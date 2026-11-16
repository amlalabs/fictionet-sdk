//! TCP sockets with the shape of tokio's.

use crate::{
    Handle,
    shared::{Listener, Phase, Stream, lock},
};
use std::{
    future::poll_fn,
    io,
    net::SocketAddr,
    pin::Pin,
    task::{Context, Poll},
};
use tokio::io::{AsyncRead, AsyncWrite, ReadBuf};

/// The address a socket binds: the host's own, or the unspecified address
/// standing for it. The port must be named.
pub(crate) fn local(host: std::net::IpAddr, addr: SocketAddr) -> io::Result<SocketAddr> {
    if addr.port() == 0 {
        return Err(io::ErrorKind::InvalidInput.into());
    }
    if addr.ip().is_unspecified() || addr.ip() == host {
        Ok(SocketAddr::new(host, addr.port()))
    } else {
        Err(io::ErrorKind::AddrNotAvailable.into())
    }
}

/// A TCP port that accepts connections, like `tokio::net::TcpListener`.
pub struct TcpListener {
    handle: Handle,
    local: SocketAddr,
}

impl TcpListener {
    /// Listens on a port of the host. Connections to it are accepted from
    /// the host's next step on.
    pub async fn bind(handle: &Handle, addr: SocketAddr) -> io::Result<Self> {
        let mut state = lock(&handle.shared);
        let local = local(state.address, addr)?;
        if state.listeners.contains_key(&local.port()) {
            return Err(io::ErrorKind::AddrInUse.into());
        }
        state.listeners.insert(local.port(), Listener::default());
        Ok(Self {
            handle: handle.clone(),
            local,
        })
    }

    /// The next established connection and its peer's address.
    pub async fn accept(&self) -> io::Result<(TcpStream, SocketAddr)> {
        poll_fn(|cx| {
            let mut guard = lock(&self.handle.shared);
            let state = &mut *guard;
            let Some(listener) = state.listeners.get_mut(&self.local.port()) else {
                return Poll::Ready(Err(io::ErrorKind::NotConnected.into()));
            };
            while let Some(name) = listener.ready.pop_front() {
                if let Some(stream) = state.streams.get(&name) {
                    let stream = (
                        TcpStream {
                            handle: self.handle.clone(),
                            name,
                        },
                        stream.remote,
                    );
                    return Poll::Ready(Ok(stream));
                }
            }
            listener.waker = Some(cx.waker().clone());
            Poll::Pending
        })
        .await
    }

    pub fn local_addr(&self) -> io::Result<SocketAddr> {
        Ok(self.local)
    }
}

impl Drop for TcpListener {
    fn drop(&mut self) {
        let mut guard = lock(&self.handle.shared);
        let state = &mut *guard;
        if let Some(listener) = state.listeners.remove(&self.local.port()) {
            for name in listener.ready {
                if let Some(stream) = state.streams.get_mut(&name) {
                    stream.dropped = true;
                    state.touch(name);
                }
            }
        }
    }
}

/// One TCP connection, like `tokio::net::TcpStream`. Reads and writes go
/// through tokio's `AsyncRead` and `AsyncWrite`. Dropping it closes the
/// connection after the bytes already written.
pub struct TcpStream {
    handle: Handle,
    name: u64,
}

impl TcpStream {
    /// Opens a connection from the host to `addr`.
    pub async fn connect(handle: &Handle, addr: SocketAddr) -> io::Result<Self> {
        let stream = {
            let mut state = lock(&handle.shared);
            let name = state.name();
            let local = SocketAddr::new(state.address, 0);
            state.streams.insert(name, Stream::new(false, local, addr));
            state.connects.push_back(name);
            state.stir();
            Self {
                handle: handle.clone(),
                name,
            }
        };
        poll_fn(|cx| {
            let mut state = lock(&handle.shared);
            match state.streams.get_mut(&stream.name) {
                Some(found) => match found.phase {
                    Phase::Open => Poll::Ready(io::Result::Ok(())),
                    Phase::Over => Poll::Ready(Err(io::ErrorKind::ConnectionRefused.into())),
                    Phase::Opening => {
                        found.writer = Some(cx.waker().clone());
                        Poll::Pending
                    }
                },
                None => Poll::Ready(Err(io::ErrorKind::NotConnected.into())),
            }
        })
        .await?;
        Ok(stream)
    }

    pub fn local_addr(&self) -> io::Result<SocketAddr> {
        self.address(|stream| stream.local)
    }

    pub fn peer_addr(&self) -> io::Result<SocketAddr> {
        self.address(|stream| stream.remote)
    }

    fn address(&self, of: impl FnOnce(&Stream) -> SocketAddr) -> io::Result<SocketAddr> {
        lock(&self.handle.shared)
            .streams
            .get(&self.name)
            .map(of)
            .ok_or_else(|| io::ErrorKind::NotConnected.into())
    }
}

impl AsyncRead for TcpStream {
    fn poll_read(
        self: Pin<&mut Self>,
        cx: &mut Context<'_>,
        buf: &mut ReadBuf<'_>,
    ) -> Poll<io::Result<()>> {
        let mut guard = lock(&self.handle.shared);
        let state = &mut *guard;
        let Some(stream) = state.streams.get_mut(&self.name) else {
            return Poll::Ready(Err(io::ErrorKind::NotConnected.into()));
        };
        let count = buf.remaining().min(stream.inbox.len());
        if count > 0 {
            let (front, back) = stream.inbox.as_slices();
            let first = count.min(front.len());
            buf.put_slice(front.get(..first).unwrap_or_default());
            buf.put_slice(back.get(..count.saturating_sub(first)).unwrap_or_default());
            stream.inbox.drain(..count);
            stream.taken = stream.taken.saturating_add(count);
            state.touch(self.name);
            Poll::Ready(Ok(()))
        } else if buf.remaining() == 0 || (stream.ended && !stream.reset) {
            Poll::Ready(Ok(()))
        } else if stream.reset {
            Poll::Ready(Err(io::ErrorKind::ConnectionReset.into()))
        } else {
            stream.reader = Some(cx.waker().clone());
            Poll::Pending
        }
    }
}

impl AsyncWrite for TcpStream {
    fn poll_write(
        self: Pin<&mut Self>,
        cx: &mut Context<'_>,
        buf: &[u8],
    ) -> Poll<io::Result<usize>> {
        let mut guard = lock(&self.handle.shared);
        let state = &mut *guard;
        let Some(stream) = state.streams.get_mut(&self.name) else {
            return Poll::Ready(Err(io::ErrorKind::NotConnected.into()));
        };
        if stream.reset {
            return Poll::Ready(Err(io::ErrorKind::ConnectionReset.into()));
        }
        if stream.shutdown || stream.phase == Phase::Over {
            return Poll::Ready(Err(io::ErrorKind::BrokenPipe.into()));
        }
        let room = stream.credit.saturating_sub(stream.outbox.len());
        let count = buf.len().min(room);
        if count == 0 && !buf.is_empty() {
            stream.writer = Some(cx.waker().clone());
            return Poll::Pending;
        }
        stream
            .outbox
            .extend_from_slice(buf.get(..count).unwrap_or_default());
        state.touch(self.name);
        Poll::Ready(Ok(count))
    }

    /// Written bytes go to TCP when the task next yields, with no flush.
    fn poll_flush(self: Pin<&mut Self>, _cx: &mut Context<'_>) -> Poll<io::Result<()>> {
        Poll::Ready(Ok(()))
    }

    fn poll_shutdown(self: Pin<&mut Self>, _cx: &mut Context<'_>) -> Poll<io::Result<()>> {
        let mut guard = lock(&self.handle.shared);
        let state = &mut *guard;
        if let Some(stream) = state.streams.get_mut(&self.name) {
            stream.shutdown = true;
            state.touch(self.name);
        }
        Poll::Ready(Ok(()))
    }
}

impl Drop for TcpStream {
    fn drop(&mut self) {
        let mut guard = lock(&self.handle.shared);
        let state = &mut *guard;
        if let Some(stream) = state.streams.get_mut(&self.name) {
            stream.dropped = true;
            stream.reader = None;
            stream.writer = None;
            if stream.phase == Phase::Over {
                state.streams.remove(&self.name);
            } else {
                state.touch(self.name);
            }
        }
    }
}
