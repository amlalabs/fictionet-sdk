//! A UDP socket with the shape of tokio's.

use crate::{
    Handle,
    shared::{Datagrams, lock},
    tcp::local,
};
use std::{future::poll_fn, io, net::SocketAddr, task::Poll};

/// The most bytes one IPv4 UDP datagram carries.
const LARGEST: usize = 65507;

/// One UDP port of the host, like `tokio::net::UdpSocket`. IPv4 only, as
/// the engine is. It holds one arrived datagram at a time, and a datagram
/// that arrives before the last was received is dropped.
pub struct UdpSocket {
    handle: Handle,
    local: SocketAddr,
}

impl UdpSocket {
    /// Binds a port of the host. It receives only if the host's UDP engine
    /// was made with that port.
    pub async fn bind(handle: &Handle, addr: SocketAddr) -> io::Result<Self> {
        let mut state = lock(&handle.shared);
        let local = local(state.address, addr)?;
        if state.datagrams.contains_key(&local.port()) {
            return Err(io::ErrorKind::AddrInUse.into());
        }
        state.datagrams.insert(local.port(), Datagrams::default());
        Ok(Self {
            handle: handle.clone(),
            local,
        })
    }

    /// Sends one datagram, once the socket's last one has gone to the
    /// engine.
    pub async fn send_to(&self, buf: &[u8], target: SocketAddr) -> io::Result<usize> {
        if !target.is_ipv4() || !self.local.is_ipv4() {
            return Err(io::ErrorKind::Unsupported.into());
        }
        if buf.len() > LARGEST {
            return Err(io::ErrorKind::InvalidInput.into());
        }
        poll_fn(|cx| {
            let mut state = lock(&self.handle.shared);
            let Some(socket) = state.datagrams.get_mut(&self.local.port()) else {
                return Poll::Ready(Err(io::ErrorKind::NotConnected.into()));
            };
            if socket.outbox.is_some() {
                socket.sender = Some(cx.waker().clone());
                return Poll::Pending;
            }
            socket.outbox = Some((target, buf.to_vec()));
            state.stir();
            Poll::Ready(Ok(buf.len()))
        })
        .await
    }

    /// Receives one datagram and its sender. Bytes past `buf` are dropped.
    pub async fn recv_from(&self, buf: &mut [u8]) -> io::Result<(usize, SocketAddr)> {
        poll_fn(|cx| {
            let mut state = lock(&self.handle.shared);
            let Some(socket) = state.datagrams.get_mut(&self.local.port()) else {
                return Poll::Ready(Err(io::ErrorKind::NotConnected.into()));
            };
            match socket.inbox.take() {
                Some((from, bytes)) => {
                    let count = bytes.len().min(buf.len());
                    if let (Some(to), Some(bytes)) = (buf.get_mut(..count), bytes.get(..count)) {
                        to.copy_from_slice(bytes);
                    }
                    Poll::Ready(Ok((count, from)))
                }
                None => {
                    socket.receiver = Some(cx.waker().clone());
                    Poll::Pending
                }
            }
        })
        .await
    }

    pub fn local_addr(&self) -> io::Result<SocketAddr> {
        Ok(self.local)
    }
}

impl Drop for UdpSocket {
    fn drop(&mut self) {
        lock(&self.handle.shared)
            .datagrams
            .remove(&self.local.port());
    }
}
