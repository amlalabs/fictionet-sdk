//! TLS for the host client: the vendored rustls over a Tokio socket, each
//! connection paid from the client's budget.
//!
//! A connection charges its own view of the budget for its protocol state
//! and record buffers (see [`rustls::budget`]). A charge the budget refuses
//! leaves the bytes where they were, and the connection waits until memory
//! frees, as every runner in a world does. A charge larger than the whole
//! budget can never fit, so it fails the connection instead.

use std::io::{self, BufRead, Read, Write};
use std::sync::Arc;
use std::task::{Context, Poll, ready};

use fictionet::stdlib::layer::{Budget, Refusals, Waiter, WakeTarget};
use fictionet::stdlib::services::tls::TlsBudget;
use fictionet::sync::Mutex;
use hyper_util::rt::TokioIo;
use rustls::client::{
    ClientSessionMemoryCache, ClientSessionStore, Tls12ClientSessionValue, Tls13ClientSessionValue,
};
use rustls::pki_types::{ServerName, UnixTime};
use rustls::{ClientConfig, ClientConnection, NamedGroup, RunState};
use tokio::net::TcpStream;

/// The client's session store, shared by its connections so that a later
/// connection resumes an earlier one's session.
#[derive(Clone, Debug)]
pub(super) struct Sessions(Arc<Mutex<ClientSessionMemoryCache>>);

impl Sessions {
    pub(super) fn new(store: ClientSessionMemoryCache) -> Self {
        Self(Arc::new(Mutex::new(store)))
    }

    /// A run state for one connection: the system's randomness and clock,
    /// and these sessions.
    fn run_state(&self) -> RunState {
        RunState {
            client_sessions: Box::new(self.clone()),
            ..RunState::new(Box::new(rustls::crypto::ring::Ring), UnixTime::now())
        }
    }
}

impl ClientSessionStore for Sessions {
    fn fork(&self) -> Box<dyn ClientSessionStore> {
        self.0.lock().fork()
    }

    fn budget(&self) -> Option<rustls::budget::BudgetHandle> {
        self.0.lock().budget()
    }

    fn set_kx_hint(&mut self, server_name: &ServerName<'_>, group: NamedGroup) {
        self.0.lock().set_kx_hint(server_name, group);
    }

    fn kx_hint(&self, server_name: &ServerName<'_>) -> Option<NamedGroup> {
        self.0.lock().kx_hint(server_name)
    }

    fn set_tls12_session(&mut self, server_name: &ServerName<'_>, value: Tls12ClientSessionValue) {
        self.0.lock().set_tls12_session(server_name, value);
    }

    fn tls12_session(&self, server_name: &ServerName<'_>) -> Option<Tls12ClientSessionValue> {
        self.0.lock().tls12_session(server_name)
    }

    fn remove_tls12_session(&mut self, server_name: &ServerName<'_>) {
        self.0.lock().remove_tls12_session(server_name);
    }

    fn insert_tls13_ticket(
        &mut self,
        server_name: &ServerName<'_>,
        value: Tls13ClientSessionValue,
    ) {
        self.0.lock().insert_tls13_ticket(server_name, value);
    }

    fn take_tls13_ticket(
        &mut self,
        server_name: &ServerName<'_>,
    ) -> Option<Tls13ClientSessionValue> {
        self.0.lock().take_tls13_ticket(server_name)
    }
}

/// One TLS connection over a TCP socket.
pub(super) struct TlsStream {
    tcp: TokioIo<TcpStream>,
    tls: ClientConnection,
    /// The randomness, clock and sessions rustls reads and changes.
    shared: RunState,
    /// This connection's view of the client's budget, so its refusals are
    /// its own.
    budget: Budget,
    /// Wakes the connection's task once memory frees after a refusal.
    waiter: Option<Waiter>,
    /// The socket's read side reached its end.
    eof: bool,
    /// close_notify is queued.
    closing: bool,
}

impl TlsStream {
    /// Starts a connection on `tcp` to `name`, paid from a view of
    /// `budget`, waiting while the budget has no room for it. It keeps and
    /// resumes sessions in `sessions`.
    pub(super) async fn connect(
        tcp: TokioIo<TcpStream>,
        config: Arc<ClientConfig>,
        name: ServerName<'static>,
        budget: &Budget,
        sessions: &Sessions,
    ) -> io::Result<Self> {
        let budget = budget.view();
        let mut shared = sessions.run_state();
        let mut waiter = None;
        let tls = std::future::poll_fn(|cx| {
            let since = budget.refusals();
            shared.now = UnixTime::now();
            match TlsBudget::of(&budget).and_then(|handle| {
                ClientConnection::with_budget(config.clone(), name.clone(), handle, &mut shared)
            }) {
                Ok(tls) => Poll::Ready(Ok(tls)),
                Err(rustls::Error::BudgetExhausted) => wait(&budget, &mut waiter, cx, since),
                Err(error) => Poll::Ready(Err(io::Error::other(error))),
            }
        })
        .await?;
        let mut stream = Self {
            tcp,
            tls,
            shared,
            budget,
            waiter: None,
            eof: false,
            closing: false,
        };
        std::future::poll_fn(|cx| stream.poll_handshake(cx)).await?;
        Ok(stream)
    }

    pub(super) fn tcp(&self) -> &TokioIo<TcpStream> {
        &self.tcp
    }

    fn poll_handshake(&mut self, cx: &mut Context<'_>) -> Poll<io::Result<()>> {
        loop {
            ready!(self.poll_send(cx))?;
            if !self.tls.is_handshaking() {
                return Poll::Ready(Ok(()));
            }
            if self.eof && !self.tls.wants_budget() {
                return Poll::Ready(Err(io::Error::new(
                    io::ErrorKind::UnexpectedEof,
                    "the server closed the connection during the TLS handshake",
                )));
            }
            ready!(self.poll_receive(cx))?;
        }
    }

    /// Sends what rustls has queued, until it is all on the socket.
    fn poll_send(&mut self, cx: &mut Context<'_>) -> Poll<io::Result<()>> {
        while self.tls.wants_write() {
            let mut wire = Wire {
                tcp: self.tcp.inner(),
                cx: &mut *cx,
            };
            match self.tls.write_tls(&mut wire) {
                Ok(_) => {}
                Err(error) if error.kind() == io::ErrorKind::WouldBlock => return Poll::Pending,
                Err(error) => return Poll::Ready(Err(error)),
            }
        }
        Poll::Ready(Ok(()))
    }

    /// Reads from the socket once, unless the end was reached or a record
    /// is waiting for room, and processes what rustls holds. Ready once
    /// rustls has moved on.
    fn poll_receive(&mut self, cx: &mut Context<'_>) -> Poll<io::Result<()>> {
        if !self.eof && !self.tls.wants_budget() {
            let since = self.budget.refusals();
            let mut wire = Wire {
                tcp: self.tcp.inner(),
                cx: &mut *cx,
            };
            match self.tls.read_tls(&mut wire) {
                Ok(0) => self.eof = true,
                Ok(_) => {}
                Err(error) if error.kind() == io::ErrorKind::WouldBlock => return Poll::Pending,
                Err(error) if error.kind() == io::ErrorKind::OutOfMemory => {
                    return wait(&self.budget, &mut self.waiter, cx, since);
                }
                Err(error) => return Poll::Ready(Err(error)),
            }
        }
        let since = self.budget.refusals();
        self.shared.now = UnixTime::now();
        match self.tls.process_new_packets(&mut self.shared) {
            Ok(_) if self.tls.wants_budget() => wait(&self.budget, &mut self.waiter, cx, since),
            Ok(_) => Poll::Ready(Ok(())),
            Err(error) => {
                // The alert rustls queued tells the server why.
                let _ = self.poll_send(cx);
                Poll::Ready(Err(io::Error::new(io::ErrorKind::InvalidData, error)))
            }
        }
    }
}

impl hyper::rt::Read for TlsStream {
    fn poll_read(
        self: std::pin::Pin<&mut Self>,
        cx: &mut Context<'_>,
        mut buf: hyper::rt::ReadBufCursor<'_>,
    ) -> Poll<io::Result<()>> {
        let this = self.get_mut();
        loop {
            let stuck = this.tls.wants_budget();
            let mut reader = this.tls.reader();
            match reader.fill_buf() {
                Ok(chunk) => {
                    let n = chunk.len().min(buf.remaining());
                    buf.put_slice(&chunk[..n]);
                    reader.consume(n);
                    return Poll::Ready(Ok(()));
                }
                Err(error) if error.kind() == io::ErrorKind::WouldBlock => {}
                // Records still waiting for room come before the end.
                Err(error) if error.kind() == io::ErrorKind::UnexpectedEof && stuck => {}
                Err(error) => return Poll::Ready(Err(error)),
            }
            // A key update's answer goes out as the records arrive. A write
            // that fails is the write side's to report: a server may close
            // on an upload it refused, with its answer still to be read.
            let _ = this.poll_send(cx);
            ready!(this.poll_receive(cx))?;
        }
    }
}

impl hyper::rt::Write for TlsStream {
    fn poll_write(
        self: std::pin::Pin<&mut Self>,
        cx: &mut Context<'_>,
        bytes: &[u8],
    ) -> Poll<io::Result<usize>> {
        let this = self.get_mut();
        if bytes.is_empty() {
            return Poll::Ready(Ok(0));
        }
        loop {
            let since = this.budget.refusals();
            let taken = this.tls.writer().write(bytes)?;
            if taken > 0 {
                // What could not go out yet goes with the next write or flush.
                if let Poll::Ready(Err(error)) = this.poll_send(cx) {
                    return Poll::Ready(Err(error));
                }
                return Poll::Ready(Ok(taken));
            }
            if !this.tls.wants_write() {
                // Nothing queued holds room: the budget refused the record.
                return wait(&this.budget, &mut this.waiter, cx, since);
            }
            ready!(this.poll_send(cx))?;
        }
    }

    fn poll_flush(self: std::pin::Pin<&mut Self>, cx: &mut Context<'_>) -> Poll<io::Result<()>> {
        self.get_mut().poll_send(cx)
    }

    fn poll_shutdown(self: std::pin::Pin<&mut Self>, cx: &mut Context<'_>) -> Poll<io::Result<()>> {
        let this = self.get_mut();
        if !this.closing {
            let since = this.budget.refusals();
            if !this.tls.send_close_notify() {
                return wait(&this.budget, &mut this.waiter, cx, since);
            }
            this.closing = true;
        }
        ready!(this.poll_send(cx))?;
        hyper::rt::Write::poll_shutdown(std::pin::Pin::new(&mut this.tcp), cx)
    }
}

/// Waits for memory after a charge refused since `since`: `waiter` wakes
/// the task once a release leaves room for it. Fails if the charge needed
/// more than the whole budget, which no release can meet.
fn wait<T>(
    budget: &Budget,
    waiter: &mut Option<Waiter>,
    cx: &mut Context<'_>,
    since: Refusals,
) -> Poll<io::Result<T>> {
    if let Some(starved) = budget.starved_since(since) {
        return Poll::Ready(Err(io::Error::new(
            io::ErrorKind::OutOfMemory,
            format!(
                "the TLS connection needs {} bytes, past its budget of {}",
                starved.need, starved.limit
            ),
        )));
    }
    if !budget.refused_since(since) {
        return Poll::Ready(Err(io::Error::other(
            "the TLS connection stopped without a refused charge",
        )));
    }
    let waiting = waiter.insert(Waiter::new(WakeTarget::Task(cx.waker().clone())));
    budget.wake_when_freed(waiting, since);
    Poll::Pending
}

/// The socket as rustls reads and writes it: an operation that would block
/// registers the task for readiness and says so.
struct Wire<'a, 'b> {
    tcp: &'a TcpStream,
    cx: &'a mut Context<'b>,
}

impl Read for Wire<'_, '_> {
    fn read(&mut self, buf: &mut [u8]) -> io::Result<usize> {
        loop {
            match self.tcp.try_read(buf) {
                Err(error) if error.kind() == io::ErrorKind::WouldBlock => {
                    match self.tcp.poll_read_ready(self.cx) {
                        Poll::Ready(Ok(())) => continue,
                        Poll::Ready(Err(error)) => return Err(error),
                        Poll::Pending => return Err(io::ErrorKind::WouldBlock.into()),
                    }
                }
                result => return result,
            }
        }
    }
}

impl Write for Wire<'_, '_> {
    fn write(&mut self, bytes: &[u8]) -> io::Result<usize> {
        loop {
            match self.tcp.try_write(bytes) {
                Err(error) if error.kind() == io::ErrorKind::WouldBlock => {
                    match self.tcp.poll_write_ready(self.cx) {
                        Poll::Ready(Ok(())) => continue,
                        Poll::Ready(Err(error)) => return Err(error),
                        Poll::Pending => return Err(io::ErrorKind::WouldBlock.into()),
                    }
                }
                result => return result,
            }
        }
    }

    fn flush(&mut self) -> io::Result<()> {
        Ok(())
    }
}
