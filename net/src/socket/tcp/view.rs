//! A TCP socket of a set, read: `SocketSet::get` hands one out. Every
//! answer is the host's STATUS (`Tcp::status`) of the socket's connection,
//! or what the socket keeps (its settings, its buffers' sizes, what it
//! listened on).

use crate::socket::tcp::Algorithm;
use fictionet_interface_streams::tcp::{TcpName, TcpStatus};

use super::{Host, Seat, Socket, State, ip_of, state_of};
use crate::iface::SocketStorage;
use crate::socket::Socket as SetSocket;
use crate::time::Duration;
use crate::wire::{IpEndpoint, IpListenEndpoint};

/// A TCP socket of a set, to read: the set's host and the socket's place.
#[derive(Clone, Copy)]
pub struct View<'s, 'a> {
    host: &'s Host<'a>,
    at: usize,
}

impl core::fmt::Debug for View<'_, '_> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_struct("View")
            .field("at", &self.at)
            .field("state", &self.state())
            .finish_non_exhaustive()
    }
}

#[cold]
#[inline(never)]
#[allow(clippy::panic)]
fn invalid_socket_slot(wrong_type: bool) -> ! {
    assert!(!wrong_type, "handle refers to a socket of a wrong type");
    panic!("handle does not refer to a valid socket")
}

/// The TCP socket in slot `at` of `host`'s memory.
///
/// # Panics
///
/// When the slot holds no socket, or one of another kind.
#[inline]
pub fn socket_at<'s, 'a>(host: &'s Host<'a>, at: usize) -> &'s Socket<'a> {
    match host.memory().storage.as_ref().get(at) {
        Some(SocketStorage {
            socket: Some(SetSocket::Tcp(s)),
        }) => s,
        other => invalid_socket_slot(matches!(other, Some(SocketStorage { socket: Some(_) }))),
    }
}

pub(crate) fn owned_socket_at<'s, 'a>(host: &'s Host<'a>, at: usize) -> &'s Socket<'a> {
    let socket = socket_at(host, at);
    if socket.shell().leaving {
        invalid_socket_slot(false);
    }
    socket
}

impl<'s, 'a> View<'s, 'a> {
    /// The TCP socket in slot `at` of `host`'s memory.
    pub(crate) fn of(host: &'s Host<'a>, at: usize) -> Self {
        let _ = owned_socket_at(host, at);
        Self { host, at }
    }

    /// The same, with the name the caller holds for it.
    pub(crate) const fn at(host: &'s Host<'a>, at: usize) -> Self {
        Self { host, at }
    }

    /// The socket's connection: none unless the slot holds a TCP socket
    /// whose row is seated, as only a seated row is given an OPEN.
    #[inline]
    pub(crate) fn name(&self) -> Option<TcpName> {
        match self.host.memory().storage.as_ref().get(self.at) {
            Some(SocketStorage {
                socket:
                    Some(SetSocket::Tcp(Socket {
                        seat: Seat::Seated(_, shell),
                    })),
            }) => shell.generation.map(|generation| TcpName {
                row: self.at,
                generation,
            }),
            _ => None,
        }
    }

    #[inline]
    fn slot(&self) -> &'s Socket<'a> {
        socket_at(self.host, self.at)
    }

    /// STATUS of the connection; none in CLOSED.
    #[inline]
    pub(crate) fn status(&self) -> Option<TcpStatus> {
        match self.name() {
            Some(name) => self.host.status(name),
            None => None,
        }
    }

    /// The connection's state; before the host has its key, the state the
    /// OPEN asked for.
    #[inline]
    #[must_use]
    pub fn state(&self) -> State {
        match self.host.row_state(self.at) {
            Some(st) => state_of(Some(st)),
            None => self.slot().asked_state(),
        }
    }

    /// Whether the socket is open: neither CLOSED nor TIME-WAIT.
    #[must_use]
    pub fn is_open(&self) -> bool {
        !matches!(self.state(), State::Closed | State::TimeWait)
    }

    /// Whether the socket listens.
    #[must_use]
    pub fn is_listening(&self) -> bool {
        matches!(self.state(), State::Listen)
    }

    /// Whether the socket has a connection, in any state but CLOSED,
    /// LISTEN and TIME-WAIT.
    #[must_use]
    pub fn is_active(&self) -> bool {
        !matches!(
            self.state(),
            State::Closed | State::Listen | State::TimeWait
        )
    }

    /// Whether data may still be sent: ESTABLISHED or CLOSE-WAIT, before
    /// `close`.
    #[inline]
    #[must_use]
    pub fn may_send(&self) -> bool {
        self.host.row_may_send(self.at)
    }

    /// Whether data may still arrive: ESTABLISHED, FIN-WAIT-1 or
    /// FIN-WAIT-2, or data waits to be read (`can_recv`).
    #[inline]
    #[must_use]
    pub fn may_recv(&self) -> bool {
        self.host.row_may_recv(self.at)
    }

    /// Whether data can be sent now: `may_send` and room in the buffer.
    #[inline]
    #[must_use]
    pub fn can_send(&self) -> bool {
        self.host.row_can_send(self.at)
    }

    /// Whether data waits to be read. Not in CLOSED: the octets a
    /// connection left unread went with it, and RECEIVE there is refused
    /// (RFC 9293 section 3.10.3, CLOSED STATE).
    #[inline]
    #[must_use]
    pub fn can_recv(&self) -> bool {
        self.host.row_ready(self.at)
    }

    /// The receive buffer's size.
    #[must_use]
    pub fn recv_capacity(&self) -> usize {
        self.slot().recv_capacity()
    }

    /// The send buffer's size.
    #[must_use]
    pub fn send_capacity(&self) -> usize {
        self.slot().send_capacity()
    }

    /// The octets waiting to be read.
    #[must_use]
    pub fn recv_queue(&self) -> usize {
        self.status().map_or(0, |st| st.ready)
    }

    /// The octets in the send buffer: not yet sent, or not yet
    /// acknowledged.
    #[must_use]
    pub fn send_queue(&self) -> usize {
        self.status().map_or(0, |st| st.queued)
    }

    /// The local endpoint of a connection.
    #[must_use]
    pub fn local_endpoint(&self) -> Option<IpEndpoint> {
        match self.status() {
            Some(st) if !matches!(state_of(Some(st.state)), State::Listen) => {
                Some(IpEndpoint::new(ip_of(st.local_address), st.local_port))
            }
            Some(_) => None,
            None => self.slot().local_endpoint(),
        }
    }

    /// The remote endpoint of a connection.
    #[must_use]
    pub fn remote_endpoint(&self) -> Option<IpEndpoint> {
        match self.status() {
            Some(st) if !matches!(state_of(Some(st.state)), State::Listen) => {
                Some(IpEndpoint::new(ip_of(st.remote_address), st.remote_port))
            }
            Some(_) => None,
            None => self.slot().remote_endpoint(),
        }
    }

    /// What the socket listens on, or listened on before its connection;
    /// the unspecified endpoint for an active socket.
    #[must_use]
    pub fn listen_endpoint(&self) -> IpListenEndpoint {
        if matches!(self.state(), State::Closed) {
            return self.slot().listen_endpoint();
        }
        self.slot().listened()
    }

    /// The user timeout, in whole milliseconds.
    #[must_use]
    pub fn timeout(&self) -> Option<Duration> {
        self.slot().timeout()
    }

    /// The keep-alive interval, in whole milliseconds.
    #[must_use]
    pub fn keep_alive(&self) -> Option<Duration> {
        self.slot().keep_alive()
    }

    /// The delayed-ACK time, or `None` for immediate ACKs.
    #[must_use]
    pub fn ack_delay(&self) -> Option<Duration> {
        self.slot().ack_delay()
    }

    /// Whether Nagle's algorithm is on.
    #[must_use]
    pub fn nagle_enabled(&self) -> bool {
        self.slot().nagle_enabled()
    }

    /// The hop limit set, `None` for the interface's.
    #[must_use]
    pub fn hop_limit(&self) -> Option<u8> {
        self.slot().hop_limit()
    }

    /// The per-connection Diffserv / TOS field.
    #[must_use]
    pub fn tos(&self) -> u8 {
        self.slot().tos()
    }

    /// The selected congestion control algorithm.
    #[must_use]
    pub fn congestion_control(&self) -> Algorithm {
        self.slot().congestion_control()
    }

    /// Whether TCP timestamps are enabled on this socket (off by default).
    #[must_use]
    pub fn timestamp_enabled(&self) -> bool {
        self.slot().timestamp_enabled()
    }
}
