//! A TCP socket, as smoltcp's `socket::tcp::Socket` is used: made on two
//! buffers, then `listen` or `connect`, `send`/`recv` between polls, and
//! `close` or `abort`.
//!
//! The socket is one row of the TCP layer (`fictionet_layer_tcp::Conn`)
//! on its two buffers: its calls are the row's OPEN, SEND, RECEIVE, CLOSE
//! and ABORT, with the data read and written in place in the buffers, and
//! its state is the row's. The layer runs the rows at each poll.
//!
//! What differs from smoltcp:
//! - A listening socket becomes the connection of the first SYN it takes,
//!   as smoltcp's does, and returns to LISTEN when that connection is
//!   reset in SYN-RECEIVED.
//! - The MSS offered is 1460 on IPv4 and 1440 on IPv6; window scaling is
//!   offered when the receive buffer is larger than 65535 octets, and
//!   timestamps on every SYN.
//! - The delayed ACK (10 ms unless set) waits for its time or a second
//!   segment of text, whichever comes first.
//! - The keep-alive and user timeout are kept but not yet used.

use fictionet_layer_boundary::Addresses;
use fictionet_layer_tcp::{CallError, Conn, Ends, Nagle, State as Row};
use fictionet_proto_tcp::segment::Network;

use crate::iface::Context;
use crate::storage::ManagedSlice;
use crate::time::Duration;
use crate::wire::{IpAddress, IpEndpoint, IpListenEndpoint, Ipv4Address, Ipv6Address};

/// The connection states of RFC 9293 3.3.2.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum State {
    /// No connection.
    Closed,
    /// Waiting for a connection request.
    Listen,
    /// A connection request sent.
    SynSent,
    /// A connection request received and answered.
    SynReceived,
    /// Open.
    Established,
    /// Closed by this end, the FIN not yet acknowledged.
    FinWait1,
    /// Closed by this end and acknowledged.
    FinWait2,
    /// Closed by the peer.
    CloseWait,
    /// Closed by both ends at once.
    Closing,
    /// Closed by the peer, then by this end.
    LastAck,
    /// Waiting out old segments.
    TimeWait,
}

impl core::fmt::Display for State {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        let name = match self {
            Self::Closed => "CLOSED",
            Self::Listen => "LISTEN",
            Self::SynSent => "SYN-SENT",
            Self::SynReceived => "SYN-RECEIVED",
            Self::Established => "ESTABLISHED",
            Self::FinWait1 => "FIN-WAIT-1",
            Self::FinWait2 => "FIN-WAIT-2",
            Self::CloseWait => "CLOSE-WAIT",
            Self::Closing => "CLOSING",
            Self::LastAck => "LAST-ACK",
            Self::TimeWait => "TIME-WAIT",
        };
        f.write_str(name)
    }
}

const fn state_of(state: Row) -> State {
    match state {
        Row::Closed => State::Closed,
        Row::Listen => State::Listen,
        Row::SynSent => State::SynSent,
        Row::SynReceived => State::SynReceived,
        Row::Established => State::Established,
        Row::FinWait1 => State::FinWait1,
        Row::FinWait2 => State::FinWait2,
        Row::CloseWait => State::CloseWait,
        Row::Closing => State::Closing,
        Row::LastAck => State::LastAck,
        Row::TimeWait => State::TimeWait,
    }
}

/// Why `listen` failed.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ListenError {
    /// The socket is open.
    InvalidState,
    /// The port is zero.
    Unaddressable,
}

/// Why `connect` failed.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ConnectError {
    /// The socket is open.
    InvalidState,
    /// An address or port is unspecified, or no source address reaches the
    /// remote.
    Unaddressable,
}

/// Why `send` failed.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum SendError {
    /// The connection does not take data now.
    InvalidState,
}

/// Why `recv` failed.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum RecvError {
    /// The connection gives no data in its state.
    InvalidState,
    /// The peer closed its side and every octet was read.
    Finished,
}

macro_rules! display_as_debug {
    ($($t:ty),*) => {$(
        impl core::fmt::Display for $t {
            fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
                write!(f, "{self:?}")
            }
        }
        impl std::error::Error for $t {}
    )*};
}

display_as_debug!(ListenError, ConnectError, SendError, RecvError);

/// A socket buffer: the caller's storage.
#[derive(Debug)]
pub struct SocketBuffer<'a> {
    storage: ManagedSlice<'a, u8>,
}

impl<'a> SocketBuffer<'a> {
    /// A buffer over `storage`.
    pub fn new<S: Into<ManagedSlice<'a, u8>>>(storage: S) -> Self {
        Self {
            storage: storage.into(),
        }
    }

    /// Its size.
    #[must_use]
    pub fn capacity(&self) -> usize {
        self.storage.len()
    }
}

/// A TCP socket: one row of the TCP layer.
pub struct Socket<'a> {
    /// The row.
    pub(crate) conn: Conn<ManagedSlice<'a, u8>>,
    timeout: Option<Duration>,
    keep_alive: Option<Duration>,
    ack_delay: Option<Duration>,
}

impl core::fmt::Debug for Socket<'_> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_struct("Socket")
            .field("state", &self.state())
            .field("local", &self.local_endpoint())
            .field("remote", &self.remote_endpoint())
            .field("snd_una", &self.conn.send.una)
            .field("snd_nxt", &self.conn.send.next)
            .field("rcv_nxt", &self.conn.recv.next)
            .finish_non_exhaustive()
    }
}

/// An address of the wire module as the layers read it.
const fn bits(address: IpAddress) -> Option<u32> {
    match address {
        IpAddress::Ipv4(a) => Some(a.to_bits()),
        IpAddress::Ipv6(_) => None,
    }
}

/// The ends of a connection from `local` to `remote`.
const fn ends_of(local: IpAddress, local_port: u16, remote: IpEndpoint) -> Option<Ends> {
    let network = match (local, remote.addr) {
        (IpAddress::Ipv4(s), IpAddress::Ipv4(d)) => Network::V4 {
            source: s.to_bits(),
            destination: d.to_bits(),
        },
        (IpAddress::Ipv6(s), IpAddress::Ipv6(d)) => Network::V6 {
            source: s.to_bits(),
            destination: d.to_bits(),
        },
        _ => return None,
    };
    Some(Ends {
        network,
        local_port,
        remote_port: remote.port,
    })
}

impl<'a> Socket<'a> {
    /// A closed socket that receives into `rx_buffer` and sends from
    /// `tx_buffer`.
    #[must_use]
    pub fn new<T: Into<SocketBuffer<'a>>>(rx_buffer: T, tx_buffer: T) -> Self {
        let rx = rx_buffer.into();
        let tx = tx_buffer.into();
        let mut socket = Self {
            conn: Conn::closed(rx.storage, tx.storage),
            timeout: None,
            keep_alive: None,
            ack_delay: None,
        };
        socket.set_ack_delay(Some(Duration::from_millis(10)));
        socket
    }

    /// The connection's state.
    #[must_use]
    pub const fn state(&self) -> State {
        state_of(self.conn.state)
    }

    /// Takes the last soft ICMP error about the connection (RFC 1122
    /// section 4.2.3.9: TCP "SHOULD make the information available to the
    /// application"). smoltcp has no such call.
    pub const fn take_icmp_error(&mut self) -> Option<fictionet_layer_boundary::Message> {
        self.conn.soft_error.take()
    }

    /// Whether the socket is open: neither CLOSED, LISTEN nor TIME-WAIT.
    #[must_use]
    pub const fn is_open(&self) -> bool {
        !matches!(self.conn.state, Row::Closed | Row::TimeWait)
    }

    /// Whether the socket listens.
    #[must_use]
    pub const fn is_listening(&self) -> bool {
        matches!(self.conn.state, Row::Listen)
    }

    /// Whether the socket has a connection, in any state but CLOSED,
    /// LISTEN and TIME-WAIT.
    #[must_use]
    pub const fn is_active(&self) -> bool {
        !matches!(self.conn.state, Row::Closed | Row::Listen | Row::TimeWait)
    }

    /// Whether data may still be sent: ESTABLISHED or CLOSE-WAIT, before
    /// `close`.
    #[must_use]
    pub const fn may_send(&self) -> bool {
        matches!(self.conn.state, Row::Established | Row::CloseWait)
            & matches!(self.conn.send.fin, fictionet_layer_tcp::Fin::None)
    }

    /// Whether data may still arrive.
    #[must_use]
    pub const fn may_recv(&self) -> bool {
        matches!(
            self.conn.state,
            Row::Established | Row::FinWait1 | Row::FinWait2
        ) | (self.conn.recv.buffer.len > 0)
    }

    /// Whether data can be sent now: `may_send` and room in the buffer.
    #[must_use]
    pub fn can_send(&self) -> bool {
        self.may_send() & (self.conn.send.buffer.room() > 0)
    }

    /// Whether data waits to be read.
    #[must_use]
    pub const fn can_recv(&self) -> bool {
        self.conn.recv.buffer.len > 0
    }

    /// The octets waiting to be read.
    #[must_use]
    pub const fn recv_queue(&self) -> usize {
        self.conn.recv.buffer.len
    }

    /// The octets not yet acknowledged.
    #[must_use]
    pub const fn send_queue(&self) -> usize {
        self.conn.send.buffer.len
    }

    /// The local endpoint of a connection.
    #[must_use]
    pub const fn local_endpoint(&self) -> Option<IpEndpoint> {
        if !self.is_active() {
            return None;
        }
        let addr = match self.conn.ends.network {
            Network::V4 { source, .. } => IpAddress::Ipv4(Ipv4Address::from_bits(source)),
            Network::V6 { source, .. } => IpAddress::Ipv6(Ipv6Address::from_bits(source)),
        };
        Some(IpEndpoint::new(addr, self.conn.ends.local_port))
    }

    /// The remote endpoint of a connection.
    #[must_use]
    pub const fn remote_endpoint(&self) -> Option<IpEndpoint> {
        if !self.is_active() {
            return None;
        }
        let addr = match self.conn.ends.network {
            Network::V4 { destination, .. } => IpAddress::Ipv4(Ipv4Address::from_bits(destination)),
            Network::V6 { destination, .. } => IpAddress::Ipv6(Ipv6Address::from_bits(destination)),
        };
        Some(IpEndpoint::new(addr, self.conn.ends.remote_port))
    }

    /// What a listening socket listens on.
    #[must_use]
    pub const fn listen_endpoint(&self) -> IpListenEndpoint {
        IpListenEndpoint {
            addr: None,
            port: self.conn.ends.local_port,
        }
    }

    /// Sets the user timeout.
    pub const fn set_timeout(&mut self, duration: Option<Duration>) {
        self.timeout = duration;
    }

    /// The user timeout.
    #[must_use]
    pub const fn timeout(&self) -> Option<Duration> {
        self.timeout
    }

    /// Sets the keep-alive interval.
    pub const fn set_keep_alive(&mut self, interval: Option<Duration>) {
        self.keep_alive = interval;
    }

    /// Sets the delayed-ACK time.
    pub const fn set_ack_delay(&mut self, duration: Option<Duration>) {
        self.ack_delay = duration;
        self.conn.ack_delay_ms = match duration {
            Some(d) => d.total_millis(),
            None => 0,
        };
    }

    /// Turns Nagle's algorithm on or off.
    pub const fn set_nagle_enabled(&mut self, enabled: bool) {
        self.conn.nagle = if enabled { Nagle::On } else { Nagle::Off };
    }

    /// Listens on `local_endpoint`'s port (a passive OPEN).
    ///
    /// # Errors
    ///
    /// `Unaddressable` for port zero, `InvalidState` when open.
    pub fn listen<T: Into<IpListenEndpoint>>(
        &mut self,
        local_endpoint: T,
    ) -> Result<(), ListenError> {
        let endpoint = local_endpoint.into();
        if endpoint.port == 0 {
            return Err(ListenError::Unaddressable);
        }
        match self.conn.open_passive(endpoint.port) {
            Ok(()) => Ok(()),
            Err(_) => Err(ListenError::InvalidState),
        }
    }

    /// Connects to `remote_endpoint` from `local_endpoint` (an active
    /// OPEN); the SYN goes at the next poll.
    ///
    /// # Errors
    ///
    /// `Unaddressable` for an unspecified remote or port, or a remote no
    /// local address reaches; `InvalidState` when open.
    pub fn connect<T, U>(
        &mut self,
        cx: &mut Context,
        remote_endpoint: T,
        local_endpoint: U,
    ) -> Result<(), ConnectError>
    where
        T: Into<IpEndpoint>,
        U: Into<IpListenEndpoint>,
    {
        let remote = remote_endpoint.into();
        let local = local_endpoint.into();
        if (remote.port == 0) | (local.port == 0) | remote.addr.is_unspecified() {
            return Err(ConnectError::Unaddressable);
        }
        let source = match local.addr {
            Some(a) => a,
            None => match cx.get_source_address(&remote.addr) {
                Some(a) => a,
                None => return Err(ConnectError::Unaddressable),
            },
        };
        let Some(ends) = ends_of(source, local.port, remote) else {
            return Err(ConnectError::Unaddressable);
        };
        let iss = cx.next_iss();
        match self.conn.open_active(ends, iss, cx.now_ms()) {
            Ok(()) => Ok(()),
            Err(_) => Err(ConnectError::InvalidState),
        }
    }

    /// Closes this end (CLOSE): the FIN goes after the data.
    pub const fn close(&mut self) {
        let _ = self.conn.close();
    }

    /// Aborts the connection (ABORT). The reset RFC 9293 sends is not sent
    /// from a socket outside its set; the peer learns of the abort from
    /// the reset its next segment draws.
    pub const fn abort(&mut self) {
        let _ = self.conn.abort();
    }

    /// Writes as much of `data` as fits the send buffer (SEND).
    ///
    /// # Errors
    ///
    /// `InvalidState` when the connection takes no data.
    pub fn send_slice(&mut self, data: &[u8]) -> Result<usize, SendError> {
        if !self.may_send() {
            return Err(SendError::InvalidState);
        }
        match self.conn.send(data) {
            Ok(n) => Ok(n),
            Err(CallError::State | CallError::Closing) => Err(SendError::InvalidState),
        }
    }

    /// Writes into the send buffer's free room in place: `f` gets the room
    /// and answers how much it wrote and a value.
    ///
    /// # Errors
    ///
    /// `InvalidState` when the connection takes no data.
    pub fn send<F, R>(&mut self, f: F) -> Result<R, SendError>
    where
        F: FnOnce(&mut [u8]) -> (usize, R),
    {
        if !self.may_send() {
            return Err(SendError::InvalidState);
        }
        let (n, r) = f(self.conn.send.buffer.free_mut());
        self.conn.commit(n);
        Ok(r)
    }

    /// The state of the receive side for a read.
    const fn readable(&self) -> Result<(), RecvError> {
        if self.conn.recv.buffer.len > 0 {
            return Ok(());
        }
        if self.conn.recv.fin {
            return Err(RecvError::Finished);
        }
        if matches!(self.conn.state, Row::Closed | Row::Listen | Row::SynSent) {
            return Err(RecvError::InvalidState);
        }
        Ok(())
    }

    /// Reads from the receive buffer in place: `f` gets the first run of
    /// ready octets and answers how many it took and a value.
    ///
    /// # Errors
    ///
    /// `Finished` once the peer closed and every octet was read,
    /// `InvalidState` with no connection.
    pub fn recv<F, R>(&mut self, f: F) -> Result<R, RecvError>
    where
        F: FnOnce(&mut [u8]) -> (usize, R),
    {
        self.readable()?;
        let len = self.conn.recv.buffer.len;
        let start = self.conn.recv.buffer.start;
        let capacity = self.conn.recv.buffer.capacity();
        let end = if start + len <= capacity {
            start + len
        } else {
            capacity
        };
        let storage: &mut [u8] = self.conn.recv.buffer.storage.as_mut();
        let (n, r) = f(&mut storage[start..end]);
        self.conn.consume(n);
        Ok(r)
    }

    /// Copies ready octets into `data` and takes them (RECEIVE).
    ///
    /// # Errors
    ///
    /// As `recv`.
    pub fn recv_slice(&mut self, data: &mut [u8]) -> Result<usize, RecvError> {
        self.readable()?;
        let n = self.copy_out(data);
        self.conn.consume(n);
        Ok(n)
    }

    /// Copies ready octets into `data` without taking them.
    ///
    /// # Errors
    ///
    /// As `recv`.
    pub fn peek_slice(&mut self, data: &mut [u8]) -> Result<usize, RecvError> {
        self.readable()?;
        Ok(self.copy_out(data))
    }

    /// Copies as many ready octets as fit into `data`.
    fn copy_out(&self, data: &mut [u8]) -> usize {
        let (first, second) = self.conn.readable();
        let a = first.len().min(data.len());
        data[..a].copy_from_slice(&first[..a]);
        let b = second.len().min(data.len() - a);
        data[a..a + b].copy_from_slice(&second[..b]);
        a + b
    }

    /// The addresses of the connection as IP takes them.
    #[must_use]
    pub const fn addresses(&self) -> Addresses {
        fictionet_layer_tcp::addresses_of(&self.conn.ends.network)
    }

    /// Whether this socket's IPv4 address is `address`.
    #[must_use]
    pub const fn local_is(&self, address: IpAddress) -> bool {
        match (bits(address), self.conn.ends.network) {
            (Some(a), Network::V4 { source, .. }) => a == source,
            _ => false,
        }
    }
}
