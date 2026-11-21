//! A TCP socket, as smoltcp's `socket::tcp::Socket` is used: made on two
//! buffers, then `listen` or `connect`, `send`/`recv` between polls, and
//! `close` or `abort`.
//!
//! Underneath is one connection engine (`fictionet_engine_tcp::TcpConnection`),
//! the one-connection machine proved against its spec. The socket's two
//! buffers are handed to it with the open or listen (its `ActiveOpen` and
//! `PassiveOpen`), it keeps the received and unacknowledged octets in them,
//! and it hands them back when the connection closes (`Notice::Released`).
//!
//! What differs from smoltcp:
//! - Received octets reach `recv` in the buffers the engine delivers them
//!   in (its `Notice::Data`), one delivery at a time, not as one ring: a
//!   `recv` call sees the octets of one delivery.
//! - The engine's settings are fixed when the socket is made: an MSS of
//!   1460 (an IPv4 path MTU of 1500) whatever the device's MTU, with
//!   timestamps, window scaling, SACK and ECN offered.
//! - The initial sequence number is RFC 6528's: a clock and a keyed hash
//!   of the socket pair, keyed by the interface's random seed.

use std::cell::Cell;
use std::rc::Rc;

use fictionet_core::byte_stream::octets::Octets;
use fictionet_core::endpoints::{One, isn_hash};
use fictionet_core::{ChaCha20, Down, Holds, Queue, Room, SM, Source, Time, Up, Wake};
use fictionet_engine_tcp::{
    Arrival, Below, Command, Config, IpOutput, Notice, Route, Segment, Services, State as Engine,
    TcpConnection, flags,
};

use crate::buf::{Buf, HEAD};
use crate::iface::Context;
use crate::storage::ManagedSlice;
use crate::time::{Duration, Instant};
use crate::wire::{IpAddress, IpEndpoint, IpListenEndpoint};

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

const fn state_of(state: Engine) -> State {
    match state {
        Engine::Closed => State::Closed,
        Engine::Listen => State::Listen,
        Engine::SynSent => State::SynSent,
        Engine::Pending | Engine::SynReceived => State::SynReceived,
        Engine::Established => State::Established,
        Engine::FinWaitOne => State::FinWait1,
        Engine::FinWaitTwo => State::FinWait2,
        Engine::CloseWait => State::CloseWait,
        Engine::Closing => State::Closing,
        Engine::LastAck => State::LastAck,
        Engine::TimeWait => State::TimeWait,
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

impl core::fmt::Display for ListenError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        write!(f, "{self:?}")
    }
}
impl core::fmt::Display for ConnectError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        write!(f, "{self:?}")
    }
}
impl core::fmt::Display for SendError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        write!(f, "{self:?}")
    }
}
impl core::fmt::Display for RecvError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        write!(f, "{self:?}")
    }
}
impl std::error::Error for ListenError {}
impl std::error::Error for ConnectError {}
impl std::error::Error for SendError {}
impl std::error::Error for RecvError {}

/// A socket buffer: the caller's storage, handed to the connection with
/// its open and back when it closes.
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

impl AsRef<[u8]> for SocketBuffer<'_> {
    fn as_ref(&self) -> &[u8] {
        &self.storage
    }
}

impl AsMut<[u8]> for SocketBuffer<'_> {
    fn as_mut(&mut self) -> &mut [u8] {
        &mut self.storage
    }
}

/// What the connection engine is given besides its inputs: its ISS, the
/// buffers its segments and deliveries are written into, and what IP
/// options cost.
struct Services4 {
    /// RFC 6528's `F()` of the connection's socket pair, set by the socket
    /// before the engine draws its ISS.
    offset: Rc<Cell<u32>>,
}

impl Services<Buf> for Services4 {
    /// RFC 6528 3: the clock in four-microsecond steps plus `F()`.
    fn iss(&mut self, now: u64) -> u32 {
        (now.wrapping_mul(250) as u32).wrapping_add(self.offset.get())
    }

    /// Pooled octets, with room in front for the TCP header.
    fn buffer(&mut self, len: usize) -> Buf {
        Buf::take(len, HEAD)
    }

    /// RFC 791 3.1: a source route option's octets, padded.
    fn option_octets(&self, route: &Option<Route>) -> u32 {
        match route {
            Some(r) => (3 + 4 * u32::from(r.len)).next_multiple_of(4),
            None => 0,
        }
    }
}

/// The queues of one connection: retransmission entries, requests for IP,
/// notices, deferred segments.
const SENT: usize = 64;
const IPQ: usize = 64;
const USERQ: usize = 64;
const DEFER: usize = 64;

type Connection<'a> =
    TcpConnection<Buf, Services4, SocketBuffer<'a>, Box<[u64]>, SENT, IPQ, USERQ, DEFER>;

/// How many writes a socket keeps between polls.
const WRITES: usize = 16;

/// How many deliveries a socket keeps for `recv` before the engine keeps
/// the rest and its window closes.
const DELIVERIES: usize = 32;

/// The engine's settings for a socket whose receive buffer holds
/// `rx_capacity` octets: the window scale offered is the least that lets the
/// window cover the buffer (RFC 7323 2.3), as smoltcp chooses it.
fn config(rx_capacity: usize) -> Config {
    let bits = usize::BITS - rx_capacity.leading_zeros();
    Config {
        offered_scale: bits.saturating_sub(16).min(14) as u8,
        local_mss: 1460,
        mms_r: 1480,
        path_mtu: 1500,
        delivery_limit: 16384,
        ..Config::default()
    }
}

/// A segment the socket gives the interface: its TCP octets, its
/// addresses, and the IP settings it goes with.
pub(crate) struct Outgoing {
    pub(crate) source: IpAddress,
    pub(crate) destination: IpAddress,
    pub(crate) bytes: Buf,
    pub(crate) tos: u8,
    pub(crate) ttl: u8,
    pub(crate) receiver_limit: u32,
}

/// A TCP socket.
pub struct Socket<'a> {
    connection: Box<Connection<'a>>,
    offset: Rc<Cell<u32>>,
    /// The two buffers while the connection does not hold them.
    buffers: Option<(SocketBuffer<'a>, SocketBuffer<'a>)>,
    rx_capacity: usize,
    tx_capacity: usize,
    listen: Option<IpListenEndpoint>,
    local: Option<IpEndpoint>,
    remote: Option<IpEndpoint>,
    /// Delivered octets not yet read, oldest first.
    received: Queue<Buf, DELIVERIES>,
    received_len: usize,
    /// The peer's FIN came, after the octets in `received`.
    fin: bool,
    now: Time,
    timeout: Option<Duration>,
    keep_alive: Option<Duration>,
    nagle: bool,
    /// Writes made since the last poll, handed to the connection at the
    /// next poll's time, oldest first.
    writes: Queue<Buf, WRITES>,
    written: usize,
    /// `close` was called: the FIN may wait for the data before it, but no
    /// more data is taken, as smoltcp's state after `close`.
    closed: bool,
}

impl core::fmt::Debug for Socket<'_> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_struct("Socket")
            .field("state", &self.state())
            .field("local", &self.local)
            .field("remote", &self.remote)
            .field("unsent", &self.connection.unsent())
            .field("flight", &self.connection.in_flight())
            .field("ipq", &self.connection.ip_queued())
            .field("wake", &Wake::wake(&*self.connection))
            .field("now", &self.connection.now())
            .field("snd_wnd", &self.connection.snd_wnd())
            .field("cwnd", &self.connection.congestion_window())
            .field("rcv_wnd", &self.connection.rcv_wnd())
            .finish_non_exhaustive()
    }
}

impl<'a> Socket<'a> {
    /// A closed socket that receives into `rx_buffer` and sends from
    /// `tx_buffer`.
    ///
    /// # Panics
    ///
    /// Never: the settings are ones the engine takes.
    #[must_use]
    pub fn new<T: Into<SocketBuffer<'a>>>(rx_buffer: T, tx_buffer: T) -> Self {
        let rx = rx_buffer.into();
        let tx = tx_buffer.into();
        let rx_capacity = rx.capacity();
        let tx_capacity = tx.capacity();
        let offset = Rc::new(Cell::new(0));
        let held = vec![0u64; rx_capacity.div_ceil(64).max(1)].into_boxed_slice();
        let board = vec![0u64; (tx_capacity + 2).div_ceil(64).max(1)].into_boxed_slice();
        let services = Services4 {
            offset: Rc::clone(&offset),
        };
        let connection = Box::new(
            Connection::new(config(rx_capacity), services, held, board)
                .expect("the settings are valid"),
        );
        Self {
            connection,
            offset,
            buffers: Some((rx, tx)),
            rx_capacity,
            tx_capacity,
            listen: None,
            local: None,
            remote: None,
            received: Queue::new(),
            received_len: 0,
            fin: false,
            now: Time(0),
            timeout: None,
            keep_alive: None,
            nagle: true,
            writes: Queue::new(),
            written: 0,
            closed: false,
        }
    }

    /// The connection's state.
    #[must_use]
    pub fn state(&self) -> State {
        state_of(self.connection.state())
    }

    /// Whether the socket is open: not closed, not in TIME-WAIT.
    #[must_use]
    pub fn is_open(&self) -> bool {
        !matches!(self.state(), State::Closed | State::TimeWait)
    }

    /// Whether it waits for a connection.
    #[must_use]
    pub fn is_listening(&self) -> bool {
        self.state() == State::Listen
    }

    /// Whether a connection is in progress or open.
    #[must_use]
    pub fn is_active(&self) -> bool {
        !matches!(
            self.state(),
            State::Closed | State::TimeWait | State::Listen
        )
    }

    /// Whether the connection takes data to send.
    #[must_use]
    pub fn may_send(&self) -> bool {
        !self.closed && matches!(self.state(), State::Established | State::CloseWait)
    }

    /// Whether data may still arrive or wait to be read.
    #[must_use]
    pub fn may_recv(&self) -> bool {
        match self.state() {
            State::Established | State::FinWait1 | State::FinWait2 => true,
            _ => !self.received.is_empty(),
        }
    }

    /// Whether `send` would take at least one octet.
    #[must_use]
    pub fn can_send(&self) -> bool {
        self.may_send() && self.send_room() > 0
    }

    /// Whether `recv` would give at least one octet.
    #[must_use]
    pub const fn can_recv(&self) -> bool {
        !self.received.is_empty()
    }

    /// The octets waiting to be read.
    #[must_use]
    pub const fn recv_queue(&self) -> usize {
        self.received_len
    }

    /// The octets written and not yet acknowledged.
    #[must_use]
    pub fn send_queue(&self) -> usize {
        (self.connection.unsent() + data_in_flight(&self.connection)) as usize + self.written
    }

    /// The receive buffer's size.
    #[must_use]
    pub const fn recv_capacity(&self) -> usize {
        self.rx_capacity
    }

    /// The send buffer's size.
    #[must_use]
    pub const fn send_capacity(&self) -> usize {
        self.tx_capacity
    }

    /// This end of the connection.
    #[must_use]
    pub const fn local_endpoint(&self) -> Option<IpEndpoint> {
        self.local
    }

    /// The peer's end of the connection.
    #[must_use]
    pub const fn remote_endpoint(&self) -> Option<IpEndpoint> {
        self.remote
    }

    /// What it listens on.
    #[must_use]
    pub fn listen_endpoint(&self) -> IpListenEndpoint {
        self.listen.unwrap_or_default()
    }

    /// The user timeout (RFC 9293 3.8.4): how long sent data may stay
    /// unacknowledged before the connection is dropped.
    #[must_use]
    pub const fn timeout(&self) -> Option<Duration> {
        self.timeout
    }

    /// Sets the user timeout. `None` leaves the engine's own limits.
    pub fn set_timeout(&mut self, duration: Option<Duration>) {
        self.timeout = duration;
        if let Some(d) = duration {
            self.command(Command::SetUserTimeout(d.total_millis()));
        }
    }

    /// The keep-alive interval.
    #[must_use]
    pub const fn keep_alive(&self) -> Option<Duration> {
        self.keep_alive
    }

    /// Sends keep-alives after `interval` of quiet, and every `interval`
    /// after, as smoltcp does (RFC 1122 4.2.3.6).
    pub fn set_keep_alive(&mut self, interval: Option<Duration>) {
        self.keep_alive = interval;
        let ms = interval.map_or(7_200_000, |d| d.total_millis().max(1));
        self.command(Command::SetKeepAlive {
            on: interval.is_some(),
            idle: ms,
            interval: ms,
            limit: 9,
        });
    }

    /// The delayed-ACK time. The engine here acknowledges every segment at
    /// once (RFC 9293 3.8.6.3 allows either), so this is always `None`.
    #[must_use]
    pub const fn ack_delay(&self) -> Option<Duration> {
        None
    }

    /// Sets the delayed-ACK time. Only `None`, acknowledging at once, is
    /// what the engine here does; another value is not taken.
    pub const fn set_ack_delay(&mut self, duration: Option<Duration>) {
        let _ = duration;
    }

    /// Whether Nagle's algorithm is on (RFC 9293 3.7.4).
    #[must_use]
    pub const fn nagle_enabled(&self) -> bool {
        self.nagle
    }

    /// Turns Nagle's algorithm on or off.
    pub fn set_nagle_enabled(&mut self, enabled: bool) {
        self.nagle = enabled;
        self.command(Command::SetNagle(enabled));
    }

    /// Waits for a connection on `local_endpoint`: a passive OPEN, the
    /// socket's buffers handed to the connection with it.
    ///
    /// # Errors
    ///
    /// `Unaddressable` for port zero, `InvalidState` when the socket is
    /// open.
    pub fn listen<T: Into<IpListenEndpoint>>(
        &mut self,
        local_endpoint: T,
    ) -> Result<(), ListenError> {
        let local = local_endpoint.into();
        if local.port == 0 {
            return Err(ListenError::Unaddressable);
        }
        if self.is_open() {
            return Err(ListenError::InvalidState);
        }
        self.reset();
        let Some((receive, send)) = self.buffers.take() else {
            return Err(ListenError::InvalidState);
        };
        self.listen = Some(local);
        self.command(Command::PassiveOpen { receive, send });
        Ok(())
    }

    /// Opens a connection from `local_endpoint` to `remote_endpoint`: an
    /// active OPEN, the socket's buffers handed to the connection with it.
    /// The local address, when not given, is the interface's source for the
    /// remote.
    ///
    /// # Errors
    ///
    /// `Unaddressable` for an unspecified remote or port, or no source;
    /// `InvalidState` when the socket is open.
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
        if self.is_open() {
            return Err(ConnectError::InvalidState);
        }
        if remote.port == 0 || remote.addr.is_unspecified() || local.port == 0 {
            return Err(ConnectError::Unaddressable);
        }
        let address = match local.addr {
            Some(address) => address,
            None => cx
                .get_source_address(&remote.addr)
                .ok_or(ConnectError::Unaddressable)?,
        };
        self.reset();
        let Some((receive, send)) = self.buffers.take() else {
            return Err(ConnectError::InvalidState);
        };
        let local = IpEndpoint::new(address, local.port);
        self.local = Some(local);
        self.remote = Some(remote);
        self.now = Time(cx.now_ms());
        self.offset.set(cx.isn_offset(local, remote));
        self.command(Command::ActiveOpen {
            broadcast_remote: false,
            receive,
            send,
        });
        Ok(())
    }

    /// Closes this end: a FIN once the written data is sent. A listening
    /// socket closes at once.
    pub fn close(&mut self) {
        self.closed = true;
        self.write_out();
        self.command(Command::Close);
    }

    /// Drops the connection at once, with a reset to the peer if it was
    /// synchronized.
    pub fn abort(&mut self) {
        self.command(Command::Abort);
    }

    /// Room in the send buffer now.
    fn send_room(&self) -> usize {
        if self.writes.len() == WRITES {
            return 0;
        }
        let used = self.connection.unsent() + self.connection.in_flight() + self.written as u64;
        self.connection.send_capacity().saturating_sub(used) as usize
    }

    /// Writes up to `data.len()` octets; gives how many were taken.
    ///
    /// # Errors
    ///
    /// `InvalidState` when the connection takes no data.
    pub fn send_slice(&mut self, data: &[u8]) -> Result<usize, SendError> {
        self.send(|room| {
            let n = room.len().min(data.len());
            room[..n].copy_from_slice(&data[..n]);
            (n, n)
        })
    }

    /// Calls `f` with the free room of the send buffer, up to 16384 octets;
    /// `f` fills a prefix and gives its length and a result.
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
        let room = self.send_room().min(16384);
        let mut buf = Buf::take(room, 0);
        let (n, result) = f(buf.as_mut());
        let n = n.min(room);
        if n > 0 {
            self.written += n;
            let _ = self.writes.push(buf.part(0, n));
        }
        Ok(result)
    }

    /// Calls `f` with the oldest unread octets; `f` gives how many it read
    /// and a result.
    ///
    /// # Errors
    ///
    /// `Finished` once the peer closed and everything was read,
    /// `InvalidState` when no data can come.
    pub fn recv<F, R>(&mut self, f: F) -> Result<R, RecvError>
    where
        F: FnOnce(&mut [u8]) -> (usize, R),
    {
        self.check_recv()?;
        let Some(front) = self.received.front_mut() else {
            let (_, result) = f(&mut []);
            return Ok(result);
        };
        let (n, result) = f(front.as_mut());
        let n = n.min(front.len());
        self.consume(n);
        Ok(result)
    }

    /// Copies unread octets into `data`; gives how many.
    ///
    /// # Errors
    ///
    /// As `recv`.
    pub fn recv_slice(&mut self, data: &mut [u8]) -> Result<usize, RecvError> {
        self.check_recv()?;
        let mut read = 0;
        while read < data.len() {
            let Some(front) = self.received.front() else {
                break;
            };
            let n = front.len().min(data.len() - read);
            data[read..read + n].copy_from_slice(&front.as_ref()[..n]);
            read += n;
            self.consume(n);
        }
        Ok(read)
    }

    /// The oldest unread octets, up to `size`, left unread.
    ///
    /// # Errors
    ///
    /// As `recv`.
    pub fn peek(&mut self, size: usize) -> Result<&[u8], RecvError> {
        self.check_recv()?;
        match self.received.front() {
            Some(front) => Ok(&front.as_ref()[..size.min(front.len())]),
            None => Ok(&[]),
        }
    }

    /// Copies unread octets into `data`, leaving them unread.
    ///
    /// # Errors
    ///
    /// As `recv`.
    pub fn peek_slice(&mut self, data: &mut [u8]) -> Result<usize, RecvError> {
        self.check_recv()?;
        let mut read = 0;
        let mut at = 0;
        while read < data.len() {
            let Some(item) = self.received.get(at) else {
                break;
            };
            let n = item.len().min(data.len() - read);
            data[read..read + n].copy_from_slice(&item.as_ref()[..n]);
            read += n;
            at += 1;
        }
        Ok(read)
    }

    fn check_recv(&self) -> Result<(), RecvError> {
        if !self.received.is_empty() {
            return Ok(());
        }
        if self.fin {
            return Err(RecvError::Finished);
        }
        if self.may_recv() {
            Ok(())
        } else {
            Err(RecvError::InvalidState)
        }
    }

    /// Marks `n` octets of the oldest delivery read, and pulls the next
    /// notices in now that there is room.
    fn consume(&mut self, n: usize) {
        if let Some(front) = self.received.front_mut() {
            *front = front.part(n, front.len());
            self.received_len -= n;
            if front.is_empty() {
                let _ = self.received.pop();
            }
        }
        self.collect();
    }

    /// Back to the start: what a closed socket held is dropped, and a
    /// connection still in TIME-WAIT is aborted so its buffers come back.
    fn reset(&mut self) {
        if self.buffers.is_none() {
            self.command(Command::Abort);
        }
        while self.received.pop().is_some() {}
        while self.writes.pop().is_some() {}
        self.written = 0;
        self.received_len = 0;
        self.fin = false;
        self.closed = false;
        self.listen = None;
        self.local = None;
        self.remote = None;
    }

    /// Steps the connection on one command at the socket's clock, then
    /// takes in what it tells.
    fn command(&mut self, command: Command<Buf, SocketBuffer<'a>>) {
        let connection = &mut *self.connection;
        if Room::<Down<Command<Buf, SocketBuffer<'a>>>>::room(connection) {
            let mut one = One(Some(Down(command)));
            let _ =
                SM::<Down<Command<Buf, SocketBuffer<'a>>>>::step(connection, self.now, &mut one);
        }
        self.collect();
    }

    /// Takes in what the connection tells, while there is room to keep
    /// deliveries.
    fn collect(&mut self) {
        while self.received.len() < DELIVERIES {
            let Some(Up(notice)) =
                Source::<Up<Notice<Buf, SocketBuffer<'a>>>>::next(&mut *self.connection)
            else {
                break;
            };
            match notice {
                Notice::Data(data) => {
                    let buf = match data {
                        Octets::Range(piece) => {
                            let start = piece.start();
                            piece.buffer().part(start, start + piece.len())
                        }
                        Octets::Short(short) => Buf::copy_of(short.bytes(), 0),
                    };
                    if !buf.is_empty() {
                        self.received_len += buf.len();
                        let _ = self.received.push(buf);
                    }
                }
                Notice::EndOfStream => self.fin = true,
                Notice::Released { receive, send } => self.buffers = Some((receive, send)),
                _ => {}
            }
        }
    }

    // ---- What the interface does with the socket.

    /// Whether the socket takes a segment from `remote` to `local`: its
    /// connection's socket pair, or what it listens on.
    pub(crate) fn accepts(&self, local: IpEndpoint, remote: IpEndpoint, syn: bool) -> Accepts {
        if let (Some(l), Some(r)) = (self.local, self.remote)
            && l == local
            && r == remote
            && self.is_active()
        {
            return Accepts::Connection;
        }
        if syn
            && self.state() == State::Listen
            && let Some(on) = self.listen
            && on.port == local.port
            && on.addr.is_none_or(|a| a == local.addr)
        {
            return Accepts::Listener;
        }
        Accepts::No
    }

    /// Hands a segment from `remote` to `local` to the connection.
    pub(crate) fn input(
        &mut self,
        now: Time,
        local: IpEndpoint,
        remote: IpEndpoint,
        segment: Segment<Buf>,
        ce: bool,
        key: &[u8; 32],
    ) {
        if self.state() == State::Listen {
            self.local = Some(local);
            self.remote = Some(remote);
            self.offset.set(offset(key, local, remote));
        }
        self.now = now;
        let arrival = Arrival {
            segment,
            broadcast_destination: false,
            source_valid: true,
            more: false,
            ce,
            return_route: None,
        };
        let connection = &mut *self.connection;
        if Room::<Up<Below<Buf>>>::room(connection) {
            let mut one = One(Some(Up(Below::Segment(arrival))));
            let _ = SM::<Up<Below<Buf>>>::step(connection, now, &mut one);
        }
        self.collect();
    }

    /// A new MTU for the connection's path.
    pub(crate) fn path_mtu(&mut self, now: Time, mtu: u32) {
        let connection = &mut *self.connection;
        if Room::<Up<Below<Buf>>>::room(connection) {
            let mut one = One(Some(Up(Below::PathMtu(mtu))));
            let _ = SM::<Up<Below<Buf>>>::step(connection, now, &mut one);
        }
        self.collect();
    }

    /// Hands the writes made since the last poll to the connection.
    fn write_out(&mut self) {
        while Room::<Down<Command<Buf, SocketBuffer<'a>>>>::room(&*self.connection) {
            let Some(data) = self.writes.pop() else {
                break;
            };
            self.written -= data.len();
            self.command(Command::Write {
                data: Octets::new(data),
                urgent: false,
            });
        }
    }

    /// Brings the connection's clock to `now`: its timers run, and the
    /// writes made since the last poll go to it.
    pub(crate) fn advance(&mut self, now: Time) {
        self.now = now;
        self.write_out();
        if Time::due(Wake::wake(&*self.connection), now) {
            let mut none = One(None);
            let _ = SM::<Up<Below<Buf>>>::step(&mut *self.connection, now, &mut none);
        }
        self.collect();
    }

    /// Whether a segment waits for IP.
    pub(crate) fn holds_output(&self) -> bool {
        Holds::<Down<IpOutput<Buf>>>::holds(&*self.connection)
    }

    /// The next segment for IP, encoded, or `None`. Requests that are not
    /// segments (path discovery, negative advice) are dropped here: the
    /// interface does no path MTU discovery.
    pub(crate) fn dispatch(&mut self) -> Option<Outgoing> {
        loop {
            let Down(output) = Source::<Down<IpOutput<Buf>>>::next(&mut *self.connection)?;
            let IpOutput::Send(out) = output else {
                continue;
            };
            let (Some(local), Some(remote)) = (self.local, self.remote) else {
                continue;
            };
            let (IpAddress::Ipv4(l), IpAddress::Ipv4(r)) = (local.addr, remote.addr) else {
                continue;
            };
            let bytes = crate::segment::encode(
                (l.to_bits(), local.port),
                (r.to_bits(), remote.port),
                out.segment,
            );
            let receiver_limit = match self.connection.peer_mss() {
                Some(mss) => 40 + u32::from(mss),
                None => 576,
            };
            return Some(Outgoing {
                source: local.addr,
                destination: remote.addr,
                bytes,
                tos: (out.diffserv << 2) | (out.ecn & 3),
                ttl: out.ttl,
                receiver_limit,
            });
        }
    }

    /// When the connection next has work.
    pub(crate) fn poll_at(&self) -> Option<Instant> {
        if self.holds_output() || !self.writes.is_empty() {
            return Some(Instant::from_millis(self.now.0 as i64));
        }
        Wake::wake(&*self.connection).map(|t| Instant::from_millis(t.0 as i64))
    }
}

/// Octets of data sent and not acknowledged: the flight less a SYN or FIN.
fn data_in_flight(connection: &Connection<'_>) -> u64 {
    let flight = connection.in_flight();
    match connection.state() {
        Engine::SynSent | Engine::SynReceived => flight.saturating_sub(1),
        _ => flight,
    }
}

/// Whether a socket takes a segment.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum Accepts {
    /// It is the segment's connection.
    Connection,
    /// It listens on the segment's destination.
    Listener,
    /// Neither.
    No,
}

/// RFC 6528 3's `F()` of a socket pair under `key`.
pub(crate) fn offset(key: &[u8; 32], local: IpEndpoint, remote: IpEndpoint) -> u32 {
    isn_hash(
        &ChaCha20,
        key,
        &local.addr.to_engine(),
        local.port,
        &remote.addr.to_engine(),
        remote.port,
    )
}

/// Whether `flags` hold a SYN without an ACK or RST.
pub(crate) const fn is_syn(flags: u8) -> bool {
    flags & (flags::SYN | flags::ACK | flags::RST) == flags::SYN
}

impl core::fmt::Write for Socket<'_> {
    fn write_str(&mut self, s: &str) -> core::fmt::Result {
        let mut rest = s.as_bytes();
        while !rest.is_empty() {
            match self.send_slice(rest) {
                Ok(0) | Err(_) => return Err(core::fmt::Error),
                Ok(n) => rest = &rest[n..],
            }
        }
        Ok(())
    }
}
