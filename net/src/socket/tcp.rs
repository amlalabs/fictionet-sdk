//! A TCP socket, as smoltcp's `socket::tcp::Socket` is used: made on two
//! buffers, then `listen` or `connect`, `send`/`recv` between polls, and
//! `close` or `abort`.
//!
//! The socket is one row of the TCP layer (`fictionet_layer_tcp::Conn`)
//! on its two buffers: its calls are the row's OPEN, SEND, RECEIVE, CLOSE,
//! ABORT and STATUS (RFC 9293 sections 3.10.1 to 3.10.6), with the data
//! read and written in place in the buffers, and its state is the row's.
//! The layer runs the rows at each poll. This module only translates
//! smoltcp's calls and answers into the row's.
//!
//! What differs from smoltcp, each by an RFC rule:
//! - `close` in ESTABLISHED enters FIN-WAIT-1 at once, as smoltcp does; in
//!   SYN-RECEIVED the CLOSE waits for ESTABLISHED, and in CLOSE-WAIT the
//!   state stays until the FIN goes (RFC 9293 section 3.10.4).
//! - `send` in SYN-SENT and SYN-RECEIVED queues the data for after the
//!   handshake (section 3.10.2: "Queue the data for transmission after
//!   entering ESTABLISHED state"); smoltcp refuses it. When a listener's
//!   connection returns to LISTEN, its queued octets go with it, and
//!   `take_abandoned` gives how many.
//! - `recv` in LISTEN, SYN-SENT and SYN-RECEIVED reads nothing (section
//!   3.10.3: "Queue for processing after entering ESTABLISHED state");
//!   smoltcp refuses it.
//! - `connect` on a socket in LISTEN makes the connection active (section
//!   3.10.1, LISTEN STATE); smoltcp refuses it. `connect` to a broadcast
//!   or multicast address is refused (MUST-46). A local port of zero takes
//!   an ephemeral port (RFC 6056 section 3.3.1); smoltcp refuses it.
//! - `listen` on a socket already in LISTEN is refused (section 3.10.1,
//!   LISTEN STATE: "error: remote socket unspecified"; MUST-41); smoltcp
//!   accepts it for the same endpoint.
//! - `listen` and `connect` on a socket in TIME-WAIT first ABORT it (in
//!   TIME-WAIT, section 3.10.5: "Respond with "ok" and delete the TCB"),
//!   as smoltcp's reset does.
//! - The user timeout (`set_timeout`) is RFC 9293's (section 3.9.1.1):
//!   it runs while data is outstanding, not while the peer answers
//!   zero-window probes (MUST-37), and with keep-alives on, after two
//!   keep-alives or more went unanswered (MUST-29). The connection it
//!   ends is deleted without a reset. smoltcp's runs from the last segment
//!   heard and sends a reset.
//! - Keep-alives go only with nothing outstanding and nothing heard for the
//!   interval (MUST-26), with no data (SHLD-12).
//! - A listening socket becomes the connection of the first SYN it takes,
//!   as smoltcp's does, and returns to LISTEN when that connection is
//!   reset in SYN-RECEIVED. The port keeps listening meanwhile, unlike
//!   smoltcp's: the set keeps a listener for it while a connection it made
//!   is open, sockets listening on the same port and address are its
//!   accept slots, and a SYN with no slot free gets a SYN cookie (RFC 4987
//!   section 3.6), whose ACK opens in the next socket set listening there.
//!   A socket listening on an overlapping other address of the port is
//!   closed when it is added to the set, or when a segment first reaches
//!   it (MUST-42).
//! - The MSS offered comes from the device IP MTU; window scaling is
//!   offered when the receive buffer is larger than 65535 octets, and
//!   timestamps when enabled via `set_tsval_generator` (off by default,
//!   matching smoltcp).
//! - The delayed ACK (10 ms unless set) waits for its time or a second
//!   segment of text, whichever comes first.
//! - Per-connection hop limit, Diffserv/TOS and congestion control
//!   (Reno or RFC 9438 CUBIC) are wired directly into the TCP layer.

#[cfg(feature = "async")]
use core::task::Waker;

pub use fictionet_core::rtt::TcpConfig;
pub use fictionet_layer_tcp::Run;
use fictionet_layer_tcp::{Algorithm, Bound, CallError, Conn, Ends, Nagle, Receive, State as Row};
#[cfg(feature = "alloc")]
use fictionet_layer_tcp::{EARLY_RUNS, runs_for};
use fictionet_proto_tcp::segment::Network;

use crate::iface::Context;
#[cfg(feature = "async")]
use crate::socket::WakerRegistration;
use crate::storage::ManagedSlice;
use crate::time::Duration;
use crate::wire::{
    IpAddress, IpEndpoint, IpListenEndpoint, Ipv4Address, Ipv6Address, TcpTimestampGenerator,
};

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

#[inline]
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
    /// An address or port is unspecified, the remote is a broadcast or
    /// multicast address, or no source address reaches the remote.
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
        impl core::error::Error for $t {}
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
    #[inline]
    pub fn new<S: Into<ManagedSlice<'a, u8>>>(storage: S) -> Self {
        Self {
            storage: storage.into(),
        }
    }

    /// Its size.
    #[inline]
    #[must_use]
    pub fn capacity(&self) -> usize {
        self.storage.len()
    }
}

#[cfg(feature = "alloc")]
pub(crate) type RunTable<'a> = alloc::vec::Vec<Run>;

#[cfg(not(feature = "alloc"))]
const RUNS_INLINE: usize = 4;

#[cfg(not(feature = "alloc"))]
const FLIGHT_INLINE: usize = 16;

#[cfg(not(feature = "alloc"))]
#[expect(
    clippy::large_enum_variant,
    reason = "heap-free sockets can own the flight table or borrow a caller's run storage"
)]
pub(crate) enum RunTable<'a> {
    Inline([Run; FLIGHT_INLINE], usize),
    Borrowed(&'a mut [Run]),
}

#[cfg(not(feature = "alloc"))]
impl RunTable<'_> {
    const fn inline(len: usize) -> Self {
        Self::Inline([Run::EMPTY; FLIGHT_INLINE], len)
    }
}

#[cfg(not(feature = "alloc"))]
impl AsRef<[Run]> for RunTable<'_> {
    fn as_ref(&self) -> &[Run] {
        match self {
            Self::Inline(runs, len) => &runs[..*len],
            Self::Borrowed(runs) => runs,
        }
    }
}

#[cfg(not(feature = "alloc"))]
impl AsMut<[Run]> for RunTable<'_> {
    fn as_mut(&mut self) -> &mut [Run] {
        match self {
            Self::Inline(runs, len) => &mut runs[..*len],
            Self::Borrowed(runs) => runs,
        }
    }
}

/// A TCP socket: one row of the TCP layer.
pub struct Socket<'a> {
    /// The row.
    pub(crate) conn: Conn<ManagedSlice<'a, u8>, RunTable<'a>>,
    /// Whether `connect` drew this socket's local port and its set has not
    /// yet checked it against the set's connections (RFC 6056 section
    /// 3.3.1).
    pub(crate) port_drawn: bool,
    #[cfg(feature = "async")]
    rx_waker: WakerRegistration,
    #[cfg(feature = "async")]
    tx_waker: WakerRegistration,
    #[cfg(feature = "async")]
    last_waker_state: Row,
}

impl core::fmt::Debug for Socket<'_> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_struct("Socket")
            .field("state", &self.state())
            .field("local", &self.local_endpoint())
            .field("remote", &self.remote_endpoint())
            .field("snd_una", &self.conn.incarnation.send.una)
            .field("snd_nxt", &self.conn.incarnation.send.next)
            .field("rcv_nxt", &self.conn.incarnation.recv.next)
            .finish_non_exhaustive()
    }
}

/// The ends of a connection from `local` to `remote`.
#[inline]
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

/// Whether an interface prefix makes `remote` a directed broadcast.
#[inline]
fn is_directed_broadcast<const ADDRESSES: usize>(
    cx: &Context<ADDRESSES>,
    remote: Ipv4Address,
) -> bool {
    let addresses = cx.ip_addrs();
    let mut at = 0;
    while at < addresses.len() {
        let Some(cidr) = addresses.get(at) else {
            return false;
        };
        if let IpAddress::Ipv4(addr) = cidr.address()
            && cidr.prefix_len() < 31
            && remote.to_bits() == (addr.to_bits() | !crate::wire::mask4(cidr.prefix_len()))
        {
            return true;
        }
        at += 1;
    }
    false
}

/// The address a listening row is bound to, as the wire module has it.
#[inline]
const fn bound_address(bound: Bound) -> Option<IpAddress> {
    match bound {
        Bound::Any => None,
        Bound::V4(a) => Some(IpAddress::Ipv4(Ipv4Address::from_bits(a))),
        Bound::V6(a) => Some(IpAddress::Ipv6(Ipv6Address::from_bits(a))),
    }
}

/// A duration in whole milliseconds, `u64::MAX` for none.
/// The longest delayed-ACK time in milliseconds, matching the TCP layer's
/// setting. RFC 9293 section 3.8.6.3 requires a delay under half a second.
const MAX_ACK_DELAY_MS: u64 = 200;

/// The delayed-ACK time in milliseconds for `duration`, at most
/// [`MAX_ACK_DELAY_MS`].
const fn ack_delay_ms(duration: Duration) -> u64 {
    let ms = duration.total_millis();
    if ms > MAX_ACK_DELAY_MS {
        MAX_ACK_DELAY_MS
    } else {
        ms
    }
}

const fn millis_or_far(duration: Option<Duration>) -> u64 {
    match duration {
        Some(d) => d.total_millis(),
        None => u64::MAX,
    }
}

const fn duration_from_millis(ms: u64) -> Option<Duration> {
    if ms == u64::MAX {
        None
    } else {
        Some(Duration::from_micros(ms.saturating_mul(1000)))
    }
}

impl<'a> Socket<'a> {
    /// A closed socket that receives into `rx_buffer` and sends from
    /// `tx_buffer`. Uses the default tables for out-of-order receive ranges
    /// and selectively acknowledged send ranges.
    ///
    /// # Panics
    ///
    /// With allocation enabled, panics if the default run tables cannot be allocated.
    #[must_use]
    pub fn new<T: Into<SocketBuffer<'a>>>(rx_buffer: T, tx_buffer: T) -> Self {
        let rx = rx_buffer.into();
        let tx = tx_buffer.into();
        #[cfg(feature = "alloc")]
        {
            Self::with_receive_run_capacity(rx, tx, EARLY_RUNS).expect("TCP socket run tables")
        }
        #[cfg(not(feature = "alloc"))]
        {
            Self::from_conn(Conn::closed_with_flight(
                rx.storage,
                tx.storage,
                RunTable::inline(RUNS_INLINE),
                RunTable::inline(RUNS_INLINE),
                RunTable::inline(FLIGHT_INLINE),
            ))
        }
    }

    /// A closed socket with room for `receive_runs` out-of-order ranges.
    /// The send tables are sized for `tx_buffer`. Returns `None` if any
    /// table cannot be allocated.
    #[cfg(feature = "alloc")]
    #[must_use]
    pub fn with_receive_run_capacity<T: Into<SocketBuffer<'a>>>(
        rx_buffer: T,
        tx_buffer: T,
        receive_runs: usize,
    ) -> Option<Self> {
        Self::with_ipv4_path_mtu_floor(
            rx_buffer,
            tx_buffer,
            receive_runs,
            fictionet_interface_datagrams::DEFAULT_IPV4_PATH_MTU_FLOOR,
        )
    }

    /// A closed socket with custom receive run capacity and IPv4 path MTU
    /// floor. Use the same floor as the interface on which it connects.
    /// Returns `None` if a run table cannot be allocated.
    #[cfg(feature = "alloc")]
    #[must_use]
    pub fn with_ipv4_path_mtu_floor<T: Into<SocketBuffer<'a>>>(
        rx_buffer: T,
        tx_buffer: T,
        receive_runs: usize,
        floor: u16,
    ) -> Option<Self> {
        fn table(len: usize) -> Option<alloc::vec::Vec<Run>> {
            let mut entries = alloc::vec::Vec::new();
            entries.try_reserve_exact(len).ok()?;
            entries.resize(len, Run::EMPTY);
            Some(entries)
        }

        let rx = rx_buffer.into();
        let tx = tx_buffer.into();
        let early = table(receive_runs)?;
        let sacked = table(runs_for(tx.capacity()))?;
        let flight = table(fictionet_layer_tcp::flight_runs_for_ipv4_floor(
            tx.capacity(),
            floor,
        ))?;
        let mut conn = Conn::closed_with_flight(rx.storage, tx.storage, early, sacked, flight);
        conn.set_ipv4_path_mtu_floor(floor)
            .then(|| Self::from_conn(conn))
    }

    /// A closed heap-free socket with caller-provided run tables.
    /// Each slice's length sets that table's capacity. `early` stores
    /// out-of-order receive ranges and `sacked` stores ranges the peer has
    /// selectively acknowledged. An empty slice disables that table.
    #[cfg(not(feature = "alloc"))]
    #[must_use]
    pub fn with_run_storage<T: Into<SocketBuffer<'a>>>(
        rx_buffer: T,
        tx_buffer: T,
        early: &'a mut [Run],
        sacked: &'a mut [Run],
    ) -> Self {
        Self::from_conn(Conn::closed_with_flight(
            rx_buffer.into().storage,
            tx_buffer.into().storage,
            RunTable::Borrowed(early),
            RunTable::Borrowed(sacked),
            RunTable::inline(FLIGHT_INLINE),
        ))
    }

    /// A closed heap-free socket whose three run tables are caller-provided.
    /// Returns `None` when the transmit buffer needs more flight entries
    /// than `flight` holds.
    #[cfg(not(feature = "alloc"))]
    #[must_use]
    pub fn with_run_and_flight_storage<T: Into<SocketBuffer<'a>>>(
        rx_buffer: T,
        tx_buffer: T,
        early: &'a mut [Run],
        sacked: &'a mut [Run],
        flight: &'a mut [Run],
    ) -> Option<Self> {
        let tx = tx_buffer.into();
        if tx.capacity() != 0 && flight.len() < fictionet_layer_tcp::flight_runs_for(tx.capacity())
        {
            return None;
        }
        Some(Self::from_conn(Conn::closed_with_flight(
            rx_buffer.into().storage,
            tx.storage,
            RunTable::Borrowed(early),
            RunTable::Borrowed(sacked),
            RunTable::Borrowed(flight),
        )))
    }

    const fn from_conn(conn: Conn<ManagedSlice<'a, u8>, RunTable<'a>>) -> Self {
        let mut socket = Self {
            conn,
            port_drawn: false,
            #[cfg(feature = "async")]
            rx_waker: WakerRegistration::new(),
            #[cfg(feature = "async")]
            tx_waker: WakerRegistration::new(),
            #[cfg(feature = "async")]
            last_waker_state: Row::Closed,
        };
        socket.set_ack_delay(Some(Duration::from_millis(10)));
        socket
    }

    /// Sets the IPv4 path MTU floor on a closed socket. Returns false
    /// if the socket is active or its flight storage is too small.
    pub fn set_ipv4_path_mtu_floor(&mut self, floor: u16) -> bool {
        self.conn.set_ipv4_path_mtu_floor(floor)
    }

    /// Configures the retransmission timer for the next handshake.
    pub const fn set_rtt_config(&mut self, config: TcpConfig) {
        self.conn.set_rtt_config(config);
    }

    /// Sets the TCP timestamp generator (RFC 7323).
    ///
    /// Matching smoltcp, RFC 7323 timestamps are disabled by default. Passing
    /// `Some(_)` enables offering and negotiating timestamps (with PAWS and
    /// timestamp RTT estimation); passing `None` disables them.
    pub const fn set_tsval_generator(&mut self, generator: Option<TcpTimestampGenerator>) {
        self.conn.set_timestamps(generator.is_some());
    }

    /// Whether TCP timestamps are enabled on this socket (off by default).
    #[must_use]
    pub const fn timestamp_enabled(&self) -> bool {
        self.conn.settings.offer_timestamps
    }

    /// Registers a waker for receive operations.
    ///
    /// The waker is woken on state changes or readiness transitions that may
    /// affect `recv` (arriving data, state change, close, abort, or ICMP
    /// error).
    #[cfg(feature = "async")]
    pub fn register_recv_waker(&mut self, waker: &Waker) {
        self.last_waker_state = self.conn.incarnation.state;
        self.rx_waker.register(waker);
    }

    /// Registers a waker for send operations.
    ///
    /// The waker is woken on state changes or readiness transitions that may
    /// affect `send` (handshake completion, buffer space freed by an ACK,
    /// close, abort, or ICMP error).
    #[cfg(feature = "async")]
    pub fn register_send_waker(&mut self, waker: &Waker) {
        self.last_waker_state = self.conn.incarnation.state;
        self.tx_waker.register(waker);
    }

    /// Wakes registered wakers when connection state or readiness changed.
    #[cfg(feature = "async")]
    #[inline]
    pub(crate) fn wake_wakers(&mut self) {
        if self.rx_waker.is_registered() | self.tx_waker.is_registered() {
            self.wake_wakers_registered();
        }
    }

    #[cfg(feature = "async")]
    #[cold]
    #[inline(never)]
    fn wake_wakers_registered(&mut self) {
        let state_changed = self.conn.incarnation.state != self.last_waker_state;
        self.last_waker_state = self.conn.incarnation.state;
        let has_error = self.conn.incarnation.soft_error.is_some();
        if self.rx_waker.is_registered()
            && (state_changed || self.can_recv() || !self.may_recv() || has_error)
        {
            self.rx_waker.wake();
        }
        if self.tx_waker.is_registered()
            && (state_changed || self.can_send() || !self.may_send() || has_error)
        {
            self.tx_waker.wake();
        }
    }

    /// The connection's state.
    #[inline]
    #[must_use]
    pub const fn state(&self) -> State {
        state_of(self.conn.incarnation.state)
    }

    /// Takes the last soft ICMP error about the connection (RFC 1122
    /// section 4.2.3.9: TCP "SHOULD make the information available to the
    /// application"). smoltcp has no such call.
    #[inline]
    pub const fn take_icmp_error(&mut self) -> Option<fictionet_interface_datagrams::IcmpMessage> {
        self.conn.incarnation.soft_error.take()
    }

    /// Takes the count of octets `send` queued in SYN-RECEIVED that went
    /// with a connection returned to LISTEN (RFC 9293 section 3.10.7.4),
    /// summed since the last call; zero when none. The layer reports them
    /// (`Report::Abandoned`); smoltcp has no such call, since it takes no
    /// data before ESTABLISHED.
    #[inline]
    pub const fn take_abandoned(&mut self) -> u64 {
        let octets = self.conn.reports.abandoned;
        self.conn.reports.abandoned = 0;
        self.conn.refresh_has_report();
        octets
    }

    /// Whether the socket is open: neither CLOSED nor TIME-WAIT.
    #[inline]
    #[must_use]
    pub const fn is_open(&self) -> bool {
        !matches!(self.conn.incarnation.state, Row::Closed | Row::TimeWait)
    }

    /// Whether the socket listens.
    #[inline]
    #[must_use]
    pub const fn is_listening(&self) -> bool {
        matches!(self.conn.incarnation.state, Row::Listen)
    }

    /// Whether the socket has a connection, in any state but CLOSED,
    /// LISTEN and TIME-WAIT.
    #[inline]
    #[must_use]
    pub const fn is_active(&self) -> bool {
        !matches!(
            self.conn.incarnation.state,
            Row::Closed | Row::Listen | Row::TimeWait
        )
    }

    /// Whether data may still be sent: ESTABLISHED or CLOSE-WAIT, before
    /// `close`.
    #[inline]
    #[must_use]
    pub const fn may_send(&self) -> bool {
        matches!(
            self.conn.incarnation.state,
            Row::Established | Row::CloseWait
        ) & matches!(
            self.conn.incarnation.send.fin,
            fictionet_layer_tcp::Fin::None
        )
    }

    /// Whether data may still arrive: ESTABLISHED, FIN-WAIT-1 or
    /// FIN-WAIT-2, or data waits to be read (`can_recv`).
    #[inline]
    #[must_use]
    pub const fn may_recv(&self) -> bool {
        matches!(
            self.conn.incarnation.state,
            Row::Established | Row::FinWait1 | Row::FinWait2
        ) | self.can_recv()
    }

    /// Whether data can be sent now: `may_send` and room in the buffer.
    #[inline]
    #[must_use]
    pub fn can_send(&self) -> bool {
        self.may_send() & (self.conn.send_buffer.room() > 0)
    }

    /// Whether data waits to be read. Not in CLOSED: the octets a
    /// connection left unread went with it, and RECEIVE there is refused
    /// (RFC 9293 section 3.10.3, CLOSED STATE).
    #[inline]
    #[must_use]
    pub const fn can_recv(&self) -> bool {
        (self.conn.recv_buffer.len > 0) && !matches!(self.conn.incarnation.state, Row::Closed)
    }

    /// The receive buffer's size.
    #[inline]
    #[must_use]
    pub fn recv_capacity(&self) -> usize {
        self.conn.recv_buffer.capacity()
    }

    /// The send buffer's size.
    #[inline]
    #[must_use]
    pub fn send_capacity(&self) -> usize {
        self.conn.send_buffer.capacity()
    }

    /// The octets waiting to be read.
    #[inline]
    #[must_use]
    pub const fn recv_queue(&self) -> usize {
        self.conn.receive_queue()
    }

    /// The octets in the send buffer: not yet sent, or not yet
    /// acknowledged.
    #[inline]
    #[must_use]
    pub const fn send_queue(&self) -> usize {
        self.conn.send_queue()
    }

    /// The local endpoint of a connection.
    #[inline]
    #[must_use]
    pub const fn local_endpoint(&self) -> Option<IpEndpoint> {
        if matches!(self.conn.incarnation.state, Row::Closed | Row::Listen) {
            return None;
        }
        let addr = match self.conn.incarnation.ends.network {
            Network::V4 { source, .. } => IpAddress::Ipv4(Ipv4Address::from_bits(source)),
            Network::V6 { source, .. } => IpAddress::Ipv6(Ipv6Address::from_bits(source)),
        };
        Some(IpEndpoint::new(addr, self.conn.incarnation.ends.local_port))
    }

    /// The remote endpoint of a connection.
    #[inline]
    #[must_use]
    pub const fn remote_endpoint(&self) -> Option<IpEndpoint> {
        if matches!(self.conn.incarnation.state, Row::Closed | Row::Listen) {
            return None;
        }
        let addr = match self.conn.incarnation.ends.network {
            Network::V4 { destination, .. } => IpAddress::Ipv4(Ipv4Address::from_bits(destination)),
            Network::V6 { destination, .. } => IpAddress::Ipv6(Ipv6Address::from_bits(destination)),
        };
        Some(IpEndpoint::new(
            addr,
            self.conn.incarnation.ends.remote_port,
        ))
    }

    /// What the socket listens on, or listened on before its connection;
    /// the unspecified endpoint for an active socket.
    #[inline]
    #[must_use]
    pub const fn listen_endpoint(&self) -> IpListenEndpoint {
        if matches!(
            self.conn.incarnation.opened,
            fictionet_layer_tcp::Opened::Active
        ) | matches!(self.conn.incarnation.state, Row::Closed)
        {
            return IpListenEndpoint {
                addr: None,
                port: 0,
            };
        }
        IpListenEndpoint {
            addr: bound_address(self.conn.bound),
            port: self.conn.incarnation.ends.local_port,
        }
    }

    /// Sets the user timeout (RFC 9293 section 3.9.1.1).
    pub const fn set_timeout(&mut self, duration: Option<Duration>) {
        self.conn.set_user_timeout(millis_or_far(duration));
    }

    /// The effective user timeout, in whole milliseconds.
    #[must_use]
    pub const fn timeout(&self) -> Option<Duration> {
        duration_from_millis(self.conn.settings.user_timeout_ms)
    }

    /// Sets the keep-alive interval, `None` for off (RFC 9293 section
    /// 3.8.4): as in smoltcp, a keep-alive goes each time nothing was heard
    /// for an interval, unanswered ones included.
    pub const fn set_keep_alive(&mut self, interval: Option<Duration>) {
        let ms = millis_or_far(interval);
        self.conn.set_keep_alive(ms);
        if ms != u64::MAX {
            self.conn.set_keep_alive_intvl(ms);
        }
    }

    /// The effective keep-alive interval, in whole milliseconds.
    #[must_use]
    pub const fn keep_alive(&self) -> Option<Duration> {
        duration_from_millis(self.conn.settings.keep_alive_ms)
    }

    /// Sets the delayed-ACK time.
    pub const fn set_ack_delay(&mut self, duration: Option<Duration>) {
        self.conn.settings.ack_delay_ms = match duration {
            Some(d) => ack_delay_ms(d),
            None => 0,
        };
        #[cfg(feature = "trace")]
        fictionet_layer_tcp::trace::wrote_settings(&mut self.conn);
    }

    /// The effective delayed-ACK time, or `None` for immediate ACKs.
    #[must_use]
    pub const fn ack_delay(&self) -> Option<Duration> {
        match self.conn.settings.ack_delay_ms {
            0 => None,
            ms => duration_from_millis(ms),
        }
    }

    /// Turns Nagle's algorithm on or off.
    pub const fn set_nagle_enabled(&mut self, enabled: bool) {
        self.conn.set_nagle(enabled);
    }

    /// Whether Nagle's algorithm is on.
    #[must_use]
    pub const fn nagle_enabled(&self) -> bool {
        matches!(self.conn.settings.nagle, Nagle::On)
    }

    /// The hop limit set, `None` for the interface's.
    #[must_use]
    pub const fn hop_limit(&self) -> Option<u8> {
        self.conn.settings.hop_limit
    }

    /// Sets the per-connection hop limit / TTL (RFC 9293 MUST-49).
    ///
    /// # Panics
    ///
    /// For a hop limit of zero (RFC 1122 section 3.2.1.7: a host MUST NOT
    /// send a datagram with a Time-to-Live of zero).
    pub const fn set_hop_limit(&mut self, hop_limit: Option<u8>) {
        if let Some(0) = hop_limit {
            panic!("the time-to-live value of a packet must not be zero");
        }
        let _ = self.conn.set_hop_limit(hop_limit);
    }

    /// Sets the per-connection Diffserv / TOS field (RFC 9293 MUST-48).
    pub const fn set_tos(&mut self, tos: u8) {
        self.conn.set_tos(tos);
    }

    /// The per-connection Diffserv / TOS field.
    #[must_use]
    pub const fn tos(&self) -> u8 {
        self.conn.settings.tos
    }

    /// Selects the congestion control algorithm (Reno or RFC 9438 CUBIC).
    pub const fn set_congestion_control(&mut self, algorithm: Algorithm) {
        self.conn.set_congestion_control(algorithm);
    }

    /// The selected congestion control algorithm.
    #[must_use]
    pub const fn congestion_control(&self) -> Algorithm {
        self.conn.settings.algorithm
    }

    /// A socket in TIME-WAIT is ended by ABORT (section 3.10.5: "delete the
    /// TCB"), so it can be opened again.
    #[inline]
    const fn leave_time_wait(&mut self) {
        if matches!(self.conn.incarnation.state, Row::TimeWait) {
            let _ = self.conn.abort();
        }
    }

    #[inline]
    const fn apply_open_settings(&mut self, settings: fictionet_layer_tcp::Settings) {
        if settings.user_timeout_ms != u64::MAX {
            self.conn.set_user_timeout(settings.user_timeout_ms);
        }
        if settings.keep_alive_ms != u64::MAX {
            self.conn.set_keep_alive(settings.keep_alive_ms);
        }
        self.conn.settings = settings;
        #[cfg(feature = "trace")]
        fictionet_layer_tcp::trace::wrote_settings(&mut self.conn);
        self.conn
            .set_ecn(matches!(settings.offer_ecn, fictionet_layer_tcp::Ecn::On));
    }

    /// Listens on `local_endpoint` (a passive OPEN).
    ///
    /// # Errors
    ///
    /// `Unaddressable` for port zero, `InvalidState` when open.
    #[inline]
    pub fn listen<T: Into<IpListenEndpoint>>(
        &mut self,
        local_endpoint: T,
    ) -> Result<(), ListenError> {
        let endpoint = local_endpoint.into();
        if endpoint.port == 0 {
            return Err(ListenError::Unaddressable);
        }
        let bound = match endpoint.addr {
            None => Bound::Any,
            Some(IpAddress::Ipv4(a)) => Bound::V4(a.to_bits()),
            Some(IpAddress::Ipv6(a)) => Bound::V6(a.to_bits()),
        };
        self.leave_time_wait();
        let settings = self.conn.settings;
        self.conn
            .open_passive(endpoint.port, bound)
            .map_err(|_| ListenError::InvalidState)?;
        self.apply_open_settings(settings);
        Ok(())
    }

    /// Connects to `remote_endpoint` from `local_endpoint` (an active
    /// OPEN); the SYN goes at the next poll. A local port of zero takes an
    /// ephemeral port; a local address of none, the interface's source for
    /// the remote.
    ///
    /// `connect` cannot see the socket set, so an ephemeral port is checked
    /// against the set's connections when the socket's set is next polled
    /// (or when the socket is added to a set), before the SYN goes: when
    /// another connection holds the same four-tuple, the socket steps to
    /// the next ephemeral port whose four-tuple is free (RFC 6056 section
    /// 3.3.1, Algorithm 1), and when none is free it is closed. Until then
    /// `local_endpoint` gives the port drawn; from then on it is final.
    ///
    /// # Errors
    ///
    /// `InvalidState` when the socket has a connection; `Unaddressable`
    /// for an unspecified remote address or port, a broadcast or multicast
    /// remote, an unspecified local address, or a remote no local address
    /// reaches.
    #[inline]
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
        self.connect_with_context(cx, remote_endpoint, local_endpoint)
    }

    /// Opens a connection using an interface with a custom address capacity.
    ///
    /// # Errors
    ///
    /// Returns the same errors as [`Self::connect`].
    #[inline]
    pub fn connect_with_context<T, U, const ADDRESSES: usize>(
        &mut self,
        cx: &mut Context<ADDRESSES>,
        remote_endpoint: T,
        local_endpoint: U,
    ) -> Result<(), ConnectError>
    where
        T: Into<IpEndpoint>,
        U: Into<IpListenEndpoint>,
    {
        let remote = remote_endpoint.into();
        let local = local_endpoint.into();
        if self.is_active() {
            return Err(ConnectError::InvalidState);
        }
        if let IpAddress::Ipv4(remote_addr) = remote.addr
            && is_directed_broadcast(cx, remote_addr)
        {
            return Err(ConnectError::Unaddressable);
        }
        let source = match local.addr {
            Some(a) if a.is_unspecified() => return Err(ConnectError::Unaddressable),
            Some(a) => a,
            None => match cx.get_source_address(&remote.addr) {
                Some(a) => a,
                None => return Err(ConnectError::Unaddressable),
            },
        };
        let port = if local.port == 0 {
            cx.ephemeral_port()
        } else {
            local.port
        };
        let Some(ends) = ends_of(source, port, remote) else {
            return Err(ConnectError::Unaddressable);
        };
        // Refused arguments leave a socket in TIME-WAIT as it was.
        if (ends.remote_port == 0)
            | fictionet_layer_tcp::unspecified_remote(&ends.network)
            | fictionet_layer_tcp::invalid_remote(&ends.network)
        {
            return Err(ConnectError::Unaddressable);
        }
        self.leave_time_wait();
        let settings = self.conn.settings;
        match self
            .conn
            .open_active_with_mtu(ends, cx.now_ms(), cx.device_ip_mtu)
        {
            Ok(()) => {
                self.apply_open_settings(settings);
                self.port_drawn = local.port == 0;
                cx.due = true;
                Ok(())
            }
            Err(CallError::ConnectionAlreadyExists) => Err(ConnectError::InvalidState),
            Err(_) => Err(ConnectError::Unaddressable),
        }
    }

    /// Takes the ends its set settled for its drawn port (`connect`): the
    /// connection's ends with a free ephemeral port, or none, when every
    /// one is taken, and the socket is closed. Before the SYN goes, so the
    /// ISS and every segment use the ends taken.
    #[cold]
    #[inline(never)]
    pub(crate) fn take_ends(&mut self, ends: Option<Ends>) {
        match ends {
            Some(ends) => {
                self.conn.incarnation.ends = ends;
                self.conn.incarnation.tx_base_sum =
                    fictionet_proto_tcp::segment::pseudo_const(&ends.network)
                        + u64::from(ends.local_port)
                        + u64::from(ends.remote_port);
                #[cfg(feature = "trace")]
                fictionet_layer_tcp::trace::wrote_ends(&mut self.conn);
            }
            None => self.abort(),
        }
    }

    /// Closes this end (CLOSE): the FIN goes after the data.
    #[allow(
        clippy::missing_const_for_fn,
        reason = "wakes registered wakers when the async feature is enabled"
    )]
    #[inline]
    pub fn close(&mut self) {
        let _ = self.conn.close();
        #[cfg(feature = "async")]
        {
            self.tx_waker.wake();
            if !self.may_recv() {
                self.rx_waker.wake();
            }
            self.last_waker_state = self.conn.incarnation.state;
        }
    }

    /// Aborts the connection (ABORT): the socket is CLOSED at once, and
    /// the reset RFC 9293 section 3.10.5 sends goes at the next poll.
    #[allow(
        clippy::missing_const_for_fn,
        reason = "wakes registered wakers when the async feature is enabled"
    )]
    #[inline]
    pub fn abort(&mut self) {
        let _ = self.conn.abort();
        #[cfg(feature = "async")]
        {
            self.rx_waker.wake();
            self.tx_waker.wake();
            self.last_waker_state = self.conn.incarnation.state;
        }
    }

    /// Writes as much of `data` as fits the send buffer (SEND).
    ///
    /// # Errors
    ///
    /// `InvalidState` when the connection takes no data.
    pub fn send_slice(&mut self, data: &[u8]) -> Result<usize, SendError> {
        match self.conn.send(data) {
            Ok(n) => Ok(n),
            Err(_) => Err(SendError::InvalidState),
        }
    }

    /// Writes into the send buffer's free room in place: `f` gets the room
    /// and answers how much it wrote and a value (SEND).
    ///
    /// # Errors
    ///
    /// `InvalidState` when the connection takes no data.
    pub fn send<F, R>(&mut self, f: F) -> Result<R, SendError>
    where
        F: FnOnce(&mut [u8]) -> (usize, R),
    {
        if self.conn.send(&[]).is_err() {
            return Err(SendError::InvalidState);
        }
        let (n, r) = f(self.conn.send_buffer.free_mut());
        self.conn.commit(n);
        Ok(r)
    }

    /// The state of the receive side for a read (RECEIVE). Before the
    /// connection is open (LISTEN, SYN-SENT, SYN-RECEIVED) nothing can be
    /// read: `InvalidState`, as smoltcp answers.
    const fn readable(&self) -> Result<(), RecvError> {
        match self.conn.receive() {
            Receive::Ready if self.may_recv() => Ok(()),
            Receive::Ready | Receive::DoesNotExist => Err(RecvError::InvalidState),
            Receive::Closing => Err(RecvError::Finished),
        }
    }

    /// The first run of ready octets, `size` at most.
    fn first_run(&mut self, size: usize) -> &mut [u8] {
        let len = self.conn.recv_buffer.len;
        let start = self.conn.recv_buffer.start;
        let capacity = self.conn.recv_buffer.capacity();
        let ready = if start + len <= capacity {
            len
        } else {
            capacity - start
        };
        let count = ready.min(size);
        let storage: &mut [u8] = self.conn.recv_buffer.storage.as_mut();
        &mut storage[start..start + count]
    }

    /// Reads from the receive buffer in place: `f` gets the first run of
    /// ready octets and answers how many it took and a value (RECEIVE).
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
        let (n, r) = f(self.first_run(usize::MAX));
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

    /// The first run of ready octets, `size` at most, read in place and
    /// left in the buffer.
    ///
    /// # Errors
    ///
    /// As `recv`.
    pub fn peek(&mut self, size: usize) -> Result<&[u8], RecvError> {
        self.readable()?;
        Ok(self.first_run(size))
    }

    /// Copies ready octets into `data` and leaves them in the buffer.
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
}
