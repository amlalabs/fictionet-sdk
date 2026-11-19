#![no_std]
#![forbid(unsafe_code)]
// Aeneas emits axioms for integer TryFrom; the row numbers and hashes are
// cut to the widths the tables use, each bounded where it is cut.
#![allow(clippy::cast_possible_truncation)]
// Aeneas leaves Option::map_or and Option::map_or_else opaque.
#![allow(clippy::option_if_let_else)]
// Aeneas leaves Option's Try and residual conversions opaque.
#![allow(clippy::question_mark)]
// With `&&` or `||` before an early return, Aeneas copies the rest of the
// function once per operand; `&` and `|` keep one copy.
#![allow(clippy::needless_bitwise_bool)]
// Aeneas translates neither `if let ... && ...` chains nor Option::map:
// one check per condition, each Option matched.
#![allow(clippy::collapsible_if, clippy::manual_map)]
// Hashing is not a const fn in Rust (`From` is not const).
#![allow(clippy::missing_const_for_fn)]
// A segment is the input IP gives almost always; boxing it would allocate
// per segment.
#![allow(clippy::large_enum_variant)]
// The reset for a closed port keeps the arrival's route, read in place.
#![allow(clippy::needless_pass_by_value)]
//! TCP between one IP layer and the applications of one host (RFC 9293),
//! built like the UDP engine (`engines/udp`) on core's shared endpoint
//! layer (`fictionet_core::endpoints`), and written from the host part of
//! `engines/tcp/verification/TcpEngineSpec.lean` (`TcpSpec.Host`).
//!
//! No I/O: segments and ICMP reports from IP and commands from applications
//! are pulled; what goes to IP, answers to commands and what each
//! connection tells its application are given when asked.
//!
//! State is fixed by the types: at most `N` listeners and `M` connections.
//! A listener is a row of the shared endpoint table, as a UDP binding is.
//! A connection is a row of a table keyed by its socket pair, whose value
//! is the per-connection engine `C` (`fictionet_engine_tcp::Tcp` is the
//! instance), found through the index `X` (`index::Hashed`, keyed hashing,
//! or `index::Scan`, core's table searched in order). Bytes stay in
//! the caller's buffers `B`.
//!
//! Demultiplexing follows `TcpSpec.Host.receive`: the connection with the
//! segment's socket pair, else a listener on its destination (RFC 9293
//! section 3.9.1.1), else the segment is processed in CLOSED and answered
//! with a reset (section 3.10.7.1). A listener stays bound after a SYN
//! makes it a connection; its backlog bounds its connections still in
//! SYN-RECEIVED, and a full backlog is answered as no listener is.

#[cfg(test)]
extern crate std;

#[cfg(test)]
mod tests;

pub mod index;

use fictionet_core::endpoints::{
    BindError, Binding, Endpoints, One, PortRange, Suitable, isn_hash, port_hash, select_port,
};
use fictionet_core::net::Address;
use fictionet_core::{ChaCha20, Down, Holds, Queue, SM, Source, Stream, Table, Time, Up, Wake};
use fictionet_engine_tcp::rules::{reset_reply, valid_envelope};
use fictionet_engine_tcp::{
    Arrival, Below, Command as Call, IcmpError, IpOutput, Notice, Outgoing, Route, Services, State,
    flags,
};

use index::PairIndex;

/// RFC 9293 section 3.9.1.1: an address and a port, one end of a
/// connection.
#[derive(Clone, Copy, Debug)]
pub struct Socket {
    /// The address.
    pub address: Address,
    /// The port.
    pub port: u16,
}

/// RFC 9293 sections 3.3.1 and 3.9.1.1: a connection's two sockets.
#[derive(Clone, Copy, Debug)]
pub struct SocketPair {
    /// This host's socket.
    pub local: Socket,
    /// The peer's socket.
    pub remote: Socket,
}

impl SocketPair {
    /// The same pair.
    #[must_use]
    pub const fn same(&self, other: &Self) -> bool {
        (self.local.port == other.local.port)
            & (self.remote.port == other.remote.port)
            & self.local.address.same(&other.local.address)
            & self.remote.address.same(&other.remote.address)
    }
}

/// Written out, as `Binding`'s is.
impl PartialEq for SocketPair {
    fn eq(&self, other: &Self) -> bool {
        self.same(other)
    }
}

impl Eq for SocketPair {}

/// What IP knows of a path, for a new connection (`TcpSpec.Host.configured`):
/// the family, `MMS_R` of the local address, and the path MTU.
#[derive(Clone, Copy, Debug)]
pub struct Path {
    /// Whether the connection is over IPv6.
    pub ipv6: bool,
    /// RFC 9293 section 3.7.1: `MMS_R` of the local address.
    pub mms_r: u64,
    /// RFC 9293 section 3.7.2: the path MTU.
    pub path_mtu: u64,
}

/// What IP fixes and the host only reads (`TcpSpec.IpServices`).
pub trait Ip {
    /// Whether `address` is one of this host's unicast addresses.
    fn is_local(&self, address: &Address) -> bool;
    /// RFC 9293 section 3.9.1.1: the local source for a remote address.
    fn source(&self, remote: &Address) -> Option<Address>;
    /// Whether IP knows `address` as a directed broadcast.
    fn directed_broadcast(&self, address: &Address) -> bool;
    /// `MMS_R` and the path MTU for a connection's pair.
    fn path(&self, pair: &SocketPair) -> Path;
}

/// The per-connection engine, as the host uses it.
///
/// Core's two-way machine (both steps, both outputs, what it holds, its wake), made from settings
/// `T` with the facts of its path and the offset of its ISS, and read for
/// its state. `fictionet_engine_tcp::Tcp` is the instance.
pub trait Connection<B, T>:
    SM<Up<Below<B>>>
    + SM<Down<Call<B>>>
    + Source<Up<Notice<B>>>
    + Source<Down<IpOutput<B>>>
    + Holds<Up<Notice<B>>>
    + Holds<Down<IpOutput<B>>>
    + Wake
    + Sized
{
    /// A closed connection, or `None` when the settings are refused.
    fn open(settings: &T, path: &Path, iss_offset: u32) -> Option<Self>;
    /// RFC 9293 section 3.3.2: the connection's state.
    fn state(&self) -> State;
}

/// What the world gives each connection besides its inputs: buffers for
/// delivered text, and what IP options cost.
pub trait World<B>: Clone {
    /// A buffer of its own, exactly `len` octets long.
    fn buffer(&mut self, len: usize) -> B;
    /// RFC 9293 section 3.9.2.1: the IP option octets of a route.
    fn option_octets(&self, route: &Option<Route>) -> u32;
}

/// The services a connection is made with.
///
/// The world's, and the keyed part of its ISS. RFC 9293 section 3.4.1 and
/// RFC 6528 section 3: ISN = M + `F()`, M the clock in four-microsecond
/// steps (`TcpSpec.IssSource.at`: 250 per millisecond), `F()` the host's
/// keyed hash of the pair.
#[derive(Clone)]
pub struct Keyed<W> {
    world: W,
    offset: u32,
}

impl<B, W: World<B>> Services<B> for Keyed<W> {
    fn iss(&mut self, now: u64) -> u32 {
        (now.wrapping_mul(250) as u32).wrapping_add(self.offset)
    }

    fn buffer(&mut self, len: usize) -> B {
        self.world.buffer(len)
    }

    fn option_octets(&self, route: &Option<Route>) -> u32 {
        self.world.option_octets(route)
    }
}

/// The settings every connection of the host is made from.
#[derive(Clone)]
pub struct Settings<W> {
    /// The connection settings; the path's own replace the family, `MMS_R`
    /// and path MTU (`TcpSpec.Host.configured`).
    pub config: fictionet_engine_tcp::Config,
    /// The world's services.
    pub world: W,
}

impl<
    B: AsRef<[u8]> + AsMut<[u8]> + Clone,
    W: World<B>,
    const SLOTS: usize,
    const SENT: usize,
    const SACK_WORDS: usize,
    const RECV: usize,
    const RECV_WORDS: usize,
    const IPQ: usize,
    const USERQ: usize,
    const DEFER: usize,
> Connection<B, Settings<W>>
    for fictionet_engine_tcp::Tcp<
        B,
        Keyed<W>,
        SLOTS,
        SENT,
        SACK_WORDS,
        RECV,
        RECV_WORDS,
        IPQ,
        USERQ,
        DEFER,
    >
{
    fn open(settings: &Settings<W>, path: &Path, iss_offset: u32) -> Option<Self> {
        let mut config = settings.config;
        if path.mms_r < 21 {
            return None;
        }
        config.ipv6 = path.ipv6;
        config.mms_r = path.mms_r;
        if config.local_mss > path.mms_r - 20 {
            config.local_mss = path.mms_r - 20;
        }
        config.path_mtu = path.path_mtu;
        let services = Keyed {
            world: settings.world.clone(),
            offset: iss_offset,
        };
        Self::new(config, services)
    }

    fn state(&self) -> State {
        Self::state(self)
    }
}

/// A segment from IP with the addresses IP read and the ports the codec
/// read (`TcpSpec.Incoming`).
pub struct Incoming<B> {
    /// Source address from the IP header.
    pub source: Address,
    /// Destination address from the IP header.
    pub destination: Address,
    /// Source port from the TCP header.
    pub source_port: u16,
    /// Destination port from the TCP header.
    pub destination_port: u16,
    /// The decoded segment and what IP knows of it.
    pub arrival: Arrival<B>,
}

impl<B> Incoming<B> {
    /// The pair the segment names, seen from this host.
    pub const fn pair(&self) -> SocketPair {
        SocketPair {
            local: Socket {
                address: self.destination,
                port: self.destination_port,
            },
            remote: Socket {
                address: self.source,
                port: self.source_port,
            },
        }
    }
}

/// Segments and reports from IP.
pub enum IpInput<B> {
    /// A segment.
    Segment(Incoming<B>),
    /// RFC 9293 section 3.9.2.2: an ICMP error quoting the pair it is about.
    Icmp {
        /// The pair of the quoted segment.
        pair: SocketPair,
        /// The error.
        error: IcmpError,
    },
    /// RFC 1191 and RFC 8201: a new path MTU for a pair.
    PathMtu {
        /// The pair.
        pair: SocketPair,
        /// The MTU.
        mtu: u32,
    },
}

/// One application request to the host.
pub enum Command<B> {
    /// RFC 9293 section 3.9.1.1, passive OPEN: listen on an endpoint, with
    /// at most `backlog` connections in SYN-RECEIVED. Port 0 asks for an
    /// ephemeral port.
    Listen {
        /// Local address, or a wildcard for all local addresses.
        address: Option<Address>,
        /// Local port.
        port: u16,
        /// Connections from this listener still in SYN-RECEIVED.
        backlog: u16,
    },
    /// Stop listening. Connections the listener made stay.
    Unlisten(Binding),
    /// RFC 9293 section 3.9.1.1, active OPEN to `remote`. Port 0 asks for an
    /// ephemeral port (RFC 6056 section 3.3.3).
    Connect {
        /// Local address, or none for IP's choice of source.
        address: Option<Address>,
        /// Local port.
        port: u16,
        /// The peer.
        remote: Socket,
    },
    /// A call on one connection (SEND, CLOSE, ABORT, STATUS, options).
    Call {
        /// The connection.
        pair: SocketPair,
        /// The call.
        call: Call<B>,
    },
}

/// Why an active OPEN failed.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ConnectError {
    /// The local endpoint could not be had (the shared endpoint refusals;
    /// `InUse` when the pair already has a connection).
    Bind(BindError),
    /// RFC 9293 section 3.9.1.1: the remote is a group or directed
    /// broadcast address.
    BadRemote,
    /// IP has no source address for the remote, or the named one is of
    /// the other family.
    NoSource,
    /// The connection settings were refused.
    Refused,
}

/// Why a call on a connection was not taken.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CallError {
    /// No connection has the pair.
    Nonexistent,
    /// The connection has no room for a call now; it stays with the caller.
    Busy,
}

/// The answer to a command.
#[derive(Clone, Copy, Debug)]
pub enum Answer {
    /// Result of a listen request.
    Listening {
        /// Requested local address.
        address: Option<Address>,
        /// Requested port.
        port: u16,
        /// The listening endpoint or the bind error.
        result: Result<Binding, BindError>,
    },
    /// Result of an active OPEN.
    Connected(Result<SocketPair, ConnectError>),
    /// Result of a call: taken, or why not.
    Called {
        /// The connection.
        pair: SocketPair,
        /// Whether it was taken.
        result: Result<(), CallError>,
    },
}

/// What goes to IP: a connection's request, with its pair.
pub struct Sent<B> {
    /// The connection's socket pair.
    pub pair: SocketPair,
    /// The request.
    pub output: IpOutput<B>,
}

/// What a connection tells its application, with the connection's pair.
pub struct Told<B> {
    /// The connection's socket pair.
    pub pair: SocketPair,
    /// The notice.
    pub notice: Notice<B>,
}

/// Why the host discarded a segment or a report.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DropReason {
    /// The destination is not one of this host's addresses.
    NotLocal,
    /// RFC 9293 section 3.10.7: an invalid envelope (a broadcast or
    /// multicast destination, an invalid source).
    Invalid,
    /// The connection had no room for the segment; to TCP it is a segment
    /// lost on the way.
    Full,
    /// A reset for a closed port could not be queued: one waits.
    ReportWaiting,
    /// No connection matches an ICMP report or path MTU.
    NoConnection,
    /// A segment to a listener that LISTEN ignores (RST, or neither SYN nor
    /// ACK).
    Ignored,
}

impl DropReason {
    const fn index(self) -> usize {
        match self {
            Self::NotLocal => 0,
            Self::Invalid => 1,
            Self::Full => 2,
            Self::ReportWaiting => 3,
            Self::NoConnection => 4,
            Self::Ignored => 5,
        }
    }
}

/// The host's settings: the RFCs leave each of these open.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Config {
    /// Where port 0 binds pick from, inside 1024..65535 (RFC 6056 3.2).
    pub ephemeral_low: u16,
    /// Last ephemeral port, inclusive.
    pub ephemeral_high: u16,
    /// RFC 9293 section 3.10.7.1: answer a segment to a closed port with a
    /// reset.
    pub reset_closed: bool,
    /// The TTL of a reset for a closed port.
    pub ttl: u8,
}

/// What a listener's row holds.
#[derive(Clone, Copy, Debug)]
struct Listener {
    backlog: u16,
    half_open: u16,
}

/// What a connection's row holds besides its engine.
struct Row<C> {
    engine: C,
    /// The listener that made it, while it counts against its backlog.
    origin: Option<Binding>,
    /// Whether the row is in the queue of rows with requests for IP.
    sending: bool,
    /// Whether the row is in the queue of rows with notices.
    telling: bool,
    /// The connection is closed and out of the index: its pair is free,
    /// and the row stays only until what it holds is pulled
    /// (`TcpSpec.Host.collect` moves it to the host's queues at once).
    retired: bool,
    /// The engine's wake, as last read.
    wake: Option<Time>,
}

/// The TCP host: `N` listeners and `M` connections, found through the
/// index `X`.
pub struct TcpHost<P, B, W, C, X, const N: usize, const M: usize> {
    ip: P,
    config: Config,
    settings: Settings<W>,
    listeners: Endpoints<Listener, N>,
    connections: Table<SocketPair, Row<C>, M>,
    index: X,
    isn_key: [u8; 32],
    port_key: [u8; 32],
    /// RFC 6056 section 3.3.3: `next_ephemeral`.
    next_ephemeral: u32,
    answer: Option<Answer>,
    /// The reset for a closed port, waiting for IP.
    report: Option<Sent<B>>,
    /// The reset goes before a connection's request.
    report_turn: bool,
    /// Rows with requests for IP, each once, in turn.
    sending: Queue<usize, M>,
    /// Rows with notices for their application, each once, in turn.
    telling: Queue<usize, M>,
    /// No connection wakes before this.
    earliest: Option<Time>,
    drops: [u64; 6],
}

/// The earlier of two wakes.
const fn sooner(a: Option<Time>, b: Option<Time>) -> Option<Time> {
    match (a, b) {
        (Some(x), Some(y)) => {
            if x.0 <= y.0 {
                Some(x)
            } else {
                Some(y)
            }
        }
        (Some(x), None) => Some(x),
        (None, y) => y,
    }
}

/// Whether a wake has come at `now`.
const fn due(wake: Option<Time>, now: Time) -> bool {
    match wake {
        Some(t) => t.0 <= now.0,
        None => false,
    }
}

/// The key the connection's pair is found by in its local socket, as a
/// shared endpoint.
const fn local_binding(pair: &SocketPair) -> Binding {
    Binding {
        address: Some(pair.local.address),
        port: pair.local.port,
    }
}

/// The endpoint an active OPEN asks for on `local`, with the remote it is
/// to: RFC 6056 section 2.2's five-tuple without the protocol.
#[derive(Clone, Copy)]
pub struct Outbound {
    local: Address,
    remote: Socket,
}

impl<
    P: Ip,
    B: AsRef<[u8]> + AsMut<[u8]> + Clone,
    W: World<B>,
    C: Connection<B, Settings<W>>,
    X: PairIndex,
    const N: usize,
    const M: usize,
> TcpHost<P, B, W, C, X, N, M>
{
    /// A host with no listeners or connections, its secret keys drawn from
    /// `entropy` (RFC 6528 section 3, RFC 6056 section 3.3.3), or `None`
    /// when the settings are not valid: the ephemeral range must lie in
    /// 1024..65535 and be ordered, and the index must hold `M` rows.
    pub fn new(config: Config, ip: P, settings: Settings<W>, entropy: &mut Stream) -> Option<Self> {
        if config.ephemeral_low < 1024 {
            return None;
        }
        if config.ephemeral_low > config.ephemeral_high {
            return None;
        }
        let mut isn_key = [0u8; 32];
        entropy.fill(&mut isn_key);
        let mut port_key = [0u8; 32];
        entropy.fill(&mut port_key);
        let Some(index) = X::empty(M, entropy.random_u64(), entropy.random_u64()) else {
            return None;
        };
        let next_ephemeral = entropy.random_u32();
        Some(Self {
            ip,
            config,
            settings,
            listeners: Endpoints::new(),
            connections: Table::new(),
            index,
            isn_key,
            port_key,
            next_ephemeral,
            answer: None,
            report: None,
            report_turn: false,
            sending: Queue::new(),
            telling: Queue::new(),
            earliest: None,
            drops: [0; 6],
        })
    }

    /// How many discards were counted under `reason`, modulo 2^64.
    pub const fn drops(&self, reason: DropReason) -> u64 {
        self.drops[reason.index()]
    }

    const fn drop(&mut self, reason: DropReason) {
        let at = reason.index();
        self.drops[at] = self.drops[at].wrapping_add(1);
    }

    /// How many connections the host holds.
    pub fn connections(&self) -> usize {
        let mut count = 0;
        let mut at = 0;
        while at < M {
            if self.connections.key(at).is_some() {
                count += 1;
            }
            at += 1;
        }
        count
    }

    /// The state of the connection with `pair`.
    pub fn state(&self, pair: &SocketPair) -> Option<State> {
        match self.find(pair) {
            Some(at) => match self.connections.get(at) {
                Some(row) => Some(row.engine.state()),
                None => None,
            },
            None => None,
        }
    }

    /// The row of the connection with `pair`.
    fn find(&self, pair: &SocketPair) -> Option<usize> {
        self.index.find(pair)
    }

    /// The ephemeral range (RFC 6056 section 3.2).
    const fn ephemeral_ports(&self) -> PortRange {
        PortRange {
            low: self.config.ephemeral_low,
            high: self.config.ephemeral_high,
        }
    }

    /// A named address that is not one of this host's.
    fn foreign(&self, address: Option<Address>) -> bool {
        match address {
            Some(a) => !self.ip.is_local(&a),
            None => false,
        }
    }

    // ---- After a connection moved.

    /// Reads what the connection in row `at` holds after it moved: queues
    /// it for IP and for its application, keeps its wake, gives its
    /// listener's backlog back once it leaves SYN-RECEIVED, and collects it
    /// once it is closed and holds nothing (`TcpSpec.Host.collect`).
    fn after(&mut self, at: usize) {
        let (state, sends, tells, wake, queue_ip, queue_user, origin, retiring) =
            match self.connections.get_mut(at) {
                Some(row) => {
                    let state = row.engine.state();
                    let sends = Holds::<Down<IpOutput<B>>>::holds(&row.engine);
                    let tells = Holds::<Up<Notice<B>>>::holds(&row.engine);
                    let wake = row.engine.wake();
                    row.wake = wake;
                    let queue_ip = sends & !row.sending;
                    let queue_user = tells & !row.telling;
                    if queue_ip {
                        row.sending = true;
                    }
                    if queue_user {
                        row.telling = true;
                    }
                    let origin = if matches!(state, State::SynReceived) {
                        None
                    } else {
                        row.origin.take()
                    };
                    let finished = matches!(state, State::Closed) | matches!(state, State::Listen);
                    let retiring = finished & !row.retired;
                    if retiring {
                        row.retired = true;
                    }
                    (
                        state, sends, tells, wake, queue_ip, queue_user, origin, retiring,
                    )
                }
                None => return,
            };
        if retiring {
            if let Some(pair) = self.connections.key(at).copied() {
                self.index.remove(&pair);
            }
        }
        if queue_ip {
            let _ = self.sending.push(at);
        }
        if queue_user {
            let _ = self.telling.push(at);
        }
        if let Some(binding) = origin {
            self.release(&binding);
        }
        self.earliest = sooner(self.earliest, wake);
        let finished = matches!(state, State::Closed) | matches!(state, State::Listen);
        if finished & !sends & !tells {
            self.collect(at);
        }
    }

    /// One connection fewer in SYN-RECEIVED for the listener on `binding`.
    fn release(&mut self, binding: &Binding) {
        if let Some(row) = self.listeners.find(binding) {
            if let Some(listener) = self.listeners.get_mut(row) {
                if listener.half_open > 0 {
                    listener.half_open -= 1;
                }
            }
        }
    }

    /// Removes the retired connection in row `at`, out of the index
    /// already.
    fn collect(&mut self, at: usize) {
        if let Some((_, row)) = self.connections.remove(at) {
            if let Some(binding) = row.origin {
                self.release(&binding);
            }
        }
    }

    /// The wake of the connection in row `at`, as last read.
    fn wake_of(&self, at: usize) -> Option<Time> {
        match self.connections.get(at) {
            Some(row) => row.wake,
            None => None,
        }
    }

    /// The socket pair of the connection in row `at`.
    fn pair_at(&self, at: usize) -> Option<SocketPair> {
        match self.connections.key(at) {
            Some(pair) => Some(*pair),
            None => None,
        }
    }

    /// One request for IP from the connection in row `at`, and whether it
    /// holds more.
    fn pull_output(&mut self, at: usize) -> (Option<IpOutput<B>>, bool) {
        match self.connections.get_mut(at) {
            Some(row) => {
                let given = match Source::<Down<IpOutput<B>>>::next(&mut row.engine) {
                    Some(Down(output)) => Some(output),
                    None => None,
                };
                let more = Holds::<Down<IpOutput<B>>>::holds(&row.engine);
                row.sending = more;
                (given, more)
            }
            None => (None, false),
        }
    }

    /// One notice from the connection in row `at`, and whether it holds
    /// more.
    fn pull_notice(&mut self, at: usize) -> (Option<Notice<B>>, bool) {
        match self.connections.get_mut(at) {
            Some(row) => {
                let given = match Source::<Up<Notice<B>>>::next(&mut row.engine) {
                    Some(Up(notice)) => Some(notice),
                    None => None,
                };
                let more = Holds::<Up<Notice<B>>>::holds(&row.engine);
                row.telling = more;
                (given, more)
            }
            None => (None, false),
        }
    }

    /// Steps the connection in row `at` from below with `input`, or with
    /// nothing; answers whether the input was taken.
    fn below(&mut self, at: usize, now: Time, input: Option<Below<B>>) -> bool {
        let mut one = match input {
            Some(below) => One(Some(Up(below))),
            None => One(None),
        };
        let taken = match self.connections.get_mut(at) {
            Some(row) => {
                let _ = SM::<Up<Below<B>>>::step(&mut row.engine, now, &mut one);
                one.0.is_none()
            }
            None => false,
        };
        self.after(at);
        taken
    }

    /// Steps the connection in row `at` from above with `call`; answers
    /// whether the call was taken.
    fn above(&mut self, at: usize, now: Time, call: Call<B>) -> bool {
        let mut one = One(Some(Down(call)));
        let taken = match self.connections.get_mut(at) {
            Some(row) => {
                let _ = SM::<Down<Call<B>>>::step(&mut row.engine, now, &mut one);
                one.0.is_none()
            }
            None => false,
        };
        self.after(at);
        taken
    }

    /// RFC 9293 section 3.10.8: every connection whose wake has come
    /// services its timers and its own work. One connection cannot
    /// postpone another's.
    fn service(&mut self, now: Time) -> bool {
        if !due(self.earliest, now) {
            return false;
        }
        let mut earliest = None;
        let mut did = false;
        let mut at = 0;
        while at < M {
            if due(self.wake_of(at), now) {
                let _ = self.below(at, now, None);
                did = true;
            }
            earliest = sooner(earliest, self.wake_of(at));
            at += 1;
        }
        self.earliest = earliest;
        did
    }

    // ---- From IP.

    /// RFC 9293 section 3.10.7.1: the reset for a segment that reached no
    /// connection and no listener, processed in CLOSED.
    fn closed(&mut self, incoming: Incoming<B>) {
        if !self.config.reset_closed {
            return;
        }
        let pair = incoming.pair();
        let Some(segment) = reset_reply(&incoming.arrival.segment) else {
            return;
        };
        if self.report.is_some() {
            return self.drop(DropReason::ReportWaiting);
        }
        let path = self.ip.path(&pair);
        let limit = if path.path_mtu > u64::from(u32::MAX) {
            u32::MAX
        } else {
            path.path_mtu as u32
        };
        self.report = Some(Sent {
            pair,
            output: IpOutput::Send(Outgoing {
                segment,
                diffserv: 0,
                ttl: self.config.ttl,
                source_route: incoming.arrival.return_route,
                ecn: 0,
                path_mtu_limit: limit,
            }),
        });
    }

    /// RFC 9293 section 3.10.7.2: a segment to a listener with room. LISTEN
    /// ignores a reset, answers an acknowledgment as CLOSED does, and makes a
    /// connection from a SYN; anything else is ignored.
    fn listen_segment(&mut self, now: Time, at: usize, incoming: Incoming<B>) {
        let segment_flags = incoming.arrival.segment.flags;
        if segment_flags & flags::RST != 0 {
            return self.drop(DropReason::Ignored);
        }
        if segment_flags & flags::ACK != 0 {
            return self.closed(incoming);
        }
        if segment_flags & flags::SYN == 0 {
            return self.drop(DropReason::Ignored);
        }
        let Some(binding) = self.listeners.binding(at).copied() else {
            return;
        };
        let pair = incoming.pair();
        let path = self.ip.path(&pair);
        let offset = self.iss_offset(&pair);
        let Some(engine) = C::open(&self.settings, &path, offset) else {
            return self.closed(incoming);
        };
        let row = Row {
            engine,
            origin: Some(binding),
            sending: false,
            telling: false,
            retired: false,
            wake: None,
        };
        let Ok(made) = self.connections.insert(pair, row) else {
            return self.closed(incoming);
        };
        if !self.index.insert(&pair, made) {
            let _ = self.connections.remove(made);
            return self.closed(incoming);
        }
        if let Some(listener) = self.listeners.get_mut(at) {
            listener.half_open += 1;
        }
        // Passive OPEN, then the SYN. LISTEN's "ok" was the listen
        // request's answer, so it is not told again.
        if let Some(row) = self.connections.get_mut(made) {
            let mut open = One(Some(Down(Call::PassiveOpen)));
            let _ = SM::<Down<Call<B>>>::step(&mut row.engine, now, &mut open);
            let _ = Source::<Up<Notice<B>>>::next(&mut row.engine);
        }
        let arrival = incoming.arrival;
        if !self.below(made, now, Some(Below::Segment(arrival))) {
            self.drop(DropReason::Full);
        }
    }

    /// The listener for a segment to `destination` and `port`, when its
    /// backlog has room.
    fn listener_for(&self, destination: &Address, port: u16) -> Option<usize> {
        match self.listeners.lookup(destination, port) {
            Some(at) => match self.listeners.get(at) {
                Some(listener) => {
                    if listener.half_open < listener.backlog {
                        Some(at)
                    } else {
                        None
                    }
                }
                None => None,
            },
            None => None,
        }
    }

    /// RFC 9293 sections 3.9.1.1 and 3.10.7 (`TcpSpec.Host.receive`): the
    /// connection with the segment's pair, else a listener, else CLOSED.
    fn receive(&mut self, now: Time, mut incoming: Incoming<B>) {
        if !self.ip.is_local(&incoming.destination) {
            return self.drop(DropReason::NotLocal);
        }
        incoming.arrival.broadcast_destination |= incoming.destination.is_group();
        if !valid_envelope(&incoming.arrival) {
            return self.drop(DropReason::Invalid);
        }
        let pair = incoming.pair();
        if let Some(at) = self.find(&pair) {
            if !self.below(at, now, Some(Below::Segment(incoming.arrival))) {
                self.drop(DropReason::Full);
            }
            return;
        }
        match self.listener_for(&incoming.destination, incoming.destination_port) {
            Some(at) => self.listen_segment(now, at, incoming),
            None => self.closed(incoming),
        }
    }

    fn ip_input(&mut self, now: Time, input: IpInput<B>) {
        match input {
            IpInput::Segment(incoming) => self.receive(now, incoming),
            IpInput::Icmp { pair, error } => match self.find(&pair) {
                Some(at) => {
                    if !self.below(at, now, Some(Below::Icmp(error))) {
                        self.drop(DropReason::Full);
                    }
                }
                None => self.drop(DropReason::NoConnection),
            },
            IpInput::PathMtu { pair, mtu } => match self.find(&pair) {
                Some(at) => {
                    if !self.below(at, now, Some(Below::PathMtu(mtu))) {
                        self.drop(DropReason::Full);
                    }
                }
                None => self.drop(DropReason::NoConnection),
            },
        }
    }

    // ---- From applications.

    /// RFC 6528 section 3: `F()` of the pair under the host's ISN key.
    fn iss_offset(&self, pair: &SocketPair) -> u32 {
        isn_hash(
            &ChaCha20,
            &self.isn_key,
            &pair.local.address,
            pair.local.port,
            &pair.remote.address,
            pair.remote.port,
        )
    }

    fn listen(&mut self, address: Option<Address>, port: u16, backlog: u16) {
        let foreign = self.foreign(address);
        let range = self.ephemeral_ports();
        let (found, _) = self
            .listeners
            .bind_result(address, port, foreign, range, 0, 0);
        let result = match found {
            Ok(b) => match self.listeners.insert(
                b,
                Listener {
                    backlog,
                    half_open: 0,
                },
            ) {
                Ok(_) => Ok(b),
                Err(e) => Err(e),
            },
            Err(e) => Err(e),
        };
        self.answer = Some(Answer::Listening {
            address,
            port,
            result,
        });
    }

    fn unlisten(&mut self, b: &Binding) {
        if let Some(at) = self.listeners.find(b) {
            let _ = self.listeners.remove(at);
        }
    }

    /// The local socket an active OPEN gets: the named address or IP's
    /// source for the remote, and the named port or RFC 6056 Algorithm 3's.
    fn local_for(
        &mut self,
        address: Option<Address>,
        port: u16,
        remote: Socket,
    ) -> Result<Socket, ConnectError> {
        if remote.address.is_group() | self.ip.directed_broadcast(&remote.address) {
            return Err(ConnectError::BadRemote);
        }
        let local = match address {
            Some(a) => a,
            None => match self.ip.source(&remote.address) {
                Some(a) => a,
                None => return Err(ConnectError::NoSource),
            },
        };
        if local.is_v4() != remote.address.is_v4() {
            return Err(ConnectError::NoSource);
        }
        if !self.ip.is_local(&local) {
            return Err(ConnectError::Bind(BindError::AddressNotLocal));
        }
        let key = Outbound { local, remote };
        if port != 0 {
            if !self.suitable(&key, port) {
                return Err(ConnectError::Bind(BindError::InUse));
            }
            return Ok(Socket {
                address: local,
                port,
            });
        }
        let offset = port_hash(
            &ChaCha20,
            &self.port_key,
            &local,
            &remote.address,
            remote.port,
        );
        let range = self.ephemeral_ports();
        let (found, next) = select_port(range, offset, self.next_ephemeral, self, &key);
        self.next_ephemeral = next;
        match found {
            Some(port) => Ok(Socket {
                address: local,
                port,
            }),
            None => Err(ConnectError::Bind(BindError::NoEphemeral)),
        }
    }

    fn connect(&mut self, now: Time, address: Option<Address>, port: u16, remote: Socket) {
        let result = self.open_active(now, address, port, remote);
        self.answer = Some(Answer::Connected(result));
    }

    fn open_active(
        &mut self,
        now: Time,
        address: Option<Address>,
        port: u16,
        remote: Socket,
    ) -> Result<SocketPair, ConnectError> {
        let local = match self.local_for(address, port, remote) {
            Ok(local) => local,
            Err(e) => return Err(e),
        };
        let pair = SocketPair { local, remote };
        let path = self.ip.path(&pair);
        let offset = self.iss_offset(&pair);
        let Some(engine) = C::open(&self.settings, &path, offset) else {
            return Err(ConnectError::Refused);
        };
        let row = Row {
            engine,
            origin: None,
            sending: false,
            telling: false,
            retired: false,
            wake: None,
        };
        let Ok(at) = self.connections.insert(pair, row) else {
            return Err(ConnectError::Bind(BindError::NoRoom));
        };
        if !self.index.insert(&pair, at) {
            let _ = self.connections.remove(at);
            return Err(ConnectError::Bind(BindError::NoRoom));
        }
        let _ = self.above(
            at,
            now,
            Call::ActiveOpen {
                broadcast_remote: false,
            },
        );
        Ok(pair)
    }

    fn call(&mut self, now: Time, pair: SocketPair, call: Call<B>) {
        let result = match self.find(&pair) {
            Some(at) => {
                if self.above(at, now, call) {
                    Ok(())
                } else {
                    Err(CallError::Busy)
                }
            }
            None => Err(CallError::Nonexistent),
        };
        self.answer = Some(Answer::Called { pair, result });
    }

    fn command(&mut self, now: Time, command: Command<B>) {
        match command {
            Command::Listen {
                address,
                port,
                backlog,
            } => self.listen(address, port, backlog),
            Command::Unlisten(b) => self.unlisten(&b),
            Command::Connect {
                address,
                port,
                remote,
            } => self.connect(now, address, port, remote),
            Command::Call { pair, call } => self.call(now, pair, call),
        }
    }
}

/// RFC 6056 section 2.2: a port is suitable for an active OPEN when the
/// pair it makes has no connection and its local endpoint no listener.
impl<
    P: Ip,
    B: AsRef<[u8]> + AsMut<[u8]> + Clone,
    W: World<B>,
    C: Connection<B, Settings<W>>,
    X: PairIndex,
    const N: usize,
    const M: usize,
> Suitable<Outbound> for TcpHost<P, B, W, C, X, N, M>
{
    fn suitable(&self, key: &Outbound, port: u16) -> bool {
        let pair = SocketPair {
            local: Socket {
                address: key.local,
                port,
            },
            remote: key.remote,
        };
        if self.find(&pair).is_some() {
            return false;
        }
        !self.listeners.conflicts(&local_binding(&pair))
    }
}

/// Segments and reports from IP. The host takes every input: what it
/// cannot keep it drops and counts, as a segment lost on the way. Timers
/// whose time has come are serviced first.
impl<
    P: Ip,
    B: AsRef<[u8]> + AsMut<[u8]> + Clone,
    W: World<B>,
    C: Connection<B, Settings<W>>,
    X: PairIndex,
    const N: usize,
    const M: usize,
> SM<IpInput<B>> for TcpHost<P, B, W, C, X, N, M>
{
    fn step<I: Source<IpInput<B>>>(&mut self, now: Time, inputs: &mut I) -> Option<Time> {
        let mut did = self.service(now);
        let mut going = true;
        while going {
            match inputs.next() {
                Some(input) => {
                    self.ip_input(now, input);
                    did = true;
                }
                None => going = false,
            }
        }
        if did { Some(now) } else { self.earliest }
    }
}

/// Commands from applications, one at a time: a command is taken only when
/// no answer waits.
impl<
    P: Ip,
    B: AsRef<[u8]> + AsMut<[u8]> + Clone,
    W: World<B>,
    C: Connection<B, Settings<W>>,
    X: PairIndex,
    const N: usize,
    const M: usize,
> SM<Command<B>> for TcpHost<P, B, W, C, X, N, M>
{
    fn step<I: Source<Command<B>>>(&mut self, now: Time, inputs: &mut I) -> Option<Time> {
        let serviced = self.service(now);
        if self.answer.is_some() {
            return if serviced { Some(now) } else { self.earliest };
        }
        match inputs.next() {
            Some(command) => {
                self.command(now, command);
                Some(now)
            }
            None => {
                if serviced {
                    Some(now)
                } else {
                    self.earliest
                }
            }
        }
    }
}

/// The answer to the last command.
impl<P, B, W, C, X, const N: usize, const M: usize> Source<Answer>
    for TcpHost<P, B, W, C, X, N, M>
{
    fn next(&mut self) -> Option<Answer> {
        self.answer.take()
    }
}

/// What goes to IP. The reset for a closed port and the connections'
/// requests take turns; connections take turns one request at a time, and
/// each connection's requests stay in its order.
impl<
    P: Ip,
    B: AsRef<[u8]> + AsMut<[u8]> + Clone,
    W: World<B>,
    C: Connection<B, Settings<W>>,
    X: PairIndex,
    const N: usize,
    const M: usize,
> Source<Sent<B>> for TcpHost<P, B, W, C, X, N, M>
{
    fn next(&mut self) -> Option<Sent<B>> {
        let report_first = self.report_turn | self.sending.is_empty();
        if report_first {
            if let Some(r) = self.report.take() {
                self.report_turn = false;
                return Some(r);
            }
        }
        let mut left = self.sending.len();
        while left > 0 {
            left -= 1;
            let Some(at) = self.sending.pop() else {
                return None;
            };
            let pair = self.pair_at(at);
            let (output, more) = self.pull_output(at);
            let given = match (output, pair) {
                (Some(output), Some(pair)) => Some(Sent { pair, output }),
                _ => None,
            };
            if more {
                let _ = self.sending.push(at);
            }
            self.after(at);
            if let Some(sent) = given {
                self.report_turn = true;
                return Some(sent);
            }
        }
        match self.report.take() {
            Some(r) => {
                self.report_turn = false;
                Some(r)
            }
            None => None,
        }
    }
}

/// What connections tell their applications, one notice at a time from
/// each connection in turn, each connection's in its order.
impl<
    P: Ip,
    B: AsRef<[u8]> + AsMut<[u8]> + Clone,
    W: World<B>,
    C: Connection<B, Settings<W>>,
    X: PairIndex,
    const N: usize,
    const M: usize,
> Source<Told<B>> for TcpHost<P, B, W, C, X, N, M>
{
    fn next(&mut self) -> Option<Told<B>> {
        let mut left = self.telling.len();
        while left > 0 {
            left -= 1;
            let Some(at) = self.telling.pop() else {
                return None;
            };
            let pair = self.pair_at(at);
            let (notice, more) = self.pull_notice(at);
            let given = match (notice, pair) {
                (Some(notice), Some(pair)) => Some(Told { pair, notice }),
                _ => None,
            };
            if more {
                let _ = self.telling.push(at);
            }
            self.after(at);
            if let Some(told) = given {
                return Some(told);
            }
        }
        None
    }
}

/// The earliest time a connection has work with no new input.
impl<P, B, W, C, X, const N: usize, const M: usize> Wake for TcpHost<P, B, W, C, X, N, M> {
    fn wake(&self) -> Option<Time> {
        self.earliest
    }
}
