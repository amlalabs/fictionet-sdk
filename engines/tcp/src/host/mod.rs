//! TCP between one IP layer and the applications of one host (RFC 9293),
//! in the shape of the UDP engine (`engines/udp`) and on the same shared
//! endpoint layer (`fictionet_core::endpoints`), written from the host part
//! of `engines/tcp/verification/TcpEngineSpec.lean` (`TcpSpec.Host`).
//!
//! As in UDP: segments and ICMP reports from IP and commands from
//! applications are pulled; what goes to IP and the answer to a command are
//! given when asked; an application reads what its connection has for it
//! (`read`, as UDP's `read` of a binding). `Bind` and `Unbind` name a
//! listening endpoint as UDP's name a binding, with the same `BindError`.
//!
//! State is fixed by the types: at most `N` listeners and `M` connections.
//! A listener is a row of the shared endpoint table, as a UDP binding is.
//! A connection is a row of a table keyed by its socket pair, whose value
//! is the connection's own engine (`crate::TcpConnection`), found through a keyed
//! hash index of `H` slots (`index::Hashed`). Bytes stay in the caller's
//! buffers `B`. Which connection's output goes to IP next is decided here
//! (`sending`: round robin, one request each), the place for priorities
//! and QoS.
//!
//! Demultiplexing follows `TcpSpec.Host.receive`: the connection with the
//! segment's socket pair, else a listener on its destination (RFC 9293
//! section 3.9.1.1), else the segment is processed in CLOSED and answered
//! with a reset (section 3.10.7.1). A listener stays bound after a SYN
//! makes it a connection; its backlog bounds its connections still in
//! SYN-RECEIVED, and a full backlog is answered as no listener is.

#[cfg(test)]
mod tests;

pub mod index;

pub use fictionet_core::endpoints::{Advice, Ip};
use fictionet_core::endpoints::{
    BindError, Binding, Endpoints, One, PortRange, Suitable, isn_hash, port_hash, select_port,
};
use fictionet_core::net::Address;
use fictionet_core::{ChaCha20, Down, Holds, Queue, SM, Source, Stream, Table, Time, Up, Wake};

use crate::rules::{reset_reply, valid_envelope};
use crate::{
    Arrival, FromIp, IcmpError, Payload, RecvMore, Route, SendMore, Services, State, TcpConnection,
    ToIp as Request, ToUser, UserCall as Call, flags,
};

use index::Hashed;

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

/// The memory of each connection the host makes: its receive and send
/// buffers, handed over with its open, and its bitmap words, given when it
/// is made (`TcpConnection::new`).
pub trait Memory<R, V> {
    /// The receive and send buffers for a connection's open.
    fn buffers(&mut self) -> (R, R);
    /// A connection's bitmap words: its held octets', then its SACK
    /// scoreboard's.
    fn bitmaps(&mut self) -> (V, V);
}

/// What the world gives each connection besides its inputs: buffers for
/// the text of the segments it sends, and what IP options cost.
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
    pub config: crate::Config,
    /// The world's services.
    pub world: W,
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

/// Segments and reports from IP (UDP's `IpInput`).
pub enum IpInput<B> {
    /// A segment (UDP: a datagram).
    Segment(Incoming<B>),
    /// RFC 9293 section 3.9.2.2: an ICMP error quoting the pair it is about.
    Icmp {
        /// The pair of the quoted segment.
        pair: SocketPair,
        /// The error.
        error: IcmpError,
    },
    /// RFC 1191 section 6.2 and RFC 8201 section 5.2: a new MTU for a
    /// path, which every connection on the path hears.
    PathMtu {
        /// The path's local address.
        source: Address,
        /// The path's remote address.
        destination: Address,
        /// IPv4 keys its path cache on the type of service as well
        /// (RFC 1191 section 5): the DSCP of the entry (RFC 2474 section 3),
        /// whose connections are those with that current diffserv. `None`
        /// for IPv6, whose cache is keyed on the addresses alone.
        dscp: Option<u8>,
        /// The MTU.
        mtu: u32,
    },
}

/// One application request to the host (UDP's `Command`).
pub enum Command<B, R> {
    /// RFC 9293 section 3.9.1.1, passive OPEN: listen on an endpoint, with
    /// at most `backlog` connections in SYN-RECEIVED. Port 0 asks for an
    /// ephemeral port.
    Bind {
        /// Local address, or a wildcard for all local addresses.
        address: Option<Address>,
        /// Requested port, or zero for an ephemeral port.
        port: u16,
        /// Connections from this listener still in SYN-RECEIVED.
        backlog: u16,
    },
    /// Stop listening. Connections the listener made stay.
    Unbind(Binding),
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
        call: Call<B, R>,
    },
    /// `GET_SRCADDR(remote, TOS)`.
    SourceAddress {
        /// Remote destination for the selection.
        remote: Address,
        /// Requested type of service.
        tos: u8,
    },
    /// `GET_MAXSIZES(local, remote, TOS)`.
    MaxSizes {
        /// Local address of the path.
        local_address: Address,
        /// Remote address of the path.
        remote: Address,
        /// Requested type of service.
        tos: u8,
    },
    /// Pass a delivery problem indication to IP (RFC 1122 3.4), as UDP's.
    Advise(Advice),
    /// RFC 9293 section 3.4.3: the host lost its memory of sequence
    /// numbers (`TcpSpec.HostStep.recover`): every connection, listener and
    /// waiting IP request goes, and the host keeps quiet for one MSL.
    Recover,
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
    /// RFC 9293 section 3.4.3: the host is in its quiet time
    /// (`TcpSpec.Host.open`: `.error .resources`).
    Resources,
}

/// Why a call on a connection was not taken.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CallError {
    /// No connection has the pair.
    Nonexistent,
    /// An OPEN, a SYN request or a recovery: the host makes these itself
    /// (`Bind`, `Connect`, `Recover`), so they are not calls on a
    /// connection (`TcpSpec.commandEvent`).
    NotACall,
    /// The connection still holds the caller's last call, not yet
    /// answered. Only an abort is taken meanwhile, and it replaces it.
    Busy,
}

/// The answer to a command (UDP's `Answer`).
#[derive(Copy, Debug)]
pub enum Answer {
    /// Result of a bind (listen) request.
    Bound {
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
    /// Result of a source address request.
    Source {
        /// Requested remote destination.
        remote: Address,
        /// Requested type of service.
        tos: u8,
        /// Selected local address, if IP found one.
        result: Option<Address>,
    },
    /// The path's sizes in TCP segment octets (`MMS_R`, `MMS_S`).
    MaxSizes {
        /// Local address of the path.
        local_address: Address,
        /// Remote address of the path.
        remote: Address,
        /// Requested type of service.
        tos: u8,
        /// `MMS_R`.
        receive: usize,
        /// `MMS_S`.
        send: usize,
    },
    /// The delivery problem indication queued for IP.
    Advised(Advice),
}

// Written as a copy: a derived clone would call `Option`'s clone, which
// Aeneas's library does not define (as `crate::types` does).
impl Clone for Answer {
    fn clone(&self) -> Self {
        *self
    }
}

/// What goes to IP (UDP's `IpOutput`): a connection's request with its
/// pair. The reset for a closed port is a send like any other.
pub enum IpOutput<B> {
    /// A request of the connection on `pair` (a segment, or path advice).
    Send {
        /// The connection's socket pair.
        pair: SocketPair,
        /// The request.
        request: Request<B>,
        /// The connection's DSCP when the request left it: the route the
        /// request concerns is the entry for it (RFC 1122 sections 3.3.1.2
        /// and 3.3.1.4; RFC 2474 section 3).
        diffserv: u8,
        /// RFC 1191 section 3.1 and RFC 8200 section 5: the largest datagram
        /// the receiver permits, the IP and TCP headers (40 octets for IPv4,
        /// 60 for IPv6) plus the MSS its SYN offered, or the family's default
        /// MSS when it offered none (536 or 1220, RFC 9293 section 3.7.1).
        /// IP reads it for both families.
        receiver_limit: u32,
    },
    /// Update IP with an application's delivery problem indication.
    Advise(Advice),
}

/// What goes to IP next, read where it lies (`Tcp::front`): the item
/// `Source<IpOutput>` gives next, with the request left in its queue.
pub enum Front<'a, B> {
    /// As `IpOutput::Send`.
    Send {
        /// The connection's socket pair.
        pair: SocketPair,
        /// The request, in its queue.
        request: &'a Request<B>,
        /// As `IpOutput::Send`'s `diffserv`.
        diffserv: u8,
        /// As `IpOutput::Send`'s `receiver_limit`.
        receiver_limit: u32,
        /// The segment's text, read where it lies: in the connection's
        /// send buffer, in two pieces when it wraps (`ip_octets`).
        text: (&'a [u8], &'a [u8]),
    },
    /// As `IpOutput::Advise`.
    Advise(Advice),
}

/// The text of a request the host made itself: its own range.
fn request_text<B: AsRef<[u8]>>(request: &Request<B>) -> (&[u8], &[u8]) {
    match request {
        Request::Segment { segment, .. } => (segment.payload.bytes(), &[]),
        _ => (&[], &[]),
    }
}

/// `output` read in place.
fn front_of<B: AsRef<[u8]>>(output: &IpOutput<B>) -> Front<'_, B> {
    match output {
        IpOutput::Send {
            pair,
            request,
            diffserv,
            receiver_limit,
        } => Front::Send {
            pair: *pair,
            request,
            diffserv: *diffserv,
            receiver_limit: *receiver_limit,
            text: request_text(request),
        },
        IpOutput::Advise(advice) => Front::Advise(*advice),
    }
}

/// How a hand-off to IP ends: the item moved out to the caller (`next`),
/// or dropped where it lies (`discard`).
#[derive(Clone, Copy)]
enum Hand {
    Move,
    Drop,
}

/// Why the host discarded a segment or a report (UDP's `DropReason`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DropReason {
    /// The destination is not one of this host's addresses.
    NotLocal,
    /// RFC 9293 section 3.10.7: an invalid envelope (a broadcast or
    /// multicast destination, an invalid source).
    Invalid,
    /// The connection had no room for the segment, or the host no row for a
    /// new connection; to TCP it is a segment lost on the way.
    Full,
    /// A reset for a closed port could not be queued: one waits.
    ReportWaiting,
    /// No connection matches an ICMP report or path MTU.
    NoConnection,
    /// A segment to a listener that LISTEN ignores (RST, or neither SYN nor
    /// ACK).
    Ignored,
    /// A SYN for a pair whose last connection still holds what its
    /// application has not read.
    Retained,
    /// A SYN whose path gives settings the connection refuses.
    Refused,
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
            Self::Retained => 6,
            Self::Refused => 7,
        }
    }
}

/// The host's settings (UDP's `Config`): the RFCs leave each open.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Config {
    /// Where port 0 binds pick from, inside 1024..65535 (RFC 6056 3.2).
    pub ephemeral_low: u16,
    /// Last ephemeral port, inclusive.
    pub ephemeral_high: u16,
    /// RFC 9293 section 3.10.7.1: answer a segment to a closed port with a
    /// reset (UDP: `report_unreachable`).
    pub reset_closed: bool,
    /// The TTL of a reset for a closed port.
    pub ttl: u8,
    /// RFC 9293 section 3.4.3: the host starts after losing its memory of
    /// sequence numbers, so it keeps quiet for one MSL from time 0
    /// (`TcpSpec.HostRun.initial`: `quietUntil = some (seconds 120)`).
    pub recovery: bool,
}

/// What a listener's row holds.
#[derive(Clone, Copy, Debug)]
struct Listener {
    backlog: u16,
    half_open: u16,
}

/// What a connection's row holds besides its engine: `E` the engine, `C`
/// a call.
struct Row<E, C> {
    engine: E,
    /// A call the connection could not take yet, offered again on each
    /// later step until it does; its answer waits until then. A write is
    /// held when only room in the send buffer refuses it, any call when the
    /// connection has no room for its results. The caller's data is never
    /// dropped, and no other connection waits for this one.
    held: Option<C>,
    /// The listener that made it, for the connection's whole life
    /// (`TcpSpec.Host`'s `Connection.listener`).
    origin: Option<Binding>,
    /// Whether it counts against its listener's backlog: from the SYN
    /// that made it until it leaves SYN-RECEIVED or is collected.
    counted: bool,
    /// Whether the row is in the queue of rows with requests for IP.
    sending: bool,
    /// The connection is closed: segments for its pair are processed as
    /// for no connection (`TcpSpec.Host.collect`), and the row stays only
    /// until its application has read what it holds.
    retired: bool,
    /// The engine's wake, as last read.
    wake: Option<Time>,
}

/// The TCP host: `N` listeners and `M` connections (UDP: `N` bindings,
/// each with `M` deliveries), found through an index of `H` slots; the
/// world `W` and the connection engine's sizes.
pub struct Tcp<
    P,
    B,
    R,
    V,
    const N: usize,
    const M: usize,
    W,
    const H: usize,
    const SENT: usize,
    const IPQ: usize,
    const USERQ: usize,
    const DEFER: usize,
> {
    ip: P,
    config: Config,
    settings: Settings<W>,
    listeners: Endpoints<Listener, N>,
    connections: Table<
        SocketPair,
        Row<TcpConnection<B, Keyed<W>, R, V, SENT, IPQ, USERQ, DEFER>, Call<B, R>>,
        M,
    >,
    index: Hashed<H>,
    isn_key: [u8; 32],
    port_key: [u8; 32],
    /// RFC 6056 section 3.3.3: `next_ephemeral`.
    next_ephemeral: u32,
    answer: Option<Answer>,
    /// The reset for a closed port, waiting for IP (UDP: `report`).
    report: Option<IpOutput<B>>,
    /// The reset goes before a connection's request (UDP: `report_turn`).
    report_turn: bool,
    /// An application's advice waiting for IP (UDP's pending request).
    pending: Option<Advice>,
    /// How many rows hold a call (`Row::held`).
    holding: usize,
    /// A listener being unbound whose SYN-RECEIVED connections did not all
    /// have room for their abort yet (`unbind`).
    unbinding: Option<Binding>,
    /// The row last located, checked against the table's key before use,
    /// so a repeated lookup skips the hash.
    located: Option<usize>,
    /// Rows with requests for IP, each once, in turn.
    sending: Queue<usize, M>,
    /// No connection wakes before this.
    earliest: Option<Time>,
    /// RFC 9293 section 3.4.3: no segment is taken and no connection
    /// opened before this time (`TcpSpec.Host.quietUntil`).
    quiet_until: Option<u64>,
    /// The host's clock: the latest time a step was given, never moved
    /// back (`TcpSpec.Host.now`). Every step runs at it, so a new
    /// connection starts at it and none runs behind another.
    now: u64,
    drops: [u64; 8],
}

/// RFC 9293 section 3.4.3: the quiet time, one MSL (`TcpSpec`: `seconds
/// 120`).
const QUIET: u64 = 120_000;

/// RFC 1191 section 3.1 with RFC 9293 section 3.7.1's default MSS: an IPv4
/// receiver's permission when its SYN offered no MSS, 40 + 536 octets.
const RECEIVER_DEFAULT_V4: u32 = 576;

/// RFC 8200 section 5 with RFC 9293 section 3.7.1's default MSS: an IPv6
/// receiver's permission when its SYN offered no MSS, 60 + 1220 octets.
const RECEIVER_DEFAULT_V6: u32 = 1280;

/// What `new` draws from its entropy: the ISN and port keys (32 octets
/// each), the index's two hash keys (8 each) and the first ephemeral
/// cursor (4).
const KEY_OCTETS: u64 = 32 + 32 + 8 + 8 + 4;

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

/// The receiver's permission in a family when its SYN offered no MSS.
const fn receiver_default(ipv6: bool) -> u32 {
    if ipv6 {
        RECEIVER_DEFAULT_V6
    } else {
        RECEIVER_DEFAULT_V4
    }
}

/// The receiver's permission in a family, given the MSS its SYN offered:
/// the IP and TCP headers plus that MSS, or the family's default.
const fn receiver_limit(ipv6: bool, mss: Option<u16>) -> u32 {
    match mss {
        Some(mss) => {
            let header: u32 = if ipv6 { 60 } else { 40 };
            header + mss as u32
        }
        None => receiver_default(ipv6),
    }
}

/// What IP passed up with a segment to `destination`
/// (`rfc/tcp`'s `RecvMore`). The host's IP input carries no IP options.
const fn received<B: AsRef<[u8]>>(destination: Address) -> RecvMore<B> {
    RecvMore {
        local_address: destination,
        ip_options: Payload::empty(),
    }
}

/// RFC 1191 section 6.1: a new MTU for a path, as the transport limit the
/// connection hears: the largest TCP size after the fixed IP header (RFC
/// 7323 section 5.7), 20 octets for IPv4 and 40 for IPv6.
const fn path_mtu<B>(destination: &Address, mtu: u32) -> FromIp<B> {
    let header = match destination {
        Address::V4(_) => 20,
        Address::V6(_) => 40,
    };
    let limit = if mtu > header { mtu - header } else { 0 };
    FromIp::PathMtuReduced(limit)
}

/// Whether an application may make `call` on a connection: OPEN is the
/// host's own (`Bind`, `Connect`; `TcpSpec.commandEvent`).
const fn connection_call<B, R>(call: &Call<B, R>) -> bool {
    match call {
        Call::OpenActive { .. } | Call::OpenPassive { .. } => false,
        _ => true,
    }
}

/// The local socket of a pair as a shared endpoint.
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

/// The facts of a path a new connection is made with
/// (`TcpSpec.Host.configured`).
struct Path {
    ipv6: bool,
    mms_r: u64,
    path_mtu: u64,
}

impl<
    P: Ip,
    B: AsRef<[u8]> + AsMut<[u8]> + Clone,
    R: AsRef<[u8]> + AsMut<[u8]>,
    V: AsRef<[u64]> + AsMut<[u64]>,
    const N: usize,
    const M: usize,
    W: World<B> + Memory<R, V>,
    const H: usize,
    const SENT: usize,
    const IPQ: usize,
    const USERQ: usize,
    const DEFER: usize,
> Tcp<P, B, R, V, N, M, W, H, SENT, IPQ, USERQ, DEFER>
{
    /// A host with no listeners or connections, its secret keys drawn from
    /// `entropy` (RFC 6528 section 3, RFC 6056 section 3.3.3), or `None`
    /// when the settings are not valid: the ephemeral range must lie in
    /// 1024..65535 and be ordered, the connection settings must be ones
    /// every connection engine takes whatever its path (`TcpConnection::admits`),
    /// `entropy` must have the keys' octets left, and the index must hold
    /// `M` rows. Nothing is drawn from `entropy` unless all of it can be.
    pub fn new(config: Config, ip: P, settings: Settings<W>, entropy: &mut Stream) -> Option<Self> {
        if config.ephemeral_low < 1024 {
            return None;
        }
        if config.ephemeral_low > config.ephemeral_high {
            return None;
        }
        if !TcpConnection::<B, Keyed<W>, R, V, SENT, IPQ, USERQ, DEFER>::admits(&settings.config) {
            return None;
        }
        if !entropy.can_draw(KEY_OCTETS) {
            return None;
        }
        let mut isn_key = [0u8; 32];
        entropy.fill(&mut isn_key);
        let mut port_key = [0u8; 32];
        entropy.fill(&mut port_key);
        let Some(index) = Hashed::<H>::empty(M, entropy.random_u64(), entropy.random_u64()) else {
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
            pending: None,
            holding: 0,
            unbinding: None,
            located: None,
            sending: Queue::new(),
            earliest: None,
            quiet_until: if config.recovery { Some(QUIET) } else { None },
            now: 0,
            drops: [0; 8],
        })
    }

    /// Moves the host's clock to `now` if that is later, and gives the
    /// clock: every step runs at the latest time it was given
    /// (`TcpSpec.HostStep.advance`), never earlier.
    fn advance(&mut self, now: Time) -> Time {
        if now.0 > self.now {
            self.now = now.0;
        }
        Time(self.now)
    }

    /// The host's IP view, replaced when IP's addresses, routes or path
    /// MTUs change. IP gives the new view here and then the inputs that
    /// follow from it (`IpInput::PathMtu` for a changed path MTU), as
    /// UDP's `set_ip`. Connections made after it are configured from it
    /// (`TcpSpec.Host.configured`); connections already made learn of a
    /// change through their own inputs.
    pub fn set_ip(&mut self, ip: P) {
        self.ip = ip;
    }

    /// How many discards were counted under `reason`, modulo 2^64.
    pub const fn drops(&self, reason: DropReason) -> u64 {
        self.drops[reason.index()]
    }

    const fn drop(&mut self, reason: DropReason) {
        let at = reason.index();
        self.drops[at] = self.drops[at].wrapping_add(1);
    }

    /// How many connection rows are held.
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
        match self.index.find(pair) {
            Some(at) => match self.connections.get(at) {
                Some(row) => Some(row.engine.state()),
                None => None,
            },
            None => None,
        }
    }

    /// RFC 9293 section 3.9.1.3: the ready octets of the connection with
    /// `pair`, where they lie (`TcpConnection::readable`); empty for a pair
    /// with no connection. The application says how many it took with a
    /// `Call::Consumed` for the pair.
    pub fn readable(&self, pair: &SocketPair) -> (&[u8], &[u8]) {
        match self.index.find(pair) {
            Some(at) => match self.connections.get(at) {
                Some(row) => row.engine.readable(),
                None => (&[], &[]),
            },
            None => (&[], &[]),
        }
    }

    /// The next notice of the connection with `pair`, in its order (UDP's
    /// `read` of a binding). A closed connection is collected once its
    /// application has read all it held.
    pub fn read(&mut self, pair: &SocketPair) -> Option<ToUser<R>> {
        let Some(at) = self.locate(pair) else {
            return None;
        };
        let notice = match self.connections.get_mut(at) {
            Some(row) => match Source::<Up<ToUser<R>>>::next(&mut row.engine) {
                Some(Up(notice)) => Some(notice),
                None => None,
            },
            None => None,
        };
        // A read that took nothing left the connection as the last `after`
        // read it, so `after` would change nothing.
        if notice.is_some() {
            self.after(at);
        }
        notice
    }

    /// The row of `pair`: the last one located when the table holds `pair`
    /// there, else the index's answer, which is kept. A row's key is the
    /// pair the index maps to it, so both answers agree.
    fn locate(&mut self, pair: &SocketPair) -> Option<usize> {
        if let Some(at) = self.located {
            if let Some(key) = self.connections.key(at) {
                if key.same(pair) {
                    return Some(at);
                }
            }
        }
        let found = self.index.find(pair);
        if let Some(at) = found {
            self.located = Some(at);
        }
        found
    }

    /// The live connection with `pair`: in the index and not retired.
    fn find(&mut self, pair: &SocketPair) -> Option<usize> {
        match self.locate(pair) {
            Some(at) => {
                if self.retired(at) {
                    None
                } else {
                    Some(at)
                }
            }
            None => None,
        }
    }

    /// Whether row `at` holds a live connection on the path from `source`
    /// to `destination`, and, for an IPv4 path cache entry, with the
    /// entry's DSCP as its current diffserv.
    fn on_path(
        &self,
        at: usize,
        source: &Address,
        destination: &Address,
        dscp: Option<u8>,
    ) -> bool {
        let pair = match self.connections.key(at) {
            Some(pair) => pair,
            None => return false,
        };
        match self.connections.get(at) {
            Some(row) => {
                let same_tos = match dscp {
                    Some(d) => row.engine.diffserv() == d,
                    None => true,
                };
                !row.retired
                    & (pair.local.address == *source)
                    & (pair.remote.address == *destination)
                    & same_tos
            }
            None => false,
        }
    }

    /// What IP gets with a request leaving the connection in row `at`
    /// (`TcpSpec.Handed`): its current DSCP, and its receiver's permission,
    /// the headers of its family plus the MSS the peer's SYN offered, or
    /// the family's default with none (RFC 1191 section 3.1, RFC 8200
    /// section 5; `TcpSpec.Tcb.receiverLimit`).
    fn leaving(&self, at: usize) -> (u8, u32) {
        match self.connections.get(at) {
            Some(row) => (
                row.engine.diffserv(),
                receiver_limit(row.engine.ipv6(), row.engine.peer_mss()),
            ),
            None => (0, RECEIVER_DEFAULT_V4),
        }
    }

    /// Whether row `at` holds a retired connection.
    fn retired(&self, at: usize) -> bool {
        match self.connections.get(at) {
            Some(row) => row.retired,
            None => false,
        }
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

    /// The path facts for a pair: the family, `MMS_R` (a TCP segment
    /// includes its header, RFC 9293 section 3.7.1) and the path MTU, which
    /// adds the IP header to `MMS_S`.
    fn path(&self, pair: &SocketPair) -> Path {
        let (receive, send) = self
            .ip
            .max_sizes(&pair.local.address, &pair.remote.address, 0);
        let ipv6 = !pair.local.address.is_v4();
        let header: u64 = if ipv6 { 40 } else { 20 };
        Path {
            ipv6,
            mms_r: receive as u64,
            path_mtu: (send as u64).saturating_add(header),
        }
    }

    /// A closed connection for a pair with this path and ISS offset
    /// (`TcpSpec.Host.configured`), or `None` when its settings are
    /// refused.
    fn open(
        &mut self,
        path: &Path,
        iss_offset: u32,
    ) -> Option<TcpConnection<B, Keyed<W>, R, V, SENT, IPQ, USERQ, DEFER>> {
        let mut config = self.settings.config;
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
            world: self.settings.world.clone(),
            offset: iss_offset,
        };
        let (held, board) = self.settings.world.bitmaps();
        TcpConnection::new(config, services, held, board)
    }

    // ---- After a connection moved.

    /// Reads the connection in row `at` after it moved: queues it for IP,
    /// keeps its wake, gives its listener's backlog back once it leaves
    /// SYN-RECEIVED, retires it once it is closed, and collects it once it
    /// is retired and holds nothing, its held call answered included
    /// (`TcpSpec.Host.collect`).
    fn after(&mut self, at: usize) {
        let (sends, tells, calls, wake, queue, origin, retired) = match self.connections.get_mut(at)
        {
            Some(row) => {
                let state = row.engine.state();
                let sends = Holds::<Down<Request<B>>>::holds(&row.engine);
                let tells = Holds::<Up<ToUser<R>>>::holds(&row.engine);
                let calls = row.held.is_some();
                let wake = row.engine.wake();
                row.wake = wake;
                let queue = sends & !row.sending;
                if queue {
                    row.sending = true;
                }
                let origin = if row.counted & !matches!(state, State::SynReceived) {
                    row.counted = false;
                    row.origin
                } else {
                    None
                };
                if matches!(state, State::Closed) | matches!(state, State::Listen) {
                    row.retired = true;
                }
                (sends, tells, calls, wake, queue, origin, row.retired)
            }
            None => return,
        };
        if queue {
            let _ = self.sending.push(at);
        }
        if let Some(binding) = origin {
            self.release(&binding);
        }
        self.earliest = sooner(self.earliest, wake);
        if retired & !sends & !tells & !calls {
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

    /// Removes the retired connection in row `at` and its index entry.
    // Kept out of line: the removed row holds the whole engine, and a
    // caller that inlined it would carry that frame on every call.
    #[inline(never)]
    fn collect(&mut self, at: usize) {
        if let Some((pair, row)) = self.connections.remove(at) {
            self.index.remove(&pair);
            if row.counted {
                if let Some(binding) = row.origin {
                    self.release(&binding);
                }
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

    // ---- To IP.

    /// One hand-off of the request for IP of the connection in row `at`,
    /// which is on `pair` with `diffserv` and `receiver_limit` as it leaves:
    /// whether it held one. A request moved out (`how` is `Move`) is built
    /// into `out` where the caller will find it; one dropped is dropped
    /// where it lies. The row is queued for IP again when it holds more.
    fn hand_request(
        &mut self,
        at: usize,
        how: Hand,
        pair: SocketPair,
        diffserv: u8,
        receiver_limit: u32,
        out: &mut Option<IpOutput<B>>,
    ) -> bool {
        let (handed, more) = match self.connections.get_mut(at) {
            Some(row) => {
                let handed = match how {
                    Hand::Move => match Source::<Down<Request<B>>>::next(&mut row.engine) {
                        Some(Down(request)) => {
                            *out = Some(IpOutput::Send {
                                pair,
                                request,
                                diffserv,
                                receiver_limit,
                            });
                            true
                        }
                        None => false,
                    },
                    Hand::Drop => {
                        let held = Holds::<Down<Request<B>>>::holds(&row.engine);
                        if held {
                            row.engine.ip_discard();
                        }
                        held
                    }
                };
                let more = Holds::<Down<Request<B>>>::holds(&row.engine);
                row.sending = more;
                (handed, more)
            }
            None => (false, false),
        };
        if more {
            let _ = self.sending.push(at);
        }
        handed
    }

    /// The reset for a closed port, handed off into `out` or dropped: the
    /// reset goes after a connection's request next.
    fn hand_report(&mut self, how: Hand, out: &mut Option<IpOutput<B>>) {
        self.report_turn = false;
        match how {
            Hand::Move => *out = self.report.take(),
            Hand::Drop => self.report = None,
        }
    }

    /// One hand-off to IP (`Source<IpOutput>`), the item moved into `out`
    /// or dropped where it lies as `how` says; `out` is left as it was when
    /// there is none. As UDP's report and request, the reset for a closed
    /// port and the connections' requests take turns; the connections take
    /// turns one request at a time (the scheduling point), and each
    /// connection's requests stay in its order. A row that holds no request
    /// leaves the queue of rows unread by `after`: nothing in it moved.
    fn hand(&mut self, how: Hand, out: &mut Option<IpOutput<B>>) {
        if let Some(a) = self.pending.take() {
            if let Hand::Move = how {
                *out = Some(IpOutput::Advise(a));
            }
            return;
        }
        // `report` is taken only when it holds a reset: taking an empty one
        // still copies the whole option.
        let report_first = self.report_turn | self.sending.is_empty();
        if report_first & self.report.is_some() {
            self.hand_report(how, out);
            return;
        }
        self.hand_rows(how, out);
    }

    /// The rows queued for IP in turn: the first that holds a request
    /// hands one off, else the reset for a closed port, if one waits.
    fn hand_rows(&mut self, how: Hand, out: &mut Option<IpOutput<B>>) {
        let mut left = self.sending.len();
        while left > 0 {
            left -= 1;
            let Some(at) = self.sending.pop() else {
                return;
            };
            if let Some(pair) = self.pair_at(at) {
                let (diffserv, receiver_limit) = self.leaving(at);
                if self.hand_request(at, how, pair, diffserv, receiver_limit, out) {
                    self.after(at);
                    self.report_turn = true;
                    return;
                }
            }
        }
        self.hand_last_report(how, out);
    }

    /// When no connection had a request: the reset for a closed port, if
    /// one waits.
    fn hand_last_report(&mut self, how: Hand, out: &mut Option<IpOutput<B>>) {
        // `report` is taken only when it holds a reset, as above.
        if self.report.is_some() {
            self.hand_report(how, out);
        }
    }

    /// What goes to IP next, read where it lies: the item a pull of
    /// `Source<IpOutput>` gives now, or `None` when it gives none. A caller
    /// that only reads the item reads it here and then calls `discard`;
    /// the two together leave the host as that pull does, and nothing is
    /// moved.
    pub fn front(&self) -> Option<Front<'_, B>> {
        if let Some(a) = self.pending {
            return Some(Front::Advise(a));
        }
        let report_first = self.report_turn | self.sending.is_empty();
        if report_first & self.report.is_some() {
            return self.front_report();
        }
        self.front_rows()
    }

    /// As `hand_rows`, read in place: the first row queued for IP in turn
    /// that holds a request, else the reset for a closed port, if one
    /// waits.
    fn front_rows(&self) -> Option<Front<'_, B>> {
        let mut i = 0;
        while i < self.sending.len() {
            if let Some(at) = self.sending.get(i) {
                if let Some(pair) = self.connections.key(*at) {
                    let (diffserv, receiver_limit) = self.leaving(*at);
                    if let Some(row) = self.connections.get(*at) {
                        if let Some(request) = row.engine.ip_front() {
                            return Some(Front::Send {
                                pair: *pair,
                                request,
                                diffserv,
                                receiver_limit,
                                text: row.engine.ip_octets(),
                            });
                        }
                    }
                }
            }
            i += 1;
        }
        self.front_report()
    }

    /// The reset for a closed port, read in place, if one waits.
    fn front_report(&self) -> Option<Front<'_, B>> {
        match &self.report {
            Some(r) => Some(front_of(r)),
            None => None,
        }
    }

    /// Drops what goes to IP next (`front`) where it lies, leaving the
    /// host as a pull of `Source<IpOutput>` leaves it.
    pub fn discard(&mut self) {
        let mut out = None;
        self.hand(Hand::Drop, &mut out);
    }

    /// Steps the connection in row `at` with no input: its timers and its
    /// own work, as far as one step of it goes.
    fn tick(&mut self, at: usize, now: Time) {
        let mut none = One(None);
        if let Some(row) = self.connections.get_mut(at) {
            let _ = SM::<Up<FromIp<B>>>::step(&mut row.engine, now, &mut none);
        }
        self.after(at);
    }

    /// Steps the connection in row `at` with no input until its wake has
    /// not come, so an input routed to it next finds its timers serviced
    /// up to `now`, or held for room (`TcpSpec.Clock`'s `rest` or `stall`),
    /// never left due for want of polls.
    fn serve(&mut self, at: usize, now: Time) {
        while due(self.wake_of(at), now) {
            self.tick(at, now);
        }
    }

    /// Steps the connection in row `at` from below with `input`, its
    /// timers serviced first (`serve`); answers whether the input was
    /// taken.
    #[inline(always)]
    fn below(&mut self, at: usize, now: Time, input: FromIp<B>) -> bool {
        self.serve(at, now);
        let mut one = One(Some(Up(input)));
        let taken = match self.connections.get_mut(at) {
            Some(row) => {
                let _ = SM::<Up<FromIp<B>>>::step(&mut row.engine, now, &mut one);
                one.0.is_none()
            }
            None => false,
        };
        self.after(at);
        taken
    }

    /// Steps the connection in row `at` from above with `call`, its timers
    /// serviced first (`serve`); gives the call back when the connection
    /// did not take it.
    fn above(&mut self, at: usize, now: Time, call: Call<B, R>) -> Option<Call<B, R>> {
        self.serve(at, now);
        let mut one = One(Some(Down(call)));
        if let Some(row) = self.connections.get_mut(at) {
            let _ = SM::<Down<Call<B, R>>>::step(&mut row.engine, now, &mut one);
        }
        self.after(at);
        match one.0 {
            Some(Down(back)) => Some(back),
            None => None,
        }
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
                self.tick(at, now);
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
        let path = self.path(&pair);
        self.report = Some(IpOutput::Send {
            pair,
            request: Request::Segment {
                segment,
                ect: false,
                dont_fragment: true,
                more: SendMore {
                    diffserv: 0,
                    ttl: self.config.ttl,
                    source_route: incoming.arrival.return_route,
                    rcv_buff: 0,
                    rcv_user: 0,
                },
            },
            diffserv: 0,
            receiver_limit: receiver_default(path.ipv6),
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
        let binding = match self.listeners.binding(at) {
            Some(b) => *b,
            None => return,
        };
        let pair = incoming.pair();
        // A SYN the host has no room for is not taken: to TCP it is a
        // segment lost on the way, and the peer retransmits it
        // (`TcpSpec.HostEngine`: no step).
        if self.index.find(&pair).is_some() {
            // The pair's last connection is closed but its application has
            // not read its end yet: no new connection on the pair until then.
            return self.drop(DropReason::Retained);
        }
        let path = self.path(&pair);
        let offset = self.iss_offset(&pair);
        let Some(engine) = self.open(&path, offset) else {
            return self.drop(DropReason::Refused);
        };
        let row = Row {
            engine,
            origin: Some(binding),
            held: None,
            counted: true,
            sending: false,
            retired: false,
            wake: None,
        };
        let Ok(made) = self.connections.insert(pair, row) else {
            return self.drop(DropReason::Full);
        };
        if !self.index.insert(&pair, made) {
            let _ = self.connections.remove(made);
            return self.drop(DropReason::Full);
        }
        if let Some(listener) = self.listeners.get_mut(at) {
            listener.half_open += 1;
        }
        // Passive OPEN, then the SYN. LISTEN's "ok" was the bind request's
        // answer, so it is not told again.
        if let Some(row) = self.connections.get_mut(made) {
            let (receive, send) = self.settings.world.buffers();
            let mut open = One(Some(Down(Call::OpenPassive {
                local_address: Some(incoming.destination),
                receive,
                send,
            })));
            let _ = SM::<Down<Call<B, R>>>::step(&mut row.engine, now, &mut open);
            let _ = Source::<Up<ToUser<R>>>::next(&mut row.engine);
        }
        let segment = FromIp::Segment {
            arrival: incoming.arrival,
            more: received(incoming.destination),
        };
        if !self.below(made, now, segment) {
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
    #[inline(always)]
    fn receive(&mut self, now: Time, mut incoming: Incoming<B>) {
        if self.quiet(now) {
            return;
        }
        if !self.ip.is_local(&incoming.destination) {
            return self.drop(DropReason::NotLocal);
        }
        // Written only when it changes: a store here, just before the
        // arrival is moved on, would stall the move's reads.
        if incoming.destination.is_group() {
            incoming.arrival.broadcast_destination = true;
        }
        if !valid_envelope(&incoming.arrival) {
            return self.drop(DropReason::Invalid);
        }
        let pair = incoming.pair();
        if let Some(at) = self.find(&pair) {
            let segment = FromIp::Segment {
                arrival: incoming.arrival,
                more: received(incoming.destination),
            };
            if !self.below(at, now, segment) {
                self.drop(DropReason::Full);
            }
            return;
        }
        match self.listener_for(&incoming.destination, incoming.destination_port) {
            Some(at) => self.listen_segment(now, at, incoming),
            None => self.closed(incoming),
        }
    }

    #[inline(always)]
    fn ip_input(&mut self, now: Time, input: IpInput<B>) {
        match input {
            IpInput::Segment(incoming) => self.receive(now, incoming),
            IpInput::Icmp { pair, error } => match self.find(&pair) {
                Some(at) => {
                    if !self.below(at, now, FromIp::Icmp(error)) {
                        self.drop(DropReason::Full);
                    }
                }
                None => self.drop(DropReason::NoConnection),
            },
            IpInput::PathMtu {
                source,
                destination,
                dscp,
                mtu,
            } => {
                let mut heard = false;
                let mut at = 0;
                while at < M {
                    if self.on_path(at, &source, &destination, dscp) {
                        heard = true;
                        if !self.below(at, now, path_mtu(&destination, mtu)) {
                            self.drop(DropReason::Full);
                        }
                    }
                    at += 1;
                }
                if !heard {
                    self.drop(DropReason::NoConnection);
                }
            }
        }
    }

    /// Whether `now` is inside the host's quiet time.
    const fn quiet(&self, now: Time) -> bool {
        match self.quiet_until {
            Some(until) => now.0 < until,
            None => false,
        }
    }

    /// `TcpSpec.HostStep.recover`: forget every connection, listener and
    /// waiting IP request, and keep quiet for one MSL from `now`.
    fn recover(&mut self, now: Time) {
        let mut at = 0;
        while at < M {
            if let Some((pair, _)) = self.connections.remove(at) {
                self.index.remove(&pair);
            }
            at += 1;
        }
        let mut row = 0;
        while row < N {
            let _ = self.listeners.remove(row);
            row += 1;
        }
        while self.sending.pop().is_some() {}
        self.report = None;
        self.pending = None;
        self.holding = 0;
        self.located = None;
        self.earliest = None;
        self.quiet_until = Some(now.0.saturating_add(QUIET));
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

    fn bind(&mut self, address: Option<Address>, port: u16, backlog: u16) {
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
        self.answer = Some(Answer::Bound {
            address,
            port,
            result,
        });
    }

    /// RFC 9293 section 3.10.4: CLOSE of a listener deletes it. The
    /// connections it made that are still in SYN-RECEIVED were never given
    /// to the application, so each is aborted first (the `.reset` command:
    /// RST sent, CLOSED), and nothing returns to the deleted listener.
    /// Connections past SYN-RECEIVED keep running and keep their origin.
    /// Answers whether the unbind is done: a child that has no room for its
    /// abort now keeps the listener until a later step (`unbinding`).
    fn unbind(&mut self, now: Time, b: &Binding) -> bool {
        let Some(found) = self.listeners.find(b) else {
            return true;
        };
        let mut done = true;
        let mut at = 0;
        while at < M {
            if self.embryonic(at, b) && self.above(at, now, Call::Abort).is_some() {
                done = false;
            }
            at += 1;
        }
        if done {
            let _ = self.listeners.remove(found);
        }
        done
    }

    /// Whether the connection in row `at` was made by the listener on `b`
    /// and is still in SYN-RECEIVED.
    fn embryonic(&self, at: usize, b: &Binding) -> bool {
        match self.connections.get(at) {
            Some(row) => {
                let made = match &row.origin {
                    Some(origin) => origin.same(b),
                    None => false,
                };
                made & matches!(row.engine.state(), State::SynReceived)
            }
            None => false,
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
            None => match self.ip.source(&remote.address, 0) {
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
        if self.quiet(now) {
            return Err(ConnectError::Resources);
        }
        let local = match self.local_for(address, port, remote) {
            Ok(local) => local,
            Err(e) => return Err(e),
        };
        let pair = SocketPair { local, remote };
        let path = self.path(&pair);
        let offset = self.iss_offset(&pair);
        let Some(engine) = self.open(&path, offset) else {
            return Err(ConnectError::Refused);
        };
        let row = Row {
            engine,
            origin: None,
            held: None,
            counted: false,
            sending: false,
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
        // A new connection has room for its first call.
        let (receive, send) = self.settings.world.buffers();
        let _ = self.above(
            at,
            now,
            Call::OpenActive {
                local_address: Some(pair.local.address),
                remote_broadcast: false,
                route: None,
                receive,
                send,
            },
        );
        Ok(pair)
    }

    /// A call on a live connection. OPEN, a SYN request and a recovery are
    /// not calls (`connection_call`). A connection still holding the
    /// caller's last call takes only an abort, which drops the held call
    /// (the connection's data goes with the abort); anything else is
    /// answered busy.
    fn call(&mut self, now: Time, pair: SocketPair, call: Call<B, R>) {
        if !connection_call(&call) {
            return self.called(pair, Err(CallError::NotACall));
        }
        let Some(at) = self.find(&pair) else {
            return self.called(pair, Err(CallError::Nonexistent));
        };
        if self.holds_call(at) {
            if !matches!(call, Call::Abort) {
                return self.called(pair, Err(CallError::Busy));
            }
            let _ = self.take_held(at);
        }
        self.offer(at, now, pair, call);
    }

    /// The answer to a call on `pair`.
    const fn called(&mut self, pair: SocketPair, result: Result<(), CallError>) {
        self.answer = Some(Answer::Called { pair, result });
    }

    /// Offers `call` to the live connection in row `at`: answered when the
    /// connection takes it, else held in the row (`Row::held`). A write
    /// the connection would refuse for send-buffer room alone is held
    /// without stepping it.
    fn offer(&mut self, at: usize, now: Time, pair: SocketPair, call: Call<B, R>) {
        if self.write_waits(at, &call) {
            return self.hold(at, call);
        }
        match self.above(at, now, call) {
            None => self.called(pair, Ok(())),
            Some(back) => self.hold(at, back),
        }
    }

    /// Whether `call` is a write the connection in row `at` refuses now for
    /// send-buffer room alone, and takes once acknowledgments free it
    /// (`TcpConnection::write_waits`).
    fn write_waits(&self, at: usize, call: &Call<B, R>) -> bool {
        match call {
            Call::Send { data, .. } => match self.connections.get(at) {
                Some(row) => row.engine.write_waits(data.len() as u64),
                None => false,
            },
            _ => false,
        }
    }

    /// Whether row `at` holds a call.
    fn holds_call(&self, at: usize) -> bool {
        match self.connections.get(at) {
            Some(row) => row.held.is_some(),
            None => false,
        }
    }

    /// Keeps `call` in row `at` until a later step offers it again.
    fn hold(&mut self, at: usize, call: Call<B, R>) {
        let fresh = match self.connections.get_mut(at) {
            Some(row) => {
                let fresh = row.held.is_none();
                row.held = Some(call);
                fresh
            }
            None => false,
        };
        if fresh {
            self.holding += 1;
        }
    }

    /// The call row `at` holds, taken from it.
    fn take_held(&mut self, at: usize) -> Option<Call<B, R>> {
        let taken = match self.connections.get_mut(at) {
            Some(row) => row.held.take(),
            None => None,
        };
        if taken.is_some() {
            self.holding -= 1;
        }
        taken
    }

    /// Offers the waiting unbind and each held call again, a held call only
    /// while no answer waits, in row order; answers whether either was
    /// waiting.
    fn retry(&mut self, now: Time) -> bool {
        let unbound = match self.unbinding.take() {
            Some(b) => {
                if !self.unbind(now, &b) {
                    self.unbinding = Some(b);
                }
                true
            }
            None => false,
        };
        let mut called = false;
        let mut at = 0;
        while (self.holding > 0) & self.answer.is_none() & (at < M) {
            if let Some(call) = self.take_held(at) {
                called = true;
                self.again(at, now, call);
            }
            at += 1;
        }
        unbound | called
    }

    /// A held call offered again. A connection that has ended answers it
    /// does not exist, and its row can then be collected.
    fn again(&mut self, at: usize, now: Time, call: Call<B, R>) {
        let Some(pair) = self.pair_at(at) else {
            return;
        };
        if self.retired(at) {
            self.called(pair, Err(CallError::Nonexistent));
            return self.after(at);
        }
        self.offer(at, now, pair, call);
    }

    /// RFC 1122 4.1.4 for TCP: `GET_MAXSIZES` as IP gives it.
    fn max_sizes(&mut self, local_address: Address, remote: Address, tos: u8) {
        let (receive, send) = self.ip.max_sizes(&local_address, &remote, tos);
        self.answer = Some(Answer::MaxSizes {
            local_address,
            remote,
            tos,
            receive,
            send,
        });
    }

    fn command(&mut self, now: Time, command: Command<B, R>) {
        match command {
            Command::Bind {
                address,
                port,
                backlog,
            } => self.bind(address, port, backlog),
            Command::Unbind(b) => {
                if !self.unbind(now, &b) {
                    self.unbinding = Some(b);
                }
            }
            Command::Connect {
                address,
                port,
                remote,
            } => self.connect(now, address, port, remote),
            Command::Call { pair, call } => self.call(now, pair, call),
            Command::SourceAddress { remote, tos } => {
                let result = self.ip.source(&remote, tos);
                self.answer = Some(Answer::Source {
                    remote,
                    tos,
                    result,
                });
            }
            Command::MaxSizes {
                local_address,
                remote,
                tos,
            } => self.max_sizes(local_address, remote, tos),
            Command::Recover => self.recover(now),
            Command::Advise(a) => {
                self.pending = Some(a);
                self.answer = Some(Answer::Advised(a));
            }
        }
    }
}

/// RFC 6056 section 2.2: a port is suitable for an active OPEN when the
/// pair it makes has no connection row and its local endpoint no listener.
impl<
    P: Ip,
    B: AsRef<[u8]> + AsMut<[u8]> + Clone,
    R: AsRef<[u8]> + AsMut<[u8]>,
    V: AsRef<[u64]> + AsMut<[u64]>,
    const N: usize,
    const M: usize,
    W: World<B> + Memory<R, V>,
    const H: usize,
    const SENT: usize,
    const IPQ: usize,
    const USERQ: usize,
    const DEFER: usize,
> Suitable<Outbound> for Tcp<P, B, R, V, N, M, W, H, SENT, IPQ, USERQ, DEFER>
{
    fn suitable(&self, key: &Outbound, port: u16) -> bool {
        let pair = SocketPair {
            local: Socket {
                address: key.local,
                port,
            },
            remote: key.remote,
        };
        if self.index.find(&pair).is_some() {
            return false;
        }
        !self.listeners.conflicts(&local_binding(&pair))
    }
}

/// Segments and reports from IP. As UDP, the host takes every input: what
/// it cannot keep it drops and counts, as a segment lost on the way.
/// Timers whose time has come are serviced first.
impl<
    P: Ip,
    B: AsRef<[u8]> + AsMut<[u8]> + Clone,
    R: AsRef<[u8]> + AsMut<[u8]>,
    V: AsRef<[u64]> + AsMut<[u64]>,
    const N: usize,
    const M: usize,
    W: World<B> + Memory<R, V>,
    const H: usize,
    const SENT: usize,
    const IPQ: usize,
    const USERQ: usize,
    const DEFER: usize,
> SM<IpInput<B>> for Tcp<P, B, R, V, N, M, W, H, SENT, IPQ, USERQ, DEFER>
{
    fn step<I: Source<IpInput<B>>>(&mut self, now: Time, inputs: &mut I) -> Option<Time> {
        let now = self.advance(now);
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
        // An acknowledgment may have made room for a held call.
        if (self.holding > 0) | self.unbinding.is_some() {
            did |= self.retry(now);
        }
        if did { Some(now) } else { self.earliest }
    }
}

/// Commands from applications, one at a time, as UDP: a command is taken
/// only when no answer waits. A call a connection holds keeps only that
/// connection waiting (`Row::held`).
impl<
    P: Ip,
    B: AsRef<[u8]> + AsMut<[u8]> + Clone,
    R: AsRef<[u8]> + AsMut<[u8]>,
    V: AsRef<[u64]> + AsMut<[u64]>,
    const N: usize,
    const M: usize,
    W: World<B> + Memory<R, V>,
    const H: usize,
    const SENT: usize,
    const IPQ: usize,
    const USERQ: usize,
    const DEFER: usize,
> SM<Command<B, R>> for Tcp<P, B, R, V, N, M, W, H, SENT, IPQ, USERQ, DEFER>
{
    fn step<I: Source<Command<B, R>>>(&mut self, now: Time, inputs: &mut I) -> Option<Time> {
        let now = self.advance(now);
        let serviced = self.service(now) | self.retry(now);
        if self.answer.is_some() | self.pending.is_some() | self.unbinding.is_some() {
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
impl<
    P,
    B,
    R,
    V,
    const N: usize,
    const M: usize,
    W,
    const H: usize,
    const SENT: usize,
    const IPQ: usize,
    const USERQ: usize,
    const DEFER: usize,
> Source<Answer> for Tcp<P, B, R, V, N, M, W, H, SENT, IPQ, USERQ, DEFER>
{
    fn next(&mut self) -> Option<Answer> {
        self.answer.take()
    }
}

/// What goes to IP. As UDP's report and request, the reset for a closed
/// port and the connections' requests take turns; the connections take
/// turns one request at a time (the scheduling point), and each
/// connection's requests stay in its order.
impl<
    P: Ip,
    B: AsRef<[u8]> + AsMut<[u8]> + Clone,
    R: AsRef<[u8]> + AsMut<[u8]>,
    V: AsRef<[u64]> + AsMut<[u64]>,
    const N: usize,
    const M: usize,
    W: World<B> + Memory<R, V>,
    const H: usize,
    const SENT: usize,
    const IPQ: usize,
    const USERQ: usize,
    const DEFER: usize,
> Source<IpOutput<B>> for Tcp<P, B, R, V, N, M, W, H, SENT, IPQ, USERQ, DEFER>
{
    fn next(&mut self) -> Option<IpOutput<B>> {
        let mut out = None;
        self.hand(Hand::Move, &mut out);
        out
    }
}

/// The earliest time a connection has work with no new input.
impl<
    P,
    B,
    R,
    V,
    const N: usize,
    const M: usize,
    W,
    const H: usize,
    const SENT: usize,
    const IPQ: usize,
    const USERQ: usize,
    const DEFER: usize,
> Wake for Tcp<P, B, R, V, N, M, W, H, SENT, IPQ, USERQ, DEFER>
{
    fn wake(&self) -> Option<Time> {
        self.earliest
    }
}
