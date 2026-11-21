//! `Tcp`: the machine that holds a host's TCP connections (RFC 9293),
//! between IP below and the applications above.
//!
//! Every connection record, a record in LISTEN included, is one slot of the
//! caller's pool `R`, named by the pool's handle `H`. The handle is the
//! slot's name above: a passive OPEN (`Command::Listen`) or an active OPEN
//! (`Command::Open`) answers with it, every call names it, and every notice
//! comes up with it. The pool's size is in no type: the same code serves
//! ten connections or a million.
//!
//! Below, a segment goes to the connection on its socket pair, else to a
//! record in LISTEN that takes it, else it is processed in CLOSED and
//! answered with a reset (RFC 9293 section 3.10.7). A record in LISTEN
//! becomes the connection a SYN makes of it (section 3.10.7.2: "the
//! unspecified fields should be filled in now"); listening again is a new
//! passive OPEN. Nothing here costs more as the number of connections
//! grows: finding a record is a keyed hash (`index`); deadlines come from a
//! timer table (`timers`); the records with something for IP or for the
//! application wait in lists threaded through them (`rows::Fifo`), so a
//! step does work only for the records that have something to do.
//!
//! Binding a port with a backlog, and deciding which connection an
//! application gets, are the socket layer's, above this one.

#[cfg(test)]
mod tests;

pub mod index;
pub mod rows;
pub mod timers;

pub use fictionet_core::endpoints::{Advice, Ip};
use fictionet_core::endpoints::{PortRange, Suitable, isn_hash, port_hash, select_port};
use fictionet_core::net::Address;
use fictionet_core::pool::Pool;
use fictionet_core::{ChaCha20, Down, Holds, Room, SM, Source, Stream, Time, Up, Wake};

use crate::rules::{reset_reply, valid_envelope};
use crate::{
    FromIp, IcmpError, RecvMore, Route, SegmentIn, SendMore, Services, State, TcpConnection,
    ToIp as Request, ToUser, UserCall as Call, flags,
};

pub use index::{Bucket, Index};
use rows::{All, Fifo, Line};
pub use rows::{Key, Listening, Row, Socket, SocketPair};
use timers::Wheel;

/// The facts of a path a connection is made for (`TcpSpec.Host.configured`):
/// its family, `MMS_R` (a TCP segment includes its header, RFC 9293
/// section 3.7.1) and the path MTU, which includes the IP header.
#[derive(Clone, Copy, Debug)]
pub struct Path {
    /// Whether the path is IPv6.
    pub ipv6: bool,
    /// `MMS_R`.
    pub mms_r: u64,
    /// The path MTU.
    pub path_mtu: u64,
}

/// The connection engine `Tcp` keeps in each record: one connection,
/// stepped from below with what IP gives it and from above with the
/// application's calls.
pub trait Connection<B, F>:
    SM<Up<FromIp<B>>>
    + SM<Down<Call<B, F>>>
    + Room<Down<Call<B, F>>>
    + Source<Down<Request<B>>>
    + Source<Up<ToUser<F>>>
    + Holds<Down<Request<B>>>
    + Holds<Up<ToUser<F>>>
    + Wake
    + Sized
{
    /// What every connection of a host is made from.
    type Settings;
    /// Whether every connection made from `settings` is made, whatever its
    /// path.
    fn admits(settings: &Self::Settings) -> bool;
    /// A closed connection for `path`, with `iss_offset` as the keyed part
    /// of its ISS (RFC 6528 section 3), or `None` when the settings are
    /// refused on that path. With no path, the settings' own.
    fn make(settings: &mut Self::Settings, path: Option<&Path>, iss_offset: u32) -> Option<Self>;
    /// RFC 9293 section 3.10.7.2: a record in LISTEN takes the path of the
    /// SYN that reached it, with `iss_offset` the keyed part of its ISS, and
    /// keeps everything else it was given (`TcpSpec.Host.receive`). `false`,
    /// and nothing changes, when the settings are refused on that path.
    fn take_path(&mut self, settings: &Self::Settings, path: &Path, iss_offset: u32) -> bool;
    /// Its state.
    fn state(&self) -> State;
    /// Its current DSCP.
    fn diffserv(&self) -> u8;
    /// Whether it is IPv6.
    fn ipv6(&self) -> bool;
    /// The MSS the peer's SYN offered.
    fn peer_mss(&self) -> Option<u16>;
    /// Whether a write of `length` octets waits for room in its send
    /// buffer alone.
    fn write_waits(&self, length: u64) -> bool;
    /// Its next request for IP, read in place.
    fn ip_front(&self) -> Option<&Request<B>>;
    /// The text of its next request for IP, read where it lies: a sent
    /// segment's octets in its send buffer, in two pieces when they wrap.
    fn ip_octets(&self) -> (&[u8], &[u8]);
    /// RFC 9293 section 3.9.1.3: its received octets ready for the
    /// application, where they lie, in two pieces when they wrap. A
    /// RECEIVE call says how many the application took.
    fn readable(&self) -> (&[u8], &[u8]);
    /// Drops its next request for IP where it lies.
    fn ip_discard(&mut self);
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

/// Each connection's own bitmap words, given when it is made
/// (`TcpConnection::new`): its held octets', then its SACK scoreboard's.
pub trait Bitmaps<V> {
    /// A connection's two bitmaps.
    fn bitmaps(&mut self) -> (V, V);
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

/// `config` with a path's facts in place of its own
/// (`TcpSpec.Host.configured`), or `None` when the path cannot carry a
/// segment.
const fn on_path(config: &crate::Config, path: &Path) -> Option<crate::Config> {
    if path.mms_r < 21 {
        return None;
    }
    let mut config = *config;
    config.ipv6 = path.ipv6;
    config.mms_r = path.mms_r;
    if config.local_mss > path.mms_r - 20 {
        config.local_mss = path.mms_r - 20;
    }
    config.path_mtu = path.path_mtu;
    Some(config)
}

impl<
    B: AsRef<[u8]> + AsMut<[u8]> + Clone,
    W: World<B> + Bitmaps<V>,
    F: AsRef<[u8]> + AsMut<[u8]>,
    V: AsRef<[u64]> + AsMut<[u64]>,
    const SENT: usize,
    const IPQ: usize,
    const USERQ: usize,
    const DEFER: usize,
> Connection<B, F> for TcpConnection<B, Keyed<W>, F, V, SENT, IPQ, USERQ, DEFER>
{
    type Settings = Settings<W>;

    fn admits(settings: &Settings<W>) -> bool {
        Self::admits(&settings.config)
    }

    fn make(settings: &mut Settings<W>, path: Option<&Path>, iss_offset: u32) -> Option<Self> {
        let config = match path {
            Some(path) => match on_path(&settings.config, path) {
                Some(config) => config,
                None => return None,
            },
            None => settings.config,
        };
        let (held, board) = settings.world.bitmaps();
        let services = Keyed {
            world: settings.world.clone(),
            offset: iss_offset,
        };
        Self::new(config, services, held, board)
    }

    fn take_path(&mut self, settings: &Settings<W>, path: &Path, iss_offset: u32) -> bool {
        let Some(config) = on_path(&settings.config, path) else {
            return false;
        };
        let services = Keyed {
            world: settings.world.clone(),
            offset: iss_offset,
        };
        Self::take_path(self, &config, services)
    }

    fn state(&self) -> State {
        Self::state(self)
    }

    fn diffserv(&self) -> u8 {
        Self::diffserv(self)
    }

    fn ipv6(&self) -> bool {
        Self::ipv6(self)
    }

    fn peer_mss(&self) -> Option<u16> {
        Self::peer_mss(self)
    }

    fn write_waits(&self, length: u64) -> bool {
        Self::write_waits(self, length)
    }

    fn ip_front(&self) -> Option<&Request<B>> {
        Self::ip_front(self)
    }

    fn ip_octets(&self) -> (&[u8], &[u8]) {
        Self::ip_octets(self)
    }

    fn readable(&self) -> (&[u8], &[u8]) {
        Self::readable(self)
    }

    fn ip_discard(&mut self) {
        Self::ip_discard(self);
    }
}

/// A segment from IP: the shared `StackBoundary.Incoming` record of the
/// datagrams interface (`fictionet_interface_datagrams::Incoming`), with
/// the addresses IP read, and the segment as `rfc/tcp`'s `SegmentIn` read
/// by the codec (`SegmentIn`: its ports, the decoded segment with IP's
/// facts, and the IP options).
pub type Incoming<B> = fictionet_interface_datagrams::Incoming<Address, SegmentIn<B>>;

/// The pair a segment from IP names, seen from this host.
pub const fn pair_of<B>(incoming: &Incoming<B>) -> SocketPair {
    SocketPair {
        local: Socket {
            address: incoming.destination,
            port: incoming.arrival.destination_port,
        },
        remote: Socket {
            address: incoming.source,
            port: incoming.arrival.source_port,
        },
    }
}

/// The number the `n` octets of `bytes` from `at` spell big-endian; the
/// caller has checked they are there.
fn big_endian(bytes: &[u8], at: usize, n: usize) -> u128 {
    let mut value: u128 = 0;
    let mut i = 0;
    while i < n {
        value = (value << 8) | u128::from(bytes[at + i]);
        i += 1;
    }
    value
}

/// RFC 9293 section 3.9.2.2, RFC 1122 section 3.2.2 and RFC 4443 section
/// 2.4 (b): the pair of the segment an ICMP error quotes, seen from this
/// host, which sent it: the addresses of the quoted IPv4 or IPv6 header
/// (RFC 791 section 3.1, RFC 8200 section 3) and the ports that begin the
/// quoted TCP header (RFC 9293 section 3.1). `None` when the quote is too
/// short to hold them or its version is neither.
fn quoted_pair(header: &[u8], quoted: &[u8]) -> Option<SocketPair> {
    if (header.is_empty()) | (quoted.len() < 4) {
        return None;
    }
    let version = header[0] >> 4;
    let (source, destination) = if version == 4 {
        if header.len() < 20 {
            return None;
        }
        (
            Address::V4(big_endian(header, 12, 4) as u32),
            Address::V4(big_endian(header, 16, 4) as u32),
        )
    } else if version == 6 {
        if header.len() < 40 {
            return None;
        }
        (
            Address::V6(big_endian(header, 8, 16)),
            Address::V6(big_endian(header, 24, 16)),
        )
    } else {
        return None;
    };
    Some(SocketPair {
        local: Socket {
            address: source,
            port: big_endian(quoted, 0, 2) as u16,
        },
        remote: Socket {
            address: destination,
            port: big_endian(quoted, 2, 2) as u16,
        },
    })
}

/// Segments and reports from IP.
pub enum IpInput<B> {
    /// A segment.
    Segment(Incoming<B>),
    /// RFC 9293 section 3.9.2.2: an ICMP error IP passed up, in the shared
    /// `StackBoundary.TransportError` record: the ICMP message, the
    /// quoted packet's IP header and the octets after it, and TCP's reading
    /// of the message. The connection it is about is the one on the pair
    /// the quote names (`quoted_pair`).
    Icmp(fictionet_interface_datagrams::TransportError<B, IcmpError>),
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

/// One request from above (many streams): open a record, or call on one.
pub enum Command<H, B, F> {
    /// RFC 9293 section 3.9.1.1, passive OPEN: a new record in LISTEN, on
    /// the receive and send buffers its opener hands over.
    Listen {
        /// What it listens on.
        listening: Listening,
        /// The buffer for octets received.
        receive: F,
        /// The buffer for octets to send.
        send: F,
    },
    /// RFC 9293 section 3.9.1.1, active OPEN to `remote`, on the receive
    /// and send buffers its opener hands over. Port 0 asks for an ephemeral
    /// port (RFC 6056 section 3.3.3).
    Open {
        /// Local address, or none for IP's choice of source.
        address: Option<Address>,
        /// Local port.
        port: u16,
        /// The peer.
        remote: Socket,
        /// The buffer for octets received.
        receive: F,
        /// The buffer for octets to send.
        send: F,
    },
    /// A call on one record (SEND, CLOSE, ABORT, STATUS, options).
    Call {
        /// The record.
        slot: H,
        /// The call.
        call: Call<B, F>,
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
    /// Pass a delivery problem indication to IP (RFC 1122 3.4).
    Advise(Advice),
    /// RFC 9293 section 3.4.3: the host lost its memory of sequence
    /// numbers (`TcpSpec.HostStep.recover`): every record and waiting IP
    /// request goes, and the host keeps quiet for one MSL.
    Recover,
}

/// Why an OPEN made no record.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum OpenError {
    /// The named local address is not one of this host's.
    AddressNotLocal,
    /// A passive OPEN named port 0: the local port is the caller's to
    /// choose.
    NoPort,
    /// The pair already has a connection, or its local endpoint a record
    /// in LISTEN.
    InUse,
    /// No ephemeral port is free for the remote.
    NoEphemeral,
    /// The pool has no free slot.
    NoRoom,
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

/// An OPEN that made no record: why, and the buffers it handed over,
/// given back.
#[derive(Debug)]
pub struct Refused<F> {
    /// Why.
    pub error: OpenError,
    /// The buffer for octets received.
    pub receive: F,
    /// The buffer for octets to send.
    pub send: F,
}

/// Why a call on a record was not taken.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CallError {
    /// No record has the slot.
    Nonexistent,
    /// An OPEN, a SYN request or a recovery: the host makes these itself
    /// (`Listen`, `Open`, `Recover`), so they are not calls on a record
    /// (`TcpSpec.commandEvent`).
    NotACall,
}

/// The answer to a command.
#[derive(Debug)]
pub enum Answer<H, F> {
    /// The record a passive OPEN made.
    Listening {
        /// What it listens on.
        listening: Listening,
        /// The record, or why there is none.
        result: Result<H, Refused<F>>,
    },
    /// The record an active OPEN made, and its pair.
    Opened(Result<(H, SocketPair), Refused<F>>),
    /// Result of a call: taken, or why not.
    Called {
        /// The record.
        slot: H,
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

/// A notice for the application, with the record it is about.
pub struct Event<H, F> {
    /// The record.
    pub slot: H,
    /// The notice.
    pub notice: ToUser<F>,
}

/// What goes to IP: a connection's request with its pair. The reset for a
/// closed port is a send like any other.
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
        /// send buffer, in two pieces when it wraps (`ip_octets`), or the
        /// request's own range.
        text: (&'a [u8], &'a [u8]),
    },
    /// As `IpOutput::Advise`.
    Advise(Advice),
}

/// The text of a request the host made itself: its own range.
fn request_text<B: AsRef<[u8]>>(request: &Request<B>) -> (&[u8], &[u8]) {
    match request {
        Request::Segment { segment, .. } => (segment.payload.bytes(), &[]),
        Request::NegativeAdvice => (&[], &[]),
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

/// The record an arriving segment reaches (`Tcp::route`).
#[derive(Clone, Copy)]
enum Reaches<H> {
    /// The TCB of its pair.
    Tcb(H),
    /// A record in LISTEN that awaits it.
    Listen(H),
    /// None: it is processed in CLOSED.
    Closed,
}

/// How a hand-off to IP ends: the item moved out to the caller (`next`),
/// or dropped where it lies (`discard`).
#[derive(Clone, Copy)]
enum Hand {
    Move,
    Drop,
}

/// Why the host discarded a segment or a report.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DropReason {
    /// The destination is not one of this host's addresses.
    NotLocal,
    /// RFC 9293 section 3.10.7: an invalid envelope (a broadcast or
    /// multicast destination, an invalid source).
    Invalid,
    /// The connection had no room for the segment, or the pool no slot for
    /// a new connection; to TCP it is a segment lost on the way.
    Full,
    /// A reset for a closed port could not be queued: one waits.
    ReportWaiting,
    /// No connection matches an ICMP report or path MTU.
    NoConnection,
    /// A segment to a record in LISTEN that LISTEN ignores (RST, or
    /// neither SYN nor ACK).
    Ignored,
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
            Self::Refused => 6,
        }
    }
}

/// The host's settings: the RFCs leave each open.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Config {
    /// Where an active OPEN to port 0 picks from, inside 1024..65535
    /// (RFC 6056 3.2).
    pub ephemeral_low: u16,
    /// Last ephemeral port, inclusive.
    pub ephemeral_high: u16,
    /// RFC 9293 section 3.10.7.1: answer a segment to a closed port with a
    /// reset.
    pub reset_closed: bool,
    /// The TTL of a reset for a closed port.
    pub ttl: u8,
    /// RFC 9293 section 3.4.3: the host starts after losing its memory of
    /// sequence numbers, so it keeps quiet for one MSL from time 0
    /// (`TcpSpec.HostRun.initial`: `quietUntil = some (seconds 120)`).
    pub recovery: bool,
}

/// The memory a host is built on, all of it the caller's: the pool of
/// records and the buckets of the index (a power of two of them; twice
/// the pool's slots keeps chains short).
pub struct Memory<R, X> {
    /// The records.
    pub rows: R,
    /// The index's buckets.
    pub buckets: X,
}

/// The TCP host: its records in the caller's pool `R` of rows holding
/// connections `C`, named by handles `H`, found through the caller's
/// buckets `X`; `P` is IP's view of the host.
pub struct Tcp<P, R, X, H, C: Connection<B, F>, B: AsRef<[u8]> + AsMut<[u8]> + Clone, F> {
    ip: P,
    config: Config,
    settings: C::Settings,
    rows: R,
    index: Index<H, X>,
    timers: Wheel<H>,
    /// Records with requests for IP, each once, in turn.
    sending: Fifo<H>,
    /// Records with notices for the application, each once, in turn.
    telling: Fifo<H>,
    /// Every record.
    all: All<H>,
    isn_key: [u8; 32],
    port_key: [u8; 32],
    /// RFC 6056 section 3.3.3: `next_ephemeral`.
    next_ephemeral: u32,
    answer: Option<Answer<H, F>>,
    /// A call taken from a source that cannot show its items in place,
    /// which its record could not take yet. No command is taken until it
    /// is.
    parked: Option<(H, Call<B, F>)>,
    /// The reset for a closed port, waiting for IP.
    report: Option<IpOutput<B>>,
    /// The reset goes before a connection's request.
    report_turn: bool,
    /// An application's advice waiting for IP.
    pending: Option<Advice>,
    /// The connection the last segment reached (`route`), checked before
    /// use.
    located: Option<H>,
    /// RFC 9293 section 3.4.3: no segment is taken and no connection
    /// opened before this time (`TcpSpec.Host.quietUntil`).
    quiet_until: Option<u64>,
    /// The host's clock: the latest time a step was given, never moved
    /// back (`TcpSpec.Host.now`).
    now: u64,
    drops: [u64; 7],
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

/// A segment from IP as its connection hears it: the decoded segment with
/// IP's facts, and the local address it was addressed to and the IP
/// options (`rfc/tcp`'s `RecvMore`; RFC 9293 section 3.9.2, MUST-50).
fn segment_of<B: AsRef<[u8]>>(incoming: Incoming<B>) -> FromIp<B> {
    FromIp::Segment {
        more: RecvMore {
            local_address: incoming.destination,
            ip_options: incoming.arrival.ip_options,
        },
        arrival: incoming.arrival.arrival,
    }
}

/// RFC 1191 section 6.1: a new MTU for a path, as the transport limit the
/// connection hears: the largest TCP size after the fixed IP header (RFC
/// 7323 section 5.7), 20 octets for IPv4 and 40 for IPv6.
const fn path_mtu<B>(local: &Address, mtu: u32) -> FromIp<B> {
    let header = match local {
        Address::V4(_) => 20,
        Address::V6(_) => 40,
    };
    let limit = if mtu > header { mtu - header } else { 0 };
    FromIp::PathMtuReduced(limit)
}

/// Whether an application may make `call` on a record: OPEN, a SYN
/// request and a recovery are the host's own (`TcpSpec.commandEvent`).
const fn record_call<B, F>(call: &Call<B, F>) -> bool {
    match call {
        Call::OpenActive { .. } | Call::OpenPassive { .. } => false,
        _ => true,
    }
}

/// RFC 9293 section 3.10.7.4: what a connection with `key`, made by a
/// passive OPEN on `origin`, listens on again once it is back in LISTEN.
const fn relisten_on(key: &Key, origin: &Option<Listening>, state: State) -> Option<Listening> {
    let connection = match key {
        Key::Pair(_) => true,
        Key::Listen(_) => false,
    };
    if connection & matches!(state, State::Listen) {
        *origin
    } else {
        None
    }
}

/// Whether a record's place in the timer table, `timer`, can stay for the
/// deadline `wake`: it is not later than the deadline. A place that comes
/// before the deadline is checked then (`Tcp::service`).
const fn keeps<H>(timer: &Option<rows::Timer<H>>, wake: Option<u64>) -> bool {
    match timer {
        Some(t) => match wake {
            Some(at) => t.at <= at,
            None => true,
        },
        None => wake.is_none(),
    }
}

/// A deadline read where it lies.
const fn copied(deadline: &Option<u64>) -> Option<u64> {
    match deadline {
        Some(at) => Some(*at),
        None => None,
    }
}

/// Whether a deadline has come at `now`.
const fn due_at(deadline: Option<u64>, now: Time) -> bool {
    match deadline {
        Some(at) => at <= now.0,
        None => false,
    }
}

/// The deadline in milliseconds a wake asks for.
const fn deadline(wake: Option<Time>) -> Option<u64> {
    match wake {
        Some(t) => Some(t.0),
        None => None,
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
    R: Pool<Row<C, H>, Handle = H>,
    X,
    H: Copy,
    C: Connection<B, F>,
    B: AsRef<[u8]> + AsMut<[u8]> + Clone,
    F,
> Tcp<P, R, X, H, C, B, F>
where
    X: AsRef<[Bucket<H>]> + AsMut<[Bucket<H>]>,
{
    /// A host with no records, on the caller's memory, its secret keys
    /// drawn from `entropy` (RFC 6528 section 3, RFC 6056 section 3.3.3),
    /// or `None` when the settings are not valid: the ephemeral range must
    /// lie in 1024..65535 and be ordered, the connection settings must be
    /// ones every connection takes whatever its path, the buckets must be a
    /// power of two of them, and `entropy` must have the keys' octets left.
    /// Nothing is drawn from `entropy` unless all of it can be.
    pub fn new(
        config: Config,
        ip: P,
        settings: C::Settings,
        memory: Memory<R, X>,
        entropy: &mut Stream,
    ) -> Option<Self> {
        if config.ephemeral_low < 1024 {
            return None;
        }
        if config.ephemeral_low > config.ephemeral_high {
            return None;
        }
        if !C::admits(&settings) {
            return None;
        }
        if !memory.buckets.as_ref().len().is_power_of_two() {
            return None;
        }
        if !entropy.can_draw(KEY_OCTETS) {
            return None;
        }
        let mut isn_key = [0u8; 32];
        entropy.fill(&mut isn_key);
        let mut port_key = [0u8; 32];
        entropy.fill(&mut port_key);
        let k0 = entropy.random_u64();
        let k1 = entropy.random_u64();
        let Some(index) = Index::new(memory.buckets, k0, k1) else {
            return None;
        };
        let next_ephemeral = entropy.random_u32();
        Some(Self {
            ip,
            config,
            settings,
            rows: memory.rows,
            index,
            timers: Wheel::new(),
            sending: Fifo::new(Line::Sending),
            telling: Fifo::new(Line::Telling),
            all: All::new(),
            isn_key,
            port_key,
            next_ephemeral,
            answer: None,
            parked: None,
            report: None,
            report_turn: false,
            pending: None,
            located: None,
            quiet_until: if config.recovery { Some(QUIET) } else { None },
            now: 0,
            drops: [0; 7],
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
    /// MTUs change. Connections made after it are configured from it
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

    /// How many records the host holds, in LISTEN, live, or closed with
    /// something not yet taken.
    pub const fn records(&self) -> usize {
        self.all.count()
    }

    /// The state of the record `slot`.
    pub fn state(&self, slot: &H) -> Option<State> {
        match self.rows.get(slot) {
            Some(row) => Some(row.engine.state()),
            None => None,
        }
    }

    /// The socket pair of the connection `slot`; `None` for a record in
    /// LISTEN or one that is gone.
    pub fn pair(&self, slot: &H) -> Option<SocketPair> {
        match self.rows.get(slot) {
            Some(row) => match row.key {
                Key::Pair(pair) => Some(pair),
                Key::Listen(_) => None,
            },
            None => None,
        }
    }

    /// RFC 9293 section 3.9.1.3: the received octets of the record `slot`
    /// ready for the application, where they lie
    /// (`TcpConnection::readable`); empty for a slot with no record. The
    /// application says how many it took with a RECEIVE call
    /// (`Call::Receive`) on the slot.
    pub fn readable(&self, slot: &H) -> (&[u8], &[u8]) {
        match self.rows.get(slot) {
            Some(row) => row.engine.readable(),
            None => (&[], &[]),
        }
    }

    /// The live connection on `pair`.
    pub fn find(&self, pair: &SocketPair) -> Option<H> {
        self.index.find_pair(&self.rows, pair)
    }

    /// What IP gets with a request leaving the connection `id`
    /// (`TcpSpec.Handed`): its current DSCP, and its receiver's
    /// permission (RFC 1191 section 3.1, RFC 8200 section 5;
    /// `TcpSpec.Tcb.receiverLimit`).
    fn leaving(&self, id: &H) -> (u8, u32) {
        match self.rows.get(id) {
            Some(row) => (
                row.engine.diffserv(),
                receiver_limit(row.engine.ipv6(), row.engine.peer_mss()),
            ),
            None => (0, RECEIVER_DEFAULT_V4),
        }
    }

    /// The ephemeral range (RFC 6056 section 3.2).
    const fn ephemeral_ports(&self) -> PortRange {
        PortRange {
            low: self.config.ephemeral_low,
            high: self.config.ephemeral_high,
        }
    }

    /// The path facts for a pair.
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

    // ---- Records.

    /// Puts a new record in the pool, the index and the list of all
    /// records, or gives the engine back when the pool has no slot.
    fn insert(&mut self, engine: C, key: Key, origin: Option<Listening>) -> Result<H, C> {
        let id = match self.rows.take(Row::new(engine, key, origin)) {
            Ok(id) => id,
            Err(row) => return Err(row.engine),
        };
        self.index.link(&mut self.rows, id);
        self.all.link(&mut self.rows, id);
        Ok(id)
    }

    /// Reads the record `id` after its connection moved: queues it for IP
    /// and for the application, keeps its deadline, returns it to LISTEN
    /// when a reset sent a passively opened connection back there (RFC 9293
    /// section 3.10.7.4), retires it once it is closed, and gives its slot
    /// back once it is retired and holds nothing (`TcpSpec.Host.collect`).
    fn after(&mut self, id: H) {
        let (state, sends, tells, wake, retired, relisten, queued, timed) =
            match self.rows.get_mut(&id) {
                Some(row) => {
                    let state = row.engine.state();
                    let relisten = relisten_on(&row.key, &row.origin, state);
                    let wake = deadline(row.engine.wake());
                    // The deadline the table holds is already this one: the
                    // usual case, after a step that moved no timer.
                    let timed = keeps(&row.timer, wake);
                    row.deadline = wake;
                    (
                        state,
                        Holds::<Down<Request<B>>>::holds(&row.engine),
                        Holds::<Up<ToUser<F>>>::holds(&row.engine),
                        wake,
                        row.retired,
                        relisten,
                        (row.sending, row.telling),
                        timed,
                    )
                }
                None => return,
            };
        if sends & !queued.0 {
            self.sending.push(&mut self.rows, id);
        }
        if tells & !queued.1 {
            self.telling.push(&mut self.rows, id);
        }
        if retired {
            if !sends & !tells {
                self.collect(id);
            }
            return;
        }
        if matches!(state, State::Closed) {
            self.retire(id);
            if !sends & !tells {
                self.collect(id);
            }
            return;
        }
        if let Some(origin) = relisten {
            self.relisten(id, origin);
        }
        if !timed {
            self.timers.arm(&mut self.rows, id, wake);
        }
    }

    /// The connection `id` is closed: no segment reaches it any more
    /// (RFC 9293 section 3.10.7.1: "If the state is CLOSED (i.e., TCB does
    /// not exist)"), and it keeps no deadline.
    fn retire(&mut self, id: H) {
        self.index.unlink(&mut self.rows, id);
        self.timers.disarm(&mut self.rows, id);
        if let Some(row) = self.rows.get_mut(&id) {
            row.retired = true;
        }
    }

    /// RFC 9293 section 3.10.7.4: the passively opened connection `id` is
    /// back in LISTEN on `origin`.
    fn relisten(&mut self, id: H, origin: Listening) {
        self.index.unlink(&mut self.rows, id);
        if let Some(row) = self.rows.get_mut(&id) {
            row.key = Key::Listen(origin);
        }
        self.index.link(&mut self.rows, id);
    }

    /// Gives the slot of the retired record `id` back to the pool.
    // Kept out of line: the removed row holds the whole engine, and a
    // caller that inlined it would carry that frame on every call.
    #[inline(never)]
    fn collect(&mut self, id: H) {
        self.index.unlink(&mut self.rows, id);
        self.timers.disarm(&mut self.rows, id);
        self.all.unlink(&mut self.rows, id);
        let _ = self.rows.give(id);
    }

    // ---- Stepping one connection.

    /// Whether the deadline of `id` has come at `now`.
    fn due(&self, id: &H, now: Time) -> bool {
        match self.rows.get(id) {
            Some(row) => due_at(row.deadline, now),
            None => false,
        }
    }

    /// Steps the connection `id` with no input: its timers and its own
    /// work, as far as one step of it goes.
    fn tick(&mut self, id: H, now: Time) {
        let mut none = One(None);
        if let Some(row) = self.rows.get_mut(&id) {
            let _ = SM::<Up<FromIp<B>>>::step(&mut row.engine, now, &mut none);
        }
        self.after(id);
    }

    /// Steps the connection `id` with no input until its deadline has not
    /// come, so an input routed to it next finds its timers serviced up to
    /// `now` (`TcpSpec.Clock`'s `rest` or `stall`).
    fn serve(&mut self, id: H, now: Time) {
        while self.due(&id, now) {
            self.timers.disarm(&mut self.rows, id);
            self.tick(id, now);
        }
    }

    /// Steps the connection `id` from below with `input`, its timers
    /// serviced first; answers whether the input was taken.
    #[inline(always)]
    fn below(&mut self, id: H, now: Time, input: FromIp<B>) -> bool {
        let mut one = One(Some(Up(input)));
        // Usually no deadline has come: one lookup checks and steps.
        let waiting = match self.rows.get_mut(&id) {
            Some(row) => {
                let waiting = due_at(row.deadline, now);
                if !waiting {
                    let _ = SM::<Up<FromIp<B>>>::step(&mut row.engine, now, &mut one);
                }
                waiting
            }
            None => false,
        };
        if waiting {
            self.serve(id, now);
            if let Some(row) = self.rows.get_mut(&id) {
                let _ = SM::<Up<FromIp<B>>>::step(&mut row.engine, now, &mut one);
            }
        }
        self.after(id);
        one.0.is_none()
    }

    /// Steps the record `id` from above with `call`, its timers serviced
    /// first; gives the call back when the record did not take it.
    fn above(&mut self, id: H, now: Time, call: Call<B, F>) -> Option<Call<B, F>> {
        let mut one = One(Some(Down(call)));
        let waiting = match self.rows.get_mut(&id) {
            Some(row) => {
                let waiting = due_at(row.deadline, now);
                if !waiting {
                    let _ = SM::<Down<Call<B, F>>>::step(&mut row.engine, now, &mut one);
                }
                waiting
            }
            None => false,
        };
        if waiting {
            self.serve(id, now);
            if let Some(row) = self.rows.get_mut(&id) {
                let _ = SM::<Down<Call<B, F>>>::step(&mut row.engine, now, &mut one);
            }
        }
        self.after(id);
        match one.0 {
            Some(Down(back)) => Some(back),
            None => None,
        }
    }

    /// Puts the record `id`, whose place in the timer table came before its
    /// deadline, at its deadline.
    fn replace(&mut self, id: H) {
        let at = self.deadline_of(&id);
        self.timers.arm(&mut self.rows, id, at);
    }

    /// The deadline of the record `id`, as last read.
    fn deadline_of(&self, id: &H) -> Option<u64> {
        match self.rows.get(id) {
            Some(row) => copied(&row.deadline),
            None => None,
        }
    }

    /// RFC 9293 section 3.10.8: every connection whose deadline has come,
    /// taken from the timer table, services its timers and its own work.
    /// One connection cannot postpone another's.
    fn service(&mut self, now: Time) -> bool {
        let mut did = false;
        loop {
            match self.timers.due(&mut self.rows, now.0) {
                Some(id) => {
                    if self.due(&id, now) {
                        self.tick(id, now);
                        did = true;
                    } else {
                        // The deadline moved later after the place was
                        // set: the place moves to it.
                        self.replace(id);
                    }
                }
                None => return did,
            }
        }
    }

    // ---- To IP.

    /// One hand-off of the request for IP of the connection `id`: whether
    /// it held one. A request moved out (`how` is `Move`) is built into
    /// `out`; one dropped is dropped where it lies. The record goes to the
    /// back of the list again when it holds more.
    fn hand_request(&mut self, id: H, how: Hand, out: &mut Option<IpOutput<B>>) -> bool {
        let pair = match self.rows.get(&id) {
            Some(row) => match row.key {
                Key::Pair(pair) => pair,
                Key::Listen(_) => return false,
            },
            None => return false,
        };
        let (diffserv, receiver_limit) = self.leaving(&id);
        let handed = match self.rows.get_mut(&id) {
            Some(row) => match how {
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
            },
            None => false,
        };
        if handed {
            self.after(id);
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
    /// or dropped where it lies as `how` says. The reset for a closed port
    /// and the connections' requests take turns; the connections take
    /// turns one request at a time (the scheduling point), and each
    /// connection's requests stay in its order.
    fn hand(&mut self, how: Hand, out: &mut Option<IpOutput<B>>) {
        if let Some(a) = self.pending.take() {
            if let Hand::Move = how {
                *out = Some(IpOutput::Advise(a));
            }
            return;
        }
        let report_first = self.report_turn | self.sending.is_empty();
        if report_first & self.report.is_some() {
            return self.hand_report(how, out);
        }
        self.hand_rows(how, out);
    }

    /// The records queued for IP in turn: the first that holds a request
    /// hands one off, else the reset for a closed port, if one waits. A
    /// record that holds none leaves the list.
    fn hand_rows(&mut self, how: Hand, out: &mut Option<IpOutput<B>>) {
        while let Some(id) = self.sending.pop(&mut self.rows) {
            if self.hand_request(id, how, out) {
                self.report_turn = true;
                return;
            }
            // It held nothing: it may now be collectable.
            self.after(id);
        }
        if self.report.is_some() {
            self.hand_report(how, out);
        }
    }

    /// What goes to IP next, read where it lies: the item a pull of
    /// `Source<IpOutput>` gives now, or `None` when it gives none. A caller
    /// that only reads the item reads it here and then calls `discard`;
    /// the two together leave the host as that pull does.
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

    /// As `hand_rows`, read in place.
    fn front_rows(&self) -> Option<Front<'_, B>> {
        let mut at = self.sending.head();
        while let Some(id) = at {
            match self.rows.get(&id) {
                Some(row) => {
                    if let (Key::Pair(pair), Some(request)) = (row.key, row.engine.ip_front()) {
                        let (diffserv, receiver_limit) = self.leaving(&id);
                        return Some(Front::Send {
                            pair,
                            request,
                            diffserv,
                            receiver_limit,
                            text: row.engine.ip_octets(),
                        });
                    }
                    at = row.next_sending;
                }
                None => break,
            }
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

    // ---- To the application.

    /// The next notice of the records in turn, one notice each.
    fn tell(&mut self) -> Option<Event<H, F>> {
        loop {
            let Some(id) = self.telling.pop(&mut self.rows) else {
                return None;
            };
            let notice = match self.rows.get_mut(&id) {
                Some(row) => match Source::<Up<ToUser<F>>>::next(&mut row.engine) {
                    Some(Up(notice)) => Some(notice),
                    None => None,
                },
                None => None,
            };
            self.after(id);
            if let Some(notice) = notice {
                return Some(Event { slot: id, notice });
            }
        }
    }

    // ---- From IP.

    /// RFC 9293 section 3.10.7.1: the reset for a segment that reached no
    /// connection and no record in LISTEN, processed in CLOSED.
    fn closed(&mut self, incoming: Incoming<B>) {
        if !self.config.reset_closed {
            return;
        }
        let pair = pair_of(&incoming);
        let Some(segment) = reset_reply(&incoming.arrival.arrival.segment) else {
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
                    source_route: incoming.arrival.arrival.return_route,
                    rcv_buff: 0,
                    rcv_user: 0,
                    local_address: pair.local.address,
                },
            },
            diffserv: 0,
            receiver_limit: receiver_default(path.ipv6),
        });
    }

    /// RFC 9293 section 3.10.7.2: a segment to the record `id` in LISTEN.
    /// A reset is ignored; an acknowledgment is answered with
    /// `<SEQ=SEG.ACK><CTL=RST>`, the reset CLOSED gives it; a SYN makes the
    /// record the connection on the segment's pair, its unspecified fields
    /// filled in from the segment and its path's facts from the pair's
    /// path, and the record processes it; anything else is dropped.
    fn listening(&mut self, now: Time, id: H, incoming: Incoming<B>) {
        let bits = incoming.arrival.arrival.segment.flags;
        if bits & flags::RST != 0 {
            return self.drop(DropReason::Ignored);
        }
        if bits & flags::ACK != 0 {
            return self.closed(incoming);
        }
        if bits & flags::SYN == 0 {
            return self.drop(DropReason::Ignored);
        }
        let pair = pair_of(&incoming);
        let path = self.path(&pair);
        let offset = self.iss_offset(&pair);
        let taken = match self.rows.get_mut(&id) {
            Some(row) => row.engine.take_path(&self.settings, &path, offset),
            None => false,
        };
        if !taken {
            return self.drop(DropReason::Refused);
        }
        self.index.unlink(&mut self.rows, id);
        if let Some(row) = self.rows.get_mut(&id) {
            if let Key::Listen(l) = row.key {
                row.origin = Some(l);
            }
            row.key = Key::Pair(pair);
        }
        self.index.link(&mut self.rows, id);
        if !self.below(id, now, segment_of(incoming)) {
            self.drop(DropReason::Full);
        }
    }

    /// The record in LISTEN that takes a segment to `pair`: the most
    /// specific listening endpoint that matches it (RFC 9293 section
    /// 3.9.1.1: a passive OPEN may leave the local address and the remote
    /// socket unspecified).
    fn listener_for(&self, pair: &SocketPair) -> Option<H> {
        let tries = [
            Listening {
                address: Some(pair.local.address),
                port: pair.local.port,
                remote: Some(pair.remote),
            },
            Listening {
                address: Some(pair.local.address),
                port: pair.local.port,
                remote: None,
            },
            Listening {
                address: None,
                port: pair.local.port,
                remote: Some(pair.remote),
            },
            Listening {
                address: None,
                port: pair.local.port,
                remote: None,
            },
        ];
        let mut at = 0;
        while at < 4 {
            if let Some(id) = self.index.find_listening(&self.rows, &tries[at]) {
                return Some(id);
            }
            at += 1;
        }
        None
    }

    /// RFC 9293 sections 3.9.1.1 and 3.10.7 (`TcpSpec.Host.receive`): the
    /// connection with the segment's pair, else a record in LISTEN, else
    /// CLOSED.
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
            incoming.arrival.arrival.broadcast_destination = true;
        }
        if !valid_envelope(&incoming.arrival.arrival) {
            return self.drop(DropReason::Invalid);
        }
        match self.route(&pair_of(&incoming)) {
            Reaches::Tcb(id) => {
                self.located = Some(id);
                if !self.below(id, now, segment_of(incoming)) {
                    self.drop(DropReason::Full);
                }
            }
            Reaches::Listen(id) => self.listening(now, id, incoming),
            Reaches::Closed => self.closed(incoming),
        }
    }

    /// Whether `id` is the connection in the index on `pair`: the record
    /// `route` found last is checked so, and a segment on the same pair
    /// skips the keyed hash. Pairs are unique in the index, so this is
    /// the record `find_pair` would find.
    fn indexed_on(&self, id: &H, pair: &SocketPair) -> bool {
        match self.rows.get(id) {
            Some(row) => {
                row.indexed
                    & match row.key {
                        Key::Pair(p) => p.same(pair),
                        Key::Listen(_) => false,
                    }
            }
            None => false,
        }
    }

    /// RFC 9293 sections 3.3.1, 3.9.1.1 and 3.10.7 (`rfc/tcp`'s
    /// `Lookup.Dispatch`): the record a segment for `pair` reaches: the TCB
    /// of its pair, else a record in LISTEN that awaits it, else none, and
    /// it is processed in CLOSED.
    #[inline(always)]
    fn route(&self, pair: &SocketPair) -> Reaches<H> {
        if let Some(id) = self.located {
            if self.indexed_on(&id, pair) {
                return Reaches::Tcb(id);
            }
        }
        if let Some(id) = self.index.find_pair(&self.rows, pair) {
            return Reaches::Tcb(id);
        }
        match self.listener_for(pair) {
            Some(id) => Reaches::Listen(id),
            None => Reaches::Closed,
        }
    }

    /// Whether the connection `id` is on the path cache entry IP named: for
    /// IPv4, with the entry's DSCP as its current diffserv.
    fn on_entry(&self, id: &H, dscp: Option<u8>) -> bool {
        match self.rows.get(id) {
            Some(row) => match dscp {
                Some(d) => row.engine.diffserv() == d,
                None => true,
            },
            None => false,
        }
    }

    /// RFC 1191 section 6.2 and RFC 8201 section 5.2: every connection on
    /// the path hears its new MTU, found through the index of paths.
    fn path_mtu(
        &mut self,
        now: Time,
        local: &Address,
        remote: &Address,
        dscp: Option<u8>,
        mtu: u32,
    ) {
        let mut heard = false;
        let head = self.index.path_head(local, remote);
        let mut at = Index::<H, X>::on_path_from(&self.rows, local, remote, head);
        while let Some(id) = at {
            // Read before the step: the step may take `id` off the path.
            let next = Index::<H, X>::path_after(&self.rows, &id);
            if self.on_entry(&id, dscp) {
                heard = true;
                if !self.below(id, now, path_mtu(local, mtu)) {
                    self.drop(DropReason::Full);
                }
            }
            at = Index::<H, X>::on_path_from(&self.rows, local, remote, next);
        }
        if !heard {
            self.drop(DropReason::NoConnection);
        }
    }

    #[inline(always)]
    fn ip_input(&mut self, now: Time, input: IpInput<B>) {
        match input {
            IpInput::Segment(incoming) => self.receive(now, incoming),
            IpInput::Icmp(report) => {
                let found =
                    match quoted_pair(report.original_header.as_ref(), report.quoted.as_ref()) {
                        Some(pair) => self.index.find_pair(&self.rows, &pair),
                        None => None,
                    };
                match found {
                    Some(id) => {
                        if !self.below(id, now, FromIp::Icmp(report.message)) {
                            self.drop(DropReason::Full);
                        }
                    }
                    None => self.drop(DropReason::NoConnection),
                }
            }
            IpInput::PathMtu {
                source,
                destination,
                dscp,
                mtu,
            } => self.path_mtu(now, &source, &destination, dscp, mtu),
        }
    }

    /// Whether `now` is inside the host's quiet time.
    const fn quiet(&self, now: Time) -> bool {
        match self.quiet_until {
            Some(until) => now.0 < until,
            None => false,
        }
    }

    /// `TcpSpec.HostStep.recover`: forget every record and waiting IP
    /// request, and keep quiet for one MSL from `now`.
    fn recover(&mut self, now: Time) {
        while let Some(id) = self.all.head() {
            self.all.unlink(&mut self.rows, id);
            let _ = self.rows.give(id);
        }
        self.index.clear();
        self.timers.clear();
        self.sending.clear();
        self.telling.clear();
        self.report = None;
        self.pending = None;
        self.parked = None;
        self.located = None;
        self.quiet_until = Some(now.0.saturating_add(QUIET));
    }

    // ---- From applications.

    /// RFC 9293 section 3.9.1.1, passive OPEN: a new record in LISTEN on
    /// the opener's buffers.
    fn listen(
        &mut self,
        now: Time,
        listening: Listening,
        receive: F,
        send: F,
    ) -> Result<H, Refused<F>> {
        let error = if listening.port == 0 {
            Some(OpenError::NoPort)
        } else {
            match listening.address {
                Some(a) => {
                    if self.ip.is_local(&a) {
                        None
                    } else {
                        Some(OpenError::AddressNotLocal)
                    }
                }
                None => None,
            }
        };
        if let Some(error) = error {
            return Err(Refused {
                error,
                receive,
                send,
            });
        }
        let Some(engine) = C::make(&mut self.settings, None, 0) else {
            return Err(Refused {
                error: OpenError::Refused,
                receive,
                send,
            });
        };
        let Ok(id) = self.insert(engine, Key::Listen(listening), Some(listening)) else {
            return Err(Refused {
                error: OpenError::NoRoom,
                receive,
                send,
            });
        };
        // A new record has room for its first call.
        let _ = self.above(
            id,
            now,
            Call::OpenPassive {
                local_address: listening.address,
                receive,
                send,
            },
        );
        Ok(id)
    }

    /// Whether a record in LISTEN would take a segment from `remote` to
    /// the local socket `local`.
    fn listened(&self, local: &Socket, remote: &Socket) -> bool {
        self.listener_for(&SocketPair {
            local: *local,
            remote: *remote,
        })
        .is_some()
    }

    /// The local socket an active OPEN gets: the named address or IP's
    /// source for the remote, and the named port or RFC 6056 Algorithm 3's.
    fn local_for(
        &mut self,
        address: Option<Address>,
        port: u16,
        remote: Socket,
    ) -> Result<Socket, OpenError> {
        if remote.address.is_group() | self.ip.directed_broadcast(&remote.address) {
            return Err(OpenError::BadRemote);
        }
        let local = match address {
            Some(a) => a,
            None => match self.ip.source(&remote.address, 0) {
                Some(a) => a,
                None => return Err(OpenError::NoSource),
            },
        };
        if local.is_v4() != remote.address.is_v4() {
            return Err(OpenError::NoSource);
        }
        if !self.ip.is_local(&local) {
            return Err(OpenError::AddressNotLocal);
        }
        let key = Outbound { local, remote };
        if port != 0 {
            if !self.suitable(&key, port) {
                return Err(OpenError::InUse);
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
            None => Err(OpenError::NoEphemeral),
        }
    }

    /// RFC 9293 section 3.9.1.1, active OPEN on the opener's buffers.
    fn open(
        &mut self,
        now: Time,
        address: Option<Address>,
        port: u16,
        remote: Socket,
        receive: F,
        send: F,
    ) -> Result<(H, SocketPair), Refused<F>> {
        let made = self.make_active(now, address, port, remote);
        let (engine, pair) = match made {
            Ok(made) => made,
            Err(error) => {
                return Err(Refused {
                    error,
                    receive,
                    send,
                });
            }
        };
        let Ok(id) = self.insert(engine, Key::Pair(pair), None) else {
            return Err(Refused {
                error: OpenError::NoRoom,
                receive,
                send,
            });
        };
        // A new record has room for its first call.
        let _ = self.above(
            id,
            now,
            Call::OpenActive {
                local_address: Some(pair.local.address),
                remote_broadcast: false,
                route: None,
                receive,
                send,
            },
        );
        Ok((id, pair))
    }

    /// The pair and the closed connection an active OPEN makes, or why it
    /// makes none.
    fn make_active(
        &mut self,
        now: Time,
        address: Option<Address>,
        port: u16,
        remote: Socket,
    ) -> Result<(C, SocketPair), OpenError> {
        if self.quiet(now) {
            return Err(OpenError::Resources);
        }
        let local = match self.local_for(address, port, remote) {
            Ok(local) => local,
            Err(e) => return Err(e),
        };
        let pair = SocketPair { local, remote };
        if !self.rows.room() {
            return Err(OpenError::NoRoom);
        }
        let path = self.path(&pair);
        let offset = self.iss_offset(&pair);
        match C::make(&mut self.settings, Some(&path), offset) {
            Some(engine) => Ok((engine, pair)),
            None => Err(OpenError::Refused),
        }
    }

    /// Whether the record `slot` holds a live connection or a record in
    /// LISTEN that cannot take `call` now: its engine has no room for it,
    /// or it is a write that waits for room in the send buffer alone.
    fn waits(&self, slot: &H, call: &Call<B, F>) -> bool {
        match self.rows.get(slot) {
            Some(row) => {
                if row.retired {
                    return false;
                }
                let write = match call {
                    Call::Send { data, .. } => row.engine.write_waits(data.len() as u64),
                    _ => false,
                };
                write | !Room::<Down<Call<B, F>>>::room(&row.engine)
            }
            None => false,
        }
    }

    /// Whether a command must wait before it is taken: a call its record
    /// cannot take now (`waits`).
    fn command_waits(&self, command: &Command<H, B, F>) -> bool {
        match command {
            Command::Call { slot, call } => record_call(call) & self.waits(slot, call),
            _ => false,
        }
    }

    /// A call on a record. OPEN, a SYN request and a recovery are not calls
    /// (`record_call`); a record that is gone or retired answers that it
    /// does not exist.
    fn call(&mut self, now: Time, slot: H, call: Call<B, F>) {
        if !record_call(&call) {
            return self.called(slot, Err(CallError::NotACall));
        }
        if !self.live(&slot) {
            return self.called(slot, Err(CallError::Nonexistent));
        }
        if self.waits(&slot, &call) {
            self.parked = Some((slot, call));
            return;
        }
        match self.above(slot, now, call) {
            None => self.called(slot, Ok(())),
            Some(back) => self.parked = Some((slot, back)),
        }
    }

    /// Whether `slot` names a record that is not retired.
    fn live(&self, slot: &H) -> bool {
        match self.rows.get(slot) {
            Some(row) => !row.retired,
            None => false,
        }
    }

    /// The parked call offered again; answered once its record takes it.
    fn retry(&mut self, now: Time) -> bool {
        let Some((slot, call)) = self.parked.take() else {
            return false;
        };
        self.call(now, slot, call);
        true
    }

    /// The answer to a call on `slot`.
    fn called(&mut self, slot: H, result: Result<(), CallError>) {
        self.answer = Some(Answer::Called { slot, result });
    }

    fn command(&mut self, now: Time, command: Command<H, B, F>) {
        match command {
            Command::Listen {
                listening,
                receive,
                send,
            } => {
                let result = self.listen(now, listening, receive, send);
                self.answer = Some(Answer::Listening { listening, result });
            }
            Command::Open {
                address,
                port,
                remote,
                receive,
                send,
            } => {
                let result = self.open(now, address, port, remote, receive, send);
                self.answer = Some(Answer::Opened(result));
            }
            Command::Call { slot, call } => self.call(now, slot, call),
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
            } => {
                let (receive, send) = self.ip.max_sizes(&local_address, &remote, tos);
                self.answer = Some(Answer::MaxSizes {
                    local_address,
                    remote,
                    tos,
                    receive,
                    send,
                });
            }
            Command::Recover => self.recover(now),
            Command::Advise(a) => {
                self.pending = Some(a);
                self.answer = Some(Answer::Advised(a));
            }
        }
    }

    /// When the host next has work with no new input: a moment at or
    /// before its earliest deadline.
    fn next_wake(&self) -> Option<Time> {
        match self.timers.earliest() {
            Some(at) => Some(Time(at)),
            None => None,
        }
    }
}

/// One item as a source.
struct One<T>(Option<T>);

impl<T> Source<T> for One<T> {
    fn next(&mut self) -> Option<T> {
        self.0.take()
    }
}

/// RFC 6056 section 2.2: a port is suitable for an active OPEN when the
/// pair it makes has no connection and no record in LISTEN would take a
/// segment on it.
impl<
    P: Ip,
    R: Pool<Row<C, H>, Handle = H>,
    X,
    H: Copy,
    C: Connection<B, F>,
    B: AsRef<[u8]> + AsMut<[u8]> + Clone,
    F,
> Suitable<Outbound> for Tcp<P, R, X, H, C, B, F>
where
    X: AsRef<[Bucket<H>]> + AsMut<[Bucket<H>]>,
{
    fn suitable(&self, key: &Outbound, port: u16) -> bool {
        let local = Socket {
            address: key.local,
            port,
        };
        let pair = SocketPair {
            local,
            remote: key.remote,
        };
        if self.index.find_pair(&self.rows, &pair).is_some() {
            return false;
        }
        !self.listened(&local, &key.remote)
    }
}

/// Segments and reports from IP. The host takes every input: what it
/// cannot keep it drops and counts, as a segment lost on the way. Timers
/// whose time has come are serviced first.
impl<
    P: Ip,
    R: Pool<Row<C, H>, Handle = H>,
    X,
    H: Copy,
    C: Connection<B, F>,
    B: AsRef<[u8]> + AsMut<[u8]> + Clone,
    F,
> SM<IpInput<B>> for Tcp<P, R, X, H, C, B, F>
where
    X: AsRef<[Bucket<H>]> + AsMut<[Bucket<H>]>,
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
        // An acknowledgment may have made room for the parked call.
        if self.parked.is_some() & self.answer.is_none() {
            did |= self.retry(now);
        }
        if did { Some(now) } else { self.next_wake() }
    }
}

/// Commands from applications, one at a time: a command is taken only
/// when no answer waits. A call its record cannot take now stays with its
/// source when the source shows it in place (`Source::front`), and is
/// parked here otherwise.
impl<
    P: Ip,
    R: Pool<Row<C, H>, Handle = H>,
    X,
    H: Copy,
    C: Connection<B, F>,
    B: AsRef<[u8]> + AsMut<[u8]> + Clone,
    F,
> SM<Command<H, B, F>> for Tcp<P, R, X, H, C, B, F>
where
    X: AsRef<[Bucket<H>]> + AsMut<[Bucket<H>]>,
{
    fn step<I: Source<Command<H, B, F>>>(&mut self, now: Time, inputs: &mut I) -> Option<Time> {
        let now = self.advance(now);
        let mut serviced = self.service(now);
        if self.parked.is_some() & self.answer.is_none() {
            serviced |= self.retry(now);
        }
        if self.answer.is_some() | self.pending.is_some() | self.parked.is_some() {
            return if serviced {
                Some(now)
            } else {
                self.next_wake()
            };
        }
        if let Some(command) = inputs.front() {
            if self.command_waits(command) {
                return if serviced {
                    Some(now)
                } else {
                    self.next_wake()
                };
            }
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
                    self.next_wake()
                }
            }
        }
    }
}

/// The answer to the last command.
impl<P, R, X, H: Copy, C: Connection<B, F>, B: AsRef<[u8]> + AsMut<[u8]> + Clone, F>
    Source<Answer<H, F>> for Tcp<P, R, X, H, C, B, F>
{
    fn next(&mut self) -> Option<Answer<H, F>> {
        self.answer.take()
    }
}

/// What goes to IP.
impl<
    P: Ip,
    R: Pool<Row<C, H>, Handle = H>,
    X,
    H: Copy,
    C: Connection<B, F>,
    B: AsRef<[u8]> + AsMut<[u8]> + Clone,
    F,
> Source<IpOutput<B>> for Tcp<P, R, X, H, C, B, F>
where
    X: AsRef<[Bucket<H>]> + AsMut<[Bucket<H>]>,
{
    fn next(&mut self) -> Option<IpOutput<B>> {
        let mut out = None;
        self.hand(Hand::Move, &mut out);
        out
    }
}

/// The notices for applications, each with its record, the records in
/// turn.
impl<
    P: Ip,
    R: Pool<Row<C, H>, Handle = H>,
    X,
    H: Copy,
    C: Connection<B, F>,
    B: AsRef<[u8]> + AsMut<[u8]> + Clone,
    F,
> Source<Event<H, F>> for Tcp<P, R, X, H, C, B, F>
where
    X: AsRef<[Bucket<H>]> + AsMut<[Bucket<H>]>,
{
    fn next(&mut self) -> Option<Event<H, F>> {
        self.tell()
    }
}

/// A moment at or before the earliest time a connection has work with no
/// new input.
impl<
    P: Ip,
    R: Pool<Row<C, H>, Handle = H>,
    X,
    H: Copy,
    C: Connection<B, F>,
    B: AsRef<[u8]> + AsMut<[u8]> + Clone,
    F,
> Wake for Tcp<P, R, X, H, C, B, F>
where
    X: AsRef<[Bucket<H>]> + AsMut<[Bucket<H>]>,
{
    fn wake(&self) -> Option<Time> {
        self.next_wake()
    }
}
