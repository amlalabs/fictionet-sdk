//! TCP's own facts on the shared records of its sides: the decoded
//! segment (`Segment`, the payload of the datagrams interface's records),
//! its options, the reports and errors of the many-streams interface
//! (`Report`, `CallError`), what an OPEN names (`Endpoint`), SEND's other
//! parameters (`SendParams`), STATUS's answer (`Status`), and the sockets.
//! The records themselves are the interfaces' (`fictionet_interface_datagrams`,
//! `fictionet_interface_streams`), named over a memory in the crate root.

use fictionet_core::Address;
use fictionet_core::{Piece, Source};
use fictionet_interface_streams as streams;

/// RFC 9293 section 3.3.2: the connection states (`TcpSpec.State`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum State {
    Closed,
    Listen,
    SynSent,
    SynReceived,
    Established,
    FinWaitOne,
    FinWaitTwo,
    CloseWait,
    Closing,
    LastAck,
    TimeWait,
}

/// RFC 2018 section 3: one SACK block, as the wire carries it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SackBlock {
    pub left: u32,
    pub right: u32,
}

/// The most SACK blocks forty option octets can carry.
pub const MAX_SACK: usize = 4;

/// RFC 7323 section 3.2: the timestamp pair.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Timestamps {
    pub value: u32,
    pub echo: u32,
}

/// A segment's options as the engine reads and writes them. The meaning is
/// the spec's option list in this order: MSS, Window Scale, Timestamps,
/// SACK-Permitted, then one SACK option with every block. The engine only
/// reads the first of each kind and all SACK blocks, so this is all of what
/// a decoded option list can mean to it; the layer below collects it.
#[derive(Copy, Debug)]
pub struct Options {
    pub mss: Option<u16>,
    pub window_scale: Option<u8>,
    pub timestamps: Option<Timestamps>,
    pub sack_permitted: bool,
    pub sack: [SackBlock; MAX_SACK],
    pub sack_len: u8,
}

impl Options {
    /// No options.
    pub const fn absent() -> Self {
        Self {
            mss: None,
            window_scale: None,
            timestamps: None,
            sack_permitted: false,
            sack: [SackBlock { left: 0, right: 0 }; MAX_SACK],
            sack_len: 0,
        }
    }
}

impl Default for Options {
    fn default() -> Self {
        Self::absent()
    }
}

/// The octets of a segment: none, one range of a buffer (an arrival's
/// text, or the packet a sent segment's text was written into), or, for a
/// segment the connection makes, positions of its send buffer. A sent
/// segment's text is copied into the send buffer when the application's
/// write enters it, and stays there until acknowledged; it is written into
/// the segment's own packet when IP pulls the segment, so what IP is given
/// owns its octets. One range keeps a segment small, so the engine moves it
/// with a few register stores rather than a call to `memmove`.
pub enum Payload<B> {
    /// No octets.
    Empty,
    /// One owned range.
    Range(Piece<B>),
    /// The octets at sequence positions `[start, start + len)` of the
    /// connection's send buffer.
    Sent { start: u64, len: u64 },
}

/// The octets the options `options` take in a TCP header's option area, as
/// the codec writes them (MSS 4, Window Scale 3, Timestamps 10,
/// SACK-Permitted 2, and 2 plus 8 per SACK block; RFC 9293 section 3.1, RFC
/// 7323 sections 2.2 and 3.2, RFC 2018 sections 2 and 3), padded to a
/// multiple of four.
#[must_use]
pub const fn options_octets(options: &Options) -> usize {
    let mut n = 0;
    if options.mss.is_some() {
        n += 4;
    }
    if options.window_scale.is_some() {
        n += 3;
    }
    if options.timestamps.is_some() {
        n += 10;
    }
    if options.sack_permitted {
        n += 2;
    }
    if options.sack_len > 0 {
        n += 2 + 8 * options.sack_len as usize;
    }
    n.div_ceil(4) * 4
}

/// The octets from `start` up to `end` of `bytes`, sharing the buffer
/// (`Octets::part` of a whole buffer).
pub fn piece_of<B: AsRef<[u8]>>(bytes: B, start: usize, end: usize) -> Piece<B> {
    let mut range = Piece::new(bytes);
    Source::<u8>::skip(&mut range, start);
    let length = if start < end { end - start } else { 0 };
    range.truncate(length);
    range
}

impl<B: AsRef<[u8]>> Payload<B> {
    /// No octets.
    pub const fn empty() -> Self {
        Self::Empty
    }

    /// One owned range.
    pub const fn one(range: Piece<B>) -> Self {
        Self::Range(range)
    }

    /// How many octets.
    pub const fn len(&self) -> usize {
        match self {
            Self::Empty => 0,
            Self::Range(range) => range.len(),
            Self::Sent { len, .. } => *len as usize,
        }
    }

    /// How many octets, in the width the engine's length sums use.
    pub const fn wide_len(&self) -> u128 {
        self.len() as u128
    }

    /// Whether there are none.
    pub const fn is_empty(&self) -> bool {
        self.len() == 0
    }

    /// The octets of an owned range. A payload of send-buffer positions
    /// shows none here; a segment IP is given owns its octets.
    pub fn bytes(&self) -> &[u8] {
        match self {
            Self::Range(range) => range.as_ref(),
            _ => &[],
        }
    }

    /// Puts the range inside its buffer, keeping the octets
    /// (`Piece::normalize_bounds`). The engine calls it on every payload
    /// it is given.
    pub fn normalize_bounds(&mut self) {
        if let Self::Range(range) = self {
            range.normalize_bounds();
        }
    }
}

/// Header control bits, as `fictionet_proto_tcp::tcp::flags` numbers them.
pub use fictionet_proto_tcp::tcp::flags;

/// RFC 9293 section 3.1: a segment as the connection reads it
/// (`rfc/tcp`'s `Segment`): every header field but the checksum, data
/// offset and reserved bits, which belong to the codec, the options as the
/// engine reads them, and the octets. The connection reads it from the
/// octets IP hands up (`wire::segment_of`), its text left in place; the
/// host carries a segment's MPTCP options from its option area.
#[derive(Clone)]
pub struct Segment<B> {
    pub source_port: u16,
    pub destination_port: u16,
    pub seq: u32,
    pub ack: u32,
    pub flags: u8,
    pub window: u16,
    pub urgent: u16,
    pub options: Options,
    pub payload: Payload<B>,
}

/// A segment TCP sends, the payload of its SEND (`IpSend`): the segment's
/// octets (after the SEND's IP options, `Leading`),
/// and the receive buffer's values when it was sent, `rfc/tcp`'s
/// `SendMore.rcvBuff` and `rcvUser`: RCV.BUFF and RCV.USER, which RFC 9293
/// section 3.8.6.2.2's receiver-side silly window syndrome avoidance reads
/// ("the total receive buffer space is RCV.BUFF. At any given moment,
/// RCV.USER octets of this total may be tied up with data that has been
/// received and acknowledged but that the user process has not yet
/// consumed"). The receive buffer is below `2^32` octets
/// (`TcpConnection::new`).
pub struct Outgoing<B> {
    pub segment: B,
    pub rcv_buff: u32,
    pub rcv_user: u32,
}

/// The most hops in a source route: forty option octets, three for the
/// option's kind, length and pointer, four per address.
pub const MAX_ROUTE: usize = 9;

/// RFC 791 section 3.1: the two source route options, "Loose Source and
/// Record Route" (type 131) and "Strict Source and Record Route" (type
/// 137).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RouteKind {
    Loose,
    Strict,
}

/// RFC 9293 section 3.9.2.1: an IP source route as IP interpreted it (a
/// return route) or as the application gave it (MUST-51): its kind, and
/// the addresses in the order the option lists them.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Route {
    pub kind: RouteKind,
    pub hops: [u32; MAX_ROUTE],
    pub len: u8,
}

/// RFC 9293 section 3.9.2.1 (MUST-51, MUST-53): how many octets the IP
/// option that sends a segment along `route` takes (`put_route`): three
/// and four for each address; none without a route.
#[must_use]
pub const fn route_len(route: &Option<Route>) -> usize {
    match route {
        Some(r) => {
            let len = if (r.len as usize) > MAX_ROUTE {
                MAX_ROUTE
            } else {
                r.len as usize
            };
            3 + 4 * len
        }
        None => 0,
    }
}

/// RFC 9293 section 3.9.2.1 (MUST-51, MUST-53): writes the IP option that
/// sends a segment along `route` into the first `route_len` octets of
/// `out`, as RFC 791 section 3.1 lays it out: the type (131 loose, 137
/// strict), the length (three octets and four for each address), the
/// pointer to the first address (4), then the addresses. `out` holds at
/// least `route_len(route)` octets.
pub fn put_route(route: &Option<Route>, out: &mut [u8]) {
    let Some(r) = route else {
        return;
    };
    let len = (route_len(route) - 3) / 4;
    out[0] = match r.kind {
        RouteKind::Loose => 131,
        RouteKind::Strict => 137,
    };
    out[1] = (3 + 4 * len) as u8;
    out[2] = 4;
    let mut i = 0;
    while i < len {
        let hop = r.hops[i].to_be_bytes();
        out[3 + 4 * i] = hop[0];
        out[4 + 4 * i] = hop[1];
        out[5 + 4 * i] = hop[2];
        out[6 + 4 * i] = hop[3];
        i += 1;
    }
}

/// RFC 9293 section 3.9.2.2: an ICMP or ICMPv6 error IP passed up for this
/// connection, as `rfc/tcp`'s `IcmpError` reads it: its version, Type and
/// Code (`IcmpError.ipv6`, `IcmpError.type`, `IcmpError.code`, the first two
/// octets of the message). The rest of the message and its quote stay with
/// IP, which demultiplexed it to this connection.
#[derive(Copy, Debug, PartialEq, Eq)]
pub struct IcmpError {
    pub ipv6: bool,
    pub kind: u8,
    pub code: u8,
}

/// RFC 9293 section 3.8.3 (a), `rfc/tcp`'s `Threshold`: "R1 and R2 might be
/// measured in time units or as a count of retransmissions". `Count(n)` is
/// reached at the n-th transmission of the segment, `Elapsed(ms)` once `ms`
/// milliseconds have passed since its first.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Threshold {
    Count(u64),
    Elapsed(u64),
}

/// RFC 2474 section 3, RFC 3260 section 4: a Differentiated Services
/// codepoint, the six bits of the DS field. RFC 9293 section 3.9.1.9
/// (MUST-48): the application specifies the Differentiated Services field
/// of the segments a connection sends; a value of six bits or fewer is the
/// only one the field can hold, so no other can be made.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Dscp(u8);

impl Dscp {
    /// The default codepoint (RFC 2474 section 4.1).
    pub const DEFAULT: Self = Self(0);

    /// The codepoint `value`, or `None` when it does not fit in six bits.
    #[must_use]
    pub const fn new(value: u8) -> Option<Self> {
        if value < 64 { Some(Self(value)) } else { None }
    }

    /// Its six bits.
    #[must_use]
    pub const fn value(self) -> u8 {
        self.0
    }
}

/// RFC 8684 section 3: the MPTCP option's kind.
pub const MPTCP: u8 = 30;

/// The octets of a segment's MPTCP options (RFC 8684 section 3, option
/// kind 30), one after another, each a whole option: kind, length, data.
/// TCP checks nothing in them beyond that framing; it carries them up with
/// the segment that carried them and down with a SEND or an OPEN, so MPTCP
/// sits on ordinary TCP connections. At most forty octets, an option
/// area's.
#[derive(Debug)]
pub struct Mptcp {
    octets: [u8; 40],
    len: u8,
}

impl Clone for Mptcp {
    fn clone(&self) -> Self {
        *self
    }
}

impl Copy for Mptcp {}

impl Mptcp {
    /// No options.
    #[must_use]
    pub const fn empty() -> Self {
        Self {
            octets: [0; 40],
            len: 0,
        }
    }

    /// `octets` as MPTCP options, or `None` when they are not whole options
    /// of kind 30 (each a kind, a length of at least two that the octets
    /// hold, and its data), or are over forty octets.
    #[must_use]
    pub fn new(octets: &[u8]) -> Option<Self> {
        if octets.len() > 40 {
            return None;
        }
        let mut at = 0;
        while at < octets.len() {
            if (octets[at] != MPTCP) | (octets.len() - at < 2) {
                return None;
            }
            let length = octets[at + 1] as usize;
            if (length < 2) | (octets.len() - at < length) {
                return None;
            }
            at += length;
        }
        let mut options = Self::empty();
        let mut i = 0;
        while i < octets.len() {
            options.octets[i] = octets[i];
            i += 1;
        }
        options.len = octets.len() as u8;
        Some(options)
    }

    /// The MPTCP options of a segment's option area, which its decoding
    /// found well framed (`fictionet_proto_tcp::segment::options`): every
    /// option of kind 30, in order, up to End of Option List. Nothing after
    /// a framing it cannot read, or past forty octets of them, is taken.
    #[must_use]
    pub fn of_area(area: &[u8]) -> Self {
        let mut options = Self::empty();
        let mut at = 0;
        while at < area.len() {
            let kind = area[at];
            if kind == 0 {
                return options;
            }
            if kind == 1 {
                at += 1;
            } else {
                if area.len() - at < 2 {
                    return options;
                }
                let length = area[at + 1] as usize;
                if (length < 2) | (area.len() - at < length) {
                    return options;
                }
                if kind == MPTCP {
                    let from = options.len as usize;
                    if 40 - from < length {
                        return options;
                    }
                    let mut i = 0;
                    while i < length {
                        options.octets[from + i] = area[at + i];
                        i += 1;
                    }
                    options.len = (from + length) as u8;
                }
                at += length;
            }
        }
        options
    }

    /// The octets.
    #[must_use]
    pub fn octets(&self) -> &[u8] {
        &self.octets[..self.len as usize]
    }

    /// Whether there are none.
    #[must_use]
    pub const fn is_empty(&self) -> bool {
        self.len == 0
    }
}

/// What TCP tells the application, `rfc/tcp`'s `Report` (RFC 9293 sections
/// 3.6, 3.8.3, 3.8.5, 3.9.1.8, 3.10.4 and 3.10.7.4): the many-streams
/// interface's report parameter. `Closing` is "error: closing", the answer
/// to the SENDs still queued when a CLOSE in SYN-SENT deleted the
/// connection (section 3.10.4, "Delete the TCB and return 'error: closing'
/// responses to any queued SENDs"), and `ConnectionClosing` the signal of
/// the peer's FIN (section 3.10.7.4, eighth check, "signal the user
/// 'connection closing'"), given once every octet before it was received.
/// STATUS is answered with the interface's own `Event::Status`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Report {
    ClosedNormally,
    Aborted,
    Closing,
    Icmp(IcmpError),
    ExcessiveRetransmission,
    Urgent(u64),
    ConnectionClosing,
}

/// The errors TCP answers a call with and does not service it,
/// `rfc/tcp`'s `CallError`, each the RFC's own words (section 3.10).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CallError {
    /// "error: insufficient resources".
    InsufficientResources,
    /// "error: connection closing".
    ConnectionClosing,
    /// "error: connection does not exist".
    ConnectionDoesNotExist,
    /// "error: connection already exists" (section 3.10.1).
    ConnectionAlreadyExists,
    /// "error: remote socket unspecified" (sections 3.10.1 and 3.10.2,
    /// LISTEN STATE): a passive OPEN names no remote socket.
    RemoteSocketUnspecified,
    /// Section 3.9.1.1: "A TCP implementation MUST reject as an error a
    /// local OPEN call for an invalid remote IP address (e.g., a broadcast
    /// or multicast address) (MUST-46)."
    InvalidRemote,
}

/// RFC 9293 sections 3.7.1 and 3.9.2.1, RFC 791 section 3.1: the IP
/// option octets a source route costs on the connection's path: the
/// option's type, length and pointer, four octets for each address, padded
/// to the header's 32-bit boundary; none without a route.
#[must_use]
pub const fn route_octets(route: &Option<Route>) -> u32 {
    match route {
        Some(r) => (3 + 4 * r.len as u32).div_ceil(4) * 4,
        None => 0,
    }
}

// Clones written out as copies: a derived clone would call `Option`'s
// clone, which Aeneas's library does not define.

impl Clone for Options {
    fn clone(&self) -> Self {
        *self
    }
}

impl Clone for IcmpError {
    fn clone(&self) -> Self {
        *self
    }
}

impl<B: Clone> Clone for Payload<B> {
    /// A second owner of the same range, or the same positions.
    fn clone(&self) -> Self {
        match self {
            Self::Empty => Self::Empty,
            Self::Range(range) => Self::Range(range.clone()),
            Self::Sent { start, len } => Self::Sent {
                start: *start,
                len: *len,
            },
        }
    }
}

/// RFC 9293 section 3.9.1.1: an address and a port, one end of a
/// connection.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Socket {
    /// The address.
    pub address: Address,
    /// The port.
    pub port: u16,
}

impl Socket {
    /// The same socket.
    #[must_use]
    pub const fn same(&self, other: &Self) -> bool {
        (self.port == other.port) & self.address.same(&other.address)
    }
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
        self.local.same(&other.local) & self.remote.same(&other.remote)
    }
}

/// Written out, as `Binding`'s is.
impl PartialEq for SocketPair {
    fn eq(&self, other: &Self) -> bool {
        self.same(other)
    }
}

impl Eq for SocketPair {}

/// RFC 9293 section 3.8.4: keep-alives on or off for one connection
/// (MUST-24) and the idle time before the first probe (MUST-27), in
/// milliseconds.
#[derive(Debug)]
pub struct KeepAlive {
    /// Whether probes are sent.
    pub on: bool,
    /// The idle time before the first probe, in milliseconds.
    pub idle_ms: u64,
}

impl Clone for KeepAlive {
    fn clone(&self) -> Self {
        *self
    }
}

impl Copy for KeepAlive {}

/// The settings RFC 9293 lets the application choose for one connection,
/// each `None` when the call leaves it as it is. They come with OPEN, so
/// they hold for its SYN, and with the many-streams interface's `Set`
/// (the connection's settings call) at any time after:
///
/// - `timeout`: OPEN's "[, timeout]" (section 3.9.1.1: "The timeout, if
///   present, permits the caller to set up a timeout for all data
///   submitted to TCP"), in milliseconds; SEND has its own
///   (`SendParams::timeout_ms`).
/// - `diffserv`: OPEN's "[, Diffserv field]" (section 3.9.1.1, MUST-48);
///   section 3.9.1.9: "the application SHOULD be able to change the
///   Differentiated Services field during the connection lifetime
///   (SHLD-21)".
/// - `nagle`: section 3.7.4: "there MUST be a way for an application to
///   disable the Nagle algorithm on an individual connection (MUST-17)".
/// - `r2`: section 3.8.3 (d): "An application MUST (MUST-21) be able to set
///   the value for R2 for a particular connection"; `Some(None)` is R2
///   "infinity", the example the RFC gives.
/// - `keep_alive`: section 3.8.4: "the application MUST be able to turn
///   them on or off for each TCP connection (MUST-24)", and the interval
///   "MUST be configurable (MUST-27)".
/// - `reports`: section 3.9.1.8: "an application program that does not want
///   to receive such ERROR_REPORT calls SHOULD be able to effectively
///   disable these calls (SHLD-20)".
///
/// - `ttl`: section 3.9.2: "The TTL value used to send TCP segments MUST
///   be configurable (MUST-49)".
/// - `r2_syn`: section 3.8.3: R2 for a SYN, "set large enough to provide
///   retransmission of the segment for at least 3 minutes (MUST-23)";
///   `Some(None)` is infinity.
/// - `ack_delay`: section 3.8.6.3: "A TCP SHOULD implement a delayed ACK
///   (SHLD-18), but an ACK should not be excessively delayed; in
///   particular, the delay MUST be less than 0.5 seconds (MUST-40)", in
///   milliseconds; `Some(None)` acknowledges every segment at once. A
///   delay of zero, or one that with the timer slack could reach half a
///   second, is not taken, as the host's own setting is not.
#[derive(Debug)]
pub struct Changes {
    /// The user timeout, in milliseconds; `Some(None)` takes it away
    /// (`rfc/tcp`'s `setUserTimeout none`).
    pub timeout_ms: Option<Option<u64>>,
    /// The Differentiated Services codepoint.
    pub diffserv: Option<Dscp>,
    /// Whether the Nagle algorithm runs.
    pub nagle: Option<bool>,
    /// R2 for data segments; `Some(None)` is infinity.
    pub r2: Option<Option<Threshold>>,
    /// Keep-alives.
    pub keep_alive: Option<KeepAlive>,
    /// Whether asynchronous reports (ERROR_REPORT) are given.
    pub reports: Option<bool>,
    /// The TTL of the segments sent.
    pub ttl: Option<u8>,
    /// R2 for a SYN; `Some(None)` is infinity.
    pub r2_syn: Option<Option<Threshold>>,
    /// The delayed-ACK time, in milliseconds; `Some(None)` sends every
    /// ACK at once.
    pub ack_delay: Option<Option<u64>>,
}

impl Clone for Changes {
    fn clone(&self) -> Self {
        *self
    }
}

impl Copy for Changes {}

impl Changes {
    /// Nothing changed.
    #[must_use]
    pub const fn kept() -> Self {
        Self {
            timeout_ms: None,
            diffserv: None,
            nagle: None,
            r2: None,
            keep_alive: None,
            reports: None,
            ttl: None,
            r2_syn: None,
            ack_delay: None,
        }
    }
}

/// OPEN's parameters besides the sockets (RFC 9293 section 3.9.1.1:
/// "OPEN (local port, remote socket, active/passive [, timeout] [,
/// Diffserv field] [, security/compartment] [, local IP address] [,
/// options])"): the settings it chooses for the connection, and its MPTCP
/// options.
///
/// No security/compartment is carried: `rfc/tcp`'s calls have none.
#[derive(Debug)]
pub struct OpenOptions {
    /// The timeout, the Diffserv field and the other settings.
    pub changes: Changes,
    /// "[, options]": MPTCP options (RFC 8684 section 3) for the SYN, and
    /// every SYN sent again, until the handshake is over.
    pub mptcp: Mptcp,
}

impl Clone for OpenOptions {
    fn clone(&self) -> Self {
        *self
    }
}

impl Copy for OpenOptions {}

impl OpenOptions {
    /// The connection's settings as the host's settings make them.
    #[must_use]
    pub const fn kept() -> Self {
        Self {
            changes: Changes::kept(),
            mptcp: Mptcp::empty(),
        }
    }
}

/// What an OPEN names (RFC 9293 section 3.9.1.1): the local socket, the
/// remote socket, and OPEN's other parameters.
///
/// An active OPEN (`streams::Opening::Open`) needs the remote socket; port
/// 0 asks for an ephemeral port (RFC 6056 section 3.3.3), and no local
/// address asks IP for one (MUST-44). A passive OPEN
/// (`streams::Opening::Listen`) needs a port; "A passive OPEN may have
/// either a fully specified remote socket to wait for a particular
/// connection or an unspecified remote socket to wait for any call", and
/// may leave the local address open (MUST-43).
#[derive(Debug)]
pub struct Endpoint {
    /// "local IP address", or `None`.
    pub address: Option<Address>,
    /// "local port".
    pub port: u16,
    /// "remote socket", or `None`.
    pub remote: Option<Socket>,
    /// A source route for the connection's segments (RFC 9293 section
    /// 3.9.2.1, MUST-51: an application "MUST be able to specify a source
    /// route"), which takes precedence over one received (MUST-52).
    pub route: Option<Route>,
    /// IP's verdict that the remote address is a directed broadcast, which
    /// the address alone cannot show (RFC 1122 3.2.1.3): an active OPEN to
    /// it is refused (RFC 9293 section 3.9.1.1, MUST-46: "A TCP
    /// implementation MUST reject as an error a local OPEN call for an
    /// invalid remote IP address (e.g., a broadcast or multicast
    /// address)").
    pub remote_broadcast: bool,
    /// IP's verdict that the named local address is not one of the host's
    /// addresses (RFC 1122 3.2.1.3): an OPEN from it is refused.
    pub local_foreign: bool,
    /// The other parameters.
    pub options: OpenOptions,
}

impl Clone for Endpoint {
    fn clone(&self) -> Self {
        *self
    }
}

impl Copy for Endpoint {}

/// RFC 9293 section 3.10.1: whether an OPEN names the remote socket.
impl streams::Endpoint for Endpoint {
    fn remote_specified(&self) -> bool {
        self.remote.is_some()
    }
}

/// SEND's parameters besides the octets (RFC 9293 section 3.9.1.2: "SEND
/// (local connection name, buffer address, byte count, URGENT flag [,
/// PUSH flag] [, timeout])"), and its MPTCP options.
#[derive(Debug)]
pub struct SendParams {
    /// "URGENT flag".
    pub urgent: bool,
    /// "PUSH flag".
    pub push: bool,
    /// "[, timeout]": "If a timeout is specified, the current user timeout
    /// for this connection is changed to the new one", in milliseconds;
    /// `Some(None)` takes it away.
    pub timeout_ms: Option<Option<u64>>,
    /// MPTCP options (RFC 8684 section 3) for the segments that carry the
    /// SEND's first octet, sent and sent again, until it is acknowledged;
    /// with no octets, for the next segment the connection sends. A SEND
    /// with options waits while the last ones given are still carried.
    pub mptcp: Mptcp,
}

impl Clone for SendParams {
    fn clone(&self) -> Self {
        *self
    }
}

impl Copy for SendParams {}

impl SendParams {
    /// SEND with these flags, changing nothing else.
    #[must_use]
    pub const fn flags(urgent: bool, push: bool) -> Self {
        Self {
            urgent,
            push,
            timeout_ms: None,
            mptcp: Mptcp::empty(),
        }
    }
}

/// RFC 9293 section 3.9.1.5: STATUS's answer, from the connection's state
/// and windows: of "local socket, remote socket, local connection name,
/// receive window, send window, connection state, number of buffers
/// awaiting acknowledgment, number of buffers pending receipt, urgent
/// state, Diffserv field value, security/compartment, and transmission
/// timeout", the ones the TCB holds. The local connection name is the slot
/// the event names; the sockets are the ones OPEN named and `Opened` told
/// (`Tcp::pair`); no security/compartment is kept. "Depending on the state
/// of the connection, or on the implementation itself, some of this
/// information may not be available or meaningful."
#[derive(Debug)]
pub struct Status {
    /// "connection state".
    pub state: State,
    /// "receive window": RCV.WND.
    pub receive_window: u64,
    /// "send window": SND.WND.
    pub send_window: u64,
    /// "number of buffers awaiting acknowledgment": octets SEND gave that
    /// are not yet acknowledged.
    pub unacknowledged: u64,
    /// "number of buffers pending receipt": octets received and ready to
    /// read.
    pub ready: u64,
    /// "urgent state": the urgent octets still to be read (section 3.8.5,
    /// MUST-33).
    pub urgent: u64,
    /// "Diffserv field value": the DSCP.
    pub diffserv: u8,
    /// "transmission timeout": when the user timeout ends the connection,
    /// in milliseconds of the connection's clock, or `None`.
    pub timeout_at: Option<u64>,
}

impl Clone for Status {
    fn clone(&self) -> Self {
        *self
    }
}

impl Copy for Status {}
