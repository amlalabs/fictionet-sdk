//! The values that cross the engine's boundaries: decoded segments from IP,
//! commands from the application, and what the engine gives each of them.
//! Each type mirrors one of TcpEngineSpec's (named in its comment).

use fictionet_core::byte_stream::octets::Octets;
use fictionet_core::net::Address;
use fictionet_core::{Piece, Source};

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

/// The octets of a segment: none, one range of a buffer the world made (an
/// arrival's text), or, for a segment the connection sends, positions of
/// its send buffer read where they lie. A sent segment's text is copied
/// once, when the application's write enters the send buffer, and stays
/// there until acknowledged; the layer below reads it in place
/// (`TcpConnection::ip_octets`) when it assembles the frame. One range
/// keeps a segment small, so the engine moves it with a few register
/// stores rather than a call to `memmove`.
pub enum Payload<B> {
    /// No octets.
    Empty,
    /// One owned range.
    Range(Piece<B>),
    /// The octets at sequence positions `[start, start + len)` of the
    /// connection's send buffer.
    Sent { start: u64, len: u64 },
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
    /// shows none here: the connection reads it (`TcpConnection::ip_octets`),
    /// and a request taken out of the queue by value owns its octets.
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

/// RFC 9293 section 3.1: a decoded segment (`TcpSpec.Segment`). Ports,
/// checksum, data offset and reserved bits belong to the codec and the
/// connection's socket pair.
#[derive(Clone)]
pub struct Segment<B> {
    pub seq: u32,
    pub ack: u32,
    pub flags: u8,
    pub window: u16,
    pub urgent: u16,
    pub options: Options,
    pub payload: Payload<B>,
}

/// The most hops in a source route: forty option octets, three for the
/// option's kind, length and pointer, four per address.
pub const MAX_ROUTE: usize = 9;

/// RFC 9293 section 3.9.2.1: an IP source route as IP interpreted it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Route {
    pub hops: [u32; MAX_ROUTE],
    pub len: u8,
}

/// RFC 9293 sections 3.1, 3.9.2 and 3.10.7.4: a decoded segment with what
/// IP knows about it, the shared `StackBoundary.Arrival` record of the
/// datagrams interface (`fictionet_interface_datagrams::Arrival`). `more`
/// says IP holds further arrivals for this connection now.
pub type Arrival<B> = fictionet_interface_datagrams::Arrival<Segment<B>, Route>;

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

/// A segment IP hands TCP, `rfc/tcp`'s `SegmentIn` as the codec reads it:
/// the ports of its header, the decoded segment with IP's facts
/// (`Arrival`), the IP options IP passed up with it, as their octets
/// (RFC 9293 section 3.9.2, MUST-50), and its MPTCP options.
pub struct SegmentIn<B> {
    pub source_port: u16,
    pub destination_port: u16,
    pub arrival: Arrival<B>,
    pub ip_options: Payload<B>,
    pub mptcp: Mptcp,
}

/// The most interface MTUs one report carries.
pub const MAX_MTUS: usize = 8;

/// What IP passed up with a received segment besides the segment itself,
/// `rfc/tcp`'s `RecvMore`: the local address it was addressed to (MUST-45)
/// and the IP options, as their octets (RFC 9293 section 3.9.2, MUST-50).
pub struct RecvMore<B> {
    pub local_address: Address,
    pub ip_options: Payload<B>,
}

/// What IP hands this connection, `rfc/tcp`'s `FromIp` (`RfcFormTcp`), with
/// the segment as the codec gives it: decoded, with IP's facts
/// (`Arrival`) and `RecvMore`. `IllegalOptions` is the codec's other answer
/// for a segment: octets whose option area has an illegal option length
/// (RFC 9293 section 3.1, MUST-7; `rfc/tcp`'s `optionReset`). Transport
/// limits are the largest TCP size after the fixed IP header (RFC 7323
/// section 5.7).
pub enum FromIp<B> {
    Segment {
        arrival: Arrival<B>,
        more: RecvMore<B>,
    },
    IllegalOptions,
    Icmp(IcmpError),
    PathMtuReduced(u32),
    PathMtuConfirmed(u32),
    PathProbeRequested {
        seq: u32,
        limit: u32,
    },
    InterfaceMtus {
        mtus: [u32; MAX_MTUS],
        len: u8,
    },
    SourceSelected(Address),
    MemoryLost,
}

/// What TCP tells the application, `rfc/tcp`'s `Report` (RFC 9293 sections
/// 3.6, 3.8.3, 3.8.5, 3.9.1.5, 3.9.1.8, 3.10.4 and 3.10.7.4). `Closing` is
/// "error: closing", the answer to the SENDs still queued when a CLOSE in
/// SYN-SENT deleted the connection (section 3.10.4, "Delete the TCB and
/// return 'error: closing' responses to any queued SENDs"). `Status` is
/// the answer to STATUS (section 3.10.6, "Return 'state = ...'"), and
/// `ConnectionClosing` the signal of the peer's FIN (section 3.10.7.4,
/// eighth check, "signal the user 'connection closing'"), given once every
/// octet before it was received.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Report {
    ClosedNormally,
    Aborted,
    Closing,
    Icmp(IcmpError),
    ExcessiveRetransmission,
    Urgent(u64),
    Status(State),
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

/// What TCP gives the application, `rfc/tcp`'s `ToUser`. The data a
/// RECEIVE returns is read in place (`TcpConnection::readable`) rather than
/// queued. `Released` gives back the receive and send buffers an OPEN
/// handed over, when the connection closed or the OPEN was refused.
pub enum ToUser<R> {
    Report(Report),
    Refused(CallError),
    Released { receive: R, send: R },
}

/// RFC 9293 sections 3.8.6.2.2, 3.9.1.9, 3.9.2 and 3.9.2.1: the IP fields
/// and receive-buffer values of one sent segment, `rfc/tcp`'s `SendMore`.
/// `rcv_buff` is RCV.BUFF and `rcv_user` RCV.USER when it was sent; the
/// receive buffer is below `2^32` octets (`TcpConnection::new`).
/// `local_address` is the local IP address TCP hands IP for the segment
/// (RFC 9293 section 3.9.1.1, MUST-44 and MUST-45).
#[derive(Copy, Debug)]
pub struct SendMore {
    pub diffserv: u8,
    pub ttl: u8,
    pub source_route: Option<Route>,
    pub rcv_buff: u32,
    pub rcv_user: u32,
    pub local_address: Address,
}

/// What TCP gives IP, `rfc/tcp`'s `ToIp`, with the segment decoded: the
/// codec encodes it. Every segment prohibits fragmentation (RFC 9293
/// section 3.9.2, RFC 1191 section 6.1).
pub enum ToIp<B> {
    Segment {
        segment: Segment<B>,
        ect: bool,
        dont_fragment: bool,
        more: SendMore,
    },
    NegativeAdvice,
}

/// The calls the application makes on this connection, `rfc/tcp`'s
/// `UserCall` (RFC 9293 section 3.9.1). An OPEN brings the connection's
/// receive and send buffers; they come back in `ToUser::Released`. SEND's
/// octets are an owned range. RECEIVE's octets are read in place
/// (`TcpConnection::readable`): `Receive(n)` takes the first `n` of them.
/// `SetR2Syn` is the R2 of a SYN (section 3.8.3, MUST-21 and MUST-23);
/// `UrgentQuery` is MUST-33's "a way for the application to learn how much
/// urgent data remains to be read".
pub enum UserCall<B, R> {
    OpenActive {
        local_address: Option<Address>,
        remote_broadcast: bool,
        route: Option<Route>,
        receive: R,
        send: R,
    },
    OpenPassive {
        local_address: Option<Address>,
        receive: R,
        send: R,
    },
    Send {
        data: Octets<B>,
        urgent: bool,
        push: bool,
    },
    Receive(u64),
    Close,
    Abort,
    SetNagle(bool),
    SetR2(Option<Threshold>),
    SetR2Syn(Option<Threshold>),
    SetUserTimeout(Option<u64>),
    SetKeepAlive {
        on: bool,
        idle: u64,
    },
    SetReports(bool),
    SetDiffserv(Dscp),
    SetTtl(u8),
    Status,
    UrgentQuery,
}

/// What the world gives the engine besides its inputs.
pub trait Services<B> {
    /// RFC 9293 section 3.4.1: the initial sequence number for this
    /// connection at `now` milliseconds: the four-microsecond clock plus
    /// the secret keyed function of the socket pair.
    fn iss(&mut self, now: u64) -> u32;
    /// A buffer of its own, `len` octets long, for the engine to write each
    /// segment's text. Its `AsMut` view must be exactly `len` octets.
    fn buffer(&mut self, len: usize) -> B;
    /// RFC 9293 sections 3.7.1 and 3.9.2.1: the IP option octets the route
    /// costs on this connection's path.
    fn option_octets(&self, route: &Option<Route>) -> u32;
}

// Clones written out as copies: a derived clone would call `Option`'s
// clone, which Aeneas's library does not define.

impl Clone for Options {
    fn clone(&self) -> Self {
        *self
    }
}

impl Clone for SendMore {
    fn clone(&self) -> Self {
        *self
    }
}

impl Clone for IcmpError {
    fn clone(&self) -> Self {
        *self
    }
}

impl<B: Clone> Clone for ToIp<B> {
    fn clone(&self) -> Self {
        match self {
            Self::Segment {
                segment,
                ect,
                dont_fragment,
                more,
            } => Self::Segment {
                segment: segment.clone(),
                ect: *ect,
                dont_fragment: *dont_fragment,
                more: *more,
            },
            Self::NegativeAdvice => Self::NegativeAdvice,
        }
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
