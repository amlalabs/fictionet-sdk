//! The values that cross the engine's boundaries: decoded segments from IP,
//! commands from the application, and what the engine gives each of them.
//! Each type mirrors one of TcpEngineSpec's (named in its comment).

use fictionet_core::byte_stream::octets::Octets;
use fictionet_core::{Piece, Source};

/// RFC 9293 section 3.3.2, with application admission before passive OPEN
/// (`TcpSpec.State`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum State {
    Closed,
    Pending,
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

/// RFC 9293 sections 3.9.1 and 3.10: answers to application calls
/// (`TcpSpec.Error`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Error {
    Nonexistent,
    Exists,
    Closing,
    Resources,
    Refused,
    Reset,
    Timeout,
    Invalid,
    Unspecified,
    BadRemote,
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
/// IP knows about it (`TcpSpec.Arrival`). `more` says IP holds further
/// arrivals for this connection now.
pub struct Arrival<B> {
    pub segment: Segment<B>,
    pub broadcast_destination: bool,
    pub source_valid: bool,
    pub more: bool,
    pub ce: bool,
    pub return_route: Option<Route>,
}

/// RFC 9293 section 3.9.2.2: an ICMP error IP demultiplexed to this
/// connection (`TcpSpec.IcmpError`).
#[derive(Copy, Debug)]
pub struct IcmpError {
    pub ipv6: bool,
    pub kind: u8,
    pub code: u8,
    pub mtu: Option<u32>,
}

/// What the application is told (`TcpSpec.Effect`, less what goes to IP).
pub enum Notice<R> {
    Request,
    Established,
    Urgent(u64),
    EndOfStream,
    Reset,
    Closed,
    Error(Error),
    Ok,
    DeliveryProblem,
    IcmpReport(IcmpError),
    Status {
        state: State,
        send_queued: u64,
        receive_queued: u64,
    },
    ScaleClamped(u8),
    /// The receive and send buffers an open or listen handed over, given
    /// back: the connection closed, or the command that brought them was
    /// refused.
    Released {
        receive: R,
        send: R,
    },
}

/// RFC 9293 section 3.9.2: one segment for IP to send on the connection's
/// socket pair, with the IP settings in force (`TcpSpec.Outgoing`). Every
/// request prohibits fragmentation.
pub struct Outgoing<B> {
    pub segment: Segment<B>,
    pub diffserv: u8,
    pub ttl: u8,
    pub source_route: Option<Route>,
    pub ecn: u8,
    pub path_mtu_limit: u32,
}

/// RFC 9293 section 3.9.2: what the engine asks of IP (`TcpSpec.IpOutput`).
#[derive(Clone)]
pub enum IpOutput<B> {
    Send(Outgoing<B>),
    NegativeAdvice,
    DiscoverPath,
    PathAck(u32),
}

/// What IP gives the engine.
#[derive(Clone)]
pub enum Below<B> {
    Segment(Arrival<B>),
    Icmp(IcmpError),
    PathMtu(u32),
    ProbePath(u32),
    IllegalOptions,
}

/// What the application, or the connection manager on its behalf, asks
/// (`TcpSpec.Event`, less the engine's own services). An open, a listen and
/// a request bring the connection's receive and send buffers; they come
/// back in `Notice::Released`.
pub enum Command<B, R> {
    ActiveOpen {
        broadcast_remote: bool,
        receive: R,
        send: R,
    },
    PassiveOpen {
        receive: R,
        send: R,
    },
    Request {
        syn: Arrival<B>,
        wait: u64,
        receive: R,
        send: R,
    },
    Accept,
    Reject,
    Write {
        data: Octets<B>,
        urgent: bool,
    },
    Close,
    Abort,
    SetNagle(bool),
    SetThresholds {
        r1: u64,
        r2: Option<u64>,
    },
    SetSynTimeout(u64),
    SetUserTimeout(u64),
    HoldWindow(bool),
    SetKeepAlive {
        on: bool,
        idle: u64,
        interval: u64,
        limit: u64,
    },
    SetReports(bool),
    SetDiffserv(u8),
    SetTtl(u8),
    SetSourceRoute(Route),
    Status,
    UrgentStatus,
    Recover,
    /// RFC 9293 section 3.9.1.3: the taker read this many of the ready
    /// octets where they lie (`TcpConnection::readable`) and took them.
    Consumed(u64),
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

impl Clone for IcmpError {
    fn clone(&self) -> Self {
        *self
    }
}

impl<B: Clone> Clone for Arrival<B> {
    fn clone(&self) -> Self {
        Self {
            segment: self.segment.clone(),
            broadcast_destination: self.broadcast_destination,
            source_valid: self.source_valid,
            more: self.more,
            ce: self.ce,
            return_route: self.return_route,
        }
    }
}

impl<B: Clone> Clone for Outgoing<B> {
    fn clone(&self) -> Self {
        Self {
            segment: self.segment.clone(),
            diffserv: self.diffserv,
            ttl: self.ttl,
            source_route: self.source_route,
            ecn: self.ecn,
            path_mtu_limit: self.path_mtu_limit,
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
