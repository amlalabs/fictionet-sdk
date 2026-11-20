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

/// The octets of a segment: an owned range of a world buffer and, when the
/// text crosses from one application write to the next, the start of the
/// next one. No octet is copied to build it. A part is a range or nothing,
/// never octets held in place, so a segment stays small to move.
pub struct Payload<B> {
    pub first: Option<Piece<B>>,
    pub second: Option<Piece<B>>,
}

/// How many octets a payload part holds.
pub fn part_len<B: AsRef<[u8]>>(part: &Option<Piece<B>>) -> usize {
    match part {
        Some(range) => range.len(),
        None => 0,
    }
}

/// The octets of a payload part.
pub fn part_bytes<B: AsRef<[u8]>>(part: &Option<Piece<B>>) -> &[u8] {
    match part {
        Some(range) => range.as_ref(),
        None => &[],
    }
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
    pub fn empty() -> Self {
        Self {
            first: None,
            second: None,
        }
    }

    /// One owned range.
    pub fn one(range: Piece<B>) -> Self {
        Self {
            first: Some(range),
            second: None,
        }
    }

    /// How many octets.
    pub fn len(&self) -> usize {
        part_len(&self.first) + part_len(&self.second)
    }

    /// How many octets, in a width the sum of the two parts always fits.
    /// The engine reads this one: each part fits a `usize`, their sum need
    /// not.
    pub fn wide_len(&self) -> u128 {
        part_len(&self.first) as u128 + part_len(&self.second) as u128
    }

    /// Whether there are none.
    pub fn is_empty(&self) -> bool {
        (part_len(&self.first) == 0) & (part_len(&self.second) == 0)
    }

    /// Puts each part's range inside its buffer, keeping the octets
    /// (`Piece::normalize_bounds`). The engine calls it on every payload
    /// it is given.
    pub fn normalize_bounds(&mut self) {
        if let Some(range) = &mut self.first {
            range.normalize_bounds();
        }
        if let Some(range) = &mut self.second {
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
#[derive(Clone)]
pub enum Notice<B> {
    Request,
    Established,
    /// Delivered octets in a buffer of their own.
    Data(Octets<B>),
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
/// (`TcpSpec.Event`, less the engine's own services).
pub enum Command<B> {
    ActiveOpen {
        broadcast_remote: bool,
    },
    PassiveOpen,
    Request {
        syn: Arrival<B>,
        wait: u64,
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
}

/// What the world gives the engine besides its inputs.
pub trait Services<B> {
    /// RFC 9293 section 3.4.1: the initial sequence number for this
    /// connection at `now` milliseconds: the four-microsecond clock plus
    /// the secret keyed function of the socket pair.
    fn iss(&mut self, now: u64) -> u32;
    /// A buffer of its own, `len` octets long, for the engine to write: for
    /// delivered text and for a segment whose text spans more than two
    /// writes. Its `AsMut` view must be exactly `len` octets.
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

/// A payload part's clone: a second owner of the same range.
fn clone_part<B: Clone>(part: &Option<Piece<B>>) -> Option<Piece<B>> {
    match part {
        Some(range) => Some(range.clone()),
        None => None,
    }
}

impl<B: Clone> Clone for Payload<B> {
    fn clone(&self) -> Self {
        Self {
            first: clone_part(&self.first),
            second: clone_part(&self.second),
        }
    }
}
