//! TCP: listeners and connections for a machine on the simulated network.
//!
//! Use this module to give a machine TCP, so that a sandbox can connect to
//! it, or so that it can connect out. [`endpoint`] takes an [`End`]
//! that carries the machine's TCP packets, and the machine's address. It
//! returns an [`Endpoint`], one machine's TCP. From it you
//! [`listen`](Endpoint::listen) on a port and [`accept`](Listener::accept)
//! connections, or [`connect`](Endpoint::connect) to another machine. Each
//! connection is a [`TcpConnection`], which implements [`Connection`].
//!
//! [`endpoint_with`] takes custom [`Options`]. [`prepare_endpoint`] builds
//! the same endpoint without starting a task, so listeners can be opened
//! before [`Prepared::start`]. Drop the driver and its handles to discard
//! the preparation.
//!
//! [`TcpLayer`] runs one connection: checked IP packets below and its
//! byte stream above. Each connection has a machine-owned proc that
//! composes this transport with the selected application, runs their work
//! and timers, and accounts for retained storage. [`Factory`] can replace
//! the transport for each connection while preserving those boundaries.
//!
//! smoltcp handles TCP receive windows, acknowledgments, and retransmission.
//! A connection keeps the chunks segments arrived in and the chunks its
//! application wrote, not rings, so one with nothing to read, send or
//! reassemble holds no buffer.
//!
//! This builds a machine at `104.18.32.7` and accepts connections on its
//! port 443. The other end of the [`pair`](fictionet::pair) goes to a router,
//! as the [`route`](fictionet::stdlib::network::route) page shows:
//!
//! ```
//! # use fictionet::{Cx, Result, pair};
//! # use fictionet::stdlib::network::{ip, tcp};
//! # async fn stripe(fcx: Cx) -> Result {
//! // A link between the router and Stripe's machine.
//! let (router_side, stripe_side) = pair();
//! // ...give router_side to the router for 104.18.32.7/32...
//!
//! let (tcp, _udp, _icmp, _other) = ip::split_protocols(&fcx, stripe_side);
//! let stripe = tcp::endpoint(&fcx, tcp, "104.18.32.7".parse()?);
//! let mut listener = stripe.listen(443)?;
//! while let Ok(conn) = fcx.run(listener.accept(&fcx)).await {
//!     // TLS, then HTTP
//! #   drop(conn);
//! }
//! # drop(router_side);
//! # Ok(())
//! # }
//! ```

use std::collections::VecDeque;
use std::net::{IpAddr, SocketAddr};
use std::sync::Arc;

use smoltcp::iface::{Config, Context as TcpContext};
use smoltcp::socket::tcp as stcp;
use smoltcp::wire::{TcpOption as WireOption, TcpPacket, TcpRepr};

use fictionet::stdlib::layer::{Budget, Chunk};
use fictionet::stdlib::network::ConnError;
use fictionet::stdlib::network::ip::{Ipv4Option, protocol::TCP, transport_checksum};
use fictionet::time::{Duration, Instant};
use fictionet_buf::Fork;

mod accept;
mod answer;
pub use answer::{Answer, DynAnswer, Offer, Question, Reply, Request, RunAnswerWork, boxed};
mod application;
mod connection;
mod facade;
mod factory;
mod layer;
mod proc;
mod socket;

pub(crate) use accept::{Accept as AcceptWith, Attempt, Keys, ROOM, accept, refuse, cookie};
pub use accept::CookieProc;
pub(crate) use application::Application;
pub(crate) use connection::ConnectionRecord;
pub use connection::{GoneWatch, TcpConnection};
#[cfg(feature = "explore")]
pub use facade::Bindings;
pub use facade::{
    Accept, Connect, Endpoint, Listener, Prepared, endpoint, endpoint_with, prepare_endpoint,
};
pub use factory::{Build, Factory, Native, Opening, Stack, Transport};
pub use layer::TcpLayer;
pub(crate) use proc::connect_in;
pub use proc::{ConnectionChange, ConnectionProc};
#[cfg(feature = "explore")]
pub use proc::{ConnectionMutation, exploration};

/// The MTU the endpoint assumes. Segments it sends are at most the smaller
/// of this and what the peer's MSS option allows.
const MTU: usize = 1500;
/// Packets emitted before downstream tasks get a turn. Splits handle
/// 64 packets per turn across both directions, including returning ACKs.
const EGRESS_PACKETS: usize = 32;
/// Receive and send buffer per connection, unless [`Options::buffer`] says
/// otherwise. The receive buffer is the window.
const BUFFER: usize = 256 * 1024;
/// The smallest and largest buffers [`Options::buffer`] allows.
const MIN_BUFFER: usize = 4 * 1024;
const MAX_BUFFER: usize = 64 * 1024 * 1024;
/// A connection whose peer sends nothing for this long while it waits for
/// an answer (a SYN, unacknowledged data, a keepalive) is given up.
const TIMEOUT: Duration = Duration::from_secs(120);
/// Idle connections send a keepalive this often, so a peer that is gone is
/// noticed within `TIMEOUT`.
const KEEPALIVE: Duration = Duration::from_secs(45);
/// Connections per port that have arrived but not been accepted yet,
/// unless [`Options::backlog`] says otherwise. Further attempts use the
/// configured cookie codec, when present.
pub(crate) const BACKLOG: usize = 4096;
/// The largest backlog [`Options::backlog`] allows.
const MAX_BACKLOG: usize = 65_536;
/// Of those, at most this many handshakes under way from one peer address.
/// A connection whose handshake is done waits for accept under the port's
/// backlog only. More attempts from that address use the configured cookie
/// codec, or are dropped. A peer whose address cannot be spoofed always has
/// further attempts dropped.
const BACKLOG_PER_PEER: usize = 256;
/// Dropped TIME-WAIT sockets per endpoint. Past this limit, those first
/// seen in TIME-WAIT by housekeeping are forgotten first.
pub(crate) const MAX_TIME_WAIT: usize = 1024;

/// The option bytes a listener's [`Answer`] can add to a SYN-ACK or a RST:
/// what the 40 bytes of option space leave beside the endpoint's own
/// options.
pub const SYN_OPTIONS_ROOM: usize = stcp::SYN_OPTIONS_ROOM;

/// One option of a TCP header (RFC 9293 section 3.1): one a peer's SYN or
/// ACK carried ([`Handshake`]), or one a listener adds to its SYN-ACK
/// ([`Answer`]). End of Option List is not one: the list just ends there.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum TcpOption {
    /// No-Operation (kind 1), which pads the next option to a word.
    NoOperation,
    /// Maximum Segment Size (kind 2).
    MaxSegmentSize(u16),
    /// Window Scale (kind 3, RFC 7323): the shift as sent, even over 14.
    WindowScale(u8),
    /// SACK-Permitted (kind 4, RFC 2018).
    SackPermitted,
    /// SACK (kind 5, RFC 2018): one to four blocks, each a left and a
    /// right edge.
    Sack(Vec<(u32, u32)>),
    /// Timestamps (kind 8, RFC 7323).
    Timestamps {
        /// TSval, the sender's clock.
        tsval: u32,
        /// TSecr, the TSval it echoes.
        tsecr: u32,
    },
    /// Any other kind, such as MPTCP's 30 (RFC 8684), or a known kind with
    /// a Length its RFC does not define: the bytes
    /// after Kind and Length.
    Unknown {
        /// The option's kind.
        kind: u8,
        /// The bytes after Kind and Length.
        data: Vec<u8>,
    },
}

impl TcpOption {
    /// The option smoltcp read, or `None` for End of Option List.
    fn from_wire(option: WireOption) -> Option<TcpOption> {
        Some(match option {
            WireOption::EndOfList => return None,
            WireOption::NoOperation => TcpOption::NoOperation,
            WireOption::MaxSegmentSize(mss) => TcpOption::MaxSegmentSize(mss),
            WireOption::WindowScale(shift) => TcpOption::WindowScale(shift),
            WireOption::SackPermitted => TcpOption::SackPermitted,
            WireOption::SackRange(blocks) => {
                TcpOption::Sack(blocks.into_iter().flatten().collect())
            }
            WireOption::TimeStamp { tsval, tsecr } => TcpOption::Timestamps { tsval, tsecr },
            WireOption::Unknown { kind, data } => TcpOption::Unknown {
                kind,
                data: data.to_vec(),
            },
        })
    }

    /// The option for smoltcp to write, or `None` for SACK without one to
    /// four blocks.
    fn to_wire(&self) -> Option<WireOption<'_>> {
        Some(match self {
            TcpOption::NoOperation => WireOption::NoOperation,
            TcpOption::MaxSegmentSize(mss) => WireOption::MaxSegmentSize(*mss),
            TcpOption::WindowScale(shift) => WireOption::WindowScale(*shift),
            TcpOption::SackPermitted => WireOption::SackPermitted,
            TcpOption::Sack(blocks) => {
                if blocks.is_empty() || blocks.len() > 4 {
                    return None;
                }
                let mut wire = [None; 4];
                for (slot, block) in wire.iter_mut().zip(blocks) {
                    *slot = Some(*block);
                }
                WireOption::SackRange(wire)
            }
            TcpOption::Timestamps { tsval, tsecr } => WireOption::TimeStamp {
                tsval: *tsval,
                tsecr: *tsecr,
            },
            TcpOption::Unknown { kind, data } => WireOption::Unknown { kind: *kind, data },
        })
    }
}

/// An option's decoded value and its original wire bytes.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum OptionRead<'a> {
    /// A complete option, including its Kind and Length bytes when present.
    Option {
        /// The original bytes, without re-encoding or normalization.
        bytes: &'a [u8],
        /// The decoded option. Known kinds with unsupported lengths are unknown.
        value: TcpOption,
    },
    /// End of Option List, followed by uninterpreted header padding.
    End {
        /// The one-byte End of Option List marker.
        bytes: &'a [u8],
        /// Every remaining byte in the option area.
        padding: &'a [u8],
    },
    /// A missing or invalid length, ending the walk.
    Malformed {
        /// The malformed option and every byte after it.
        bytes: &'a [u8],
    },
}

/// Reads a TCP header's option area, preserving every original byte.
/// Stops after End of Option List or the first malformed option. The same
/// parser reads the options used by the TCP endpoint and [`options`].
pub fn read_options(mut bytes: &[u8]) -> impl Iterator<Item = OptionRead<'_>> {
    std::iter::from_fn(move || {
        if bytes.is_empty() {
            return None;
        }
        let original = bytes;
        Some(match WireOption::parse(original) {
            Ok((remaining, option)) => {
                let consumed = &original[..original.len() - remaining.len()];
                match TcpOption::from_wire(option) {
                    Some(value) => {
                        bytes = remaining;
                        OptionRead::Option {
                            bytes: consumed,
                            value,
                        }
                    }
                    None => {
                        bytes = &[];
                        OptionRead::End {
                            bytes: consumed,
                            padding: remaining,
                        }
                    }
                }
            }
            Err(_) => {
                bytes = &[];
                OptionRead::Malformed { bytes: original }
            }
        })
    })
}

/// Why [`options`] could not read all of a segment's options.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum OptionsError {
    /// The segment is shorter than 20 bytes or than its header length
    /// says, or its header length is under 20 bytes.
    Header,
    /// An option's Length is under 2 or runs past the header. Holds the
    /// options before it, which read correctly.
    Malformed(Vec<TcpOption>),
}

impl std::fmt::Display for OptionsError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            OptionsError::Header => f.write_str("TCP header length does not fit the segment"),
            OptionsError::Malformed(read) => {
                write!(f, "TCP option malformed after {} good ones", read.len())
            }
        }
    }
}

impl std::error::Error for OptionsError {}

/// The options in the header of `segment`, a TCP segment from its first
/// header byte, in the order they were sent. Reading stops at End of
/// Option List. The checks are those the world's TCP makes, so any bytes
/// may be passed, such as a packet straight off an attachment.
pub fn options(segment: &[u8]) -> Result<Vec<TcpOption>, OptionsError> {
    let iter = TcpPacket::new_unchecked(segment)
        .options_iter()
        .map_err(|_| OptionsError::Header)?;
    let mut read = Vec::new();
    for option in iter {
        match option {
            Ok(option) => read.extend(TcpOption::from_wire(option)),
            Err(_) => return Err(OptionsError::Malformed(read)),
        }
    }
    Ok(read)
}

/// The options of `segment`, a TCP segment that smoltcp parsed, up to the
/// first malformed one.
fn segment_options(segment: &[u8]) -> Arc<[TcpOption]> {
    match options(segment) {
        Ok(read) | Err(OptionsError::Malformed(read)) => read.into(),
        Err(OptionsError::Header) => Arc::default(),
    }
}

/// Whether `addr` can be one host's address, as smoltcp asks of a source:
/// not unspecified, multicast, or the IPv4 limited broadcast.
pub(crate) fn unicast(addr: IpAddr) -> bool {
    match addr {
        IpAddr::V4(a) => !(a.is_unspecified() || a.is_multicast() || a.is_broadcast()),
        IpAddr::V6(a) => !(a.is_unspecified() || a.is_multicast()),
    }
}

/// The options as they go on the wire, or `None` if they cannot be sent:
/// more than [`SYN_OPTIONS_ROOM`] bytes, or one that would not read back
/// as written.
fn encode(options: &[TcpOption]) -> Option<Vec<u8>> {
    let wire: Option<Vec<_>> = options.iter().map(TcpOption::to_wire).collect();
    stcp::encode_options(&wire?).ok()
}

/// How a listener retained a connection's handshake.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub enum HandshakeOrigin {
    /// The endpoint kept the SYN while waiting for the final ACK.
    #[default]
    Syn,
    /// The peer returned a SYN cookie; the listener may have retained options.
    Cookie,
}

/// What a handshake carried, for a connection a listener accepted: what
/// a listener's [`Answer::answer`] sees, and what the connection keeps
/// ([`TcpConnection::handshake`]).
#[derive(Clone, Debug, Default, PartialEq, Eq, Hash)]
pub struct Handshake {
    /// Whether the endpoint kept the SYN or used a SYN cookie.
    pub origin: HandshakeOrigin,
    /// The options of the peer's SYN, in the order it sent them, up to the
    /// first malformed one. `None` when the endpoint kept nothing of the
    /// SYN, because its SYN-ACK was a SYN cookie (see [`Options::backlog`]),
    /// unless the listener kept them itself ([`Answer::answer`]).
    pub syn: Option<Arc<[TcpOption]>>,
    /// The options the listener's [`Answer::answer`] added to its SYN-ACK, in
    /// order. `None` as for `syn`.
    pub syn_ack: Option<Arc<[TcpOption]>>,
    /// IPv4 options on the first SYN; absent for IPv6 or an unretained cookie.
    pub syn_ipv4: Option<Arc<[Ipv4Option]>>,
    /// IPv4 options selected for its SYN-ACK, before wire padding.
    pub syn_ack_ipv4: Option<Arc<[Ipv4Option]>>,
    /// The options of the ACK that completed the handshake, as `syn` reads
    /// them.
    pub ack: Arc<[TcpOption]>,
    /// How many bytes of data that ACK carried.
    pub ack_payload: usize,
    /// The peer's initial sequence number, its SYN's.
    pub irs: u32,
    /// This side's initial sequence number, its SYN-ACK's.
    pub iss: u32,
}

/// A SYN for a listening port, as [`Answer::answer`] sees it.
#[derive(Clone, Copy, Debug)]
pub struct Syn<'a> {
    /// Its options, in the order sent, up to the first malformed one.
    pub options: &'a [TcpOption],
    /// IPv4 options in wire order; empty for IPv6.
    pub ipv4_options: &'a [Ipv4Option],
    /// The listener address and port.
    pub to: SocketAddr,
    /// Its source address and port.
    pub from: SocketAddr,
    /// Its sequence number.
    pub seq: u32,
    /// Whether it gets a SYN cookie, as the backlog is full: the endpoint
    /// keeps nothing of the attempt (see [`Options::backlog`]).
    pub cookie: bool,
}

/// What a handshake answered with a SYN cookie carried at its SYN and
/// SYN-ACK, as the listener kept it: what [`Answer::answer`] returns.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Kept {
    /// The SYN's options: the handshake's [`syn`](Handshake::syn).
    pub syn: Arc<[TcpOption]>,
    /// The options the SYN-ACK added: its [`syn_ack`](Handshake::syn_ack).
    pub syn_ack: Arc<[TcpOption]>,
    /// Retained IPv4 SYN options, or none for IPv6 or missing state.
    pub syn_ipv4: Option<Arc<[Ipv4Option]>>,
    /// Retained IPv4 SYN-ACK options, or none for IPv6 or missing state.
    pub syn_ack_ipv4: Option<Arc<[Ipv4Option]>>,
}

/// How a listener answers one connection attempt's SYN: what
/// [`Answer::answer`] returns.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum SynAnswer {
    /// Answer with a SYN-ACK that carries these options after the
    /// endpoint's own. An empty list is the SYN-ACK the endpoint sends
    /// with no answer set.
    Accept(Vec<TcpOption>),
    /// Refuse with a RST that carries these options, as an MPTCP host
    /// refuses a subflow for a connection it does not know with MP_TCPRST
    /// (RFC 8684 section 3.6). The attempt never reaches `accept`.
    Refuse(Vec<TcpOption>),
}

/// How a listener answers the ACK that completes a handshake: what
/// [`Answer::answer`] returns.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum AckAnswer {
    /// Take the connection: it goes to `accept`.
    Accept,
    /// Refuse it with a RST that carries these options, as an MPTCP host
    /// refuses a subflow at its third ACK with MP_TCPRST (RFC 8684 sections
    /// 3.2 and 3.6). The connection never reaches `accept`.
    Refuse(Vec<TcpOption>),
    /// Drop the ACK and forget the connection without sending anything,
    /// as requested by the listener. The connection never reaches `accept`.
    Drop,
}

/// A segment a connection sends, as [`Segments::sent`] sees it.
#[derive(Clone, Copy, Debug)]
pub struct Sent<'a> {
    /// Its sequence number.
    pub seq: u32,
    /// Its data.
    pub payload: &'a [u8],
    /// Whether it carries a FIN.
    pub fin: bool,
    /// Its acknowledgment number.
    pub ack: Option<u32>,
}

/// A segment a connection took, in its receive window, as
/// [`Segments::received`] sees it.
#[derive(Clone, Copy, Debug)]
pub struct Received<'a> {
    /// Its sequence number.
    pub seq: u32,
    /// Its data, all of it, as sent.
    pub payload: &'a [u8],
    /// Whether it carries a FIN.
    pub fin: bool,
    /// Its options, in order, up to the first malformed one.
    pub options: &'a [TcpOption],
}

/// Options a connection carries on every segment after its handshake,
/// beside the endpoint's own, from [`Answer::answer`]: what a protocol
/// over TCP, such as Multipath TCP, puts on each segment.
pub trait Segments: Send + fictionet::stdlib::layer::Audit {
    /// The most option bytes [`sent`](Segments::sent) gives one segment,
    /// at most [`SEGMENT_OPTIONS_ROOM`]. Each segment with data leaves this
    /// much room, so it carries that much less data.
    fn room(&self) -> usize;

    /// The options for `segment`, which is about to be sent: any segment
    /// but a RST, retransmissions included. Options that take more than
    /// [`room`](Segments::room) bytes, or would not read back as written,
    /// are not sent.
    fn sent(&mut self, segment: &Sent<'_>) -> Vec<TcpOption>;

    /// Sees an accepted segment, including the handshake ACK, before its
    /// data can be read, and chooses whether to acknowledge or reset it.
    fn received(&mut self, segment: &Received<'_>) -> SegmentVerdict;

    /// Validates and orders contiguous bytes, `data` from subflow sequence
    /// number `seq`, before the application reads them, in place: what is
    /// left in `data` is what the application reads. Edit them with
    /// [`Chunk::make_mut`], charged to `budget`, or put other bytes in
    /// their place, fewer while some wait for a mapping. The default leaves
    /// them as they are and copies nothing. Output must fit `room`; the
    /// socket resets on oversized output before committing any of it.
    fn arrived(
        &mut self,
        seq: u32,
        data: &mut Chunk,
        room: usize,
        budget: &Budget,
    ) -> SegmentVerdict {
        let _ = (seq, data, room, budget);
        SegmentVerdict::Take
    }

    /// Releases retained bytes when an application read opens `room` in
    /// the receive store. `data` starts empty and may hold at most `room`
    /// bytes on return. The socket calls this synchronously after reads.
    fn drain(&mut self, data: &mut Chunk, room: usize, budget: &Budget) -> SegmentVerdict {
        let _ = (data, room, budget);
        SegmentVerdict::Take
    }

    /// The options for a RST the connection sends with none of its own,
    /// such as when the server resets it, as an MPTCP host puts MP_TCPRST
    /// on every RST of a subflow (RFC 8684 section 3.6). Default none.
    fn reset(&mut self) -> Vec<TcpOption> {
        Vec::new()
    }
}

/// The action requested by the protocol carried over a TCP connection.
pub enum SegmentVerdict {
    /// Accept the segment.
    Take,
    /// Send an immediate ACK.
    Acknowledge,
    /// Reset with these TCP options.
    Reset(Vec<TcpOption>),
}

impl SegmentVerdict {
    fn on_wire(self) -> stcp::Verdict {
        match self {
            Self::Take => stcp::Verdict::Take,
            Self::Acknowledge => stcp::Verdict::Acknowledge,
            Self::Reset(options) => stcp::Verdict::Reset(encode(&options).unwrap_or_default()),
        }
    }
}

/// The option bytes a [`Segments`] can add to one segment: what the 40
/// bytes of option space leave beside timestamps.
pub const SEGMENT_OPTIONS_ROOM: usize = stcp::SEGMENT_OPTIONS_ROOM;

/// The options on the segments of a connection whose listener answers its
/// handshakes: the [`Segments`] that [`Answer::answer`] gave it, as
/// smoltcp asks for them. `G` is the answer's [`Answer::Segments`]: a
/// world that forks names its answer's own type, which forks with the
/// connection, and a run names the boxed one, the default.
pub struct Answered<G = Box<dyn Segments>, W = RunAnswerWork>(G, std::marker::PhantomData<fn() -> W>);

impl<G, W> Answered<G, W> {
    /// Wraps the accepted connection's segment options.
    pub fn new(segments: G) -> Self { Self(segments, std::marker::PhantomData) }
}

/// A fork carries the same options, forked.
impl<G: Fork, W> Fork for Answered<G, W> {
    fn fork(&self) -> Answered<G, W> {
        Answered::new(self.0.fork())
    }
}

/// Boxed options add what the options in the box add.
impl Segments for Box<dyn Segments> {
    fn room(&self) -> usize {
        (**self).room()
    }

    fn sent(&mut self, segment: &Sent<'_>) -> Vec<TcpOption> {
        (**self).sent(segment)
    }

    fn received(&mut self, segment: &Received<'_>) -> SegmentVerdict {
        (**self).received(segment)
    }

    fn arrived(
        &mut self,
        seq: u32,
        data: &mut Chunk,
        room: usize,
        budget: &Budget,
    ) -> SegmentVerdict {
        (**self).arrived(seq, data, room, budget)
    }

    fn drain(&mut self, data: &mut Chunk, room: usize, budget: &Budget) -> SegmentVerdict {
        (**self).drain(data, room, budget)
    }

    fn reset(&mut self) -> Vec<TcpOption> {
        (**self).reset()
    }
}

/// A world state whose listeners may have a say in their handshakes: it
/// hands out the [`Answer`] of the listener on a port. Each listener owns
/// its answer, and the state finds it in its
/// [`Listeners`](fictionet::stdlib::network::Listeners) table. A machine
/// asks it at a SYN, and each connection's proc at its SYN-ACKs sent again
/// and at the ACK that completes its handshake, so every question reaches
/// the one answer, which keeps what its handshakes share.
///
///
/// The state names the type of its listeners' answers. A world that forks
/// names its own answer, a type it can fork with the rest of its state,
/// whose [`Answer::Segments`] it can fork too; a run, whose answers are
/// made by each port's
/// [`AnswerFor`](fictionet::stdlib::world::net::AnswerFor), names
/// `Box<DynAnswer>`.
pub trait Answers {
    /// The answer a listener of the world owns.
    type Answer: Answer;

    /// The answer of the listener on `port`, while it listens there, if it
    /// has one.
    fn answer(&mut self, port: &fictionet::stdlib::network::Port) -> Option<&mut Self::Answer>;
}

/// Associates native TCP segment options with their typed handshake work.
pub trait ConnectionOptions: stcp::SegmentOptions {
    /// The options returned by the listener.
    type Segments: Segments;
    /// The listener work retained while a decision is pending.
    type Work: fictionet::stdlib::layer::Audit + Send;
    /// Installs accepted segment options.
    fn accepted(segments: Self::Segments) -> Self;
}

impl<G: Segments, W: fictionet::stdlib::layer::Audit + Send> ConnectionOptions for Answered<G, W> {
    type Segments = G;
    type Work = W;
    fn accepted(segments: G) -> Self { Self::new(segments) }
}

impl Segments for NoSegments {
    fn room(&self) -> usize { 0 }
    fn sent(&mut self, _: &Sent<'_>) -> Vec<TcpOption> { Vec::new() }
    fn received(&mut self, _: &Received<'_>) -> SegmentVerdict { SegmentVerdict::Take }
}
impl ConnectionOptions for NoSegments {
    type Segments = Self;
    type Work = fictionet::stdlib::services::tls::AtOnce<Reply<Self>>;
    fn accepted(segments: Self) -> Self { segments }
}

/// The uninhabited policy of a world with no listener segment options.
pub enum Unanswered {}
impl Answer for Unanswered {
    type Segments = NoSegments;
    type Work = fictionet::stdlib::services::tls::AtOnce<Reply<NoSegments>>;
    fn answer(&mut self, _: Request) -> fictionet::stdlib::services::tls::Pick<Reply<NoSegments>, Self::Work> {
        match *self {}
    }
}

/// Finds the listener policy for this connection in world state.
pub trait SegmentsIn<S>: ConnectionOptions + Sized {
    /// The policy whose decisions produce these options and work.
    type Answer: Answer<Segments = Self::Segments, Work = Self::Work> + ?Sized;
    /// The current listener policy on a port.
    fn answer<'s>(state: &'s mut S, port: &fictionet::stdlib::network::Port) -> Option<&'s mut Self::Answer>;
}
impl<S> SegmentsIn<S> for NoSegments {
    type Answer = Unanswered;
    fn answer<'s>(_: &'s mut S, _: &fictionet::stdlib::network::Port) -> Option<&'s mut Unanswered> { None }
}
impl<S: Answers> SegmentsIn<S> for Answered<<S::Answer as Answer>::Segments, <S::Answer as Answer>::Work> {
    type Answer = S::Answer;
    fn answer<'s>(state: &'s mut S, port: &fictionet::stdlib::network::Port) -> Option<&'s mut S::Answer> { state.answer(port) }
}

/// The options print as their room: what they are is the listener's.
impl<G: Segments, W> std::fmt::Debug for Answered<G, W> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("Segments")
            .field("room", &self.0.room())
            .finish()
    }
}

impl<G: Segments, W> stcp::SegmentOptions for Answered<G, W> {
    fn room(&self) -> usize {
        self.0.room()
    }

    fn sent(&mut self, segment: &stcp::Outgoing<'_>, out: &mut Vec<u8>) {
        let options = self.0.sent(&Sent {
            seq: segment.seq,
            payload: segment.payload,
            fin: segment.fin,
            ack: segment.ack,
        });
        let wire: Option<Vec<_>> = options.iter().map(TcpOption::to_wire).collect();
        let room = self.0.room().min(SEGMENT_OPTIONS_ROOM);
        if let Some(bytes) = wire.and_then(|w| stcp::encode_options_within(&w, room).ok()) {
            out.extend_from_slice(&bytes);
        }
    }

    fn received(&mut self, segment: &stcp::Incoming<'_>) -> stcp::Verdict {
        let mut options = Vec::new();
        for option in smoltcp::wire::TcpOptions::new(segment.options) {
            match option {
                Ok(option) => options.extend(TcpOption::from_wire(option)),
                Err(_) => break,
            }
        }
        self.0
            .received(&Received {
                seq: segment.seq,
                payload: segment.payload,
                fin: segment.fin,
                options: &options,
            })
            .on_wire()
    }

    fn arrived(
        &mut self,
        seq: u32,
        data: &mut Chunk,
        room: usize,
        budget: &Budget,
    ) -> stcp::Verdict {
        self.0.arrived(seq, data, room, budget).on_wire()
    }

    fn drain(&mut self, data: &mut Chunk, room: usize, budget: &Budget) -> stcp::Verdict {
        self.0.drain(data, room, budget).on_wire()
    }

    fn reset(&mut self, out: &mut Vec<u8>) {
        out.extend(encode(&self.0.reset()).unwrap_or_default());
    }
}

/// Stateless handshake input. The key belongs to this endpoint only.
pub struct CookieInput<'a> {
    /// Endpoint secret, independent of initial sequence numbers.
    pub key: &'a [u8; 32],
    /// Local address and port.
    pub local: SocketAddr,
    /// Remote address and port.
    pub remote: SocketAddr,
    /// Initial remote sequence number.
    pub sequence: u32,
    /// Time since the world started.
    pub now: Duration,
    /// Options from the incoming segment.
    pub options: &'a [TcpOption],
    /// Whether the SYN requested ECN negotiation.
    pub ecn: bool,
}

/// Options recovered from a validated SYN cookie.
#[derive(Clone, Copy, Debug)]
pub struct CookieState {
    /// Remote maximum segment size.
    pub mss: u16,
    /// Remote receive window scale.
    pub scale: Option<u8>,
    /// Whether selective acknowledgments were negotiated.
    pub sack: bool,
    /// Whether ECN was negotiated.
    pub ecn: bool,
    /// Local timestamp offset and latest remote timestamp.
    pub timestamp: Option<(u32, u32)>,
}

/// A stateless SYN-ACK produced by a world's cookie codec.
pub struct CookieReply {
    /// Authenticated initial sequence number.
    pub sequence: u32,
    /// Options after MSS, including any codec-specific padding.
    pub options: Vec<TcpOption>,
    /// Whether to acknowledge an ECN request in the SYN-ACK.
    pub ecn: bool,
}

/// Encoding and validation of stateless handshakes (RFC 4987).
/// Implementations must authenticate the tuple, sequence and expiry.
pub trait SynCookies: Send + Sync + std::fmt::Debug {
    /// Issues a sequence number, options after MSS, and ECN negotiation.
    fn issue(&self, input: &CookieInput<'_>) -> CookieReply;
    /// Validates a returned sequence number and recovers negotiated options.
    fn validate(&self, input: &CookieInput<'_>, cookie: u32) -> Option<CookieState>;
}

/// What answers a segment for a port with no listener and no connection:
/// [`Settings::closed_port`].
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub enum ClosedPort {
    /// A RST, as RFC 9293 section 3.10.7.1 says of the CLOSED state. A
    /// segment that is itself a RST gets nothing. The default.
    #[default]
    Reset,
    /// Nothing. The segment is dropped, as a host behind a firewall that
    /// drops rather than rejects looks from outside.
    Silent,
}

/// What a SYN from source port 0 gets: [`Settings::source_port_zero`].
/// Port 0 is reserved (RFC 6335), but TCP itself gives it no meaning, so
/// stacks differ.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub enum SourcePortZero {
    /// The same as a SYN from any other port: it is matched against the
    /// listeners, and a connection it makes goes to `accept`. The default.
    #[default]
    Accept,
    /// Nothing. The SYN is dropped before any listener is looked for, so
    /// neither a SYN-ACK nor a RST goes back.
    Drop,
    /// The handshake runs to the end, and the connection is then closed as
    /// an application that found no usable peer address would close it:
    /// with a FIN, or a RST if the last ACK carried data. It never reaches
    /// `accept`. A SYN for a port with no listener still gets what
    /// [`Settings::closed_port`] says.
    CloseAfterHandshake,
}

/// Transport choices for an endpoint. Core defaults use the buffer window,
/// compact options, and a four minute TIME-WAIT (RFC 9293).
#[derive(Clone, Copy, Debug)]
pub struct Settings {
    /// Socket window, option layout, TIME-WAIT and handshake choices.
    pub socket: SocketSettings,
    /// Stateless handshake codec. With none, a full SYN queue drops new SYNs.
    pub cookies: Option<&'static dyn SynCookies>,
    /// Optional limit of handshakes under way from each peer address on a
    /// port. `None` uses only the port's total backlog limit.
    pub backlog_per_peer: Option<usize>,
    /// Whether an ECN-capable SYN may negotiate ECN, given its IP ECN bits
    /// and TCP reserved bits.
    pub ecn_syn: fn(u8, u8) -> bool,
    /// Initial identification for each IPv4 socket; subsequent packets
    /// increment it. With none, packets use identification zero.
    pub ipv4_id: Option<fn(&mut fictionet::Stream) -> u16>,
    /// Timestamp offset derived from the endpoint secret and address pair.
    pub timestamp_offset: Option<TimestampOffset>,
    /// Timestamp clock; the configured address-pair offset is added separately.
    pub timestamp_clock: Option<smoltcp::wire::TcpTimestampGenerator>,
    /// Time without a peer response before giving up a connection.
    pub timeout: Option<Duration>,
    /// Idle interval before sending keepalive probes; `None` disables them.
    pub keep_alive: Option<Duration>,
    /// How long an incomplete handshake may occupy the backlog.
    pub handshake_timeout: Duration,
    /// How long a detached connection may remain in FIN-WAIT-2.
    pub orphan_timeout: Duration,
    /// Answer a SYN with a reset when the accept queue is full.
    pub reset_full_queue: bool,
    /// Accept the valid prefix of a malformed option list. Otherwise, answer
    /// illegal option lengths with a reset, as suggested by RFC 9293 section 3.1.
    pub ignore_malformed_options: bool,
    /// What answers a segment for a port with no listener and no
    /// connection. Default a RST.
    pub closed_port: ClosedPort,
    /// What a SYN from source port 0 gets. Default the same as any other.
    pub source_port_zero: SourcePortZero,
}

impl Settings {
    fn key(&self) -> impl PartialEq + Eq + std::hash::Hash {
        (
            self.socket,
            self.cookies.map(|codec| codec as *const dyn SynCookies),
            self.backlog_per_peer,
            self.ecn_syn as usize,
            self.ipv4_id.map(|make| make as usize),
            self.timestamp_offset.map(|make| make as usize),
            self.timestamp_clock.map(|make| make as usize),
            (
                self.timeout,
                self.keep_alive,
                self.handshake_timeout,
                self.orphan_timeout,
                self.reset_full_queue,
                self.ignore_malformed_options,
                self.closed_port,
                self.source_port_zero,
            ),
        )
    }
}

impl PartialEq for Settings {
    fn eq(&self, other: &Self) -> bool {
        self.key() == other.key()
    }
}
impl Eq for Settings {}
impl std::hash::Hash for Settings {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        std::hash::Hash::hash(&self.key(), state);
    }
}

/// Derives a timestamp offset from an endpoint secret and its local and
/// remote addresses, in that order.
pub type TimestampOffset = fn(&[u8; 32], IpAddr, IpAddr) -> u32;

impl Default for Settings {
    fn default() -> Self {
        Self {
            socket: SocketSettings::default(),
            cookies: None,
            backlog_per_peer: Some(BACKLOG_PER_PEER),
            ecn_syn: |_, _| true,
            ipv4_id: None,
            timestamp_offset: None,
            timestamp_clock: Some(|now| (now.total_micros() / 1000) as u32),
            timeout: Some(TIMEOUT),
            keep_alive: Some(KEEPALIVE),
            handshake_timeout: TIMEOUT,
            orphan_timeout: TIMEOUT,
            reset_full_queue: false,
            ignore_malformed_options: false,
            closed_port: ClosedPort::Reset,
            source_port_zero: SourcePortZero::Accept,
        }
    }
}

/// TCP socket settings and option layout, independent of an operating system.
pub use smoltcp::socket::tcp::{
    KeepAlivePayload, NoSegments, SegmentOptions, Settings as SocketSettings, SynMss as Mss,
};

/// What a stack's segments show of it beyond the socket settings: the
/// IPv4 header fields of what it sends, the MSS it advertises, and the
/// extensions it implements. Every choice is one the standards leave to
/// the implementation, and the default is core's own stack. Set with
/// [`Options::wire`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Wire {
    /// The IPv4 header fields of segments other than resets.
    pub segments: Ipv4,
    /// The IPv4 header fields of resets, from connections and closed
    /// ports alike.
    pub resets: Ipv4,
    /// Where IPv4 segments' identification comes from.
    pub identification: Identification,
    /// The MSS a SYN or SYN-ACK advertises.
    pub mss: Mss,
    /// Whether the stack implements window scaling (RFC 7323 section 2).
    /// Without it a peer's option is ignored, as an unknown option is
    /// (RFC 9293 section 3.1), and a SYN-ACK carries none. Set by default.
    pub window_scale: bool,
    /// Whether the stack implements selective acknowledgment (RFC 2018).
    /// Without it a peer's SACK-permitted option is ignored and a SYN-ACK
    /// carries none. Set by default.
    pub sack: bool,
}

impl Default for Wire {
    fn default() -> Wire {
        Wire {
            segments: Ipv4::default(),
            resets: Ipv4::default(),
            identification: Identification::PerConnection,
            mss: Mss::Interface,
            window_scale: true,
            sack: true,
        }
    }
}

/// The IPv4 header fields a [`Wire`] sets on one kind of segment.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Ipv4 {
    /// The TTL. 64 by default.
    pub ttl: u8,
    /// Whether the segment carries Don't Fragment. Set by default.
    pub dont_fragment: bool,
}

impl Default for Ipv4 {
    fn default() -> Ipv4 {
        Ipv4 {
            ttl: 64,
            dont_fragment: true,
        }
    }
}

/// Where an endpoint's IPv4 identification comes from: [`Wire::identification`].
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub enum Identification {
    /// Each connection counts on its own from the value
    /// [`Settings::ipv4_id`] draws, or sends zero without it. The default.
    #[default]
    PerConnection,
    /// One counter for the whole endpoint, started at a random value: every
    /// IPv4 segment it sends, resets for closed ports included, takes the
    /// next number, as many embedded stacks do.
    Shared,
}
pub use smoltcp::wire::{OptionLayout, OptionOrder};

/// Starts TCP for a machine with address `addr`, on the TCP packets of
/// `inner`.
///
/// Starts a background task and returns immediately with an [`Endpoint`].
/// The task takes TCP packets sent to `addr` and drops the rest. A
/// connection attempt to a port with no listener gets a RST, because that
/// is part of TCP's job; [`Settings::closed_port`] can make it silent
/// instead, and [`Settings::source_port_zero`] says what a SYN from port 0
/// gets. Everything it sends goes into `inner`.
///
/// The task stops when the caller's [region](fictionet::Cx#regions) is
/// cancelled or `inner` closes. The endpoint's listeners and connections
/// then fail with [`ConnError::Closed`].
///
/// Each connection has 256 KiB buffers each way, a 1,500-byte MTU, no
/// Nagle delay, and Reno congestion control. Each listening port holds up
/// to the default [`backlog`](Options::backlog) of connections not yet
/// accepted, including handshakes. Further SYNs are dropped unless a world
/// supplies [`Settings::cookies`]. Incomplete handshakes expire after
/// [`Settings::handshake_timeout`]. [`endpoint_with`] takes other settings,
/// buffer sizes and backlogs, subject to the maximum and
/// per-peer limits described in [`Options::backlog`]. Buffer memory is used
/// only as data passes through: a connection keeps the chunks its bytes came
/// in until they are read or acknowledged, and holds none once its peer has
/// acknowledged what it sent and it read what came. A connection gives up with
/// [`ConnError::TimedOut`] when the peer has not answered for two minutes:
/// a SYN, data that is not acknowledged, or a keepalive (sent after 45
/// seconds of quiet). A connection whose handle was dropped finishes
/// closing in the background, and is given up when the peer has sent
/// nothing for [`Settings::orphan_timeout`]. Once the peer acknowledges its
/// FIN, that same limit bounds FIN-WAIT-2, regardless of later ACKs. ICMPv4
/// destination-unreachable messages can fail a pending connect; see
/// [`Endpoint::connect`]. Other ICMP messages are dropped. Established
/// connections ignore ICMP, and there is no path MTU discovery.
///
/// A connection that reaches TIME-WAIT, or that times out, releases items
/// kept with [`TcpConnection::hold_until_gone`], including connection
/// counts, and makes its [`GoneWatch`] ready, whether or not its handle
/// was dropped. For a dropped one only transport recovery state stays:
/// its socket, tuple, buffers and outgoing port remain until smoltcp's
/// configured TIME-WAIT timer expires. Retransmitted FINs get ACKs and
/// restart that timer. An endpoint retains at most 1,024 such sockets.
/// Past that cap, housekeeping forgets them in the order it first saw
/// them as TIME-WAIT orphans, so later packets for those tuples may get
/// RSTs. Live handles and sockets still closing are not evicted. A socket
/// in TIME-WAIT has nothing to read or send, so it holds no buffer.
/// Settings for [`endpoint_with`]. The default is what [`endpoint`] uses.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Options {
    settings: Settings,
    wire: Wire,
    buffer: usize,
    backlog: usize,
}

impl Default for Options {
    fn default() -> Options {
        Options {
            settings: Settings::default(),
            wire: Wire::default(),
            buffer: BUFFER,
            backlog: BACKLOG,
        }
    }
}

impl Options {
    /// Uses transport choices supplied by the world.
    pub fn settings(self, settings: Settings) -> Self {
        Self { settings, ..self }
    }

    /// Uses `wire` for the IPv4 header fields, the advertised MSS and the
    /// extensions of the segments this endpoint sends.
    pub fn wire(self, wire: Wire) -> Self {
        Self { wire, ..self }
    }

    /// Sets the size of each connection's receive buffer and of its send
    /// buffer, in bytes. The default is 256 KiB. Sizes below 4 KiB or above
    /// 64 MiB are raised or lowered to those limits.
    ///
    /// The buffers bound how fast one connection can go over a link with
    /// delay. The receive buffer is the window: the most the peer may send
    /// before this side acknowledges it. The send buffer holds what this
    /// side has sent until the peer acknowledges it. Either way, a
    /// connection carries at most one buffer of data per round trip, so its
    /// rate is at most the buffer size divided by the round-trip time. With
    /// 256 KiB that is about 13 MB/s at a 20 ms round trip, and 2.6 MB/s at
    /// 100 ms. Both ends need the larger buffer: a sender is held to the
    /// smaller of its own send buffer and the receiver's window.
    ///
    /// On a link with 10 ms of delay each way, one connection moving 16 MiB
    /// ran at a median of 9.2 MB/s with 256 KiB buffers at both ends, and
    /// 27 MB/s with 1 MiB buffers. With 50 ms each way, moving 8 MiB, it
    /// ran at 1.9 and 3.9 MB/s. These come from the `delay` group of the performance
    /// suite, described in `CONTRIBUTING.md`.
    ///
    /// Larger buffers cost memory only as data passes through them, but they
    /// let each connection put more packets in flight at once. Links
    /// with a size limit on the way, such as those of
    /// [`split_protocols`](fictionet::stdlib::network::ip::split_protocols), drop what
    /// does not fit, and TCP then sends it again.
    pub fn buffer(self, bytes: usize) -> Options {
        Options {
            buffer: bytes.clamp(MIN_BUFFER, MAX_BUFFER),
            ..self
        }
    }

    /// Sets how many connections each listening port holds that have
    /// arrived but not been accepted yet: handshakes under way, and
    /// connections waiting for [`Listener::accept`]. The default is 4,096.
    /// Values below 1 or above 65,536 are raised or lowered to those
    /// limits. By default at most 256 attempts from one peer address keep
    /// handshake state; [`Settings::backlog_per_peer`] changes that limit.
    /// A configured cookie codec can answer
    /// further SYNs without allocating connection state.
    ///
    /// Past the backlog, a SYN is dropped unless [`Settings::cookies`]
    /// supplies a stateless handshake codec (RFC 4987 section 3.6).
    /// The codec determines which negotiated options survive. When the
    /// accept queue is full, [`Settings::reset_full_queue`] selects whether
    /// a new SYN gets a reset; otherwise it is dropped.
    ///
    /// Each connection in the backlog is charged the places for the chunks
    /// it may retain from its first SYN, and holds bytes only once data
    /// arrives. Spoofed SYNs from many addresses fill the backlog of every
    /// port they reach, so a world with many listening ports may want a
    /// smaller one.
    pub fn backlog(self, connections: usize) -> Options {
        Options {
            backlog: connections.clamp(1, MAX_BACKLOG),
            ..self
        }
    }
}

impl<G: fictionet::stdlib::layer::Audit, W> fictionet::stdlib::layer::Audit for Answered<G, W> {
    fn audit(&self, held: &mut fictionet::stdlib::layer::Held) {
        self.0.audit(held)
    }
}
