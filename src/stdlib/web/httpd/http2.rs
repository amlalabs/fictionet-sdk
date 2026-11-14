// Copyright (c) 2017 h2 authors
// Portions adapted from h2 under the MIT license; see LICENSE-h2 in this directory.

//! HTTP/2 as layers: [`Http2`], the connection, with a byte stream below
//! and one [`HttpExchange`] child per stream above; [`Respond`], a
//! [`Handler`](super::Handler) on one exchange; and [`Grpc`], gRPC calls on
//! one exchange.

use fictionet::world::TURN;
use std::convert::Infallible;
use std::time::SystemTime;

use http::{HeaderMap, HeaderValue, Request};

use fictionet::stdlib::codec::Wire;
use fictionet::stdlib::layer::{
    Admit, Armed, Budget, ByteStream, Charge, ChargedBytes, ChargedDeque, ChargedSegments,
    ChargedVec, ChildId, Chunk, Closing, Env, Layer, Mux, MuxCommand, MuxEvent, MuxOp, Pool,
    ScopeSource, Slots, StreamCommand, StreamEvent, Top,
};
use fictionet::stdlib::protocols::fields::Fields;
use fictionet::stdlib::protocols::hpack;
use fictionet::stdlib::protocols::http2::{
    self as wire, Begin, Control, ErrorCode, FrameHeader, Read,
};
use fictionet::time::Instant;

use super::Limits;
use super::response::Dates;
use fictionet_buf::Audit;

#[cfg(feature = "explore")]
mod control;
mod exchange;
#[cfg(feature = "explore")]
mod exploration;
#[cfg(feature = "explore")]
pub use control::Http2Control;
mod grpc;
mod respond;
#[cfg(feature = "explore")]
mod server_key;
#[cfg(feature = "explore")]
pub use exchange::{
    ExchangeCommandKey, ExchangeEventKey, HeaderMapKey, OpeningKey, RequestHeadKey,
};
#[cfg(feature = "explore")]
pub use exploration::{Http2Flow, Http2StreamFlow};
#[cfg(feature = "explore")]
pub use exploration::{Http2Key, UpKey};
#[cfg(feature = "explore")]
pub use server_key::{
    DownKey, Http2ServerKey, LayersKey, RouterKey, exploration_layers_key, exploration_server_key,
};

pub use exchange::{
    Ending, ExchangeCommand, ExchangeEvent, HttpExchange, Opening, RequestHead, RequestTrailers,
    ResponseHead,
};
pub use grpc::{Grpc, GrpcCommand, GrpcEvent};
#[cfg(feature = "explore")]
pub use respond::RespondKey;
pub use respond::{Http2Server, Respond, Responder, Work as RespondWork};

/// HTTP/2 connection deadlines.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
#[cfg_attr(feature = "explore", derive(Hash))]
pub enum Timer {
    /// The SETTINGS acknowledgment deadline.
    Deadline,
    /// The first of the responses that wait for the client's window with
    /// nothing sent has waited the write timeout.
    Stalled,
    /// The oldest stream in the reset list is forgotten, as the code did
    /// before it kept RFC 9113 section 5.1's rule. Only an exploration's
    /// control arms it.
    #[cfg(feature = "explore")]
    ResetExpiry,
}

/// What [`Http2`] reports about its connection.
#[derive(Audit, Clone, Copy, Debug, PartialEq, Eq)]
pub enum Report {
    /// The connection failed and sent GOAWAY with this error.
    Failed(#[audit(skip)] wire::Error),
    /// The connection held more than its budget allows: GOAWAY with
    /// `ENHANCE_YOUR_CALM`, then the end.
    Budget,
}

const RESET_MAX: usize = 50;
const PENDING_RESET_MAX: usize = 20;
const ERROR_RESET_MAX: usize = 1024;
/// The receive window of the connection and of each stream, which the
/// server never changes from the protocol's default.
const WINDOW: i32 = 65_535;
/// How many response body bytes the connection takes from one exchange
/// before it has framed them.
const SEND_CREDIT: u64 = wire::DEFAULT_FRAME_SIZE as u64;
/// How many events wait for the children before decoding pauses.
const UP_LIMIT: usize = 64;
/// How many output bytes wait for the transport before input pauses.
const OUT_LIMIT: usize = 64 << 10;
/// The bytes of the last GOAWAY, kept back from the start.
const LAST_WORDS: usize = wire::HEADER_LEN + 8;
/// The places each growing queue keeps while it is empty, held from the
/// start, so ordinary requests do not allocate them again. A queue that
/// grew past them gives the rest back once it drains.
const KEEP: usize = 8;
/// The bytes of a block a request's head is decoded into: most heads fit,
/// and one that does not grows into a larger block, charged first.
const HEAD_SLOT: usize = 2048;
/// The head blocks the connection keeps free for the next requests and
/// responses: a request's head, and a response's head and a short DATA
/// frame that wait for the transport together.
const HEADS_KEPT: usize = 2;
/// The bytes of a block for a frame that carries no data: a control frame
/// or a DATA frame's header.
const SMALL_SLOT: usize = 32;
/// Small blocks charged when the connection opens and kept: for control
/// frames that must go out when the budget is full (SETTINGS and PING
/// acknowledgments, WINDOW_UPDATE, RST_STREAM and GOAWAY), and for the
/// DATA headers and WINDOW_UPDATEs one batch of input and output queues
/// at once, so a steady exchange makes none.
const CONTROL: usize = 8;
/// What the connection keeps for its input while it is open: one frame.
/// It is the HPACK table at its bound, a block for a request's head, and
/// storage to join header blocks that come split across frames or pieces,
/// so a head that fits in it is read when the budget is full. DATA needs
/// none of it: its data goes up in the chunks it came in.
const INPUT: usize = wire::HEADER_LEN + wire::DEFAULT_FRAME_SIZE;

/// HTTP/2 for one connection: a [`Layer`] with an ordered byte stream below
/// and one [`HttpExchange`] child per stream above ([`Mux`]).
///
/// The connection owns everything the streams share: the frame reader,
/// HPACK in both directions, SETTINGS and their acknowledgment deadline,
/// the wire's stream numbers and states, both levels of flow control,
/// resets and their limits, PING and GOAWAY. A request whose head is valid
/// opens a child with the head as its [`Opening`]; its body and end come up
/// within the credit the child grants, and the child's response goes down
/// within the credit the connection grants. Receive credit returns to the
/// client by WINDOW_UPDATE once a batch of input is read: on the connection
/// for bytes it no longer holds, and on a stream once its child has read
/// what it was given, so a child that stops reading stops its own stream
/// and leaves the others the connection's window. Response bytes go out
/// within both of the client's windows; a response that waits for them
/// the write timeout ([`Limits::write_timeout`]) with nothing sent is reset
/// with `CANCEL`, its stream alone.
///
/// Input is read a step of a frame at a time from the chunks the transport
/// delivers ([`wire::FrameReader`]), and nothing holds a whole frame: a
/// DATA frame's data goes up as pieces of the chunks it came in, never
/// copied, and a header block that came whole in one piece is decoded from
/// where it lies. A request's head is decoded straight into one block
/// ([`RequestHead`]), taken from blocks the connection keeps, so opening a
/// stream allocates nothing once the connection has served one.
///
/// [`Responder::http2`] puts a [`Respond`] on each stream, answering with a
/// [`Handler`](super::Handler); [`Grpc`] serves gRPC calls on a stream.
///
/// After the server resets a stream, it ignores that stream's late frames,
/// remembering the last 50 streams it reset. A client
/// that makes the server reset more than 1024 streams for its errors, or
/// resets more than 20 streams the server has not taken in yet, loses the
/// connection with `ENHANCE_YOUR_CALM`. Everything the connection holds is
/// charged to its budget before it is allocated: the list of recent resets
/// and the HPACK table at their bounds when the connection opens, with one
/// block for request heads; the joining of header blocks split across
/// frames or pieces as it grows; request heads as they are decoded;
/// request trailers at their bound before they are decoded; places in the
/// lists of streams when streams are admitted; stream state, events for
/// the children and output frames as they come. DATA is paid for by
/// whatever paid for the chunks it came in, and moves to the connection's
/// budget as it goes up. A header block without room to join, or trailers
/// without room to decode, wait for memory; a request head without room is
/// refused with `REFUSED_STREAM`, and a body without room overflows its
/// own stream alone. Past the budget otherwise, the connection sends
/// GOAWAY with `ENHANCE_YOUR_CALM` and ends.
#[derive(Audit)]
pub struct Http2 {
    scopes: ScopeSource,
    #[audit(skip)]
    limits: Limits,
    phase: Phase,
    /// The stall timer.
    stall: Armed,
    /// The chunk of input being read, all of one delivery.
    input: Option<Chunk>,
    /// A step read from the input whose handling waits for memory: it is
    /// handled again before any step after it.
    held: Option<Read>,
    peer_ended: bool,
    codec: InputState,
    /// The frame being read, from its beginning to its end.
    reading: Reading,
    /// The header block being read, from its HEADERS to its last frame.
    block: Option<Block>,
    /// Blocks for request heads, response heads and short DATA frames,
    /// kept between requests.
    heads: Option<Pool>,
    /// Blocks for control frames and DATA frame headers, with the control
    /// reserve.
    small: Option<Pool>,
    /// A stream's two queues, empty, with their places, for the next
    /// stream: made when the connection opens, and left by each stream
    /// that ends while none waits.
    spare: Option<(ChargedDeque<Chunk>, ChargedDeque<Chunk>)>,
    /// A budget with no room, for blocks decoded only to keep HPACK in
    /// step: whatever they hold is left out.
    nothing: Budget,
    #[audit(skip)]
    encoder: hpack::Encoder,
    /// The open streams, each in a slot whose key is its child's id.
    streams: Slots<Stream>,
    /// The open streams' identifiers, ascending, with their children.
    ids: ChargedVec<(u32, ChildId)>,
    /// The streams the server reset, oldest first, at most [`RESET_MAX`].
    resets: ChargedDeque<u32>,
    recv_window: i32,
    /// The DATA bytes all streams hold for their children: they count
    /// against the connection's receive window.
    windowed_bytes: u64,
    /// Streams whose child has not granted credit yet.
    uncredited: usize,
    /// Streams whose receive credit may be due: their window, held bytes
    /// or child credit changed since the last release, or they are new.
    /// Each open stream is in it at most once.
    credit_due: ChargedVec<u32>,
    send_window: i32,
    initial: i32,
    frame: usize,
    last_stream: u32,
    received_settings: bool,
    awaiting_ack: bool,
    continuations: usize,
    error_resets: usize,
    pending_resets: usize,
    /// Credit may be due: since it last returned, input arrived, a child
    /// granted credit, or a stream with held bytes ended.
    batch: bool,
    draining: bool,
    shutdown_ping: Option<[u8; 8]>,
    shutdown_requested: bool,
    goaway_last: Option<u32>,
    /// Events for the children. It always has a free place for each open
    /// stream, so the event that ends a stream never waits for memory.
    up: ChargedDeque<MuxEvent<HttpExchange, Top, Opening>>,
    /// Bytes queued for the transport whose completion has not come.
    unwritten_bytes: usize,
    /// What was queued for the transport, in order: first the pieces it
    /// took, waiting for their completions, then those it has not taken.
    /// It always has a free place for the last GOAWAY.
    sent: ChargedDeque<Piece>,
    /// How many pieces at the front of `sent` the transport took.
    taken: usize,
    /// The streams a completion touched and finished: kept between
    /// completions so none allocates, bounded by the streams open at once.
    touched: ChargedVec<u32>,
    finished: ChargedVec<u32>,
    /// Streams with a frame they can send, in the order they take turns.
    runnable: ChargedDeque<u32>,
    /// Streams whose next frame waits for the connection's send window.
    awaiting_window: ChargedDeque<u32>,
    dates_storage: Option<Charge>,
    last_words: Option<Charge>,
    /// The request an HTTP/1 `Upgrade: h2c` brought, for stream 1, with
    /// the whole body that came with it.
    upgrade: Option<Upgrade>,
    /// The `Date` headers of the responses: one made per second of the
    /// world's clock serves every stream framed in that second.
    #[audit(skip)]
    dates: Dates,
    /// The rule an exploration broke, if any.
    #[cfg(feature = "explore")]
    #[audit(skip)]
    control: Http2Control,
    /// When each stream in the reset list is forgotten, oldest first: kept
    /// only under [`Http2Control::ForgetsResetsAfterASecond`].
    #[cfg(feature = "explore")]
    #[audit(skip)]
    reset_expiry: std::collections::VecDeque<Instant>,
    /// Every byte the connection took from below, in order, for an
    /// exploration to compare with what the peer sent, once the exploration
    /// asked for it ([`Http2::exploration_record`]). It is history, not
    /// state: [`Http2Key`] leaves it out, and an exploration that judges
    /// it keys it itself. Until asked for it is `None`, so a connection
    /// built with the feature allocates for it no more than one without.
    #[cfg(feature = "explore")]
    #[audit(skip)]
    received: Option<Vec<u8>>,
}

/// The request an HTTP/1 `Upgrade: h2c` brought, waiting to open stream 1.
#[derive(Audit)]
struct Upgrade {
    /// Its head, which holds no charge.
    #[audit(skip)]
    request: Request<()>,
    /// The whole body that came with it, charged to the connection.
    body: Option<Chunk>,
}

#[derive(Audit, Clone, Copy, Debug, PartialEq, Eq)]
#[cfg_attr(feature = "explore", derive(Hash))]
enum Phase {
    Opening,
    Open,
    /// The end is queued behind the output.
    Closing,
    Closed,
}

/// The connection's input: the frame reader, header blocks split across
/// frames or pieces kept in segments of their own, and the HPACK table,
/// charged at its bound once. Nothing here holds a frame.
#[derive(Audit)]
struct InputState {
    #[audit(skip)]
    reader: wire::FrameReader,
    headers: wire::HeaderBlocks<ChargedSegments>,
    /// What the HPACK table can hold: the server never raises its table
    /// setting, so the table holds at most this.
    table: Charge,
}

impl InputState {
    /// Input on `budget` that holds nothing: what it is before the
    /// connection opens, on a budget with no room.
    fn new(limits: Limits, budget: &Budget) -> Self {
        let headers = wire::HeaderBlocks::in_storage(
            wire::Limits {
                header_list: limits.head.head,
                header_block: limits.head.head,
                ..wire::Limits::default()
            },
            ChargedSegments::new(budget, limits.head.head),
        );
        Self {
            reader: wire::FrameReader::client_side(wire::DEFAULT_FRAME_SIZE),
            headers,
            table: Charge::nothing(budget),
        }
    }

    /// The input of a connection opening on `budget`: the table charged
    /// at its bound, and a first segment to keep split header blocks in,
    /// with its place, so that with the block a request's head is decoded
    /// into ([`HEAD_SLOT`]) the input keeps one frame ([`INPUT`]) while
    /// the connection is open.
    /// `None`, with nothing charged, if the budget has no room for them.
    fn open(limits: Limits, budget: &Budget) -> Option<Self> {
        let mut input = Self::new(limits, budget);
        input.table = budget.charge(input.headers.most_table())?;
        let floor = INPUT.saturating_sub(input.table.bytes() + HEAD_SLOT + ChargedSegments::PLACE);
        input.headers.keep(floor).then_some(input)
    }
}

/// The frame being read, between its [`Read::Begin`] and its
/// [`Read::End`].
#[derive(Audit, Clone, Copy, Debug, PartialEq, Eq)]
#[cfg_attr(feature = "explore", derive(Hash))]
enum Reading {
    /// No frame, or one whose content nothing takes.
    Idle,
    /// DATA whose data goes to stream `id`, and ends its request with
    /// `end`.
    Data { id: u32, end: bool },
    /// A frame of the header block being read.
    Block,
    /// SETTINGS whose entries apply.
    Settings,
}

/// A header block being read.
#[derive(Audit)]
struct Block {
    stream: u32,
    /// END_STREAM on the HEADERS that opened it.
    end: bool,
    /// The HEADERS made its stream depend on itself.
    self_dependent: bool,
    /// The block, when it came whole in one piece: it is decoded from
    /// where it lies, with nothing joined.
    whole: Option<Chunk>,
}

#[derive(Audit)]
struct Stream {
    id: u32,
    /// A release has taken the stream in. A client reset of a stream not
    /// yet taken in counts toward the pending reset limit.
    accepted: bool,
    receive: Receive,
    delivery: Delivery,
    response: Response,
}

impl Stream {
    /// A stream with nothing in it, holding nothing of `budget`'s: what
    /// keeps an ended stream's slot under
    /// [`Http2Control::KeepsEndedStreamsSlot`].
    #[cfg(feature = "explore")]
    fn exploration_husk(id: u32, budget: &Budget) -> Stream {
        Stream {
            id,
            accepted: true,
            receive: Receive {
                content_remaining: None,
                closed: true,
                window: 0,
                credit_due: false,
            },
            delivery: Delivery {
                pending: ChargedDeque::new(budget, 0),
                windowed_bytes: 0,
                unwindowed_bytes: 0,
                credit_bytes: 0,
                peak_credit_bytes: 0,
                credited: true,
                overflow: Overflow::None,
                end: RequestEnd::Told,
            },
            response: Response {
                window: 0,
                credit_bytes: 0,
                queue: ChargedDeque::new(budget, 0),
                queued_bytes: 0,
                written_bytes: 0,
                stalled_since: None,
                reply: Reply::Ended,
                turn: Turn::Idle,
            },
        }
    }
}

/// The request as it comes off the wire, within the stream's receive
/// window.
#[derive(Audit)]
struct Receive {
    /// Body bytes still promised by the validated request head.
    content_remaining: Option<u64>,
    /// The client sent the request's end.
    closed: bool,
    /// The bytes the client may still send on the stream.
    window: i32,
    /// The stream is in the connection's `credit_due`.
    credit_due: bool,
}

impl Receive {
    /// Consumes the payload length supplied by the frame parser, before
    /// body storage or child delivery. Padding is already excluded.
    fn body(&mut self, bytes: usize, ended: bool) -> bool {
        let Some(remaining) = self.content_remaining else {
            return true;
        };
        let Some(remaining) = remaining.checked_sub(bytes as u64) else {
            return false;
        };
        self.content_remaining = Some(remaining);
        !ended || remaining == 0
    }
}

/// The request on its way up to the child, within the credit the child
/// grants.
#[derive(Audit)]
struct Delivery {
    /// Body bytes that wait for the child's credit, in order. Behind them
    /// go the overflow, if any, and then the end.
    pending: ChargedDeque<Chunk>,
    /// Bytes of DATA frames waiting in `pending`: they count against the
    /// receive windows until they go up.
    windowed_bytes: u32,
    /// Bytes waiting in `pending` that came outside the receive windows:
    /// the body an `Upgrade: h2c` request brought over HTTP/1. They are
    /// first in `pending`, ahead of any DATA.
    unwindowed_bytes: u64,
    /// Credit the child granted that its events have not used.
    credit_bytes: u64,
    /// The most credit the child has held at once: its window. Its credit
    /// is back at the peak once it has read all it was given.
    peak_credit_bytes: u64,
    /// The child has granted credit at least once.
    credited: bool,
    overflow: Overflow,
    end: RequestEnd,
}

/// Whether the connection could hold a request's body.
#[derive(Audit)]
#[cfg_attr(feature = "explore", derive(Clone, Debug, PartialEq, Eq, Hash))]
enum Overflow {
    /// All of it so far.
    None,
    /// It dropped this many bytes and drops the rest of the body. The
    /// child hears once the body before them has gone up.
    Dropped(u64),
    /// It drops the rest of the body, as the child heard.
    Told,
}

/// A request's end on its way to the child.
#[derive(Audit)]
enum RequestEnd {
    /// The request goes on.
    Open,
    /// The request ended, with these trailers if it had any. The child
    /// hears once its body and any overflow have gone up.
    Ended(Option<RequestTrailers>),
    /// The child heard the end.
    Told,
}

/// The response on its way out, within the client's send windows.
#[derive(Audit)]
struct Response {
    /// The bytes the client lets the server send on the stream.
    window: i32,
    /// Body credit the child holds: the bytes it may still send down.
    credit_bytes: u64,
    /// Body bytes the child sent that wait to be framed.
    queue: ChargedDeque<Chunk>,
    /// The bytes in `queue`.
    queued_bytes: u64,
    /// Body bytes whose whole frames the transport took.
    written_bytes: u64,
    /// Since when its queued body has waited for the client's window, its
    /// own or the connection's, with no frame of it sent. `None` while
    /// the queue is empty or both windows are open. A client that
    /// withholds its window holds the stream no longer than the write
    /// timeout.
    stalled_since: Option<Instant>,
    reply: Reply,
    turn: Turn,
}

impl Response {
    /// Whether the stream has a frame its own window lets it send: body
    /// bytes, or its end once they are all out. Without `windowed`, as
    /// only an exploration that breaks the rule has it, the window does
    /// not count.
    fn has_frame(&self, windowed: bool) -> bool {
        if self.queue.is_empty() {
            matches!(self.reply, Reply::Ending(_))
        } else {
            self.window > 0 || !windowed
        }
    }

    /// Notes at `now` whether its queued body waits for the client's
    /// window, given the connection's `window`: a wait already under way
    /// keeps its start.
    fn note_stall(&mut self, window: i32, now: Instant) {
        if self.queue.is_empty() || (self.window > 0 && window > 0) {
            self.stalled_since = None;
        } else {
            self.stalled_since.get_or_insert(now);
        }
    }
}

#[derive(Audit)]
enum Reply {
    Waiting,
    Body,
    Ending(#[audit(skip)] Option<Box<HeaderMap>>),
    Ended,
}

/// Where a stream waits to send.
#[derive(Audit, Clone, Copy, PartialEq, Eq)]
#[cfg_attr(feature = "explore", derive(Debug, Hash))]
enum Turn {
    /// Nowhere: it has no frame it can send.
    Idle,
    /// In the connection's `runnable`.
    Runnable,
    /// In the connection's `awaiting_window`.
    AwaitingWindow,
}

/// What one turn of a stream sent.
enum Sent {
    Frame,
    Nothing,
    /// Its next frame needs the connection's send window.
    AwaitingWindow,
}

/// Bytes for the transport, and what their completion means.
#[derive(Audit)]
struct Piece {
    /// The bytes, until the transport takes them.
    chunk: Option<Chunk>,
    stream: u32,
    bytes: u64,
    body: u64,
    end: bool,
    /// The bytes continue the frame of the piece before them.
    continues: bool,
}

/// The stream a client HEADERS lands on.
enum HeadersOn {
    /// One the server reset a moment ago: the frame is ignored.
    Reset,
    /// One already open: the block is its trailers.
    Open,
    /// A new stream, above every identifier used so far.
    New,
}

/// Stream `id`, if it is open, and its child: found in `ids`, kept in
/// `streams`.
fn find<'a>(
    ids: &ChargedVec<(u32, ChildId)>,
    streams: &'a mut Slots<Stream>,
    id: u32,
) -> Option<(ChildId, &'a mut Stream)> {
    let at = ids.binary_search_by_key(&id, |&(id, _)| id).ok()?;
    let child = ids[at].1;
    Some((child, streams.get_mut(child)?))
}

impl Http2 {
    /// The connection, with these limits.
    pub fn new(scopes: &ScopeSource, limits: Limits) -> Self {
        // Until the connection opens on its own budget, its queues hold
        // nothing and can take nothing.
        let none = Budget::new(0);
        Self {
            scopes: scopes.clone(),
            limits,
            phase: Phase::Opening,
            input: None,
            stall: Armed::default(),
            peer_ended: false,
            codec: InputState::new(limits, &none),
            held: None,
            reading: Reading::Idle,
            block: None,
            heads: None,
            small: None,
            spare: None,
            encoder: hpack::Encoder::new(0),
            streams: Slots::new(scopes, 0),
            ids: ChargedVec::new(&none, 0),
            resets: ChargedDeque::new(&none, 0),
            recv_window: WINDOW,
            windowed_bytes: 0,
            uncredited: 0,
            credit_due: ChargedVec::new(&none, 0),
            send_window: WINDOW,
            initial: WINDOW,
            frame: wire::DEFAULT_FRAME_SIZE,
            last_stream: 0,
            received_settings: false,
            awaiting_ack: true,
            continuations: 0,
            error_resets: 0,
            pending_resets: 0,
            batch: false,
            draining: false,
            shutdown_ping: None,
            shutdown_requested: false,
            goaway_last: None,
            up: ChargedDeque::new(&none, 0),
            unwritten_bytes: 0,
            sent: ChargedDeque::new(&none, 0),
            taken: 0,
            touched: ChargedVec::new(&none, 0),
            finished: ChargedVec::new(&none, 0),
            runnable: ChargedDeque::new(&none, 0),
            awaiting_window: ChargedDeque::new(&none, 0),
            dates_storage: None,
            last_words: None,
            upgrade: None,
            dates: Dates::new(None),
            nothing: none,
            #[cfg(feature = "explore")]
            control: Http2Control::Correct,
            #[cfg(feature = "explore")]
            reset_expiry: std::collections::VecDeque::new(),
            #[cfg(feature = "explore")]
            received: None,
        }
    }

    /// Keeps every byte the connection takes from below from now on, for
    /// [`exploration_received`](Self::exploration_received).
    #[cfg(feature = "explore")]
    pub fn exploration_record(&mut self) {
        self.received.get_or_insert_with(Vec::new);
    }

    /// Every byte the connection took from below since
    /// [`exploration_record`](Self::exploration_record), in order, and
    /// whether the peer's end came after them.
    ///
    /// # Panics
    ///
    /// If the exploration never asked for the bytes to be kept.
    #[cfg(feature = "explore")]
    pub fn exploration_received(&self) -> (&[u8], bool) {
        let received = self
            .received
            .as_deref()
            .expect("an exploration reads the bytes it asked to keep");
        (received, self.peer_ended)
    }

    /// Breaks one rule of the connection, for an exploration that must
    /// then find the property it keeps broken.
    #[cfg(feature = "explore")]
    pub fn exploration_control(&mut self, control: Http2Control) {
        self.control = control;
        if let Http2Control::HeaderBlocks(blocks) = control {
            self.codec.headers.exploration_control(blocks);
        }
        self.codec.reader.exploration_control(control.reader());
    }

    /// The HPACK table the client's header blocks are decoded with.
    #[cfg(feature = "explore")]
    pub fn exploration_table(&self) -> &hpack::Table {
        self.codec.headers.exploration_table()
    }

    /// Dates each response head that has no `Date` as it is framed:
    /// `start`, the world's date and time at the start of the run, plus the
    /// run's clock, one header per second shared by every stream. Without
    /// it, responses carry no `Date`. See [Dates](super#dates).
    pub fn date(mut self, start: SystemTime) -> Self {
        self.dates = Dates::new(Some(start));
        self
    }

    /// The connection an HTTP/1 `Upgrade: h2c` started: the client's
    /// `HTTP2-Settings` already apply, and `request` is stream 1, with
    /// `body`, the whole body that came with it. The client's preface
    /// comes next.
    /// Returns the protocol error for a SETTINGS value a peer may not announce.
    pub fn upgraded(
        scopes: &ScopeSource,
        limits: Limits,
        settings: &[wire::Setting],
        request: Request<()>,
        body: Option<Chunk>,
    ) -> Result<Self, wire::Error> {
        let mut h2 = Self::new(scopes, limits);
        for setting in settings {
            wire::setting_valid(*setting)?;
            h2.peer_setting(*setting)?;
        }
        h2.last_stream = 1;
        h2.upgrade = Some(Upgrade { request, body });
        Ok(h2)
    }

    /// The child credit each exchange should grant: a stream's whole
    /// receive window, so the connection never holds body bytes for a child
    /// that reads.
    pub const WINDOW: u64 = WINDOW as u64;

    /// Begins graceful shutdown: GOAWAY and a PING, then, once the PING
    /// comes back and the streams in flight are known, a final GOAWAY. The
    /// connection closes when those streams finish.
    pub fn graceful_shutdown(&mut self) {
        self.shutdown_requested = true;
    }

    /// The streams open now.
    pub fn streams(&self) -> usize {
        self.streams.len()
    }

    /// Reserves the input, dates, the small queue floor and a block for
    /// request heads. Admitting streams reserves their places.
    fn hold(&mut self, budget: &Budget) -> Option<()> {
        // The server never raises its input frame size, and its encoder's
        // table stays empty.
        self.codec = InputState::open(self.limits, budget)?;
        #[cfg(feature = "explore")]
        if let Http2Control::HeaderBlocks(blocks) = self.control {
            self.codec.headers.exploration_control(blocks);
        }
        #[cfg(feature = "explore")]
        self.codec.reader.exploration_control(self.control.reader());
        self.dates_storage = Some(budget.charge(self.dates.held())?);
        // The list of recent resets is small and bounded, so it is paid
        // for at its bound: recording a reset never needs memory.
        self.resets = ChargedDeque::with_places(budget, RESET_MAX, RESET_MAX)?;
        // Each open stream is in each list of streams at most once.
        let streams = self.limits.streams as usize;
        self.streams = Slots::with_places(&self.scopes, budget, KEEP, streams)?;
        self.ids = ChargedVec::with_places(budget, KEEP, streams)?;
        self.credit_due = ChargedVec::with_places(budget, KEEP, streams)?;
        self.touched = ChargedVec::with_places(budget, KEEP, streams)?;
        self.finished = ChargedVec::with_places(budget, KEEP, streams)?;
        self.runnable = ChargedDeque::with_places(budget, KEEP, streams)?;
        self.awaiting_window = ChargedDeque::with_places(budget, KEEP, streams)?;
        self.up = ChargedDeque::with_places(budget, KEEP, usize::MAX)?;
        self.sent = ChargedDeque::with_places(budget, KEEP, usize::MAX)?;
        // One head block, made now and given straight back, so the pool
        // keeps it: each request takes it and gives it back, and its
        // charge moves with it.
        let heads = Pool::new(budget, HEAD_SLOT, HEADS_KEPT);
        drop(heads.take(budget, 0)?);
        self.heads = Some(heads);
        // The control reserve, paid for now, so the connection can always
        // answer: its blocks come back to it once the transport has them.
        let small = Pool::new(budget, SMALL_SLOT, CONTROL);
        if !small.reserve_control(budget, CONTROL) {
            return None;
        }
        self.small = Some(small);
        // The first stream's queues, with the places each keeps.
        self.spare = Some((
            ChargedDeque::with_places(budget, KEEP, usize::MAX)?,
            ChargedDeque::with_places(budget, KEEP, usize::MAX)?,
        ));
        Some(())
    }

    fn open(&mut self, env: &mut Env<'_, Report, Timer>) {
        self.phase = Phase::Open;
        if self.hold(env.budget()).is_none() {
            // Nothing is queued: the connection ends without a word.
            self.phase = Phase::Closing;
            return;
        }
        let last_words = true;
        #[cfg(feature = "explore")]
        let last_words = last_words && self.control != Http2Control::PaysNoLastWords;
        if last_words {
            self.last_words = env.budget().charge(LAST_WORDS);
            if self.last_words.is_none() {
                return self.over_budget(env);
            }
        }
        // SETTINGS_MAX_CONCURRENT_STREAMS and SETTINGS_MAX_HEADER_LIST_SIZE.
        let mut settings = [0; 12];
        settings[..6].copy_from_slice(&setting(3, self.limits.streams));
        let list = self.limits.head.head.min(u32::MAX as usize) as u32;
        settings[6..].copy_from_slice(&setting(6, list));
        if !self.control(env, 4, 0, &settings) {
            return;
        }
        // The acknowledgment is due within the head timeout. With no time
        // at all, it is late already.
        let at = env.now() + self.limits.header_timeout;
        if at <= env.now() {
            return self.settings_timeout(env);
        }
        #[cfg(feature = "explore")]
        if self.control == Http2Control::SetsNoDeadline {
            return;
        }
        let _ = env.arm(Timer::Deadline, at);
        if let Some(Upgrade { request, body }) = self.upgrade.take() {
            self.open_upgraded(env, &request, body);
        }
    }

    /// The client did not acknowledge the server's SETTINGS in time.
    fn settings_timeout(&mut self, env: &mut Env<'_, Report, Timer>) {
        self.fail(
            env,
            problem(
                ErrorCode::SettingsTimeout,
                "SETTINGS acknowledgment timed out",
            ),
        );
    }

    /// Resets each stream whose response has waited the write timeout for
    /// the client's window with nothing sent, and arms [`Timer::Stalled`]
    /// for the next such wait to run out, if one is under way. Returns
    /// whether a stream was reset.
    fn settle_stalls(&mut self, env: &mut Env<'_, Report, Timer>) -> bool {
        let now = env.now();
        let mut reset = false;
        // The client's other streams go on.
        while let Some(id) = self.stalled(now) {
            self.write_reset(env, id, ErrorCode::Cancel);
            reset = true;
        }
        // Every wait still under way runs out later than now.
        let next = self
            .ids
            .iter()
            .filter_map(|&(_, child)| self.streams.get(child)?.response.stalled_since)
            .min()
            .map(|since| since + self.limits.write_timeout);
        // The stall timer has only to fire no later than the next stall
        // ([`Armed`]): when it fires early, the stall it was armed for has
        // moved later or gone, and this arms the next.
        match next {
            Some(at) => {
                let _ = self.stall.by(env, Timer::Stalled, at);
            }
            None => self.stall.disarm(env, &Timer::Stalled),
        }
        reset
    }

    /// Opens stream 1 for the request an HTTP/1 `Upgrade: h2c` brought,
    /// with its head written into a block charged as it is written. The
    /// request came whole over HTTP/1: stream 1 is half closed from the
    /// client's side (RFC 7540 section 3.2).
    fn open_upgraded(
        &mut self,
        env: &mut Env<'_, Report, Timer>,
        request: &Request<()>,
        body: Option<Chunk>,
    ) {
        let budget = env.budget();
        let mut fields = Fields::new();
        let uri = request.uri();
        fields.push(budget, b":method", request.method().as_str().as_bytes());
        fields.push(budget, b":scheme", b"http");
        if let Some(authority) = uri.authority() {
            fields.push(budget, b":authority", authority.as_str().as_bytes());
        }
        let path = uri.path_and_query().map_or("/", |p| p.as_str());
        fields.push(budget, b":path", path.as_bytes());
        for (name, value) in request.headers() {
            if !connection_specific(name.as_str().as_bytes()) {
                fields.push(budget, name.as_str().as_bytes(), value.as_bytes());
            }
        }
        let ended = body.is_none();
        let head = match request_head(fields, self.limits) {
            Some(head) if head.fields().refused() == 0 => head,
            _ => {
                self.write_reset(env, 1, ErrorCode::RefusedStream);
                return;
            }
        };
        let opening = Opening {
            head,
            ended,
            at: env.now(),
        };
        let admitted = self.admit(env, 1, opening, ended).is_ok();
        if let Some((_, stream)) = find(&self.ids, &mut self.streams, 1) {
            stream.receive.closed = true;
        }
        if admitted && let Some(mut chunk) = body {
            let Some((_, stream)) = find(&self.ids, &mut self.streams, 1) else {
                return;
            };
            if !stream.receive.body(chunk.len(), true) {
                if let Err(error) = self.reset(env, 1, ErrorCode::ProtocolError) {
                    self.fail(env, error);
                }
                return;
            }
            if chunk.repay(env.budget()) {
                // The body came over HTTP/1, outside the receive windows.
                let windowed = false;
                #[cfg(feature = "explore")]
                let windowed = windowed || self.control == Http2Control::HoldsUpgradeBody;
                self.deliver_body(env, 1, chunk, windowed);
            } else {
                self.overflow(env, 1, chunk.len() as u64);
            }
            if let Err(error) = self.end_request(env, 1, None) {
                self.fail(env, error);
            }
        }
    }

    // -----------------------------------------------------------------------
    // Output

    /// Queues output bytes, charged before they were allocated, for
    /// `stream` (0 for the connection). Past the budget, the connection
    /// ends. Returns whether they were queued.
    fn queue(
        &mut self,
        env: &mut Env<'_, Report, Timer>,
        chunk: Chunk,
        stream: u32,
        body: u64,
        end: bool,
    ) -> bool {
        self.push_piece(env, piece(chunk, stream, body, end, false))
    }

    /// Queues the rest of the frame queued last: a DATA frame's payload
    /// behind its header.
    fn queue_continuation(
        &mut self,
        env: &mut Env<'_, Report, Timer>,
        chunk: Chunk,
        stream: u32,
        body: u64,
    ) -> bool {
        self.push_piece(env, piece(chunk, stream, body, false, true))
    }

    fn push_piece(&mut self, env: &mut Env<'_, Report, Timer>, piece: Piece) -> bool {
        // Once the connection is closing, its last frame is queued: a
        // GOAWAY for an error ends the connection (RFC 9113 section 5.4.1).
        let closing = self.phase != Phase::Open;
        #[cfg(feature = "explore")]
        let closing = closing && self.control != Http2Control::QueuesWhileClosing;
        if closing {
            return false;
        }
        let bytes = piece.bytes as usize;
        // A place stays free behind every piece for the last GOAWAY.
        let places = 2;
        #[cfg(feature = "explore")]
        let places = if self.control == Http2Control::KeepsNoPlaceForGoaway {
            1
        } else {
            places
        };
        if !self.sent.reserve(places) || self.sent.push_back(piece).is_err() {
            self.over_budget(env);
            return false;
        }
        self.unwritten_bytes += bytes;
        true
    }

    /// A block for `len` bytes of output, charged to `budget` at its full
    /// size: one of the connection's small blocks or head blocks when it
    /// fits one, and an allocation of its own otherwise. A `control` block
    /// the budget refuses comes from the control reserve while it lasts.
    /// `None` when there is no room.
    fn block(&self, budget: &Budget, len: usize, control: bool) -> Option<Chunk> {
        if len <= SMALL_SLOT
            && let Some(small) = &self.small
        {
            let taken = small.take(budget, 0);
            return taken.or_else(|| control.then(|| small.take_control(0)).flatten());
        }
        if len <= HEAD_SLOT
            && let Some(block) = self.heads.as_ref().and_then(|heads| heads.take(budget, 0))
        {
            return Some(block);
        }
        Chunk::block(budget, 0, len)
    }

    /// Writes the frame `header` begins, with `payload`, into one block for
    /// the transport: the frame of stream `header.stream` (0 for the
    /// connection) that carries `body` bytes of its body and, with `end`,
    /// its end. A `control` frame goes out whatever the budget says while
    /// the control reserve lasts. Past the budget otherwise, the connection
    /// ends. Returns whether it was queued.
    fn frame(
        &mut self,
        env: &mut Env<'_, Report, Timer>,
        header: FrameHeader,
        payload: &[u8],
        body: u64,
        end: bool,
        control: bool,
    ) -> bool {
        let Some(block) = self.framed(env.budget(), header, payload, control) else {
            self.over_budget(env);
            return false;
        };
        self.queue(env, block, header.stream, body, end)
    }

    /// The frame `header` begins, with `payload`, written into one block
    /// charged to `budget` (see [`block`](Self::block)). `None` when there
    /// is no room for it.
    fn framed(
        &self,
        budget: &Budget,
        header: FrameHeader,
        payload: &[u8],
        control: bool,
    ) -> Option<Chunk> {
        let head = header.to_array().ok()?;
        let mut block = self.block(budget, wire::HEADER_LEN + payload.len(), control)?;
        let written = block.extend_within(&head).and(block.extend_within(payload));
        debug_assert!(written.is_ok(), "a block has room for its frame");
        Some(block)
    }

    /// A frame of the connection's own, of `kind` and `flags`, with
    /// `payload`: one that goes out whatever the budget says while the
    /// control reserve lasts.
    fn control(
        &mut self,
        env: &mut Env<'_, Report, Timer>,
        kind: u8,
        flags: u8,
        payload: &[u8],
    ) -> bool {
        self.stream_control(env, kind, flags, 0, payload)
    }

    /// A control frame on `stream`.
    fn stream_control(
        &mut self,
        env: &mut Env<'_, Report, Timer>,
        kind: u8,
        flags: u8,
        stream: u32,
        payload: &[u8],
    ) -> bool {
        let header = FrameHeader {
            length: payload.len(),
            kind,
            flags,
            stream,
        };
        self.frame(env, header, payload, 0, false, true)
    }

    fn goaway(&mut self, env: &mut Env<'_, Report, Timer>, code: ErrorCode, last: u32) {
        let kept = last.min(self.goaway_last.unwrap_or(wire::MAX_WINDOW));
        #[cfg(feature = "explore")]
        let kept = if self.control == Http2Control::GoawayGrows {
            last
        } else {
            kept
        };
        let last = kept;
        self.goaway_last = Some(last);
        self.control(env, 7, 0, &goaway_payload(last, code));
    }

    /// Ends the connection for `error`: GOAWAY, then the end.
    fn fail(&mut self, env: &mut Env<'_, Report, Timer>, error: wire::Error) {
        env.report(Report::Failed(error));
        #[cfg(feature = "explore")]
        if self.control == Http2Control::FailsWithoutGoaway {
            return self.close(env);
        }
        self.finish(env, error.code);
    }

    /// Ends the connection once what is queued is written. Every exchange
    /// still open is told the connection is gone, and its timers go.
    fn close(&mut self, env: &mut Env<'_, Report, Timer>) {
        if matches!(self.phase, Phase::Closing | Phase::Closed) {
            return;
        }
        self.stall.disarm(env, &Timer::Stalled);
        env.disarm_where(|_| true);
        let end_all = true;
        #[cfg(feature = "explore")]
        let end_all = end_all && self.control != Http2Control::LeavesStreamsOnClose;
        if end_all {
            self.end_all();
        }
        self.resets.clear();
        self.resets.shrink_to(0);
        let stop_reading = true;
        #[cfg(feature = "explore")]
        let stop_reading = stop_reading && self.control != Http2Control::ReadsWhileClosing;
        if stop_reading {
            self.input = None;
            self.held = None;
            self.block = None;
        }
        // The end goes behind what is queued (see `take_command`).
        self.phase = Phase::Closing;
    }

    /// Every stream still open ends: its exchange is told the connection
    /// is gone, and nothing waits for a turn or for credit.
    fn end_all(&mut self) {
        self.runnable.clear();
        self.awaiting_window.clear();
        self.credit_due.clear();
        while let Some(&(id, _)) = self.ids.first() {
            self.end_stream(id, Ending::Gone);
        }
    }

    /// The connection holds more than its budget allows: nothing more is
    /// written but GOAWAY with `ENHANCE_YOUR_CALM`, which was paid for at
    /// the start, and it ends.
    fn over_budget(&mut self, env: &mut Env<'_, Report, Timer>) {
        if matches!(self.phase, Phase::Closing | Phase::Closed) {
            return;
        }
        env.report(Report::Budget);
        // What the transport has not taken is dropped, except the rest of
        // a frame whose start it took: GOAWAY must begin a frame of its
        // own. Bytes the transport took keep their pieces, so the
        // completions still to come count against them.
        let first = self.taken;
        let keep = usize::from(self.sent.get(first).is_some_and(|piece| piece.continues));
        #[cfg(feature = "explore")]
        let keep = if self.control == Http2Control::DropsTakenFramesPayload {
            0
        } else {
            keep
        };
        for piece in self.sent.drain(first + keep..) {
            self.unwritten_bytes -= piece.bytes as usize;
        }
        self.finish(env, ErrorCode::EnhanceYourCalm);
    }

    /// Terminal errors use the reserved final frame, so a refusal already
    /// queued for a stream does not lose its place to another allocation.
    fn finish(&mut self, env: &mut Env<'_, Report, Timer>, code: ErrorCode) {
        let recorded = self.last_stream;
        // As the code was: a stream counted as the last once its header
        // block began, read whole or not.
        #[cfg(feature = "explore")]
        let recorded = match &self.block {
            Some(block) if self.control == Http2Control::RecordsLastAtBegin => {
                recorded.max(block.stream)
            }
            _ => recorded,
        };
        let last_stream = recorded.min(self.goaway_last.unwrap_or(wire::MAX_WINDOW));
        #[cfg(feature = "explore")]
        let last_stream = if self.control == Http2Control::EndingGoawayGrows {
            recorded
        } else {
            last_stream
        };
        if let Some(charge) = self.last_words.take() {
            let goaway = wire::GoAway {
                flags: 0,
                last_stream,
                code: code as u32,
                debug: Vec::new(),
            };
            let mut bytes = ChargedBytes::from_charge(charge);
            if bytes.fill(|bytes| goaway.write(bytes)).is_ok() {
                // The place every other piece left free takes it.
                let len = bytes.len();
                let goaway = piece(Chunk::from(bytes), 0, 0, false, false);
                if self.sent.push_back(goaway).is_ok() {
                    self.unwritten_bytes += len;
                }
            }
        }
        self.close(env);
    }

    /// Resets stream `id`, open or new, and ignores its late frames. Not an
    /// error of the client's: it does not count toward the reset limit.
    fn write_reset(&mut self, env: &mut Env<'_, Report, Timer>, id: u32, code: ErrorCode) {
        self.end_stream(id, Ending::Reset(code));
        self.write_rst(env, id, code);
        self.remember(env, id);
    }

    /// Puts stream `id` in the reset list. The client may have sent frames
    /// on the stream before it saw the reset; they are discarded however
    /// late they come (RFC 9113 section 5.1, which advises against a timer
    /// for this). A closed connection reads no more frames to ignore. The
    /// list has places for its most, paid for at the start: once full, it
    /// forgets its oldest stream for this one.
    #[cfg_attr(not(feature = "explore"), allow(unused_variables))]
    fn remember(&mut self, env: &mut Env<'_, Report, Timer>, id: u32) {
        if self.phase != Phase::Open || self.listed(id) {
            return;
        }
        let most = RESET_MAX;
        #[cfg(feature = "explore")]
        let most = if self.control == Http2Control::ResetListOfOne {
            1
        } else {
            most
        };
        if self.resets.len() >= most {
            self.resets.pop_front();
            #[cfg(feature = "explore")]
            self.reset_expiry.pop_front();
        }
        let _ = self.resets.push_back(id);
        #[cfg(feature = "explore")]
        if self.control == Http2Control::ForgetsResetsAfterASecond {
            let at = env.now() + std::time::Duration::from_secs(1);
            if self.reset_expiry.is_empty() {
                let _ = env.arm(Timer::ResetExpiry, at);
            }
            self.reset_expiry.push_back(at);
        }
    }

    /// Queues RST_STREAM for stream `id`.
    fn write_rst(&mut self, env: &mut Env<'_, Report, Timer>, id: u32, code: ErrorCode) {
        self.stream_control(env, 3, 0, id, &(code as u32).to_be_bytes());
    }

    /// Resets stream `id` for the client's error. Too many such resets end
    /// the connection.
    fn reset(
        &mut self,
        env: &mut Env<'_, Report, Timer>,
        id: u32,
        code: ErrorCode,
    ) -> Result<(), wire::Error> {
        self.write_reset(env, id, code);
        self.client_error()
    }

    /// Resets stream `id`, closed already, for the client's error: a frame
    /// the RFC answers with a stream error even on a closed stream
    /// (sections 6.1 and 6.3). The stream is not remembered: the client
    /// has no frames in flight that this reset would excuse, so it stays
    /// closed as it was (section 5.1).
    fn reset_closed(
        &mut self,
        env: &mut Env<'_, Report, Timer>,
        id: u32,
        code: ErrorCode,
    ) -> Result<(), wire::Error> {
        self.write_rst(env, id, code);
        #[cfg(feature = "explore")]
        if self.control == Http2Control::RemembersClosedResets {
            self.remember(env, id);
        }
        self.client_error()
    }

    /// Counts a refusal for the client's error. Too many end the connection.
    fn client_error(&mut self) -> Result<(), wire::Error> {
        self.error_resets += 1;
        if self.error_resets > ERROR_RESET_MAX {
            return Err(problem(
                ErrorCode::EnhanceYourCalm,
                "too many local error resets",
            ));
        }
        Ok(())
    }

    /// Whether the server reset stream `id` and ignores its late frames.
    fn ignored(&self, id: u32) -> bool {
        #[cfg(feature = "explore")]
        if self.control == Http2Control::JudgesResetStreams {
            return false;
        }
        self.listed(id)
    }

    /// Whether stream `id` is in the reset list.
    fn listed(&self, id: u32) -> bool {
        self.resets.iter().any(|&s| s == id)
    }

    /// Whether stream `id` is open.
    fn is_open(&self, id: u32) -> bool {
        self.ids.binary_search_by_key(&id, |&(id, _)| id).is_ok()
    }

    // -----------------------------------------------------------------------
    // Children

    /// Opens stream `id`'s child with `opening`, or refuses the stream
    /// when its state does not fit the budget.
    fn admit(
        &mut self,
        env: &mut Env<'_, Report, Timer>,
        id: u32,
        mut opening: Opening,
        ended: bool,
    ) -> Result<(), wire::Error> {
        let content_remaining = opening.head.content_length();
        if ended && content_remaining.is_some_and(|remaining| remaining != 0) {
            return self.reset(env, id, ErrorCode::ProtocolError);
        }
        // Places for its first two events and, from now on, for the event
        // that ends it; and its place in every list of streams.
        let streams = self.streams.len() + 1;
        let room = self.up.reserve(2 + streams)
            && self.ids.reserve(1)
            && self
                .credit_due
                .reserve(streams.saturating_sub(self.credit_due.len()))
            && self
                .touched
                .reserve(streams.saturating_sub(self.touched.len()))
            && self
                .finished
                .reserve(streams.saturating_sub(self.finished.len()))
            && self
                .runnable
                .reserve(streams.saturating_sub(self.runnable.len()))
            && self
                .awaiting_window
                .reserve(streams.saturating_sub(self.awaiting_window.len()));
        if !room {
            // No room in the budget: refused, not the client's error.
            self.write_reset(env, id, ErrorCode::RefusedStream);
            return Ok(());
        }
        // The stream's queues charge their storage as they grow: the pair
        // the last stream left, or a new pair with none.
        let (pending, queue) = self.spare.take().unwrap_or_else(|| {
            let budget = env.budget();
            (
                ChargedDeque::new(budget, usize::MAX),
                ChargedDeque::new(budget, usize::MAX),
            )
        });
        let stream = Stream {
            id,
            accepted: false,
            receive: Receive {
                content_remaining,
                closed: ended,
                window: WINDOW,
                credit_due: false,
            },
            delivery: Delivery {
                pending,
                windowed_bytes: 0,
                unwindowed_bytes: 0,
                credit_bytes: 0,
                peak_credit_bytes: 0,
                credited: false,
                overflow: Overflow::None,
                end: RequestEnd::Open,
            },
            response: Response {
                window: self.initial,
                credit_bytes: SEND_CREDIT,
                queue,
                queued_bytes: 0,
                written_bytes: 0,
                stalled_since: None,
                reply: Reply::Waiting,
                turn: Turn::Idle,
            },
        };
        // Its slot is charged as the slots grow; past the budget or the
        // limit, the stream is refused.
        let Ok(child) = self.streams.insert(stream) else {
            // Past the budget or the limit: refused, not the client's
            // error.
            self.write_reset(env, id, ErrorCode::RefusedStream);
            return Ok(());
        };
        let child_id = child.id();
        // New streams come in ascending order, so the index stays sorted;
        // its place was reserved above.
        let indexed = self.ids.push((id, child_id)).is_ok();
        debug_assert!(indexed, "the index has a place for every open stream");
        opening.ended = ended;
        self.uncredited += 1;
        // The next release takes the stream in.
        self.credit_may_be_due(id);
        // Reserved above: neither refuses.
        if self.push_up(env, MuxEvent::Opened(child, opening, SEND_CREDIT)) {
            self.push_up(env, MuxEvent::Credit(child_id, SEND_CREDIT));
        }
        Ok(())
    }

    /// Queues `event` for the children, keeping a free place for each open
    /// stream's end. Past the budget, the connection ends. Returns whether
    /// it was queued.
    fn push_up(
        &mut self,
        env: &mut Env<'_, Report, Timer>,
        event: MuxEvent<HttpExchange, Top, Opening>,
    ) -> bool {
        if !self.up.reserve(1 + self.streams.len()) || self.up.push_back(event).is_err() {
            self.over_budget(env);
            return false;
        }
        true
    }

    /// Stream `id`'s receive credit may be due at the next release.
    fn credit_may_be_due(&mut self, id: u32) {
        if let Some((_, stream)) = find(&self.ids, &mut self.streams, id) {
            due(&mut self.credit_due, id, &mut stream.receive);
        }
    }

    /// Puts stream `id` in line to send, if it has a frame its window lets
    /// it send and is not in line already.
    fn schedule(&mut self, id: u32) {
        let windowed = self.windowed();
        if let Some((_, stream)) = find(&self.ids, &mut self.streams, id) {
            schedule(&mut self.runnable, id, &mut stream.response, windowed);
        }
    }

    /// Whether a stream's own send window holds back its DATA: always,
    /// but where an exploration breaks the rule.
    fn windowed(&self) -> bool {
        #[cfg(feature = "explore")]
        if self.control == Http2Control::SendsPastStreamWindow {
            return false;
        }
        true
    }

    /// Sends stream `id`'s child body bytes, in order behind what waits for
    /// its credit. `windowed` bytes came in DATA frames, within the receive
    /// windows; the others are the body an `Upgrade: h2c` request brought
    /// over HTTP/1. Bytes the stream's queue cannot hold overflow.
    fn deliver_body(
        &mut self,
        env: &mut Env<'_, Report, Timer>,
        id: u32,
        chunk: Chunk,
        windowed: bool,
    ) {
        let Some((_, stream)) = find(&self.ids, &mut self.streams, id) else {
            return;
        };
        let delivery = &mut stream.delivery;
        let len = chunk.len();
        match delivery.pending.push_back(chunk) {
            Ok(()) if windowed => {
                delivery.windowed_bytes += len as u32;
                self.windowed_bytes += len as u64;
            }
            Ok(()) => delivery.unwindowed_bytes += len as u64,
            Err(_) => delivery.overflow = Overflow::Dropped(len as u64),
        }
        self.forward(env, id);
    }

    /// The connection cannot hold the next `dropped` bytes of stream
    /// `id`'s body: it drops them and the rest of the body, and the child
    /// hears so.
    fn overflow(&mut self, env: &mut Env<'_, Report, Timer>, id: u32, dropped: u64) {
        if let Some((_, stream)) = find(&self.ids, &mut self.streams, id)
            && matches!(stream.delivery.overflow, Overflow::None)
        {
            stream.delivery.overflow = Overflow::Dropped(dropped);
        }
        self.forward(env, id);
    }

    /// Stream `id`'s request ended, with `trailers` if it had them.
    fn end_request(
        &mut self,
        env: &mut Env<'_, Report, Timer>,
        id: u32,
        trailers: Option<RequestTrailers>,
    ) -> Result<(), wire::Error> {
        if let Some((_, stream)) = find(&self.ids, &mut self.streams, id) {
            if !stream.receive.body(0, true) {
                return self.reset(env, id, ErrorCode::ProtocolError);
            }
            stream.delivery.end = RequestEnd::Ended(trailers);
        }
        self.forward(env, id);
        Ok(())
    }

    /// Moves what waits for stream `id`'s credit up, as far as it goes. A
    /// body piece larger than the credit goes up in part: the child's
    /// credit may never cover it whole. The overflow and the end follow
    /// the body, and need no credit. Past the budget, the connection ends.
    fn forward(&mut self, env: &mut Env<'_, Report, Timer>, id: u32) {
        let open = self.streams.len();
        let Some((child, stream)) = find(&self.ids, &mut self.streams, id) else {
            return;
        };
        let delivery = &mut stream.delivery;
        let mut moved = false;
        let mut refused = false;
        while delivery.credit_bytes > 0
            && let Some(front) = delivery.pending.front_mut()
        {
            // The event's place comes first, so a refusal takes nothing.
            if !self.up.reserve(1 + open) {
                refused = true;
                break;
            }
            let n = (front.len() as u64).min(delivery.credit_bytes);
            #[cfg(feature = "explore")]
            if self.control == Http2Control::MovesWholeEvents && n < front.len() as u64 {
                break;
            }
            let chunk = if n == front.len() as u64 {
                delivery.pending.pop_front().expect("a pending chunk")
            } else {
                front.split_to(n as usize)
            };
            delivery.credit_bytes -= n;
            let unwindowed = n.min(delivery.unwindowed_bytes);
            delivery.unwindowed_bytes -= unwindowed;
            delivery.windowed_bytes -= (n - unwindowed) as u32;
            self.windowed_bytes -= n - unwindowed;
            moved = true;
            let data = MuxEvent::Child(child, ExchangeEvent::Data(chunk));
            if self.up.push_back(data).is_err() {
                refused = true;
                break;
            }
        }
        trim(&mut delivery.pending, KEEP);
        // The child's credit and the bytes held changed.
        if moved {
            due(&mut self.credit_due, id, &mut stream.receive);
        }
        if refused {
            return self.over_budget(env);
        }
        let delivery = &mut stream.delivery;
        if !delivery.pending.is_empty() {
            return;
        }
        let overflow = match delivery.overflow {
            Overflow::Dropped(dropped) => {
                delivery.overflow = Overflow::Told;
                Some(ExchangeEvent::Overflow(dropped))
            }
            _ => None,
        };
        let end = match std::mem::replace(&mut delivery.end, RequestEnd::Told) {
            RequestEnd::Ended(trailers) => {
                Some(trailers.map_or(ExchangeEvent::End, ExchangeEvent::Trailers))
            }
            other => {
                delivery.end = other;
                None
            }
        };
        for event in overflow.into_iter().chain(end) {
            if !self.push_up(env, MuxEvent::Child(child, event)) {
                return;
            }
        }
    }

    /// Stream `id` is over: its child hears why, and its number is free.
    fn end_stream(&mut self, id: u32, why: Ending) {
        let Ok(at) = self.ids.binary_search_by_key(&id, |&(id, _)| id) else {
            return;
        };
        let (_, child) = self.ids.remove(at).expect("a place found in the index");
        let Some(stream) = self.streams.remove(child) else {
            return;
        };
        // As the code would be with the slot kept: an empty stream holds
        // it, which no identifier finds.
        #[cfg(feature = "explore")]
        if self.control == Http2Control::KeepsEndedStreamsSlot {
            let kept = Stream::exploration_husk(id, &self.nothing);
            let _ = self.streams.insert(kept);
        }
        // What it held is dropped: its credit may be due.
        let due = stream.delivery.windowed_bytes > 0;
        #[cfg(feature = "explore")]
        let due = due && self.control != Http2Control::NoReleaseOnEnd;
        self.batch |= due;
        self.windowed_bytes -= u64::from(stream.delivery.windowed_bytes);
        self.uncredited -= usize::from(!stream.delivery.credited);
        if stream.receive.credit_due {
            self.credit_due.retain(|&due| due != id);
        }
        match stream.response.turn {
            Turn::Idle => {}
            Turn::Runnable => self.runnable.retain(|&next| next != id),
            Turn::AwaitingWindow => self.awaiting_window.retain(|&next| next != id),
        }
        let closed = MuxEvent::Child(
            child,
            ExchangeEvent::Closed {
                why,
                written: stream.response.written_bytes,
            },
        );
        // The place kept for this stream's end since it opened takes it.
        let told = self.up.push_back(closed).is_ok();
        debug_assert!(told, "a place is kept for each open stream's end");
        // Its queues, emptied and back to the places they keep, wait for
        // the next stream, unless a pair with as many places waits already:
        // one pair is kept, the one that saves the next stream the most.
        let (mut pending, mut queue) = (stream.delivery.pending, stream.response.queue);
        let places = |(pending, queue): &(ChargedDeque<Chunk>, ChargedDeque<Chunk>)| {
            pending.places() + queue.places()
        };
        pending.clear();
        queue.clear();
        pending.shrink_to(KEEP);
        queue.shrink_to(KEEP);
        let pair = (pending, queue);
        if self
            .spare
            .as_ref()
            .is_none_or(|spare| places(spare) < places(&pair))
        {
            self.spare = Some(pair);
        }
        if self.streams.is_empty() {
            self.streams.shrink_to(KEEP);
        }
    }

    // -----------------------------------------------------------------------
    // Input

    /// Finds the stream a client HEADERS on stream `id` lands on. One on an
    /// even stream, a stream that ended, or one below an identifier already
    /// used ends the connection.
    fn headers_on(&self, id: u32) -> Result<HeadersOn, wire::Error> {
        let even = id & 1 == 0;
        #[cfg(feature = "explore")]
        let even = even && self.control != Http2Control::OpensEvenStreams;
        if even {
            return Err(problem(
                ErrorCode::ProtocolError,
                "client opened an even stream",
            ));
        }
        if self.ignored(id) {
            return Ok(HeadersOn::Reset);
        }
        if self.is_open(id) {
            return Ok(HeadersOn::Open);
        }
        let used = id <= self.last_stream;
        #[cfg(feature = "explore")]
        let used = used && self.control != Http2Control::OpensBelowLastStream;
        if used {
            // A stream that ended, or one below an identifier already used
            // (RFC 9113 sections 5.1 and 5.1.1): either is a connection
            // error, and, as in h2, the two are not told apart.
            return Err(problem(
                ErrorCode::ProtocolError,
                "HEADERS on a closed stream",
            ));
        }
        Ok(HeadersOn::New)
    }

    /// Handles one step of input. A step that waits for memory comes back,
    /// to be handled again before anything after it.
    fn step(
        &mut self,
        env: &mut Env<'_, Report, Timer>,
        read: Read,
    ) -> Result<Option<Read>, wire::Error> {
        match read {
            Read::Preface => {}
            Read::Refused {
                header,
                error,
                scope,
                ..
            } => self.refused(env, header, error, scope)?,
            Read::Begin(begin) => self.begin(env, begin)?,
            Read::Setting(setting) => {
                if self.reading == Reading::Settings {
                    self.peer_setting(setting)?;
                }
            }
            Read::Content(piece) => return Ok(self.content(env, piece)?.map(Read::Content)),
            Read::End(header) => return self.end(env, header),
        }
        Ok(None)
    }

    /// A frame the reader refused.
    fn refused(
        &mut self,
        env: &mut Env<'_, Report, Timer>,
        header: FrameHeader,
        error: wire::Error,
        scope: wire::ErrorScope,
    ) -> Result<(), wire::Error> {
        if scope == wire::ErrorScope::Connection {
            return Err(error);
        }
        // PRIORITY may name a stream in any state (RFC 9113 section 6.3),
        // so a bad one resets just that stream. RST_STREAM may not name an
        // idle stream (section 6.4), so there it ends the connection
        // instead, as section 5.4.1 allows.
        let priority = header.kind == 2;
        let idle = header.stream > self.last_stream || header.stream & 1 == 0;
        #[cfg(feature = "explore")]
        let ignore = priority && self.control == Http2Control::IgnoresMalformedPriority;
        #[cfg(not(feature = "explore"))]
        let ignore = false;
        #[cfg(feature = "explore")]
        let ignore =
            ignore || (header.kind == 8 && self.control == Http2Control::IgnoresZeroIncrement);
        if !self.received_settings || self.codec.headers.pending() || (!priority && idle) {
            Err(problem(
                ErrorCode::ProtocolError,
                "invalid frame on an idle stream or inside headers",
            ))
        } else if ignore {
            Ok(())
        } else if idle {
            Err(error)
        } else if self.ignored(header.stream) {
            // The server reset this stream a moment ago, so it ignores the
            // stream's late frames (section 5.1).
            Ok(())
        } else if self.is_open(header.stream) {
            self.reset(env, header.stream, error.code)
        } else if priority {
            self.reset_closed(env, header.stream, error.code)
        } else {
            Ok(())
        }
    }

    /// A frame begins: what it says is checked and acted on, and its
    /// content, if any, has somewhere to go.
    fn begin(&mut self, env: &mut Env<'_, Report, Timer>, begin: Begin) -> Result<(), wire::Error> {
        self.reading = Reading::Idle;
        let early = !self.received_settings
            && !matches!(&begin, Begin::Settings { header } if header.flags & 1 == 0);
        #[cfg(feature = "explore")]
        let early = early && self.control != Http2Control::ActsBeforeSettings;
        if early {
            return Err(problem(
                ErrorCode::ProtocolError,
                "first frame is not SETTINGS",
            ));
        }
        if matches!(begin, Begin::Continuation { .. }) {
            self.continuations += 1;
            let minimum = (self.limits.head.head / wire::DEFAULT_FRAME_SIZE).max(1);
            let suspicious = self.continuations > minimum.saturating_add(minimum >> 2).max(5);
            #[cfg(feature = "explore")]
            let suspicious = suspicious && self.control != Http2Control::TakesEveryContinuation;
            if suspicious {
                return Err(problem(
                    ErrorCode::EnhanceYourCalm,
                    "too many continuation frames",
                ));
            }
        } else {
            self.continuations = 0;
            // A header block admits nothing but its own CONTINUATION
            // until it ends (RFC 9113 section 6.10).
            let interleaved = self.codec.headers.pending();
            #[cfg(feature = "explore")]
            let interleaved = interleaved
                && self.control
                    != Http2Control::HeaderBlocks(wire::HeaderBlocksControl::TakesInterleaved);
            if interleaved {
                return Err(problem(
                    ErrorCode::ProtocolError,
                    "interleaved header block",
                ));
            }
        }
        match begin {
            Begin::Data { header, len } => self.data(env, header, len)?,
            Begin::Headers {
                header,
                priority,
                len,
            } => {
                let read = self.codec.headers.begin(header, None, len)?;
                let self_dependent = priority.is_some_and(|p| p.stream == header.stream);
                #[cfg(feature = "explore")]
                let self_dependent =
                    self_dependent && self.control != Http2Control::TakesSelfDependentHeaders;
                self.block = Some(Block {
                    stream: read.stream,
                    end: read.end,
                    self_dependent,
                    whole: None,
                });
                self.reading = Reading::Block;
            }
            Begin::Continuation { header } => {
                self.codec.headers.begin(header, None, header.length)?;
                self.reading = Reading::Block;
            }
            #[cfg(feature = "explore")]
            Begin::PushPromise { .. } if self.control == Http2Control::IgnoresPushPromise => {}
            Begin::PushPromise { .. } => {
                return Err(problem(
                    ErrorCode::ProtocolError,
                    "client sent PUSH_PROMISE",
                ));
            }
            Begin::Settings { header } if header.flags & 1 != 0 => {
                #[cfg(feature = "explore")]
                if !self.awaiting_ack && self.control == Http2Control::IgnoresUnexpectedAck {
                    return Ok(());
                }
                let unexpected = !self.awaiting_ack;
                #[cfg(feature = "explore")]
                let unexpected = unexpected || self.control == Http2Control::RefusesAwaitedAck;
                if unexpected {
                    return Err(problem(
                        ErrorCode::ProtocolError,
                        "unexpected SETTINGS acknowledgment",
                    ));
                }
                self.awaiting_ack = false;
                #[cfg(feature = "explore")]
                if self.control == Http2Control::KeepsDeadlineAfterAck {
                    return Ok(());
                }
                env.disarm(&Timer::Deadline);
            }
            Begin::Settings { .. } => {
                self.received_settings = true;
                self.reading = Reading::Settings;
                #[cfg(feature = "explore")]
                if self.control == Http2Control::AcksBeforeApplying {
                    self.control(env, 4, 1, &[]);
                }
            }
            Begin::Control { control, .. } => self.on_control(env, control)?,
        }
        Ok(())
    }

    /// A frame of fixed fields only.
    fn on_control(
        &mut self,
        env: &mut Env<'_, Report, Timer>,
        control: Control,
    ) -> Result<(), wire::Error> {
        match control {
            Control::WindowUpdate(update) => {
                let windowed = self.windowed();
                if update.stream == 0 {
                    let window = grown(self.send_window, update.increment);
                    #[cfg(feature = "explore")]
                    let window = window.or_else(|| {
                        (self.control == Http2Control::TakesConnectionCreditPastMaximum)
                            .then(|| self.send_window.wrapping_add(update.increment as i32))
                    });
                    self.send_window = window.ok_or_else(|| {
                        problem(ErrorCode::FlowControlError, "connection window overflow")
                    })?;
                    if self.send_window > 0 {
                        // The streams that waited for it take their turns again.
                        while let Some(id) = self.awaiting_window.pop_front() {
                            // It has a place there, as every open stream has.
                            if let Some((_, stream)) = find(&self.ids, &mut self.streams, id) {
                                stream.response.turn = if self.runnable.push_back(id).is_ok() {
                                    Turn::Runnable
                                } else {
                                    Turn::Idle
                                };
                            }
                        }
                    }
                } else if let Some((_, stream)) = find(&self.ids, &mut self.streams, update.stream)
                {
                    let window = grown(stream.response.window, update.increment);
                    #[cfg(feature = "explore")]
                    let window = window.or_else(|| {
                        (self.control == Http2Control::TakesStreamCreditPastMaximum)
                            .then(|| stream.response.window.wrapping_add(update.increment as i32))
                    });
                    if let Some(n) = window {
                        stream.response.window = n;
                        schedule(
                            &mut self.runnable,
                            update.stream,
                            &mut stream.response,
                            windowed,
                        );
                    } else {
                        self.reset(env, update.stream, ErrorCode::FlowControlError)?;
                    }
                } else if self.idle(update.stream) {
                    return Err(problem(
                        ErrorCode::ProtocolError,
                        "window update on idle stream",
                    ));
                } else {
                    #[cfg(feature = "explore")]
                    if self.control == Http2Control::FailsUpdatesOnClosedStreams
                        && !self.listed(update.stream)
                    {
                        return Err(problem(
                            ErrorCode::StreamClosed,
                            "window update on a closed stream",
                        ));
                    }
                }
            }
            Control::Reset(reset) => {
                if self.idle(reset.stream) {
                    return Err(problem(ErrorCode::ProtocolError, "reset on idle stream"));
                }
                #[cfg(feature = "explore")]
                if self.control == Http2Control::AnswersResetWithReset && self.is_open(reset.stream)
                {
                    self.write_reset(env, reset.stream, ErrorCode::StreamClosed);
                    return Ok(());
                }
                if find(&self.ids, &mut self.streams, reset.stream)
                    .is_some_and(|(_, s)| !s.accepted)
                {
                    self.pending_resets += 1;
                    if self.pending_resets > PENDING_RESET_MAX {
                        return Err(problem(
                            ErrorCode::EnhanceYourCalm,
                            "too many pending request resets",
                        ));
                    }
                }
                let code = code_of(reset.code);
                #[cfg(feature = "explore")]
                if self.control == Http2Control::KeepsClientResetStreams {
                    return Ok(());
                }
                self.end_stream(reset.stream, Ending::Reset(code));
            }
            Control::Ping(ping) if ping.flags & 1 == 0 => {
                self.control(env, 6, 1, &ping.opaque);
            }
            Control::Ping(ping) => {
                if self.shutdown_ping == Some(ping.opaque) {
                    self.shutdown_ping = None;
                    self.draining = true;
                    self.goaway(env, ErrorCode::NoError, self.last_stream);
                }
            }
            Control::GoAway(_) => {
                self.draining = true;
                self.goaway(env, ErrorCode::NoError, self.last_stream);
            }
            #[cfg(feature = "explore")]
            Control::Priority(priority)
                if self.control == Http2Control::FailsPriorityOnIdleStreams
                    && (priority.stream > self.last_stream || priority.stream & 1 == 0) =>
            {
                return Err(problem(
                    ErrorCode::ProtocolError,
                    "priority on an idle stream",
                ));
            }
            Control::Priority(_) | Control::Unknown => {}
        }
        Ok(())
    }

    /// Whether stream `id`, which is not open, is idle: even, which a
    /// client never opens, or above every stream the client opened. A
    /// DATA, WINDOW_UPDATE or RST_STREAM on it ends the connection (RFC
    /// 9113 sections 5.1 and 6.4).
    fn idle(&self, id: u32) -> bool {
        #[cfg(feature = "explore")]
        if self.control == Http2Control::TakesIdleFrames {
            return false;
        }
        id > self.last_stream || id & 1 == 0
    }

    /// A DATA frame begins: it counts against both
    /// receive windows whole, padding included, and its data goes to its
    /// stream if the stream takes it.
    fn data(
        &mut self,
        env: &mut Env<'_, Report, Timer>,
        header: FrameHeader,
        len: usize,
    ) -> Result<(), wire::Error> {
        let id = header.stream;
        let size = header.length;
        #[cfg(feature = "explore")]
        let size = if self.control == Http2Control::CountsPayloadOnly {
            len
        } else {
            size
        };
        self.recv_window -= size as i32;
        let over = self.recv_window < 0;
        #[cfg(feature = "explore")]
        let over = over && self.control != Http2Control::TakesPastConnectionWindow;
        if over {
            return Err(problem(
                ErrorCode::FlowControlError,
                "connection receive window exceeded",
            ));
        }
        // The connection window counts every DATA frame, padding and frames for
        // reset streams included. Credit returns after the input batch, so DATA
        // sent before the client saw a WINDOW_UPDATE must fit the old window.
        self.batch = true;
        if self.ignored(id) {
            return Ok(());
        }
        let Some((_, stream)) = find(&self.ids, &mut self.streams, id) else {
            if self.idle(id) {
                return Err(problem(ErrorCode::ProtocolError, "data on an idle stream"));
            }
            #[cfg(feature = "explore")]
            if self.control == Http2Control::UncountsDataOnClosedStreams {
                self.recv_window += size as i32;
            }
            return self.reset_closed(env, id, ErrorCode::StreamClosed);
        };
        #[cfg(feature = "explore")]
        let send_window = stream.response.window;
        let receive = &mut stream.receive;
        let closed = receive.closed;
        #[cfg(feature = "explore")]
        let closed = closed && self.control != Http2Control::TakesAfterRemoteEnd;
        if closed {
            return self.reset(env, id, ErrorCode::StreamClosed);
        }
        receive.window -= size as i32;
        due(&mut self.credit_due, id, receive);
        let over = receive.window < 0;
        #[cfg(feature = "explore")]
        let over = match self.control {
            Http2Control::TakesPastStreamWindow => false,
            Http2Control::JudgesDataBySendWindow => send_window < size as i32,
            _ => over,
        };
        if over {
            return self.reset(env, id, ErrorCode::FlowControlError);
        }
        let end = header.flags & 1 != 0;
        if !receive.body(len, end) {
            return self.reset(env, id, ErrorCode::ProtocolError);
        }
        receive.closed = end;
        self.reading = Reading::Data { id, end };
        Ok(())
    }

    /// The next bytes of the frame being read: DATA's data go to their
    /// stream, a header block's fragment is kept where it lies or joined.
    /// A piece that cannot be joined for want of memory comes back.
    fn content(
        &mut self,
        env: &mut Env<'_, Report, Timer>,
        piece: Chunk,
    ) -> Result<Option<Chunk>, wire::Error> {
        match self.reading {
            Reading::Data { id, .. } => {
                let taking = find(&self.ids, &mut self.streams, id)
                    .is_some_and(|(_, s)| matches!(s.delivery.overflow, Overflow::None));
                if taking {
                    // The body moves to the connection's budget as it goes
                    // up: in place, when the budget already pays for it.
                    let mut chunk = piece;
                    if chunk.repay(env.budget()) {
                        self.deliver_body(env, id, chunk, true);
                    } else {
                        // The body is the stream's alone to lose: its
                        // child answers, and the other streams go on.
                        self.overflow(env, id, chunk.len() as u64);
                    }
                }
            }
            Reading::Block => {
                if self.codec.headers.is_whole(piece.len()) {
                    if let Some(block) = &mut self.block {
                        block.whole = Some(piece);
                    }
                } else if !self.codec.headers.join(&piece)? {
                    return Ok(Some(piece));
                }
            }
            Reading::Idle | Reading::Settings => {}
        }
        Ok(None)
    }

    /// The frame being read ends. A header block it completes is decoded
    /// and acted on; one without the memory it needs comes back.
    fn end(
        &mut self,
        env: &mut Env<'_, Report, Timer>,
        header: FrameHeader,
    ) -> Result<Option<Read>, wire::Error> {
        match std::mem::replace(&mut self.reading, Reading::Idle) {
            Reading::Data { id, end: true } => self.end_request(env, id, None)?,
            Reading::Settings => {
                // Every value is applied: now the acknowledgment (RFC 9113
                // section 6.5.3).
                #[cfg(feature = "explore")]
                let ack = match &mut self.control {
                    Http2Control::AcksBeforeApplying => false,
                    Http2Control::AcksFirstSettingsOnly { acknowledged } => {
                        !std::mem::replace(acknowledged, true)
                    }
                    _ => true,
                };
                #[cfg(not(feature = "explore"))]
                let ack = true;
                if ack {
                    self.control(env, 4, 1, &[]);
                }
            }
            Reading::Block if self.codec.headers.end_frame() => {
                if !self.complete_block(env)? {
                    self.reading = Reading::Block;
                    return Ok(Some(Read::End(header)));
                }
            }
            Reading::Data { .. } | Reading::Block | Reading::Idle => {}
        }
        Ok(None)
    }

    /// Decodes the header block that just ended and acts on it. Every
    /// block is decoded, so HPACK stays in step: a request's head into a
    /// block of the connection's, trailers into a block charged at their
    /// bound first, and a block on a stream that takes none into nothing.
    /// `false`, with nothing decoded, when trailers wait for memory.
    fn complete_block(&mut self, env: &mut Env<'_, Report, Timer>) -> Result<bool, wire::Error> {
        let Some(mut block) = self.block.take() else {
            return Ok(true);
        };
        let id = block.stream;
        let kept = !block.self_dependent && !self.ignored(id);
        let encoded = block
            .whole
            .as_ref()
            .map_or_else(|| self.codec.headers.joined_len(), |whole| whole.len());
        let mut fields = if kept && self.is_open(id) {
            let bound = self.codec.headers.most_block(encoded);
            match Chunk::block(env.budget(), 0, bound.bytes()) {
                Some(room) => Fields::in_block(room),
                None => {
                    self.block = Some(block);
                    return Ok(false);
                }
            }
        } else if kept {
            self.heads
                .as_ref()
                .and_then(|heads| heads.take(env.budget(), 0))
                .map_or_else(Fields::new, Fields::in_block)
        } else {
            Fields::new()
        };
        let whole = block.whole.take();
        let budget = if kept { env.budget() } else { &self.nothing };
        #[cfg(feature = "explore")]
        self.codec.headers.exploration_discarding(self.ignored(id));
        self.codec
            .headers
            .decode(whole.as_deref(), &mut fields, budget)?;
        drop(whole);
        debug_assert!(
            self.codec.headers.table_held() <= self.codec.table.bytes(),
            "the HPACK table holds {} bytes, past its bound of {}",
            self.codec.headers.table_held(),
            self.codec.table.bytes()
        );
        self.on_block(env, block, fields)?;
        Ok(true)
    }

    /// A header block decoded into `fields`: a request's head or its
    /// trailers.
    fn on_block(
        &mut self,
        env: &mut Env<'_, Report, Timer>,
        block: Block,
        fields: Fields,
    ) -> Result<(), wire::Error> {
        let id = block.stream;
        let on = self.headers_on(id)?;
        if block.self_dependent {
            // A stream that depends on itself is a stream error (RFC 9113
            // section 5.3.1). Its block was decoded, so HPACK stays in step.
            match on {
                HeadersOn::Reset => {}
                HeadersOn::Open => self.reset(env, id, ErrorCode::ProtocolError)?,
                HeadersOn::New => {
                    self.last_stream = id;
                    self.reset(env, id, ErrorCode::ProtocolError)?;
                }
            }
            return Ok(());
        }
        match on {
            HeadersOn::Reset => return Ok(()),
            HeadersOn::Open => return self.on_trailers(env, block, fields),
            HeadersOn::New => {
                let record = true;
                #[cfg(feature = "explore")]
                let record = record && self.control != Http2Control::LeavesLastStream;
                if record {
                    self.last_stream = id;
                }
            }
        }
        let draining = self.draining;
        #[cfg(feature = "explore")]
        let draining = draining && self.control != Http2Control::AdmitsWhileDraining;
        let full = self.streams.len() >= self.limits.streams as usize;
        #[cfg(feature = "explore")]
        let full = full && self.control != Http2Control::AdmitsPastTheLimit;
        if draining || full {
            // A client can open streams before it reads our SETTINGS or GOAWAY,
            // so, as in h2, these refusals do not count as errors.
            self.write_reset(env, id, ErrorCode::RefusedStream);
            return Ok(());
        }
        let list_size: usize = fields.iter().map(|(n, v)| n.len() + v.len() + 32).sum();
        if fields.over() != 0
            || fields.len() > self.limits.head.headers
            || list_size > self.limits.head.head
        {
            let none = HeaderMap::new();
            let head = HeadFields {
                status: Some("431"),
                headers: &none,
                date: None,
            };
            if !self.header_block(env, id, head, true) {
                return Ok(());
            }
            // The 431 ends the stream from the server's side. After a
            // request that ended, the stream is closed, and nothing but
            // PRIORITY may follow on it (RFC 9113 section 5.1); a request
            // still open is reset, so its body stops.
            let ended = block.end;
            #[cfg(feature = "explore")]
            let ended = ended && self.control != Http2Control::ResetsAfterEvery431;
            if ended {
                return self.client_error();
            }
            return self.reset(env, id, ErrorCode::RefusedStream);
        }
        if fields.refused() != 0 {
            // The budget had no room for the head: the stream is refused,
            // and the client may send it again. Not the client's error.
            self.write_reset(env, id, ErrorCode::RefusedStream);
            return Ok(());
        }
        let Some(head) = request_head(fields, self.limits) else {
            return self.reset(env, id, ErrorCode::ProtocolError);
        };
        self.batch = true;
        let opening = Opening {
            head,
            ended: block.end,
            at: env.now(),
        };
        self.admit(env, id, opening, block.end)
    }

    /// A header block on open stream `id`: its request's trailers.
    fn on_trailers(
        &mut self,
        env: &mut Env<'_, Report, Timer>,
        block: Block,
        fields: Fields,
    ) -> Result<(), wire::Error> {
        let id = block.stream;
        let Some((_, stream)) = find(&self.ids, &mut self.streams, id) else {
            return Ok(());
        };
        let closed = stream.receive.closed;
        #[cfg(feature = "explore")]
        let closed = closed && self.control != Http2Control::TakesAfterRemoteEnd;
        if closed {
            return self.reset(env, id, ErrorCode::StreamClosed);
        }
        let end = block.end;
        #[cfg(feature = "explore")]
        let end = end || self.control == Http2Control::TakesTrailersWithoutEnd;
        if !end || !valid_trailers(&fields) {
            return self.reset(env, id, ErrorCode::ProtocolError);
        }
        stream.receive.closed = true;
        self.end_request(env, id, Some(RequestTrailers::new(fields)))
    }

    /// Applies one of the client's settings.
    fn peer_setting(&mut self, setting: wire::Setting) -> Result<(), wire::Error> {
        match setting.id {
            1 => self.encoder.set_settings_limit(setting.value as usize),
            4 => {
                let initial = setting.value as i32;
                let windowed = self.windowed();
                for &(id, child) in self.ids.iter() {
                    // The change moves the windows of streams that may still
                    // send (RFC 9113 section 6.9.2). One whose END_STREAM is
                    // framed sends no more DATA, and its window is left alone.
                    let Some(stream) = self.streams.get_mut(child).filter(|stream| {
                        let ended = matches!(stream.response.reply, Reply::Ended);
                        #[cfg(feature = "explore")]
                        let ended = ended && self.control != Http2Control::MovesEndedResponses;
                        !ended
                    }) else {
                        continue;
                    };
                    #[cfg(feature = "explore")]
                    if self.control == Http2Control::KeepsWindowsOnInitialChange {
                        continue;
                    }
                    stream.response.window = shifted(stream.response.window, self.initial, initial)
                        .ok_or_else(|| {
                            problem(ErrorCode::FlowControlError, "initial window overflow")
                        })?;
                    schedule(&mut self.runnable, id, &mut stream.response, windowed);
                }
                self.initial = initial;
            }
            5 => self.frame = setting.value as usize,
            _ => {}
        }
        Ok(())
    }

    /// Reads input until a bounded number of steps is read, the children
    /// or the transport fall behind, a step waits for memory, or the input
    /// is used up. Returns whether anything moved, and whether all the
    /// input is read.
    fn read(&mut self, env: &mut Env<'_, Report, Timer>) -> (bool, bool) {
        let mut moved = false;
        let reads = self.phase == Phase::Open;
        #[cfg(feature = "explore")]
        let reads = reads
            || (self.phase == Phase::Closing && self.control == Http2Control::ReadsWhileClosing);
        for _ in 0..TURN {
            if !reads || self.up.len() >= UP_LIMIT || self.unwritten_bytes >= OUT_LIMIT {
                return (moved, false);
            }
            let (read, again) = match self.held.take() {
                Some(read) => (read, true),
                None => {
                    let Some(input) = &mut self.input else {
                        if self.peer_ended
                            && let Err(error) = self.codec.reader.finish()
                        {
                            self.fail(env, error);
                            return (true, false);
                        }
                        return (moved, true);
                    };
                    match self.codec.reader.next(input) {
                        Some(Ok(read)) => (read, false),
                        Some(Err(error)) => {
                            self.fail(env, error);
                            return (true, false);
                        }
                        None => {
                            // All of it is read: what went up shares it.
                            // The connection takes the next delivery now,
                            // even when the bytes read finished no frame.
                            self.input = None;
                            moved = true;
                            continue;
                        }
                    }
                }
            };
            match self.step(env, read) {
                Ok(None) => moved = true,
                Ok(Some(wait)) => {
                    self.held = Some(wait);
                    // A step that waits again moved nothing.
                    return (moved || !again, false);
                }
                Err(error) => {
                    self.fail(env, error);
                    return (true, false);
                }
            }
        }
        (moved, false)
    }

    /// The batch of input is read: credit goes back to the client, on the
    /// connection for what it no longer holds, on each stream for what its
    /// child can still take, once it is at least half of what the client
    /// has left, as h2 does, so many small frames share one WINDOW_UPDATE.
    /// Streams opened in the batch are taken in.
    fn release(&mut self, env: &mut Env<'_, Report, Timer>) -> bool {
        let held = self.windowed_bytes as i64;
        #[cfg(feature = "explore")]
        let held = if self.control == Http2Control::ReleasesHeldCredit {
            0
        } else {
            held
        };
        if let Some(back) = credit_back(self.recv_window, i64::from(WINDOW) - held) {
            if !self.window_update(env, 0, back) {
                return true;
            }
            self.recv_window += back as i32;
        }
        // Only streams whose credit changed can be due, in ascending order
        // as the client reads them. Writing credit adds none to the list;
        // a write past the budget ends the connection, which empties it.
        self.credit_due.sort_unstable();
        let mut next = 0;
        while let Some(&id) = self.credit_due.get(next) {
            next += 1;
            let Some((_, stream)) = find(&self.ids, &mut self.streams, id) else {
                continue;
            };
            stream.receive.credit_due = false;
            stream.accepted = true;
            // A stream's window follows its child: once the child has read
            // all it was given, the client may send what it can take. A
            // child that stops reading stops its stream, and only its
            // stream.
            let delivery = &stream.delivery;
            let follows = true;
            #[cfg(feature = "explore")]
            let follows = follows && self.control != Http2Control::ReleasesUnreadCredit;
            if follows && delivery.credit_bytes < delivery.peak_credit_bytes {
                continue;
            }
            let can_take = if follows {
                delivery.credit_bytes.min(WINDOW as u64) as i64
            } else {
                // As the code was: a whole window, whatever the child read.
                i64::from(WINDOW)
            };
            let room = can_take - i64::from(delivery.windowed_bytes);
            if let Some(back) = credit_back(stream.receive.window, room) {
                if !self.window_update(env, id, back) {
                    // The connection is over: every stream has ended.
                    return true;
                }
                if let Some((_, stream)) = find(&self.ids, &mut self.streams, id) {
                    stream.receive.window += back as i32;
                }
            }
        }
        self.credit_due.clear();
        self.pending_resets = 0;
        self.batch = false;
        true
    }

    fn window_update(
        &mut self,
        env: &mut Env<'_, Report, Timer>,
        stream: u32,
        increment: u32,
    ) -> bool {
        let increment = increment & wire::MAX_WINDOW;
        self.stream_control(env, 8, 0, stream, &increment.to_be_bytes())
    }

    // -----------------------------------------------------------------------
    // Responses

    fn on_child(
        &mut self,
        env: &mut Env<'_, Report, Timer>,
        child: ChildId,
        command: ExchangeCommand,
    ) {
        let Some(stream) = self.streams.get_mut(child) else {
            return;
        };
        let id = stream.id;
        let response = &mut stream.response;
        let body = matches!(response.reply, Reply::Body);
        match command {
            ExchangeCommand::Reset(code) => self.write_reset(env, id, code),
            ExchangeCommand::Head(head) if matches!(response.reply, Reply::Waiting) => {
                self.response_head(env, id, *head);
            }
            // Empty data frames nothing and spends no credit: it is not
            // queued, so every queued chunk has bytes to send.
            ExchangeCommand::Data(chunk) if body && chunk.is_empty() => {}
            ExchangeCommand::Data(chunk) if body && chunk.len() as u64 <= response.credit_bytes => {
                let len = chunk.len() as u64;
                if response.queue.push_back(chunk).is_err() {
                    return self.over_budget(env);
                }
                response.credit_bytes -= len;
                response.queued_bytes += len;
            }
            ExchangeCommand::Trailers(trailers) if body => {
                response.reply = Reply::Ending(Some(trailers));
            }
            ExchangeCommand::End if body => response.reply = Reply::Ending(None),
            // A child that answers out of order, or past its credit, broke
            // its exchange: the stream alone is reset.
            _ => self.write_reset(env, id, ErrorCode::InternalError),
        }
        self.schedule(id);
    }

    /// Encodes a response head as HEADERS and CONTINUATION frames, which go
    /// out together. A head without a `Date` is dated as it is framed, when
    /// the world has a date.
    fn response_head(&mut self, env: &mut Env<'_, Report, Timer>, id: u32, head: ResponseHead) {
        let date = if head.headers.contains_key(http::header::DATE) {
            None
        } else {
            self.dates.at(env.now())
        };
        let fields = HeadFields {
            status: Some(head.status.as_str()),
            headers: &head.headers,
            date: date.as_ref(),
        };
        if self.header_block(env, id, fields, head.end)
            && let Some((_, stream)) = find(&self.ids, &mut self.streams, id)
        {
            stream.response.reply = if head.end { Reply::Ended } else { Reply::Body };
        }
    }
    /// Writes a header block on stream `id`, framed as HEADERS and
    /// CONTINUATION frames in one write. Its room is charged before
    /// anything is encoded, from a bound found without allocating, and the
    /// block is encoded and framed in that room: a head block of the
    /// connection's when it fits one. Returns whether it went out; past the
    /// budget, the connection ends, and one that cannot be encoded resets
    /// the stream.
    fn header_block(
        &mut self,
        env: &mut Env<'_, Report, Timer>,
        id: u32,
        fields: HeadFields<'_>,
        end: bool,
    ) -> bool {
        let max = self.frame.max(1);
        let Some(len) = self
            .encoder
            .block_bound(fields)
            .and_then(|block| framed_len(block, max))
        else {
            self.write_reset(env, id, ErrorCode::InternalError);
            return false;
        };
        let Some(mut block) = self.block(env.budget(), len, false) else {
            self.over_budget(env);
            return false;
        };
        // A zero-capacity table keeps response storage bounded while still
        // honoring the peer's required table-size updates.
        let encoder = &mut self.encoder;
        let mut framed = Err(());
        block.fill(|room| {
            let room = &mut room[..len];
            framed = encoder
                .encode_block_into(fields, &mut room[wire::HEADER_LEN..])
                .map_err(|_| ())
                .and_then(|encoded| frame_block(room, encoded, id, end, max).map_err(|_| ()));
            *framed.as_ref().unwrap_or(&0)
        });
        if framed.is_err() {
            drop(block);
            self.write_reset(env, id, ErrorCode::InternalError);
            return false;
        }
        self.queue(env, block, id, 0, end)
    }

    /// Frames response bodies within both windows, a frame per stream in
    /// turn, and the ends of bodies whose bytes are all out.
    fn send(&mut self, env: &mut Env<'_, Report, Timer>) -> bool {
        let mut moved = false;
        // Streams take turns a frame at a time: one that sent goes to the
        // back of the line if it has more it can send.
        while self.unwritten_bytes < OUT_LIMIT
            && self.phase == Phase::Open
            && let Some(id) = self.runnable.pop_front()
        {
            let Some((_, stream)) = find(&self.ids, &mut self.streams, id) else {
                continue;
            };
            stream.response.turn = Turn::Idle;
            match self.send_one(env, id) {
                Sent::Frame => {
                    moved = true;
                    self.schedule(id);
                }
                Sent::Nothing => {}
                Sent::AwaitingWindow => {
                    // It has a place there, as every open stream has.
                    if let Some((_, stream)) = find(&self.ids, &mut self.streams, id)
                        && self.awaiting_window.push_back(id).is_ok()
                    {
                        stream.response.turn = Turn::AwaitingWindow;
                    }
                }
            }
        }
        moved
    }

    /// One frame of stream `id`'s response, if it can go.
    fn send_one(&mut self, env: &mut Env<'_, Report, Timer>, id: u32) -> Sent {
        let frame = self.frame.min(wire::DEFAULT_FRAME_SIZE);
        let window = self.send_window;
        let windowed = self.windowed();
        let Some((_, stream)) = find(&self.ids, &mut self.streams, id) else {
            return Sent::Nothing;
        };
        let response = &mut stream.response;
        if let Some(front) = response.queue.front_mut() {
            if response.window <= 0 && windowed {
                // A stream window that opens schedules the stream again.
                return Sent::Nothing;
            }
            if window <= 0 {
                return Sent::AwaitingWindow;
            }
            // Both windows are open and the front has bytes (empty data is
            // never queued), so the frame carries at least one.
            let stream_window = if windowed { response.window } else { i32::MAX };
            let n = sendable(front.len(), window, stream_window, frame);
            let payload = front.split_to(n);
            if front.is_empty() {
                response.queue.pop_front();
                trim(&mut response.queue, KEEP);
            }
            response.window -= n as i32;
            response.queued_bytes -= n as u64;
            self.send_window -= n as i32;
            // A frame went: a wait for the window, if one follows, starts
            // after it.
            response.stalled_since = None;
            // A frame short of the largest is copied whole into one write,
            // so the transport, and a TLS layer below it, takes the header
            // and payload together. A largest frame keeps its payload in
            // the child's allocation, behind a header of its own: that is
            // where bulk bodies go, and a TLS record could not hold both. A
            // copy the budget has no room for goes the second way too: it
            // only saves a write.
            let header = FrameHeader {
                length: n,
                kind: 0,
                flags: 0,
                stream: id,
            };
            let whole = (n < frame)
                .then(|| self.framed(env.budget(), header, &payload, false))
                .flatten();
            let queued = match whole {
                Some(block) => self.queue(env, block, id, n as u64, false),
                None => {
                    self.frame(env, header, &[], 0, false, false)
                        && self.queue_continuation(env, payload, id, n as u64)
                }
            };
            if queued {
                self.grant(env, id);
            }
            return Sent::Frame;
        }
        match std::mem::replace(&mut response.reply, Reply::Ended) {
            Reply::Ending(None) => {
                let header = FrameHeader {
                    length: 0,
                    kind: 0,
                    flags: 1,
                    stream: id,
                };
                self.frame(env, header, &[], 0, true, false);
                Sent::Frame
            }
            Reply::Ending(Some(trailers)) => {
                let fields = HeadFields {
                    status: None,
                    headers: &trailers,
                    date: None,
                };
                self.header_block(env, id, fields, true);
                Sent::Frame
            }
            other => {
                response.reply = other;
                Sent::Nothing
            }
        }
    }

    /// A stream whose queued body has waited the write timeout at `now`
    /// with no frame of it framed, if one has.
    fn stalled(&self, now: Instant) -> Option<u32> {
        self.ids.iter().find_map(|&(id, child)| {
            let since = self.streams.get(child)?.response.stalled_since?;
            (since + self.limits.write_timeout <= now).then_some(id)
        })
    }

    /// Gives stream `id`'s child more credit for its body, as the bytes it
    /// sent go out.
    fn grant(&mut self, env: &mut Env<'_, Report, Timer>, id: u32) {
        let Some((child, stream)) = find(&self.ids, &mut self.streams, id) else {
            return;
        };
        let response = &mut stream.response;
        let queued = response.queued_bytes;
        #[cfg(feature = "explore")]
        let queued = if self.control == Http2Control::GrantsPastQueued {
            0
        } else {
            queued
        };
        let more = more_credit(response.credit_bytes, queued);
        if more > 0 && matches!(response.reply, Reply::Body) {
            #[cfg(feature = "explore")]
            let recorded = self.control != Http2Control::GrantsUnrecorded;
            #[cfg(not(feature = "explore"))]
            let recorded = true;
            if recorded {
                response.credit_bytes += more;
            }
            self.push_up(env, MuxEvent::Credit(child, more));
        }
    }

    /// The transport took `n` more bytes: the frames they finish count for
    /// their streams, and a stream whose response's end went out is over.
    fn written(&mut self, env: &mut Env<'_, Report, Timer>, mut n: u64) {
        while n > 0 {
            let Some(piece) = self.sent.front_mut() else {
                break;
            };
            let step = n.min(piece.bytes);
            piece.bytes -= step;
            n -= step;
            self.unwritten_bytes = self.unwritten_bytes.saturating_sub(step as usize);
            if piece.bytes > 0 {
                break;
            }
            let piece = self.sent.pop_front().expect("a piece");
            // The transport completes only what it took.
            self.taken = self.taken.saturating_sub(1);
            trim(&mut self.sent, KEEP);
            if piece.stream == 0 {
                continue;
            }
            // Each list has a place for every open stream, which it holds
            // at most once.
            if let Some((_, stream)) = find(&self.ids, &mut self.streams, piece.stream) {
                if piece.body > 0 {
                    stream.response.written_bytes += piece.body;
                    if !self.touched.contains(&piece.stream) {
                        let _ = self.touched.push(piece.stream);
                    }
                }
                if piece.end {
                    let _ = self.finished.push(piece.stream);
                }
            }
        }
        for at in 0..self.touched.len() {
            let id = self.touched[at];
            if let Some((child, stream)) = find(&self.ids, &mut self.streams, id)
                && !self.finished.contains(&id)
            {
                let written = ExchangeEvent::Written(stream.response.written_bytes);
                let event = MuxEvent::Child(child, written);
                if !self.push_up(env, event) {
                    break;
                }
            }
        }
        // Ending streams and writing their resets adds no stream to the
        // list.
        for at in 0..self.finished.len() {
            let id = self.finished[at];
            let open =
                find(&self.ids, &mut self.streams, id).is_some_and(|(_, s)| !s.receive.closed);
            #[cfg(feature = "explore")]
            if self.control == Http2Control::KeepsWrittenStreams {
                continue;
            }
            self.end_stream(id, Ending::Done);
            if open {
                // The response is complete but the request is not: ask the
                // client to stop sending it, without an error (RFC 9113
                // section 8.1). Not the client's error, so not counted.
                self.write_reset(env, id, ErrorCode::NoError);
            }
        }
        self.touched.clear();
        self.finished.clear();
    }
}

impl Layer for Http2 {
    type Lower = ByteStream;
    type Upper = Mux<HttpExchange, Top, Opening>;
    type Report = Report;
    type Timer = Timer;
    type Work = Infallible;
    type Done = ();
    type Error = Infallible;

    fn report_bytes(_: &Report) -> Option<usize> {
        Some(0)
    }

    fn on_event(
        &mut self,
        env: &mut Env<'_, Report, Timer>,
        event: StreamEvent,
    ) -> Result<Admit<StreamEvent>, Infallible> {
        if self.phase == Phase::Opening {
            self.open(env);
        }
        match event {
            StreamEvent::Data(chunk) => {
                let closing = matches!(self.phase, Phase::Closing | Phase::Closed);
                #[cfg(feature = "explore")]
                let closing = closing
                    && !(self.phase == Phase::Closing
                        && self.control == Http2Control::ReadsWhileClosing);
                if closing || self.peer_ended {
                    return Ok(Admit::Closed(StreamEvent::Data(chunk)));
                }
                if chunk.is_empty() {
                    return Ok(Admit::Taken);
                }
                // One delivery at a time, read whole before the next, and
                // none while the transport falls behind. The delivery keeps
                // whatever charge it came with, and so does every piece of
                // it that goes up as DATA: nothing is copied out of it.
                if self.input.is_some() || self.unwritten_bytes >= OUT_LIMIT {
                    return Ok(Admit::Blocked(StreamEvent::Data(chunk)));
                }
                #[cfg(feature = "explore")]
                if let Some(received) = &mut self.received {
                    received.extend_from_slice(&chunk);
                }
                self.input = Some(chunk);
                Ok(Admit::Taken)
            }
            StreamEvent::Written(n) => {
                self.written(env, n);
                Ok(Admit::Taken)
            }
            StreamEvent::Ended => {
                self.peer_ended = true;
                Ok(Admit::Taken)
            }
            StreamEvent::Reset => {
                self.stall.disarm(env, &Timer::Stalled);
                env.disarm_where(|_| true);
                self.end_all();
                self.sent.clear();
                self.taken = 0;
                self.unwritten_bytes = 0;
                self.input = None;
                self.held = None;
                self.block = None;
                self.resets.clear();
                self.resets.shrink_to(0);
                self.phase = Phase::Closed;
                Ok(Admit::Taken)
            }
        }
    }

    fn on_command(
        &mut self,
        env: &mut Env<'_, Report, Timer>,
        command: MuxCommand<HttpExchange, Top>,
    ) -> Result<Admit<MuxCommand<HttpExchange, Top>>, Infallible> {
        if self.phase == Phase::Opening {
            self.open(env);
        }
        if matches!(self.phase, Phase::Closing | Phase::Closed) {
            return Ok(Admit::Closed(command));
        }
        // A response head is framed at once: it waits while the transport
        // falls behind.
        if matches!(command.op(), MuxOp::Child(_, ExchangeCommand::Head(_)))
            && self.unwritten_bytes >= OUT_LIMIT
        {
            return Ok(Admit::Blocked(command));
        }
        match command.into_op() {
            MuxOp::Child(child, command) => {
                self.on_child(env, child, command);
                Ok(Admit::Taken)
            }
            MuxOp::Credit(child, units) | MuxOp::Window(child, units, _) => {
                if let Some(stream) = self.streams.get_mut(child) {
                    let id = stream.id;
                    let delivery = &mut stream.delivery;
                    delivery.credit_bytes = delivery.credit_bytes.saturating_add(units);
                    delivery.peak_credit_bytes =
                        delivery.peak_credit_bytes.max(delivery.credit_bytes);
                    self.uncredited -= usize::from(!delivery.credited);
                    delivery.credited = true;
                    self.credit_may_be_due(id);
                    self.forward(env, id);
                    // The child read: credit for its stream may be due.
                    let due = true;
                    #[cfg(feature = "explore")]
                    let due = due && self.control != Http2Control::NoReleaseOnGrant;
                    self.batch |= due;
                }
                Ok(Admit::Taken)
            }
            MuxOp::Close(child, why) => {
                // The children closed this exchange for the cause `why`.
                // One they never took, past their limit, refused by the
                // application or for want of memory, was not processed,
                // so the client may send it again: REFUSED_STREAM. One
                // that failed after it was taken is INTERNAL_ERROR. One
                // they are done with is refused if its response never
                // began, and reset if it had.
                if let Some(stream) = self.streams.get(child) {
                    let id = stream.id;
                    let code = match why {
                        Closing::Prohibited | Closing::ResourceShortage => ErrorCode::RefusedStream,
                        Closing::Failed => ErrorCode::InternalError,
                        Closing::Done if matches!(stream.response.reply, Reply::Waiting) => {
                            ErrorCode::RefusedStream
                        }
                        Closing::Done => ErrorCode::InternalError,
                    };
                    self.write_reset(env, id, code);
                }
                Ok(Admit::Taken)
            }
            MuxOp::Control(never) => match never {},
        }
    }

    /// Both timers are disarmed when the connection closes or is reset,
    /// and the SETTINGS deadline when the acknowledgment comes, so the one
    /// that fires is on an open connection still waiting for it.
    fn on_timer(
        &mut self,
        env: &mut Env<'_, Report, Timer>,
        timer: Timer,
    ) -> Result<(), Infallible> {
        match timer {
            Timer::Deadline => self.settings_timeout(env),
            // A response the client let wait the write timeout for its
            // window ends with its stream alone.
            Timer::Stalled => {
                // The driver took the timer out to fire it.
                self.stall.fired();
                self.settle_stalls(env);
            }
            // The reset list's timer, as the code had it before it kept
            // RFC 9113 section 5.1's rule.
            #[cfg(feature = "explore")]
            Timer::ResetExpiry => {
                let now = env.now();
                while self.reset_expiry.front().is_some_and(|&at| at <= now) {
                    self.reset_expiry.pop_front();
                    self.resets.pop_front();
                }
                if let Some(&at) = self.reset_expiry.front() {
                    let _ = env.arm(Timer::ResetExpiry, at);
                }
            }
        }
        Ok(())
    }

    fn advance(&mut self, env: &mut Env<'_, Report, Timer>) -> Result<bool, Infallible> {
        let mut moved = false;
        if self.phase == Phase::Opening {
            // Its SETTINGS go out, or its end.
            self.open(env);
            env.made_output();
            moved = true;
        }
        #[cfg(feature = "explore")]
        if self.phase == Phase::Closing && self.control == Http2Control::ReadsWhileClosing {
            let read = self.read(env).0;
            if read {
                env.took_input();
            }
            return Ok(read || moved);
        }
        if self.phase != Phase::Open {
            return Ok(moved);
        }
        if self.shutdown_requested && self.shutdown_ping.is_none() && !self.draining {
            self.shutdown_requested = false;
            let opaque = env.entropy().random_u64().to_be_bytes();
            self.shutdown_ping = Some(opaque);
            self.goaway(env, ErrorCode::NoError, wire::MAX_WINDOW);
            self.control(env, 6, 0, &opaque);
            env.made_output();
            moved = true;
        }
        let (read, drained) = self.read(env);
        if read {
            env.took_input();
            moved = true;
        }
        // The batch is over once every byte of it is read and handed up,
        // and every child it opened has granted its first credit.
        if drained
            && self.batch
            && self.up.is_empty()
            && self.uncredited == 0
            && self.phase == Phase::Open
        {
            // The batch of input is done with, and its credit goes back.
            if self.release(env) {
                env.took_input();
                moved = true;
            }
        }
        if self.phase == Phase::Open {
            if self.send(env) {
                env.made_output();
                moved = true;
            }
            // Which responses now wait for the client's window, and since
            // when: after every event, command and frame sent.
            let now = env.now();
            for &(_, child) in self.ids.iter() {
                if let Some(stream) = self.streams.get_mut(child) {
                    stream.response.note_stall(self.send_window, now);
                }
            }
            if self.settle_stalls(env) {
                env.made_output();
                moved = true;
            }
        }
        let drained = self.streams.is_empty();
        #[cfg(feature = "explore")]
        let drained = drained || self.control == Http2Control::ClosesDrainingAtOnce;
        if self.phase == Phase::Open && self.draining && drained {
            self.close(env);
            env.made_output();
            moved = true;
        }
        if self.phase == Phase::Open && drained && self.peer_ended && self.input.is_none() {
            // The client sent everything: what is queued goes out, and the
            // connection ends with no GOAWAY.
            self.close(env);
            env.made_output();
            moved = true;
        }
        if self.streams.is_empty() {
            self.ids.shrink_to(KEEP);
            self.credit_due.shrink_to(KEEP);
            self.touched.shrink_to(KEEP);
            self.finished.shrink_to(KEEP);
            self.runnable.shrink_to(KEEP);
            self.awaiting_window.shrink_to(KEEP);
        }
        Ok(moved)
    }

    fn take_command(
        &mut self,
        _: &mut Env<'_, Self::Report, Self::Timer>,
    ) -> Option<StreamCommand> {
        // The piece stays until its completion comes.
        if let Some(piece) = self.sent.get_mut(self.taken) {
            self.taken += 1;
            let chunk = piece
                .chunk
                .take()
                .expect("a piece the transport has not taken holds its bytes");
            return Some(StreamCommand::Write(chunk));
        }
        // The end goes once every piece queued before it has.
        if self.phase == Phase::Closing {
            self.phase = Phase::Closed;
            return Some(StreamCommand::End);
        }
        None
    }

    fn take_event(
        &mut self,
        _env: &mut crate::stdlib::layer::Env<'_, Self::Report, Self::Timer>,
    ) -> Option<MuxEvent<HttpExchange, Top, Opening>> {
        let event = self.up.pop_front()?;
        // Drained, it still keeps a place for each open stream's end.
        trim(&mut self.up, KEEP.max(self.streams.len()));
        Some(event)
    }

    fn is_terminal(&self) -> bool {
        self.phase == Phase::Closed
    }
}

/// A SETTINGS entry as it is on the wire.
fn setting(id: u16, value: u32) -> [u8; 6] {
    let [i0, i1] = id.to_be_bytes();
    let [v0, v1, v2, v3] = value.to_be_bytes();
    [i0, i1, v0, v1, v2, v3]
}

/// A GOAWAY's payload: the last stream and the code, without debug bytes.
fn goaway_payload(last: u32, code: ErrorCode) -> [u8; 8] {
    let [l0, l1, l2, l3] = (last & wire::MAX_WINDOW).to_be_bytes();
    let [c0, c1, c2, c3] = (code as u32).to_be_bytes();
    [l0, l1, l2, l3, c0, c1, c2, c3]
}

fn problem(code: ErrorCode, reason: &'static str) -> wire::Error {
    wire::Error { code, reason }
}

/// A drained queue gives back the places it grew past `keep`, and the
/// budget what they cost.
fn trim<T>(queue: &mut ChargedDeque<T>, keep: usize) {
    if queue.is_empty() {
        queue.shrink_to(keep);
    }
}

/// Bytes for the transport.
fn piece(chunk: Chunk, stream: u32, body: u64, end: bool, continues: bool) -> Piece {
    Piece {
        bytes: chunk.len() as u64,
        chunk: Some(chunk),
        stream,
        body,
        end,
        continues,
    }
}

/// Puts stream `id`, with `response`, at the back of `runnable` if it has
/// a frame its window lets it send and waits nowhere yet. `runnable` has
/// a place for every open stream, which it holds at most once. `windowed`
/// is [`Http2::windowed`].
fn schedule(runnable: &mut ChargedDeque<u32>, id: u32, response: &mut Response, windowed: bool) {
    if response.turn == Turn::Idle && response.has_frame(windowed) && runnable.push_back(id).is_ok()
    {
        response.turn = Turn::Runnable;
    }
}

/// Stream `id`, with `receive`, goes in `credit_due` if it is not there
/// yet. `credit_due` has a place for every open stream, which it holds at
/// most once.
fn due(credit_due: &mut ChargedVec<u32>, id: u32, receive: &mut Receive) {
    if !receive.credit_due && credit_due.push(id).is_ok() {
        receive.credit_due = true;
    }
}

/// The bytes a header block of `block` bytes takes framed as HEADERS and
/// CONTINUATION frames of at most `max` bytes each, or `None` past
/// `usize`. A shorter block never takes more.
fn framed_len(block: usize, max: usize) -> Option<usize> {
    let first = block.min(max);
    let frames = 1 + (block - first).div_ceil(max);
    block.checked_add(frames.checked_mul(wire::HEADER_LEN)?)
}

/// Frames, in place, the header block of `block` bytes that follows
/// [`wire::HEADER_LEN`] bytes kept free at the start of `out`: a HEADERS
/// frame with as much as a frame of `max` bytes carries, then
/// CONTINUATION frames with the rest. The fragments move apart, last
/// first, so each has its header in front of it, within the room
/// [`framed_len`] counts. Returns the framed length; `out` shorter than it
/// is an error, with nothing moved.
fn frame_block(
    out: &mut [u8],
    block: usize,
    stream: u32,
    end: bool,
    max: usize,
) -> Result<usize, wire::Error> {
    let first = block.min(max);
    let rest = block - first;
    let more = rest.div_ceil(max);
    // Where the rest starts before it moves.
    let start = wire::HEADER_LEN + first;
    let framed = wire::HEADER_LEN + block + more * wire::HEADER_LEN;
    if out.len() < framed {
        return Err(problem(
            ErrorCode::InternalError,
            "no room to frame a header block",
        ));
    }
    for i in (0..more).rev() {
        let from = start + i * max;
        let len = max.min(rest - i * max);
        // Each fragment moves by the headers in front of it, its own
        // included, onto bytes no fragment before it still needs.
        let at = start + i * (wire::HEADER_LEN + max);
        out.copy_within(from..from + len, at + wire::HEADER_LEN);
        let header = wire::FrameHeader {
            length: len,
            kind: 9,
            flags: if i + 1 == more { 4 } else { 0 },
            stream,
        };
        out[at..at + wire::HEADER_LEN].copy_from_slice(&header.to_array()?);
    }
    let header = wire::FrameHeader {
        length: first,
        kind: 1,
        flags: u8::from(end) | if more == 0 { 4 } else { 0 },
        stream,
    };
    out[..wire::HEADER_LEN].copy_from_slice(&header.to_array()?);
    Ok(framed)
}

/// The fields of a head or trailers as HTTP/2 carries them, borrowed: the
/// status first, if any, then the headers but the connection-specific
/// ones (RFC 9113 section 8.2.2), then a `Date` the server adds, if any.
/// Going through them copies nothing, so they can be gone through twice.
#[derive(Clone, Copy)]
struct HeadFields<'a> {
    status: Option<&'a str>,
    headers: &'a HeaderMap,
    date: Option<&'a HeaderValue>,
}

impl<'a> IntoIterator for HeadFields<'a> {
    type Item = hpack::FieldRef<'a>;
    type IntoIter = HeadIter<'a>;

    fn into_iter(self) -> HeadIter<'a> {
        HeadIter {
            status: self.status,
            headers: self.headers.iter(),
            date: self.date,
        }
    }
}

/// One pass over [`HeadFields`].
struct HeadIter<'a> {
    status: Option<&'a str>,
    headers: http::header::Iter<'a, HeaderValue>,
    date: Option<&'a HeaderValue>,
}

impl<'a> Iterator for HeadIter<'a> {
    type Item = hpack::FieldRef<'a>;

    fn next(&mut self) -> Option<hpack::FieldRef<'a>> {
        if let Some(status) = self.status.take() {
            return Some(hpack::FieldRef::new(b":status", status.as_bytes()));
        }
        for (name, value) in self.headers.by_ref() {
            let name = name.as_str();
            if !matches!(
                name,
                "connection" | "proxy-connection" | "keep-alive" | "transfer-encoding" | "upgrade"
            ) {
                return Some(hpack::FieldRef::new(name.as_bytes(), value.as_bytes()));
            }
        }
        let date = self.date.take()?;
        Some(hpack::FieldRef::new(b"date", date.as_bytes()))
    }
}

/// The credit `release` returns for a receive window at `window` that may
/// hold up to `room`: what tops it up to `room`, once that is at least half
/// of what the client has left, as h2 does, so many small frames share one
/// WINDOW_UPDATE.
fn credit_back(window: i32, room: i64) -> Option<u32> {
    let back = room - i64::from(window);
    (back > 0 && back >= i64::from(window / 2)).then_some(back as u32)
}

/// How much of a body piece of `len` bytes one DATA frame carries: the
/// least of it, the connection's and the stream's send windows, and the
/// frame size. A window is negative after the client shrinks its initial
/// window, and then carries nothing.
fn sendable(len: usize, connection: i32, stream: i32, frame: usize) -> usize {
    len.min(connection.max(0) as usize)
        .min(stream.max(0) as usize)
        .min(frame)
}

/// A send window after a WINDOW_UPDATE of `increment`, or `None` past
/// 2^31 - 1 (RFC 9113 section 6.9.1).
fn grown(window: i32, increment: u32) -> Option<i32> {
    window.checked_add(i32::try_from(increment).ok()?)
}

/// A stream's send window after the client moves its initial window from
/// `old` to `new`, or `None` past 2^31 - 1 (RFC 9113 section 6.9.2).
fn shifted(window: i32, old: i32, new: i32) -> Option<i32> {
    window.checked_add(new - old)
}

/// The body credit a child gets as its bytes go out: what tops its granted
/// and queued bytes back up to `SEND_CREDIT`.
fn more_credit(granted: u64, queued: u64) -> u64 {
    SEND_CREDIT.saturating_sub(granted.saturating_add(queued))
}

/// The code of a wire value, with unknown codes treated as `INTERNAL_ERROR`
/// (RFC 9113 section 7).
fn code_of(code: u32) -> ErrorCode {
    use ErrorCode::*;
    [
        NoError,
        ProtocolError,
        InternalError,
        FlowControlError,
        SettingsTimeout,
        StreamClosed,
        FrameSizeError,
        RefusedStream,
        Cancel,
        CompressionError,
        ConnectError,
        EnhanceYourCalm,
        InadequateSecurity,
        Http11Required,
    ]
    .get(code as usize)
    .copied()
    .unwrap_or(InternalError)
}

pub(super) fn content_length(headers: &http::HeaderMap) -> Result<Option<u64>, ()> {
    let mut length = None;
    for value in headers.get_all("content-length") {
        let value = value.to_str().map_err(|_| ())?;
        if value.is_empty() || !value.bytes().all(|c| c.is_ascii_digit()) {
            return Err(());
        }
        let value = value.parse().map_err(|_| ())?;
        if length.is_some_and(|old| old != value) {
            return Err(());
        }
        length = Some(value);
    }
    Ok(length)
}

/// Whether a block of trailers can end a request: whole, with no
/// pseudo-fields, and every field one HTTP/2 carries.
fn valid_trailers(fields: &Fields) -> bool {
    fields.left_out() == 0
        && fields
            .iter()
            .all(|(name, value)| !name.starts_with(b":") && valid_name(name) && valid_value(value))
}

/// Fields that concern only one connection, which HTTP/2 does not carry
/// (RFC 9113 section 8.2.2).
fn connection_specific(name: &[u8]) -> bool {
    matches!(
        name,
        b"connection" | b"proxy-connection" | b"keep-alive" | b"transfer-encoding" | b"upgrade"
    )
}

/// A token character (RFC 9110 section 5.6.2).
fn token_char(b: u8) -> bool {
    b.is_ascii_alphanumeric() || b"!#$%&'*+-.^_`|~".contains(&b)
}

/// A field name HTTP/2 carries: a token, in lower case (RFC 9113 section
/// 8.2.1), and not connection-specific.
fn valid_name(name: &[u8]) -> bool {
    !name.is_empty()
        && name
            .iter()
            .all(|&b| token_char(b) && !b.is_ascii_uppercase())
        && !connection_specific(name)
}

/// A field value with no control characters but horizontal tab, which
/// neither starts nor ends with a space or tab (RFC 9113 section 8.2.1).
fn valid_value(value: &[u8]) -> bool {
    let whitespace = |b: &u8| matches!(b, b' ' | b'\t');
    !value.first().is_some_and(whitespace)
        && !value.last().is_some_and(whitespace)
        && value
            .iter()
            .all(|&b| (b >= 0x20 && b != 0x7f) || b == b'\t')
}

/// A scheme's characters (RFC 3986 section 3.1), at most 64 of them.
fn valid_scheme(scheme: &[u8]) -> bool {
    (1..=64).contains(&scheme.len())
        && scheme
            .iter()
            .all(|&b| b.is_ascii_alphanumeric() || b"+-.".contains(&b))
}

/// The length a `content-length` value gives, if it is one, and agrees
/// with the length an earlier one gave.
fn length_of(value: &[u8], before: Option<u64>) -> Option<u64> {
    if value.is_empty() || !value.iter().all(u8::is_ascii_digit) {
        return None;
    }
    let length = std::str::from_utf8(value).ok()?.parse().ok()?;
    before
        .is_none_or(|before| before == length)
        .then_some(length)
}

/// A request's head, checked as RFC 9113 section 8.3 asks, from its
/// fields: every one kept; pseudo-fields first, each known and once, in
/// UTF-8; regular fields valid, in lower case and not connection-specific,
/// `te` only as `trailers`, and `content-length` a number every time it
/// comes. `:method` is a token; a CONNECT names an authority and no scheme
/// or path, and any other method has a scheme and a path, which starts
/// with `/`, or is `*` for OPTIONS. Nothing is allocated: what the head
/// says is read from its block.
fn request_head(fields: Fields, limits: Limits) -> Option<RequestHead> {
    if fields.left_out() != 0 || fields.len() > limits.head.headers {
        return None;
    }
    let mut method = None;
    let mut scheme = None;
    let mut authority = None;
    let mut path = None;
    let mut regular = false;
    let mut length = None;
    for (name, value) in fields.iter() {
        if let Some(pseudo) = name.strip_prefix(b":") {
            if regular {
                return None;
            }
            let target = match pseudo {
                b"method" => &mut method,
                b"scheme" => &mut scheme,
                b"authority" => &mut authority,
                b"path" => &mut path,
                _ => return None,
            };
            if std::str::from_utf8(value).is_err() || target.replace(value).is_some() {
                return None;
            }
        } else {
            regular = true;
            if !valid_name(name) || !valid_value(value) || (name == b"te" && value != b"trailers") {
                return None;
            }
            if name == b"content-length" {
                length = Some(length_of(value, length)?);
            }
        }
    }
    let method = method?;
    if method.is_empty() || !method.iter().all(|&b| token_char(b)) {
        return None;
    }
    if method == b"CONNECT" {
        if scheme.is_some() || path.is_some() || authority.is_none() {
            return None;
        }
    } else {
        let path = path?;
        if !valid_scheme(scheme?)
            || path.is_empty()
            || (!path.starts_with(b"/") && !(method == b"OPTIONS" && path == b"*"))
        {
            return None;
        }
    }
    Some(RequestHead::new(fields, length))
}

/// Bounded proofs over the flow-control arithmetic, run with `cargo kani`.
#[cfg(kani)]
#[path = "../../../../verification/http2-layer/kani/flow.rs"]
mod proofs;

#[cfg(test)]
mod tests {
    use super::super::{Body, Exchange, Handler, HttpOptions, Reply, text};
    use super::*;
    use fictionet::stdlib::layer::{Budget, Harness, ScopeSource};
    use fictionet::stdlib::network::ConnInfo;
    use fictionet::stdlib::network::{ConnError, Connection};
    use fictionet::stdlib::protocols::http2::Frame;
    use fictionet::sync::Mutex;
    use fictionet::world::Env as WorldEnv;
    use http::{HeaderName, Method, StatusCode, Version};
    use std::collections::VecDeque;
    use std::future::{Future, poll_fn};
    use std::pin::pin;
    use std::sync::Arc;
    use std::task::Poll;
    use std::time::Duration;

    struct StalledBody {
        input: bytes::Bytes,
        output: Arc<Mutex<Vec<u8>>>,
    }

    impl<S: 'static, P: 'static> Connection<S, P> for StalledBody {
        fn poll_read(
            &mut self,
            _: &mut WorldEnv<'_, S, P>,
            buf: &mut [u8],
        ) -> Poll<Result<usize, ConnError>> {
            if self.input.is_empty() {
                return Poll::Pending;
            }
            let n = buf.len().min(self.input.len());
            buf[..n].copy_from_slice(&self.input.split_to(n));
            Poll::Ready(Ok(n))
        }

        fn poll_write(
            &mut self,
            _: &mut WorldEnv<'_, S, P>,
            data: &[u8],
        ) -> Poll<Result<usize, ConnError>> {
            self.output.lock().extend_from_slice(data);
            Poll::Ready(Ok(data.len()))
        }

        fn poll_shutdown(&mut self, _: &mut WorldEnv<'_, S, P>) -> Poll<Result<(), ConnError>> {
            Poll::Ready(Ok(()))
        }
    }

    /// A delivery that ends inside a frame is read whole with no frame to
    /// show for it. The connection can then take the next delivery, so
    /// `advance` must say something changed, or a driver that offers
    /// refused input again only after a change never offers it.
    #[test]
    fn reading_a_delivery_that_finishes_no_frame_is_a_change() {
        let mut connection = Http2::new(&ScopeSource::default(), Limits::default());
        let budget = Budget::unlimited();
        let mut entropy = fictionet::Stream::new(fictionet::Seed::from_u64(0));
        let mut discard = fictionet::stdlib::layer::Discard;
        let mut timers = fictionet::stdlib::layer::Timetable::new();
        let mut world = crate::stdlib::layer::LayerWorld::new(budget.limit());
        world.enter(Instant::ZERO, |mut room| {
            let mut env = Env::new(
                Instant::ZERO,
                &mut entropy,
                &budget,
                &mut discard,
                &mut timers,
                room.reborrow(),
            );
            let first = Chunk::unpaid(wire::PREFACE[..4].to_vec());
            let rest = Chunk::unpaid(wire::PREFACE[4..].to_vec());
            assert!(matches!(
                connection.on_event(&mut env, StreamEvent::Data(first)),
                Ok(Admit::Taken)
            ));
            // The first delivery waits to be read, so the next is refused.
            let Ok(Admit::Blocked(rest)) = connection.on_event(&mut env, StreamEvent::Data(rest))
            else {
                panic!("a second delivery waits for the first to be read");
            };
            while connection.take_command(&mut env).is_some() {}
            assert_eq!(connection.advance(&mut env), Ok(true));
            assert!(matches!(
                connection.on_event(&mut env, rest),
                Ok(Admit::Taken)
            ));
        });
    }

    #[test]
    fn http2_body_timeout_uses_the_fictionet_deadline() {
        fictionet::block_on(fictionet::lab(
            fictionet::Seed::from_u64(1),
            |fcx| async move {
                let mut input = wire::PREFACE.to_vec();
                input.extend_from_slice(&[0, 0, 0, 4, 0, 0, 0, 0, 0]);
                // POST / over HTTP, with no END_STREAM on the headers.
                let block = b"\x83\x86\x84\x01\x01a";
                input.extend_from_slice(&[0, 0, block.len() as u8, 1, 4, 0, 0, 0, 1]);
                input.extend_from_slice(block);
                let output = Arc::new(Mutex::new(Vec::new()));
                let conn = StalledBody {
                    output: output.clone(),
                    input: bytes::Bytes::from(input),
                };
                let duration = Duration::from_millis(40);
                let opts = HttpOptions {
                    limits: Limits {
                        body_timeout: duration,
                        ..Limits::default()
                    },
                    ..HttpOptions::default()
                };
                struct Reject;
                impl Handler for Reject {
                    fn call(
                        &self,
                        _: fictionet::stdlib::web::Request,
                        _: &mut Exchange<'_>,
                    ) -> Reply {
                        panic!("a stalled body cannot reach the handler")
                    }
                }
                let handler = Reject;
                let mut served = pin!(fcx.run(fictionet::run::serve_http(
                    &fcx,
                    conn,
                    ConnInfo::default(),
                    Arc::new(handler),
                    &opts
                )));
                let mut blocks = wire::HeaderBlocks::with_limits(Default::default());
                let mut consumed = 0;
                let status = poll_fn(|cx| {
                    assert!(served.as_mut().poll(cx).is_pending());
                    let output = output.lock();
                    while output.len() >= consumed + 9 {
                        let header =
                            wire::FrameHeader::parse(&output[consumed..consumed + 9]).unwrap();
                        let end = consumed + 9 + header.length;
                        if end > output.len() {
                            break;
                        }
                        let frame = Frame::parse(&output[consumed..end]).unwrap();
                        consumed = end;
                        let mut fields = Fields::new();
                        let read = blocks
                            .read_frame(&frame, &mut fields, &Budget::unlimited())
                            .unwrap();
                        if read.complete
                            && let Some(status) = fields.get(b":status")
                        {
                            return Poll::Ready(status.to_vec());
                        }
                    }
                    Poll::Pending
                })
                .await;
                assert_eq!(status, b"408");
                assert_eq!(fcx.now().since_start(), duration);
                Ok(())
            },
        ))
        .unwrap();
    }

    #[test]
    fn closing_http2_returns_the_unaccepted_command() {
        use fictionet::stdlib::layer::{Budget, Driver, Slots};
        let child_scopes = ScopeSource::default();
        for phase in [Phase::Closing, Phase::Closed] {
            let mut http = Http2::new(&child_scopes, Limits::default());
            http.phase = phase;
            let mut driver = Driver::new(
                http,
                fictionet::Stream::new(fictionet::Seed::from_u64(91)),
                Budget::unlimited(),
                Instant::ZERO,
            );
            let mut slots = Slots::new(&child_scopes, 1);
            let child = slots.insert(()).unwrap();
            let id = child.id();
            let answer = driver
                .command(child.close(fictionet::stdlib::layer::Closing::Done))
                .unwrap();
            let Admit::Closed(command) = answer else {
                panic!("closed input must return ownership")
            };
            assert!(
                matches!(command.into_op(), MuxOp::Close(found, fictionet::stdlib::layer::Closing::Done) if found == id)
            );
        }
    }

    struct NotFound;
    impl Handler for NotFound {
        fn call(&self, _: fictionet::stdlib::web::Request, ex: &mut Exchange<'_>) -> Reply {
            Reply::Now(text(ex.responses(), StatusCode::NOT_FOUND, "Not found.\n"))
        }
    }

    fn harness() -> Harness<Http2Server> {
        Harness::new(
            fictionet::Seed::from_u64(1),
            Responder::new(NotFound).http2(&ScopeSource::default()),
        )
    }

    /// The client sends `bytes`; what the server wrote back.
    fn push(harness: &mut Harness<Http2Server>, bytes: &[u8]) -> Vec<u8> {
        harness.push(bytes).unwrap();
        harness.take_output()
    }

    fn write<W: Wire<WriteError = wire::Error>>(frame: &W, out: &mut Vec<u8>) {
        frame.write(out).expect("outbound frame has valid fields");
    }

    /// The client preface, its SETTINGS, and its acknowledgment of the server's.
    fn client_preface() -> Vec<u8> {
        let mut bytes = wire::PREFACE.to_vec();
        for flags in [0, 1] {
            write(
                &wire::Settings {
                    flags,
                    entries: Vec::new(),
                },
                &mut bytes,
            );
        }
        bytes
    }

    /// `POST /` over HTTP as one HEADERS frame on `stream` that ends the
    /// stream. With `self_dependent`, its priority names the stream itself,
    /// which no writer produces.
    fn post(stream: u32, self_dependent: bool) -> Vec<u8> {
        let block = [0x83, 0x86, 0x84];
        let priority = if self_dependent { 5 } else { 0 };
        let mut bytes = vec![0, 0, (block.len() + priority) as u8, 1];
        bytes.push(if self_dependent { 0x25 } else { 5 });
        bytes.extend_from_slice(&stream.to_be_bytes());
        if self_dependent {
            bytes.extend_from_slice(&stream.to_be_bytes());
            bytes.push(0);
        }
        bytes.extend_from_slice(&block);
        bytes
    }

    fn frames(bytes: &[u8]) -> Vec<Frame> {
        whole_frames(bytes).expect("the output is whole frames")
    }

    /// The frames in `bytes`, or `None` if they are not whole frames.
    fn whole_frames(mut bytes: &[u8]) -> Option<Vec<Frame>> {
        let mut frames = Vec::new();
        while !bytes.is_empty() {
            let header = wire::FrameHeader::parse(bytes.get(..wire::HEADER_LEN)?).ok()?;
            let end = wire::HEADER_LEN + header.length;
            frames.push(Frame::parse(bytes.get(..end)?).ok()?);
            bytes = &bytes[end..];
        }
        Some(frames)
    }

    #[test]
    fn self_dependent_headers_preserve_compression_across_continuations() {
        for fragmented in [false, true] {
            let mut harness = harness();
            push(&mut harness, &client_preface());
            let mut encoder = hpack::Encoder::new(4096);
            let fields = [
                hpack::Field::new(":method", "GET"),
                hpack::Field::new(":scheme", "http"),
                hpack::Field::new(":path", "/"),
                hpack::Field::new("x-saved", "retained"),
            ];
            let mut block = Vec::new();
            encoder.encode_block(&fields, &mut block).unwrap();
            let split = if fragmented {
                block.len() / 2
            } else {
                block.len()
            };
            let mut input = wire::FrameHeader {
                length: 5 + split,
                kind: 1,
                flags: if fragmented { 0x21 } else { 0x25 },
                stream: 1,
            }
            .to_bytes()
            .unwrap();
            input.extend_from_slice(&[0, 0, 0, 1, 0]);
            input.extend_from_slice(&block[..split]);
            if fragmented {
                wire::Continuation {
                    stream: 1,
                    flags: 4,
                    fragment: block[split..].to_vec(),
                }
                .write(&mut input)
                .unwrap();
            }
            let mut indexed = Vec::new();
            encoder.encode_block(&fields, &mut indexed).unwrap();
            assert!(indexed.len() < block.len());
            wire::Headers {
                stream: 3,
                flags: 5,
                fragment: indexed,
                priority: None,
                padding: None,
            }
            .write(&mut input)
            .unwrap();
            let output = frames(&push(&mut harness, &input));
            assert!(output.iter().any(|f| matches!(f, Frame::Reset(r)
                if r.stream == 1 && r.code == ErrorCode::ProtocolError as u32)));
            assert!(
                output
                    .iter()
                    .any(|f| matches!(f, Frame::Headers(h) if h.stream == 3))
            );
            assert!(!output.iter().any(|f| matches!(f, Frame::GoAway(_))));
            assert!(!harness.ended());
        }
    }

    #[test]
    fn self_dependent_headers_on_a_closed_stream_end_the_connection() {
        // HEADERS on a stream that has ended, or below one already opened,
        // ends the connection (RFC 9113 sections 5.1 and 5.1.1), whatever
        // priority the frame carries.
        for (open, again) in [(1, 1), (5, 3)] {
            let mut harness = harness();
            push(&mut harness, &client_preface());
            let output = frames(&push(&mut harness, &post(open, false)));
            assert!(
                output
                    .iter()
                    .any(|f| matches!(f, Frame::Headers(h) if h.stream == open))
            );
            let output = frames(&push(&mut harness, &post(again, true)));
            assert!(
                output.iter().any(|f| matches!(f, Frame::GoAway(g)
                    if g.last_stream == open && g.code == ErrorCode::ProtocolError as u32)),
                "{output:?}"
            );
            assert!(!output.iter().any(|f| matches!(f, Frame::Reset(_))));
            assert!(harness.ended());
        }
    }

    /// A child that takes every event but body bytes, which it reads only
    /// while `reads` is set, or from the time `from` on.
    #[derive(fictionet_buf::Audit)]
    struct Sink {
        reads: bool,
        /// When it starts to read, until its first call arms it.
        from: Option<Instant>,
    }

    impl Sink {
        fn reading(reads: bool) -> Sink {
            Sink { reads, from: None }
        }

        fn reading_from(at: Instant) -> Sink {
            Sink {
                reads: false,
                from: Some(at),
            }
        }

        fn arm(&mut self, env: &mut Env<'_, Infallible>) {
            if let Some(at) = self.from.take() {
                let _ = env.arm((), at);
            }
        }
    }

    impl Layer for Sink {
        type Lower = HttpExchange;
        type Upper = Top;
        type Report = Infallible;
        type Timer = ();
        type Work = Infallible;
        type Done = ();
        type Error = Infallible;

        fn on_event(
            &mut self,
            env: &mut Env<'_, Infallible>,
            event: ExchangeEvent,
        ) -> Result<Admit<ExchangeEvent>, Infallible> {
            self.arm(env);
            if !self.reads && matches!(event, ExchangeEvent::Data(_)) {
                return Ok(Admit::Blocked(event));
            }
            Ok(Admit::Taken)
        }

        fn advance(&mut self, env: &mut Env<'_, Infallible>) -> Result<bool, Infallible> {
            self.arm(env);
            Ok(false)
        }

        fn on_timer(&mut self, _: &mut Env<'_, Infallible>, (): ()) -> Result<(), Infallible> {
            self.reads = true;
            Ok(())
        }

        fn on_command(
            &mut self,
            _: &mut Env<'_, Infallible>,
            command: Infallible,
        ) -> Result<Admit<Infallible>, Infallible> {
            match command {}
        }

        fn take_command(&mut self, _: &mut Env<'_, Self::Report>) -> Option<ExchangeCommand> {
            None
        }

        fn take_event(
            &mut self,
            _env: &mut crate::stdlib::layer::Env<'_, Self::Report, Self::Timer>,
        ) -> Option<Infallible> {
            None
        }
    }

    /// A child that keeps every body piece it is given.
    #[derive(fictionet_buf::Audit)]
    struct Keeper(Arc<Mutex<Vec<Chunk>>>);

    impl Layer for Keeper {
        type Lower = HttpExchange;
        type Upper = Top;
        type Report = Infallible;
        type Timer = ();
        type Work = Infallible;
        type Done = ();
        type Error = Infallible;

        fn on_event(
            &mut self,
            _: &mut Env<'_, Infallible>,
            event: ExchangeEvent,
        ) -> Result<Admit<ExchangeEvent>, Infallible> {
            if let ExchangeEvent::Data(chunk) = event {
                self.0.lock().push(chunk);
            }
            Ok(Admit::Taken)
        }

        fn on_command(
            &mut self,
            _: &mut Env<'_, Infallible>,
            command: Infallible,
        ) -> Result<Admit<Infallible>, Infallible> {
            match command {}
        }

        fn take_command(&mut self, _: &mut Env<'_, Self::Report>) -> Option<ExchangeCommand> {
            None
        }

        fn take_event(
            &mut self,
            _env: &mut crate::stdlib::layer::Env<'_, Self::Report, Self::Timer>,
        ) -> Option<Infallible> {
            None
        }
    }

    /// DATA goes up in the chunk it came in: every piece the child gets
    /// shares the backing of the delivery that brought it, for frames
    /// whole in one delivery and for frames split across deliveries, and
    /// the pieces are the data, in order, padding left out.
    #[test]
    fn data_goes_up_in_the_chunks_it_came_in() {
        use fictionet::stdlib::layer::{Chain, Children};
        let budget = Budget::unlimited();
        let kept = Arc::new(Mutex::new(Vec::new()));
        let keeper = kept.clone();
        let server = Chain::new(
            Http2::new(&ScopeSource::default(), Limits::default()),
            Children::new(8, Http2::WINDOW, move |_, _, _| {
                Some(Keeper(keeper.clone()))
            }),
        );
        let mut harness =
            Harness::with_budget(fictionet::Seed::from_u64(3), server, budget.clone());
        harness.push(&client_preface()).unwrap();
        harness.push(&headers_without_end(1)).unwrap();
        let mut bytes = Vec::new();
        let first: Vec<u8> = (0..5000).map(|i| i as u8).collect();
        write(
            &wire::Data {
                stream: 1,
                flags: 8,
                data: first.clone(),
                padding: Some(vec![0; 7]),
            },
            &mut bytes,
        );
        let second = vec![b's'; 3000];
        write(
            &wire::Data {
                stream: 1,
                flags: 1,
                data: second.clone(),
                padding: None,
            },
            &mut bytes,
        );
        // Two deliveries, the second frame split between them.
        let cut = bytes.len() - 1000;
        let deliveries = harness.hold([
            Chunk::copy_of(&budget, &bytes[..cut]).unwrap(),
            Chunk::copy_of(&budget, &bytes[cut..]).unwrap(),
        ]);
        for delivery in deliveries.iter() {
            let taken = harness
                .driver(|driver, room| driver.deliver(room, StreamEvent::Data(delivery.clone()))).unwrap()
                .unwrap();
            assert!(matches!(taken, Admit::Taken));
            harness.settle().unwrap();
        }
        let kept = kept.lock();
        assert!(kept.len() >= 3, "{} pieces", kept.len());
        for piece in kept.iter() {
            assert!(
                deliveries.iter().any(|delivery| piece.shares(delivery)),
                "a piece of DATA was copied"
            );
        }
        let got: Vec<u8> = kept
            .iter()
            .flat_map(|piece| piece.iter().copied())
            .collect();
        assert_eq!(got, [first, second].concat());
    }

    /// DATA of every size up to a frame, at a full budget, leaves the
    /// connection open: nothing holds a frame, so none needs room. The
    /// body the stream cannot take overflows that stream alone, and the
    /// connection still answers a PING.
    #[test]
    fn data_at_a_full_budget_leaves_the_connection_open() {
        use fictionet::stdlib::layer::{Chain, Children};
        for len in [1, 4 << 10, 10 << 10, wire::DEFAULT_FRAME_SIZE] {
            let budget = Budget::new(1 << 22);
            let server = Chain::new(
                Http2::new(&ScopeSource::default(), Limits::default()),
                Children::new(8, Http2::WINDOW, |_, _, _| Some(Sink::reading(true))),
            );
            let mut harness =
                Harness::with_budget(fictionet::Seed::from_u64(5), server, budget.clone());
            harness.push(&client_preface()).unwrap();
            harness.push(&headers_without_end(1)).unwrap();
            harness.take_output();
            let _rest = harness.hold(budget.charge(budget.limit() - budget.used()).unwrap());
            let mut input = Vec::new();
            write(
                &wire::Data {
                    stream: 1,
                    flags: 0,
                    data: vec![b'd'; len],
                    padding: None,
                },
                &mut input,
            );
            write(
                &wire::Ping {
                    flags: 0,
                    opaque: *b"stillopn",
                },
                &mut input,
            );
            harness.push(&input).unwrap();
            let output = frames(&harness.take_output());
            assert!(
                !output.iter().any(|f| matches!(f, Frame::GoAway(_))),
                "{len} bytes: {output:?}"
            );
            assert!(
                output
                    .iter()
                    .any(|f| matches!(f, Frame::Ping(p) if p.flags & 1 != 0)),
                "{len} bytes: {output:?}"
            );
            assert!(!harness.ended());
        }
    }

    /// Streams refused because the budget has no room are not the
    /// client's errors: however many there are, the connection stays
    /// open, and each is refused so that the client may send it again.
    #[test]
    fn streams_refused_for_memory_are_not_counted_as_errors() {
        use fictionet::stdlib::layer::{Chain, Children};
        let budget = Budget::new(1 << 22);
        let server = Chain::new(
            Http2::new(&ScopeSource::default(), Limits::default()),
            Children::new(8, Http2::WINDOW, |_, _, _| Some(Sink::reading(true))),
        );
        let mut harness =
            Harness::with_budget(fictionet::Seed::from_u64(5), server, budget.clone());
        harness.push(&client_preface()).unwrap();
        harness.take_output();
        let _rest = harness.hold(budget.charge(budget.limit() - budget.used()).unwrap());
        // POST / with one field longer than a pooled head block, not
        // indexed: decoding it needs a block the budget has no room for.
        let mut block = vec![0x83, 0x86, 0x84, 0x00, 5];
        block.extend_from_slice(b"x-big");
        block.extend_from_slice(&[0x7f, 0xb9, 0x16]); // 127 + 2873 = 3000
        block.extend_from_slice(&[b'a'; 3000]);
        let streams = 2 * ERROR_RESET_MAX as u32;
        let mut refused = 0;
        for stream in (1..2 * streams).step_by(2) {
            let mut input = Vec::new();
            write(
                &wire::Headers {
                    stream,
                    flags: 5,
                    fragment: block.clone(),
                    priority: None,
                    padding: None,
                },
                &mut input,
            );
            harness.push(&input).unwrap();
            let output = frames(&harness.take_output());
            assert!(
                !output.iter().any(|f| matches!(f, Frame::GoAway(_))),
                "stream {stream}: {output:?}"
            );
            refused += output
                .iter()
                .filter(|f| {
                    matches!(f, Frame::Reset(r) if r.stream == stream
                        && r.code == ErrorCode::RefusedStream as u32)
                })
                .count();
        }
        assert_eq!(refused, streams as usize, "every stream refused once");
        assert!(!harness.ended());
    }

    #[test]
    fn a_stalled_upgrade_body_holds_back_only_its_own_stream() {
        use fictionet::stdlib::layer::{Chain, Children};
        // An `Upgrade: h2c` request whose child never reads its body. The
        // body came over HTTP/1, outside every receive window, so the
        // bytes it holds must not keep the connection's credit from the
        // client's other streams.
        let request = Request::builder()
            .method(Method::POST)
            .uri("/stall")
            .version(Version::HTTP_2)
            .body(())
            .unwrap();
        let body = Chunk::unpaid(vec![b'x'; 200_000]);
        let server = Chain::new(
            Http2::upgraded(
                &ScopeSource::default(),
                Limits::default(),
                &[],
                request,
                Some(body),
            )
            .unwrap(),
            Children::new(8, Http2::WINDOW, |_, opening: Opening, _| {
                Some(Sink::reading(opening.head.path() != Some(b"/stall")))
            }),
        );
        let mut harness = Harness::new(fictionet::Seed::from_u64(1), server);
        harness.push(&client_preface()).unwrap();
        harness.take_output();
        let mut input = headers_without_end(3);
        input.extend(window_of_data(3));
        harness.push(&input).unwrap();
        let output = frames(&harness.take_output());
        assert!(
            output
                .iter()
                .any(|f| matches!(f, Frame::WindowUpdate(w) if w.stream == 0)),
            "{output:?}"
        );
        assert!(!harness.ended());
    }

    /// Every head a child opens with carries its charge inside it, on the
    /// stream an `Upgrade: h2c` brought and on one a HEADERS frame opened:
    /// what is charged covers what the head holds, and goes with the head.
    #[test]
    fn every_opening_carries_the_charge_of_its_head() {
        use fictionet::stdlib::layer::{Chain, Children};
        let request = Request::builder()
            .method(Method::POST)
            .uri("/upgraded")
            .version(Version::HTTP_2)
            .body(())
            .unwrap();
        // Each head's path, what it is charged, and what it holds.
        let seen = Arc::new(std::sync::Mutex::new(Vec::new()));
        let noted = seen.clone();
        let server = Chain::new(
            Http2::upgraded(
                &ScopeSource::default(),
                Limits::default(),
                &[],
                request,
                None,
            )
            .unwrap(),
            Children::new(8, Http2::WINDOW, move |_, opening: Opening, _| {
                noted.lock().unwrap().push((
                    String::from_utf8_lossy(opening.head.path().unwrap_or_default()).into_owned(),
                    opening.head.fields().charged(),
                    opening.head.fields().capacity(),
                ));
                Some(Sink::reading(true))
            }),
        );
        let mut harness = Harness::new(fictionet::Seed::from_u64(1), server);
        harness.push(&client_preface()).unwrap();
        harness.push(&headers_without_end(3)).unwrap();
        let seen = seen.lock().unwrap();
        let paths: Vec<&str> = seen.iter().map(|(path, ..)| path.as_str()).collect();
        assert_eq!(paths, ["/upgraded", "/"], "both streams opened");
        for (path, charged, held) in seen.iter() {
            assert!(*held > 0, "{path}: a head holds something");
            assert!(charged >= held, "{path}: {charged} charged, {held} held");
        }
    }

    /// `POST /` over HTTP as one HEADERS frame on `stream`, its body to
    /// come.
    fn headers_without_end(stream: u32) -> Vec<u8> {
        let mut bytes = vec![0, 0, 3, 1, 4];
        bytes.extend_from_slice(&stream.to_be_bytes());
        bytes.extend_from_slice(&[0x83, 0x86, 0x84]);
        bytes
    }

    /// DATA on `stream` filling a whole default receive window.
    fn window_of_data(stream: u32) -> Vec<u8> {
        let mut bytes = Vec::new();
        for len in [16_384, 16_384, 16_384, 16_383] {
            write(
                &wire::Data {
                    stream,
                    flags: 0,
                    data: vec![b'y'; len],
                    padding: None,
                },
                &mut bytes,
            );
        }
        bytes
    }

    /// `POST <path>` over HTTP as one HEADERS frame on `stream`, its body to
    /// come.
    fn headers_to(stream: u32, path: &str) -> Vec<u8> {
        let mut block = vec![0x83, 0x86, 0x04, path.len() as u8];
        block.extend_from_slice(path.as_bytes());
        let mut bytes = Vec::new();
        write(
            &wire::Headers {
                stream,
                flags: 4,
                fragment: block,
                priority: None,
                padding: None,
            },
            &mut bytes,
        );
        bytes
    }

    #[test]
    fn a_child_that_stops_reading_stops_only_its_own_stream() {
        use fictionet::stdlib::layer::{Chain, Children};
        let server = Chain::new(
            Http2::new(&ScopeSource::default(), Limits::default()),
            Children::new(8, Http2::WINDOW, |_, opening: Opening, _| {
                Some(Sink::reading(opening.head.path() != Some(b"/stall")))
            }),
        );
        let mut harness = Harness::new(fictionet::Seed::from_u64(1), server);
        harness.push(&client_preface()).unwrap();
        harness.take_output();
        harness.push(&headers_to(1, "/stall")).unwrap();
        // The client sends stream 1 all the credit the server gives it.
        let (mut connection, mut stream) = (i64::from(WINDOW), i64::from(WINDOW));
        for _ in 0..64 {
            let n = connection.min(stream).min(16_384);
            if n == 0 {
                break;
            }
            let mut data = Vec::new();
            write(
                &wire::Data {
                    stream: 1,
                    flags: 0,
                    data: vec![b'y'; n as usize],
                    padding: None,
                },
                &mut data,
            );
            harness.push(&data).unwrap();
            connection -= n;
            stream -= n;
            for frame in frames(&harness.take_output()) {
                if let Frame::WindowUpdate(w) = frame {
                    match w.stream {
                        0 => connection += i64::from(w.increment),
                        1 => stream += i64::from(w.increment),
                        _ => {}
                    }
                }
            }
        }
        // Its child stopped reading, so stream 1 stopped; the connection
        // still has room for the other streams.
        assert_eq!(stream, 0);
        assert!(connection > 0, "{connection}");
        let mut input = headers_to(3, "/");
        input.extend(window_of_data(3));
        harness.push(&input).unwrap();
        let output = frames(&harness.take_output());
        assert!(!output.iter().any(|f| matches!(f, Frame::GoAway(_))));
        assert!(!harness.ended());
    }

    #[test]
    fn credit_returns_once_a_slow_child_reads() {
        use fictionet::stdlib::layer::{Chain, Children};
        let later = std::time::Duration::from_secs(1);
        let mut child = Some(Sink::reading_from(Instant::ZERO + later));
        let server = Chain::new(
            Http2::new(&ScopeSource::default(), Limits::default()),
            Children::new(8, Http2::WINDOW, move |_, _, _| {
                Some(child.take().expect("one stream"))
            }),
        );
        let mut harness = Harness::new(fictionet::Seed::from_u64(1), server);
        harness.push(&client_preface()).unwrap();
        harness.take_output();
        // The window goes up to the child, which does not read it yet: the
        // connection's credit comes back, the stream's does not.
        let mut input = headers_without_end(1);
        input.extend(window_of_data(1));
        harness.push(&input).unwrap();
        let output = frames(&harness.take_output());
        assert!(
            output
                .iter()
                .any(|f| matches!(f, Frame::WindowUpdate(w) if w.stream == 0)),
            "{output:?}"
        );
        assert!(
            !output
                .iter()
                .any(|f| matches!(f, Frame::WindowUpdate(w) if w.stream == 1)),
            "{output:?}"
        );
        // The child reads, long after the batch: the stream's credit comes
        // back with no more input.
        harness.advance(later).unwrap();
        let output = frames(&harness.take_output());
        assert!(
            output
                .iter()
                .any(|f| matches!(f, Frame::WindowUpdate(w) if w.stream == 1)),
            "{output:?}"
        );
        assert!(!harness.ended());
    }

    #[test]
    fn credit_held_for_a_stream_that_ends_returns() {
        use fictionet::stdlib::layer::{Chain, Children};
        // With a child window smaller than the stream's, the connection
        // holds the rest of a window of body for a child that never reads.
        // When the stream ends, those bytes are gone, and the client's
        // connection credit must come back.
        let server = Chain::new(
            Http2::new(&ScopeSource::default(), Limits::default()),
            Children::new(8, 16_384, |_, _, _| Some(Sink::reading(false))),
        );
        let mut harness = Harness::new(fictionet::Seed::from_u64(1), server);
        harness.push(&client_preface()).unwrap();
        let mut input = headers_without_end(1);
        input.extend(window_of_data(1));
        harness.push(&input).unwrap();
        harness.take_output();
        let mut reset = Vec::new();
        write(
            &wire::Reset {
                stream: 1,
                flags: 0,
                code: ErrorCode::Cancel as u32,
            },
            &mut reset,
        );
        harness.push(&reset).unwrap();
        let output = frames(&harness.take_output());
        assert!(
            output
                .iter()
                .any(|f| matches!(f, Frame::WindowUpdate(w) if w.stream == 0)),
            "{output:?}"
        );
        assert!(!harness.ended());
    }

    /// A child that fails on its first visit.
    #[derive(fictionet_buf::Audit)]
    struct Fails;

    impl Layer for Fails {
        type Lower = HttpExchange;
        type Upper = Top;
        type Report = Infallible;
        type Timer = ();
        type Work = Infallible;
        type Done = ();
        type Error = ();

        fn advance(&mut self, _: &mut Env<'_, Infallible>) -> Result<bool, ()> {
            Err(())
        }

        fn on_event(
            &mut self,
            _: &mut Env<'_, Infallible>,
            _: ExchangeEvent,
        ) -> Result<Admit<ExchangeEvent>, ()> {
            Ok(Admit::Taken)
        }

        fn on_command(
            &mut self,
            _: &mut Env<'_, Infallible>,
            command: Infallible,
        ) -> Result<Admit<Infallible>, ()> {
            match command {}
        }

        fn take_command(&mut self, _: &mut Env<'_, Self::Report>) -> Option<ExchangeCommand> {
            None
        }

        fn take_event(
            &mut self,
            _env: &mut crate::stdlib::layer::Env<'_, Self::Report, Self::Timer>,
        ) -> Option<Infallible> {
            None
        }
    }

    /// The code of the RST_STREAM that a request on stream 1 gets from
    /// `server`.
    fn reset_code<L>(server: L) -> u32
    where
        L: Layer<
                Lower = ByteStream,
                Upper = Top,
                Error: std::fmt::Debug,
                Report: fictionet_buf::Audit,
            > + fictionet_buf::Audit,
    {
        let mut harness = Harness::new(fictionet::Seed::from_u64(1), server);
        harness.push(&client_preface()).unwrap();
        harness.take_output();
        harness.push(&post(1, false)).unwrap();
        let output = frames(&harness.take_output());
        assert!(!harness.ended(), "the connection goes on");
        let codes: Vec<u32> = output
            .iter()
            .filter_map(|f| match f {
                Frame::Reset(r) if r.stream == 1 => Some(r.code),
                _ => None,
            })
            .collect();
        assert_eq!(codes.len(), 1, "one reset for the stream: {output:?}");
        codes[0]
    }

    /// A stream closed by the children above is reset with their cause: one
    /// they never took, past their limit, is refused, so the client may
    /// send it again; one taken that failed before its response began is
    /// an internal error, not a refusal.
    #[test]
    fn a_closed_stream_is_reset_with_the_childrens_cause() {
        use fictionet::stdlib::layer::{Chain, Children};
        let child_scopes = ScopeSource::default();
        let refused = ErrorCode::RefusedStream as u32;
        let limit = Chain::new(
            Http2::new(&child_scopes, Limits::default()),
            Children::new(0, Http2::WINDOW, |_, _, _| Some(Sink::reading(true))),
        );
        assert_eq!(reset_code(limit), refused, "past the limit");
        let failed = Chain::new(
            Http2::new(&child_scopes, Limits::default()),
            Children::new(8, Http2::WINDOW, |_, _, _| Some(Fails)),
        );
        assert_eq!(
            reset_code(failed),
            ErrorCode::InternalError as u32,
            "failed after it was taken"
        );
    }

    #[test]
    fn settings_that_fail_are_not_acknowledged() {
        let mut harness = harness();
        push(&mut harness, &client_preface());
        // Stream 1 is open, its send window raised to 2^31 - 1.
        let mut input = headers_without_end(1);
        write(
            &wire::WindowUpdate {
                stream: 1,
                flags: 0,
                increment: wire::MAX_WINDOW - WINDOW as u32,
            },
            &mut input,
        );
        push(&mut harness, &input);
        // One more byte of initial window takes it past 2^31 - 1: a
        // connection error (RFC 9113 section 6.9.2), so the settings were
        // never applied and get no acknowledgment (section 6.5.3).
        let mut settings = Vec::new();
        write(
            &wire::Settings {
                flags: 0,
                entries: vec![wire::Setting {
                    id: 4,
                    value: WINDOW as u32 + 1,
                }],
            },
            &mut settings,
        );
        let output = frames(&push(&mut harness, &settings));
        assert!(
            output.iter().any(|f| matches!(f, Frame::GoAway(g)
                if g.code == ErrorCode::FlowControlError as u32)),
            "{output:?}"
        );
        assert!(
            !output
                .iter()
                .any(|f| matches!(f, Frame::Settings(s) if s.flags & 1 != 0)),
            "{output:?}"
        );
    }

    /// A stream whose response has ended has no active send window: a
    /// change of initial window that would take that window past 2^31 - 1
    /// leaves it alone, and is no error (RFC 9113 section 6.9.2 applies the
    /// change to streams open or half closed (remote) only).
    #[test]
    fn an_initial_window_change_leaves_ended_responses_alone() {
        let mut harness = answering(BODY.to_vec(), BODY.len(), Budget::new(1 << 24));
        harness.push(&client_preface()).unwrap();
        harness.take_output();
        // The response to stream 1 is framed to its END_STREAM, but the
        // transport has not taken it yet: the stream is still known.
        harness.withhold();
        let mut encoder = hpack::Encoder::new(4096);
        harness.push(&get(&mut encoder, 1, "/")).unwrap();
        // Its send window, raised to exactly 2^31 - 1.
        let mut input = Vec::new();
        write(
            &wire::WindowUpdate {
                stream: 1,
                flags: 0,
                increment: wire::MAX_WINDOW - (WINDOW as u32 - BODY.len() as u32),
            },
            &mut input,
        );
        write(
            &wire::Settings {
                flags: 0,
                entries: vec![wire::Setting {
                    id: 4,
                    value: WINDOW as u32 + 1,
                }],
            },
            &mut input,
        );
        harness.push(&input).unwrap();
        harness.allow_all().unwrap();
        let output = frames(harness.output());
        assert!(
            !output.iter().any(|f| matches!(f, Frame::GoAway(_))),
            "{output:?}"
        );
        assert!(
            output
                .iter()
                .any(|f| matches!(f, Frame::Settings(s) if s.flags & 1 != 0)),
            "{output:?}"
        );
        let body: Vec<u8> = output
            .iter()
            .filter_map(|f| match f {
                Frame::Data(d) if d.stream == 1 => Some(d.data.clone()),
                _ => None,
            })
            .flatten()
            .collect();
        assert_eq!(body, BODY);
    }

    const BODY: &[u8] = b"hello";

    /// A stream's child installed in place of [`Respond`]: with a request
    /// for `/stuck` it never takes an event; otherwise it answers with
    /// [`BODY`] once the request ends.
    #[derive(fictionet_buf::Audit)]
    struct Picky {
        stuck: bool,
        body: Vec<u8>,
        /// The bytes of body each command carries.
        piece: usize,
        out: VecDeque<ExchangeCommand>,
    }

    impl Picky {
        fn new(opening: Opening) -> Self {
            Self::answering(opening, BODY.to_vec(), BODY.len())
        }

        /// The same, answering with `body` in commands of `piece` bytes.
        fn answering(opening: Opening, body: Vec<u8>, piece: usize) -> Self {
            let mut picky = Picky {
                stuck: opening.head.path() == Some(b"/stuck"),
                body,
                piece,
                out: VecDeque::new(),
            };
            if opening.ended && !picky.stuck {
                picky.answer();
            }
            picky
        }

        fn answer(&mut self) {
            self.out
                .push_back(ExchangeCommand::Head(Box::new(ResponseHead {
                    status: StatusCode::OK,
                    headers: HeaderMap::new(),
                    end: false,
                })));
            for piece in self.body.chunks(self.piece) {
                self.out
                    .push_back(ExchangeCommand::Data(Chunk::unpaid(piece.to_vec())));
            }
            self.out.push_back(ExchangeCommand::End);
        }
    }

    impl Layer for Picky {
        type Lower = HttpExchange;
        type Upper = Top;
        type Report = ();
        type Timer = ();
        type Work = Infallible;
        type Done = ();
        type Error = Infallible;

        fn on_event(
            &mut self,
            _: &mut Env<'_, ()>,
            event: ExchangeEvent,
        ) -> Result<Admit<ExchangeEvent>, Infallible> {
            if self.stuck {
                return Ok(Admit::Blocked(event));
            }
            if matches!(event, ExchangeEvent::End | ExchangeEvent::Trailers(_)) {
                self.answer();
            }
            Ok(Admit::Taken)
        }

        fn on_command(
            &mut self,
            _: &mut Env<'_, ()>,
            command: Infallible,
        ) -> Result<Admit<Infallible>, Infallible> {
            match command {}
        }

        fn take_command(&mut self, _: &mut Env<'_, Self::Report>) -> Option<ExchangeCommand> {
            self.out.pop_front()
        }

        fn take_event(
            &mut self,
            _env: &mut crate::stdlib::layer::Env<'_, Self::Report, Self::Timer>,
        ) -> Option<Infallible> {
            None
        }
    }

    fn request_block(encoder: &mut hpack::Encoder, method: &str, path: &str) -> Vec<u8> {
        let mut block = Vec::new();
        encoder
            .encode_block(
                &[
                    hpack::Field::new(":method", method),
                    hpack::Field::new(":scheme", "http"),
                    hpack::Field::new(":path", path),
                ],
                &mut block,
            )
            .unwrap();
        block
    }

    #[test]
    fn announced_data_length_is_checked_before_payload_arrives() {
        let server = fictionet::stdlib::layer::Chain::new(
            Http2::new(&ScopeSource::default(), Limits::default()),
            fictionet::stdlib::layer::Children::new(16, Http2::WINDOW, |_, opening, _| {
                Some(Picky::new(opening))
            }),
        );
        let mut harness = Harness::new(fictionet::Seed::from_u64(2), server);
        harness.push(&client_preface()).unwrap();
        harness.take_output();
        let mut fragment = Vec::new();
        hpack::Encoder::default()
            .encode_block(
                &[
                    hpack::Field::new(":method", "POST"),
                    hpack::Field::new(":scheme", "http"),
                    hpack::Field::new(":path", "/"),
                    hpack::Field::new("content-length", "1"),
                ],
                &mut fragment,
            )
            .unwrap();
        let mut input = Vec::new();
        write(
            &wire::Headers {
                stream: 1,
                flags: 4,
                fragment,
                priority: None,
                padding: None,
            },
            &mut input,
        );
        harness.push(&input).unwrap();
        harness.take_output();
        let mut data = Vec::new();
        write(
            &wire::Data {
                stream: 1,
                flags: 9,
                data: vec![0; 2],
                padding: Some(vec![0; 3]),
            },
            &mut data,
        );
        // Only the frame header and pad length arrive. The parser already
        // knows the payload length, before any body storage is admitted.
        harness.push(&data[..10]).unwrap();
        let output = frames(&harness.take_output());
        assert!(output.iter().any(|f| matches!(f, Frame::Reset(r)
            if r.stream == 1 && r.code == ErrorCode::ProtocolError as u32)));
        assert!(!harness.ended());
    }

    /// RFC 9113 section 8.2.1: a field value must not start or end with a
    /// space or tab, and a request with one is malformed: its stream is
    /// reset with PROTOCOL_ERROR (section 8.1.1). Whitespace inside a value
    /// is fine.
    #[test]
    fn a_value_with_whitespace_at_either_end_is_malformed() {
        for (value, valid) in [
            (" v", false),
            ("v ", false),
            ("\tv", false),
            ("v\t", false),
            ("a b\tc", true),
            ("", true),
        ] {
            let server = fictionet::stdlib::layer::Chain::new(
                Http2::new(&ScopeSource::default(), Limits::default()),
                fictionet::stdlib::layer::Children::new(16, Http2::WINDOW, |_, opening, _| {
                    Some(Picky::new(opening))
                }),
            );
            let mut harness = Harness::new(fictionet::Seed::from_u64(2), server);
            harness.push(&client_preface()).unwrap();
            harness.take_output();
            let mut fragment = Vec::new();
            hpack::Encoder::default()
                .encode_block(
                    &[
                        hpack::Field::new(":method", "GET"),
                        hpack::Field::new(":scheme", "http"),
                        hpack::Field::new(":path", "/"),
                        hpack::Field::new("x-field", value),
                    ],
                    &mut fragment,
                )
                .unwrap();
            let mut input = Vec::new();
            write(
                &wire::Headers {
                    stream: 1,
                    flags: 5,
                    fragment,
                    priority: None,
                    padding: None,
                },
                &mut input,
            );
            harness.push(&input).unwrap();
            let output = frames(&harness.take_output());
            assert_eq!(
                output.iter().any(|f| matches!(f, Frame::Reset(r)
                if r.stream == 1 && r.code == ErrorCode::ProtocolError as u32)),
                !valid,
                "value {value:?}"
            );
        }
    }

    #[test]
    fn content_length_is_enforced_before_any_exchange_child() {
        for (length, pieces, trailers, valid) in [
            (1, vec![], false, false),
            (2, vec![1], false, false),
            (1, vec![2], false, false),
            (2, vec![1], true, false),
            (2, vec![1, 2], false, false),
            (2, vec![1, 1], false, true),
            (2, vec![1, 1], true, true),
            (0, vec![], false, true),
        ] {
            let server = fictionet::stdlib::layer::Chain::new(
                Http2::new(&ScopeSource::default(), Limits::default()),
                fictionet::stdlib::layer::Children::new(16, Http2::WINDOW, |_, opening, _| {
                    Some(Picky::new(opening))
                }),
            );
            let mut harness = Harness::new(fictionet::Seed::from_u64(2), server);
            harness.push(&client_preface()).unwrap();
            harness.take_output();
            let mut encoder = hpack::Encoder::default();
            let mut fragment = Vec::new();
            encoder
                .encode_block(
                    &[
                        hpack::Field::new(":method", "POST"),
                        hpack::Field::new(":scheme", "http"),
                        hpack::Field::new(":path", "/"),
                        hpack::Field::new("content-length", length.to_string()),
                    ],
                    &mut fragment,
                )
                .unwrap();
            let mut input = Vec::new();
            write(
                &wire::Headers {
                    stream: 1,
                    flags: if pieces.is_empty() { 5 } else { 4 },
                    fragment,
                    priority: None,
                    padding: None,
                },
                &mut input,
            );
            for (i, size) in pieces.iter().enumerate() {
                write(
                    &wire::Data {
                        stream: 1,
                        flags: 8 | u8::from(!trailers && i + 1 == pieces.len()),
                        data: vec![0; *size],
                        padding: Some(vec![0; 3]),
                    },
                    &mut input,
                );
            }
            if trailers {
                write(
                    &wire::Headers {
                        stream: 1,
                        flags: 5,
                        fragment: Vec::new(),
                        priority: None,
                        padding: None,
                    },
                    &mut input,
                );
            }
            harness.push(&input).unwrap();
            let output = frames(&harness.take_output());
            assert_eq!(
                output.iter().any(|f| matches!(f, Frame::Reset(r)
                if r.stream == 1 && r.code == ErrorCode::ProtocolError as u32)),
                !valid,
                "length {length}, pieces {pieces:?}, trailers {trailers}"
            );
            if valid {
                assert!(
                    output
                        .iter()
                        .any(|f| matches!(f, Frame::Headers(h) if h.stream == 1))
                );
            }
            assert!(!output.iter().any(|f| matches!(f, Frame::GoAway(_))));
            assert!(!harness.ended());
        }
    }

    #[test]
    fn a_child_that_never_reads_holds_up_neither_its_siblings_nor_the_connection() {
        let server = fictionet::stdlib::layer::Chain::new(
            Http2::new(&ScopeSource::default(), Limits::default()),
            fictionet::stdlib::layer::Children::new(16, Http2::WINDOW, |_, opening, _| {
                Some(Picky::new(opening))
            }),
        );
        let mut harness = Harness::new(fictionet::Seed::from_u64(2), server);
        // The client's streams start with no window, so a response body
        // goes out only after the client's WINDOW_UPDATE is read.
        let mut input = wire::PREFACE.to_vec();
        write(
            &wire::Settings {
                flags: 0,
                entries: vec![wire::Setting { id: 4, value: 0 }],
            },
            &mut input,
        );
        write(
            &wire::Settings {
                flags: 1,
                entries: Vec::new(),
            },
            &mut input,
        );
        harness.push(&input).unwrap();
        harness.take_output();

        let mut encoder = hpack::Encoder::new(4096);
        let mut input = Vec::new();
        // Stream 1's child never reads: its body comes in far more pieces
        // than a child holds, and past half the connection's window.
        write(
            &wire::Headers {
                stream: 1,
                flags: 4,
                fragment: request_block(&mut encoder, "POST", "/stuck"),
                priority: None,
                padding: None,
            },
            &mut input,
        );
        for _ in 0..200 {
            write(
                &wire::Data {
                    stream: 1,
                    flags: 0,
                    data: vec![0; 200],
                    padding: None,
                },
                &mut input,
            );
        }
        // Behind it: connection traffic and a sibling request.
        write(
            &wire::Ping {
                flags: 0,
                opaque: *b"isolated",
            },
            &mut input,
        );
        write(
            &wire::Settings {
                flags: 0,
                entries: vec![wire::Setting { id: 2, value: 0 }],
            },
            &mut input,
        );
        write(
            &wire::Headers {
                stream: 3,
                flags: 5,
                fragment: request_block(&mut encoder, "GET", "/"),
                priority: None,
                padding: None,
            },
            &mut input,
        );
        write(
            &wire::WindowUpdate {
                stream: 3,
                flags: 0,
                increment: BODY.len() as u32,
            },
            &mut input,
        );
        harness.push(&input).unwrap();
        let output = frames(&harness.take_output());

        assert!(
            output.iter().any(|f| matches!(f, Frame::Ping(p)
                if p.flags & 1 == 1 && p.opaque == *b"isolated")),
            "{output:?}"
        );
        assert!(
            output
                .iter()
                .any(|f| matches!(f, Frame::Settings(s) if s.flags & 1 == 1))
        );
        // The stuck child alone is reset, and the body it never read gives
        // the connection's window back.
        assert!(
            output
                .iter()
                .any(|f| matches!(f, Frame::Reset(r) if r.stream == 1))
        );
        assert!(
            output
                .iter()
                .any(|f| matches!(f, Frame::WindowUpdate(w) if w.stream == 0))
        );
        assert!(
            output
                .iter()
                .any(|f| matches!(f, Frame::Headers(h) if h.stream == 3))
        );
        let body: Vec<u8> = output
            .iter()
            .filter_map(|f| match f {
                Frame::Data(d) if d.stream == 3 => Some(d.data.clone()),
                _ => None,
            })
            .flatten()
            .collect();
        assert_eq!(body, BODY);
        assert!(!output.iter().any(|f| matches!(f, Frame::GoAway(_))));
        assert!(!harness.ended());
    }

    #[test]
    fn late_frames_on_a_reset_stream_are_ignored() {
        let mut harness = harness();
        push(&mut harness, &client_preface());
        let output = frames(&push(&mut harness, &post(1, true)));
        assert!(output.iter().any(|f| matches!(f, Frame::Reset(r)
            if r.stream == 1 && r.code == ErrorCode::ProtocolError as u32)));
        // The server reset stream 1, so it ignores the stream's late frames
        // for a while (RFC 9113 section 5.1), even ones that would be
        // stream errors on an open stream.
        for late in [
            post(1, false),
            post(1, true),
            // PRIORITY with a 4-byte payload.
            vec![0, 0, 4, 2, 0, 0, 0, 0, 1, 0, 0, 0, 0],
        ] {
            assert_eq!(frames(&push(&mut harness, &late)), [], "{late:?}");
        }
        assert!(!harness.ended());
    }

    /// A DATA frame of one byte on `stream`.
    fn data(stream: u32) -> Vec<u8> {
        let mut bytes = Vec::new();
        write(
            &wire::Data {
                stream,
                flags: 0,
                data: vec![0],
                padding: None,
            },
            &mut bytes,
        );
        bytes
    }

    #[test]
    fn late_frames_on_a_reset_stream_are_ignored_however_late() {
        // RFC 9113 section 5.1: frames on a stream the server reset are
        // discarded, and a timer is no signal that the client saw the
        // reset. A client on a slow path sends trailers after a second.
        let mut harness = harness();
        push(&mut harness, &client_preface());
        let output = frames(&push(&mut harness, &post(1, true)));
        assert!(
            output
                .iter()
                .any(|f| matches!(f, Frame::Reset(r) if r.stream == 1))
        );
        harness.advance(Duration::from_secs(5)).unwrap();
        for late in [post(1, false), data(1)] {
            assert_eq!(frames(&push(&mut harness, &late)), [], "{late:?}");
        }
        assert!(!harness.ended());
    }

    #[test]
    fn the_newest_reset_is_remembered_when_the_list_is_full() {
        let mut harness = harness();
        push(&mut harness, &client_preface());
        let streams: Vec<u32> = (0..RESET_MAX as u32 + 1).map(|n| 2 * n + 1).collect();
        for &stream in &streams {
            let output = frames(&push(&mut harness, &post(stream, true)));
            assert!(
                output
                    .iter()
                    .any(|f| matches!(f, Frame::Reset(r) if r.stream == stream))
            );
        }
        let newest = *streams.last().unwrap();
        assert_eq!(frames(&push(&mut harness, &post(newest, false))), []);
        assert!(!harness.ended());
    }

    #[test]
    fn a_reset_of_a_closed_stream_leaves_it_closed() {
        // Stream 3 skips stream 1, which closes (RFC 9113 section 5.1.1).
        // DATA on it is a stream error (section 6.1), but the reset is not
        // one the client can have frames in flight for: HEADERS on stream 1
        // is still an identifier below one already used.
        let mut harness = harness();
        push(&mut harness, &client_preface());
        push(&mut harness, &post(3, false));
        let output = frames(&push(&mut harness, &data(1)));
        assert!(output.iter().any(|f| matches!(f, Frame::Reset(r)
            if r.stream == 1 && r.code == ErrorCode::StreamClosed as u32)));
        let output = frames(&push(&mut harness, &post(1, false)));
        assert!(
            output.iter().any(|f| matches!(f, Frame::GoAway(g)
                if g.code == ErrorCode::ProtocolError as u32)),
            "{output:?}"
        );
        assert!(harness.ended());
    }

    /// A server whose streams answer `GET` with `body`, charging `budget`.
    fn answering(
        body: Vec<u8>,
        piece: usize,
        budget: Budget,
    ) -> Harness<
        impl Layer<
            Lower = ByteStream,
            Upper = Top,
            Error: std::fmt::Debug,
            Report: fictionet_buf::Audit,
        > + fictionet_buf::Audit,
    > {
        use fictionet::stdlib::layer::{Chain, Children};
        let server = Chain::new(
            Http2::new(&ScopeSource::default(), Limits::default()),
            Children::new(16, Http2::WINDOW, move |_, opening, _| {
                Some(Picky::answering(opening, body.clone(), piece))
            }),
        );
        Harness::with_budget(fictionet::Seed::from_u64(3), server, budget)
    }

    /// `GET <path>` on `stream`, with no body.
    fn get(encoder: &mut hpack::Encoder, stream: u32, path: &str) -> Vec<u8> {
        let mut bytes = Vec::new();
        write(
            &wire::Headers {
                stream,
                flags: 5,
                fragment: request_block(encoder, "GET", path),
                priority: None,
                padding: None,
            },
            &mut bytes,
        );
        bytes
    }

    /// A response the client never lets out, by withholding its window,
    /// ends with its stream once it has waited the write timeout: the
    /// stream is reset, not before, and the connection goes on.
    #[test]
    fn a_response_held_back_by_the_clients_window_is_reset_after_the_write_timeout() {
        let mut harness = answering(vec![b'w'; 1000], 1000, Budget::unlimited());
        // The client gives each stream a window of nothing.
        let mut preface = wire::PREFACE.to_vec();
        write(
            &wire::Settings {
                flags: 0,
                entries: vec![wire::Setting { id: 4, value: 0 }],
            },
            &mut preface,
        );
        write(
            &wire::Settings {
                flags: 1,
                entries: Vec::new(),
            },
            &mut preface,
        );
        harness.push(&preface).unwrap();
        harness.take_output();
        let mut encoder = hpack::Encoder::new(4096);
        harness.push(&get(&mut encoder, 1, "/")).unwrap();
        let output = frames(&harness.take_output());
        assert!(
            output
                .iter()
                .any(|f| matches!(f, Frame::Headers(h) if h.stream == 1)),
            "{output:?}"
        );
        assert!(!output.iter().any(|f| matches!(f, Frame::Data(_))));
        let reset = |output: &[Frame]| {
            output.iter().any(|f| {
                matches!(f, Frame::Reset(r) if r.stream == 1
                    && r.code == ErrorCode::Cancel as u32)
            })
        };
        let timeout = Limits::default().write_timeout;
        harness.advance(timeout - Duration::from_millis(1)).unwrap();
        assert!(!reset(&frames(&harness.take_output())), "reset early");
        harness.advance(Duration::from_millis(1)).unwrap();
        let output = frames(&harness.take_output());
        assert!(reset(&output), "{output:?}");
        assert!(!output.iter().any(|f| matches!(f, Frame::GoAway(_))));
        assert!(!harness.ended());

        // A client that opens the window a little at a time lets a frame
        // out each time, and each frame starts the wait again.
        harness.push(&get(&mut encoder, 3, "/")).unwrap();
        harness.take_output();
        let mut sent = 0;
        for _ in 0..4 {
            harness.advance(timeout - Duration::from_secs(1)).unwrap();
            let mut update = Vec::new();
            write(
                &wire::WindowUpdate {
                    stream: 3,
                    flags: 0,
                    increment: 1,
                },
                &mut update,
            );
            harness.push(&update).unwrap();
            let output = frames(&harness.take_output());
            assert!(
                !output.iter().any(|f| matches!(f, Frame::Reset(_))),
                "{output:?}"
            );
            sent += output
                .iter()
                .filter(|f| matches!(f, Frame::Data(d) if d.stream == 3))
                .count();
        }
        assert_eq!(sent, 4, "a frame for each byte of window");
    }

    #[test]
    fn running_out_of_budget_mid_frame_finishes_the_frame_before_goaway() {
        // A whole frame of body: its DATA header and payload go down as
        // separate writes.
        let body = vec![b'z'; wire::DEFAULT_FRAME_SIZE];
        let budget = Budget::new(1 << 24);
        let mut harness = answering(body.clone(), body.len(), budget.clone());
        harness.push(&client_preface()).unwrap();
        harness.take_output();
        harness.withhold();
        let mut encoder = hpack::Encoder::new(4096);
        harness.push(&get(&mut encoder, 1, "/")).unwrap();
        // The transport takes the response's HEADERS frame and part of the
        // DATA frame's header; the payload waits behind it.
        harness.allow(wire::HEADER_LEN).unwrap();
        let head = wire::FrameHeader::parse(harness.output()).unwrap();
        assert_eq!(head.kind, 1, "the response's HEADERS go first");
        harness.allow(head.length + 4).unwrap();
        // The budget runs out, and then the control reserve, while PINGs
        // wait for their answers: the answers past the reserve have no
        // room.
        let _rest = harness.hold(budget.charge(budget.limit() - budget.used()).unwrap());
        let mut ping = Vec::new();
        for _ in 0..=CONTROL {
            write(
                &wire::Ping {
                    flags: 0,
                    opaque: *b"overfull",
                },
                &mut ping,
            );
        }
        harness.push(&ping).unwrap();
        harness.allow_all().unwrap();
        let output = whole_frames(harness.output()).expect("the output is whole frames");
        let sent: Vec<u8> = output
            .iter()
            .filter_map(|f| match f {
                Frame::Data(d) if d.stream == 1 => Some(d.data.clone()),
                _ => None,
            })
            .flatten()
            .collect();
        assert_eq!(sent, body);
        assert!(
            matches!(output.last(), Some(Frame::GoAway(g))
                if g.code == ErrorCode::EnhanceYourCalm as u32),
            "{output:?}"
        );
        assert!(harness.ended());
    }

    #[test]
    fn a_body_in_many_small_frames_charges_the_queue_that_holds_it() {
        use fictionet::stdlib::layer::{Chain, Children};
        // A child that grants one byte of credit and never reads: the rest
        // of the body waits in the connection, one queue entry per frame.
        let budget = Budget::unlimited();
        let server = Chain::new(
            Http2::new(&ScopeSource::default(), Limits::default()),
            Children::new(8, 1, |_, _, _| Some(Sink::reading(false))),
        );
        let mut harness =
            Harness::with_budget(fictionet::Seed::from_u64(4), server, budget.clone());
        harness.push(&client_preface()).unwrap();
        harness.push(&headers_without_end(1)).unwrap();
        let before = budget.used();
        let count = 8192;
        let mut input = Vec::new();
        for _ in 0..count {
            write(
                &wire::Data {
                    stream: 1,
                    flags: 0,
                    data: vec![b'y'],
                    padding: None,
                },
                &mut input,
            );
        }
        harness.push(&input).unwrap();
        assert!(!harness.ended());
        let charged = budget.used() - before;
        assert!(
            charged >= count * size_of::<Chunk>(),
            "{charged} bytes charged for {count} queued pieces"
        );
    }

    #[test]
    fn a_response_in_many_small_pieces_charges_the_queue_that_holds_it() {
        let count = 4096;
        let budget = Budget::unlimited();
        let mut harness = answering(vec![b'p'; count], 1, budget.clone());
        // The client's streams start with no window: the body waits in
        // the connection.
        let mut input = wire::PREFACE.to_vec();
        write(
            &wire::Settings {
                flags: 0,
                entries: vec![wire::Setting { id: 4, value: 0 }],
            },
            &mut input,
        );
        write(
            &wire::Settings {
                flags: 1,
                entries: Vec::new(),
            },
            &mut input,
        );
        harness.push(&input).unwrap();
        let before = budget.used();
        let mut encoder = hpack::Encoder::new(4096);
        harness.push(&get(&mut encoder, 1, "/")).unwrap();
        let output = frames(&harness.take_output());
        assert!(
            output
                .iter()
                .any(|f| matches!(f, Frame::Headers(h) if h.stream == 1))
        );
        assert!(!output.iter().any(|f| matches!(f, Frame::Data(_))));
        let charged = budget.used() - before;
        assert!(
            charged >= count * size_of::<Chunk>(),
            "{charged} bytes charged for {count} queued pieces"
        );
    }

    #[test]
    fn received_trailers_are_charged_while_they_are_held() {
        let budget = Budget::unlimited();
        // `/stuck` takes no event, so the trailers wait for it.
        let mut harness = answering(BODY.to_vec(), BODY.len(), budget.clone());
        harness.push(&client_preface()).unwrap();
        harness.push(&headers_to(1, "/stuck")).unwrap();
        let before = budget.used();
        let value = vec![b'v'; 4000];
        let mut block = Vec::new();
        hpack::Encoder::new(0)
            .encode_block(
                &[hpack::Field::new("x-trailer", value.as_slice())],
                &mut block,
            )
            .unwrap();
        let mut input = Vec::new();
        write(
            &wire::Headers {
                stream: 1,
                flags: 5,
                fragment: block,
                priority: None,
                padding: None,
            },
            &mut input,
        );
        harness.push(&input).unwrap();
        let held = budget.used() - before;
        assert!(held >= value.len(), "{held} bytes charged while held");
        // The client gives up on the stream: the trailers are dropped, and
        // their charge with them.
        let mut reset = Vec::new();
        write(
            &wire::Reset {
                stream: 1,
                flags: 0,
                code: ErrorCode::Cancel as u32,
            },
            &mut reset,
        );
        harness.push(&reset).unwrap();
        assert!(budget.used() < before + value.len());
        assert!(!harness.ended());
    }

    /// Trailers are paid for before they are decoded. With no room for
    /// them the connection waits, resetting nothing, and reads them once
    /// memory frees.
    #[test]
    fn trailers_without_room_wait_for_memory() {
        let budget = Budget::new(4 << 20);
        let mut harness = answering(BODY.to_vec(), BODY.len(), budget.clone());
        harness.push(&client_preface()).unwrap();
        harness.push(&headers_to(1, "/stuck")).unwrap();
        harness.take_output();
        let value = vec![b'v'; 4000];
        let mut block = Vec::new();
        hpack::Encoder::new(0)
            .encode_block(
                &[hpack::Field::new("x-trailer", value.as_slice())],
                &mut block,
            )
            .unwrap();
        let mut input = Vec::new();
        write(
            &wire::Headers {
                stream: 1,
                flags: 5,
                fragment: block,
                priority: None,
                padding: None,
            },
            &mut input,
        );
        let before = budget.used();
        let rest = harness.hold(budget.charge(budget.limit() - before).unwrap());
        harness.push(&input).unwrap();
        let resets = |output: &[u8]| {
            frames(output)
                .iter()
                .any(|f| matches!(f, Frame::Reset(r) if r.stream == 1))
        };
        assert!(!resets(&harness.take_output()), "the stream was reset");
        assert!(!harness.ended());
        drop(rest);
        harness.settle().unwrap();
        assert!(!resets(&harness.take_output()), "the stream was reset");
        assert!(!harness.ended());
        let held = budget.used() - before;
        assert!(held >= value.len(), "the trailers were not read: {held}");
    }

    /// A header block split into CONTINUATION frames is joined in storage
    /// charged as it grows. With no room for it the connection waits,
    /// ending nothing, and reads the block once memory frees.
    #[test]
    fn a_split_block_without_room_waits_for_memory() {
        let budget = Budget::new(4 << 20);
        let mut harness = answering(BODY.to_vec(), BODY.len(), budget.clone());
        harness.push(&client_preface()).unwrap();
        harness.take_output();
        // A head larger than all the input the connection keeps, so the
        // storage kept for joining split blocks cannot hold it.
        let mut encoder = hpack::Encoder::new(4096);
        encoder.set_huffman(false);
        let fields = [
            hpack::Field::new(":method", "GET"),
            hpack::Field::new(":scheme", "http"),
            hpack::Field::new(":path", "/"),
            hpack::Field::new("x-pad", vec![b'p'; INPUT]),
        ];
        let mut block = Vec::new();
        encoder.encode_block(&fields, &mut block).unwrap();
        let mut input = Vec::new();
        write(
            &wire::Headers {
                stream: 1,
                flags: 1,
                fragment: block[..2].to_vec(),
                priority: None,
                padding: None,
            },
            &mut input,
        );
        let rest: Vec<&[u8]> = block[2..].chunks(wire::DEFAULT_FRAME_SIZE).collect();
        for (i, fragment) in rest.iter().enumerate() {
            write(
                &wire::Continuation {
                    stream: 1,
                    flags: if i + 1 == rest.len() { 4 } else { 0 },
                    fragment: fragment.to_vec(),
                },
                &mut input,
            );
        }
        let rest = harness.hold(budget.charge(budget.limit() - budget.used()).unwrap());
        harness.push(&input).unwrap();
        let output = frames(&harness.take_output());
        assert!(
            !output.iter().any(|f| matches!(f, Frame::GoAway(_))),
            "{output:?}"
        );
        assert!(!harness.ended());
        drop(rest);
        harness.settle().unwrap();
        let output = frames(&harness.take_output());
        assert!(
            output
                .iter()
                .any(|f| matches!(f, Frame::Headers(h) if h.stream == 1)),
            "the request was not answered: {output:?}"
        );
        assert!(!harness.ended());
    }

    /// The request a child makes of a head holds at most the head's bound
    /// for it, which the child charges before it makes the request: over
    /// heads of a few fields and of many, with names repeated and not, and
    /// with `cookie` split across fields, which the request joins.
    #[test]
    fn a_request_made_from_a_head_holds_at_most_its_bound() {
        use http::{HeaderMap, HeaderName, HeaderValue, Request};
        /// Owned HTTP head storage. `http` hides allocation capacities, so charge
        /// string lengths and the header map's capacity, including shared values
        /// in full. Extensions and third-party allocation overhead are excluded.
        fn request_held<B>(request: &Request<B>) -> usize {
            let uri = request.uri();
            std::mem::size_of::<http::request::Parts>()
                + request.method().as_str().len()
                + uri.scheme_str().map_or(0, str::len)
                + uri.authority().map_or(0, |a| a.as_str().len())
                + uri.path_and_query().map_or(0, |p| p.as_str().len())
                + headers_held(request.headers())
        }

        /// What a header map holds beyond its inline value, counted as for
        /// [`request_held`].
        fn headers_held(headers: &HeaderMap) -> usize {
            let slots = headers.capacity() + headers.len() - headers.keys_len();
            slots * std::mem::size_of::<(HeaderName, HeaderValue)>()
                + headers
                    .iter()
                    .map(|(name, value)| name.as_str().len() + value.as_bytes().len())
                    .sum::<usize>()
        }

        let mut encoder = hpack::Encoder::new(4096);
        let mut table = hpack::Table::new(4096);
        let limits = Limits {
            head: crate::stdlib::protocols::http1::Limits {
                headers: 1024,
                head: 1 << 20,
                ..Limits::default().head
            },
            ..Limits::default()
        };
        // A head has at most 256 fields; four are its pseudo-fields.
        let shapes: [(usize, usize); 6] =
            [(1, 1), (3, 3), (40, 7), (127, 127), (128, 128), (252, 9)];
        for (round, &(count, names)) in shapes.iter().cycle().take(60).enumerate() {
            let mut fields = vec![
                hpack::Field::new(":method", "GET"),
                hpack::Field::new(":scheme", "https"),
                hpack::Field::new(":authority", "example.test"),
                hpack::Field::new(":path", "/a/b?c=d"),
            ];
            fields.extend((0..count).map(|i| {
                let value = vec![b'a' + (round % 26) as u8; (i * 7 + round) % 90];
                let name = if i % 5 == 4 {
                    "cookie".to_owned()
                } else {
                    format!("x-t{}", i % names)
                };
                hpack::Field::new(name, value)
            }));
            let mut bytes = Vec::new();
            encoder.encode_block(&fields, &mut bytes).unwrap();
            let mut block = Fields::new();
            table
                .decode_block(&bytes, &mut block, &Budget::unlimited(), hpack::MAX_DECODED)
                .unwrap();
            let head = request_head(block, limits).expect("a valid head");
            let request = head.to_http().expect("a request http takes");
            let held = request_held(&request);
            assert!(
                held <= head.most_http(),
                "{count} fields hold {held}, more than the bound {}",
                head.most_http()
            );
        }
    }

    /// Every write the server queues for the transport after a request
    /// for `body`.
    fn writes_for(body: Vec<u8>) -> Vec<Chunk> {
        let mut harness = answering(body.clone(), body.len(), Budget::unlimited());
        harness.push(&client_preface()).unwrap();
        harness.take_output();
        harness.withhold();
        let mut encoder = hpack::Encoder::new(4096);
        harness.push(&get(&mut encoder, 1, "/")).unwrap();
        let mut writes = Vec::new();
        while let Some(command) = harness.driver(|driver, room| driver.take_command(room)).unwrap() {
            if let StreamCommand::Write(chunk) = command {
                writes.push(chunk);
            }
        }
        writes
    }

    #[test]
    fn a_short_data_frame_goes_down_in_one_write() {
        let body = vec![b's'; 100];
        let writes = writes_for(body.clone());
        // Each write is whole frames, so a TLS layer below seals a frame's
        // header and payload together.
        for write in &writes {
            assert!(whole_frames(write).is_some(), "{write:?}");
        }
        let sent: Vec<u8> = writes
            .iter()
            .flat_map(|write| frames(write))
            .filter_map(|f| match f {
                Frame::Data(d) if d.stream == 1 => Some(d.data),
                _ => None,
            })
            .flatten()
            .collect();
        assert_eq!(sent, body);
    }

    #[test]
    fn drained_queues_keep_a_few_places_between_requests() {
        let mut harness = Harness::new(
            fictionet::Seed::from_u64(5),
            Http2::new(&ScopeSource::default(), Limits::default()),
        );
        harness.push(&client_preface()).unwrap();
        // A burst of PINGs fills the output queues past what they keep.
        let mut input = Vec::new();
        for i in 0..64u64 {
            write(
                &wire::Ping {
                    flags: 0,
                    opaque: i.to_be_bytes(),
                },
                &mut input,
            );
        }
        harness.push(&input).unwrap();
        let acks = frames(&harness.take_output())
            .iter()
            .filter(|f| matches!(f, Frame::Ping(p) if p.flags & 1 != 0))
            .count();
        assert_eq!(acks, 64);
        // Drained, they keep a few places for the next request, and no
        // more.
        let http = harness.layer();
        for capacity in [http.up.places(), http.sent.places()] {
            assert!((1..=KEEP).contains(&capacity), "{capacity}");
        }
        assert!(!harness.ended());
    }

    #[test]
    fn streams_take_turns_a_frame_at_a_time() {
        let body = vec![b't'; 3 * wire::DEFAULT_FRAME_SIZE];
        let mut harness = answering(body.clone(), wire::DEFAULT_FRAME_SIZE, Budget::unlimited());
        let mut input = client_preface();
        // Room on the connection for both bodies whole.
        write(
            &wire::WindowUpdate {
                stream: 0,
                flags: 0,
                increment: 1 << 20,
            },
            &mut input,
        );
        let mut encoder = hpack::Encoder::new(4096);
        input.extend(get(&mut encoder, 1, "/"));
        input.extend(get(&mut encoder, 3, "/"));
        harness.push(&input).unwrap();
        let order: Vec<u32> = frames(&harness.take_output())
            .into_iter()
            .filter_map(|f| match f {
                Frame::Data(d) if !d.data.is_empty() => Some(d.stream),
                _ => None,
            })
            .collect();
        for stream in [1, 3] {
            let sent = order.iter().filter(|&&s| s == stream).count();
            assert!(sent >= 3, "{order:?}");
        }
        // A stream sends twice in a row only once the other has no frame
        // left.
        for (i, pair) in order.windows(2).enumerate() {
            if pair[0] == pair[1] {
                assert!(order[i + 1..].iter().all(|&s| s == pair[0]), "{order:?}");
            }
        }
    }

    #[test]
    fn streams_blocked_on_the_connection_window_send_when_it_opens() {
        let body = vec![b'c'; 40_000];
        let mut harness = answering(body.clone(), body.len(), Budget::unlimited());
        // The client's streams have room for their bodies, but the
        // connection's window holds less than both.
        let mut input = wire::PREFACE.to_vec();
        write(
            &wire::Settings {
                flags: 0,
                entries: vec![wire::Setting {
                    id: 4,
                    value: 1 << 20,
                }],
            },
            &mut input,
        );
        write(
            &wire::Settings {
                flags: 1,
                entries: Vec::new(),
            },
            &mut input,
        );
        harness.push(&input).unwrap();
        harness.take_output();
        let mut encoder = hpack::Encoder::new(4096);
        let mut input = get(&mut encoder, 1, "/");
        input.extend(get(&mut encoder, 3, "/"));
        harness.push(&input).unwrap();
        let mut output = frames(&harness.take_output());
        let data = |output: &[Frame]| -> usize {
            output
                .iter()
                .filter_map(|f| match f {
                    Frame::Data(d) => Some(d.data.len()),
                    _ => None,
                })
                .sum()
        };
        assert_eq!(data(&output), WINDOW as usize);
        let mut update = Vec::new();
        write(
            &wire::WindowUpdate {
                stream: 0,
                flags: 0,
                increment: 1 << 20,
            },
            &mut update,
        );
        harness.push(&update).unwrap();
        output.extend(frames(&harness.take_output()));
        assert_eq!(data(&output), 2 * body.len());
        for stream in [1, 3] {
            assert!(
                output
                    .iter()
                    .any(|f| matches!(f, Frame::Data(d) if d.stream == stream && d.flags & 1 != 0)),
                "{output:?}"
            );
        }
    }

    /// A server whose streams each send `commands` once the request ends.
    fn sending(
        server: Http2,
        commands: impl Fn() -> Vec<ExchangeCommand> + Send + 'static,
    ) -> Harness<
        impl Layer<
            Lower = ByteStream,
            Upper = Top,
            Error: std::fmt::Debug,
            Report: fictionet_buf::Audit,
        > + fictionet_buf::Audit,
    > {
        use fictionet::stdlib::layer::{Chain, Children};
        let server = Chain::new(
            server,
            Children::new(16, Http2::WINDOW, move |_, _, _| {
                Some(Picky {
                    stuck: false,
                    body: Vec::new(),
                    piece: 1,
                    out: commands().into(),
                })
            }),
        );
        Harness::new(fictionet::Seed::from_u64(9), server)
    }

    fn head(end: bool) -> ExchangeCommand {
        ExchangeCommand::Head(Box::new(ResponseHead {
            status: StatusCode::OK,
            headers: HeaderMap::new(),
            end,
        }))
    }

    #[test]
    fn an_empty_body_chunk_holds_up_nothing_behind_it() {
        let mut harness = sending(
            Http2::new(&ScopeSource::default(), Limits::default()),
            || {
                vec![
                    head(false),
                    ExchangeCommand::Data(Chunk::unpaid(Vec::new())),
                    ExchangeCommand::Data(Chunk::unpaid(BODY.to_vec())),
                    ExchangeCommand::End,
                ]
            },
        );
        harness.push(&client_preface()).unwrap();
        harness.take_output();
        let mut encoder = hpack::Encoder::new(4096);
        harness.push(&get(&mut encoder, 1, "/")).unwrap();
        let output = frames(&harness.take_output());
        let sent: Vec<u8> = output
            .iter()
            .filter_map(|f| match f {
                Frame::Data(d) if d.stream == 1 => Some(d.data.clone()),
                _ => None,
            })
            .flatten()
            .collect();
        assert_eq!(sent, BODY);
        assert!(
            output
                .iter()
                .any(|f| matches!(f, Frame::Data(d) if d.stream == 1 && d.flags & 1 != 0)),
            "the stream ends: {output:?}"
        );
    }

    /// The `Date` fields of the response heads on `stream` in `output`.
    fn dates_on(stream: u32, output: &[u8]) -> Vec<Vec<u8>> {
        let mut blocks = wire::HeaderBlocks::with_limits(Default::default());
        let mut dates = Vec::new();
        for frame in frames(output) {
            let on = matches!(&frame, Frame::Headers(h) if h.stream == stream);
            let mut fields = Fields::new();
            let read = blocks
                .read_frame(&frame, &mut fields, &Budget::unlimited())
                .unwrap();
            if read.complete && on {
                dates.extend(
                    fields
                        .iter()
                        .filter(|(name, _)| *name == b"date")
                        .map(|(_, value)| value.to_vec()),
                );
            }
        }
        dates
    }

    #[test]
    fn a_connection_given_the_world_date_dates_the_heads_of_its_own_children() {
        use fictionet::stdlib::web::httpd::date_header;
        fn answer() -> Vec<ExchangeCommand> {
            vec![head(true)]
        }
        let child_scopes = ScopeSource::default();
        let start = SystemTime::UNIX_EPOCH + Duration::from_secs(1_500_000_000);
        let mut dated = sending(
            Http2::new(&child_scopes, Limits::default()).date(start),
            answer,
        );
        let mut undated = sending(Http2::new(&child_scopes, Limits::default()), answer);
        for harness in [&mut dated, &mut undated] {
            harness.push(&client_preface()).unwrap();
            harness.advance(Duration::from_secs(5)).unwrap();
            let mut encoder = hpack::Encoder::new(4096);
            harness.push(&get(&mut encoder, 1, "/")).unwrap();
        }
        let now = dated.view().now();
        let date = date_header(Some(start), now).unwrap();
        assert_eq!(
            dates_on(1, &dated.take_output()),
            [date.as_bytes().to_vec()]
        );
        assert!(dates_on(1, &undated.take_output()).is_empty());
    }

    #[test]
    fn a_head_held_back_by_the_transport_is_dated_when_it_is_framed() {
        use fictionet::stdlib::web::httpd::date_header;
        use std::time::SystemTime;
        struct Answers;
        impl Handler for Answers {
            fn call(
                &self,
                request: fictionet::stdlib::web::Request,
                ex: &mut Exchange<'_>,
            ) -> Reply {
                let parts = request.head.to_http().expect("valid request head");
                let request = http::Request::from_parts(parts, request.body);
                if request.uri().path() == "/big" {
                    return Reply::Now(fictionet::stdlib::web::Response::new(Body::from(
                        vec![b'b'; 100_000],
                    )));
                }
                let responses = ex.responses().clone();
                Reply::Later(Box::new(move |fcx| {
                    Box::pin(async move {
                        fcx.sleep(Duration::from_secs(1)).await?;
                        Ok(text(&responses, StatusCode::OK, "late\n"))
                    })
                }))
            }
        }
        let start = SystemTime::UNIX_EPOCH;
        fictionet::block_on(fictionet::lab(
            fictionet::Seed::from_u64(7),
            move |fcx| async move {
                let server = Responder::new(Answers)
                    .date(start)
                    .http2(fcx.child_scopes());
                let mut harness = Harness::new(fictionet::Seed::from_u64(7), server)
                    .with_worker(fictionet::TaskWorks::new(&fcx));
                harness.push(&client_preface()).unwrap();
                harness.take_output();
                harness.withhold();
                let mut encoder = hpack::Encoder::new(4096);
                let mut input = get(&mut encoder, 1, "/big");
                input.extend(get(&mut encoder, 3, "/late"));
                harness.push(&input).unwrap();
                // The big body fills what the transport may fall behind by.
                // The late answer comes after it, and its head waits.
                fcx.sleep(Duration::from_millis(1500)).await?;
                let made = fcx.now();
                harness.allow(0).unwrap();
                fcx.sleep(Duration::from_secs(2)).await?;
                let framed = fcx.now();
                harness.allow_all().unwrap();
                let dates = dates_on(3, harness.output());
                let when = |at| date_header(Some(start), at).unwrap().as_bytes().to_vec();
                assert_ne!(when(made), when(framed));
                assert_eq!(dates, [when(framed)]);
                assert_eq!(dates_on(1, harness.output()).len(), 1);
                fcx.cancel();
                Ok(())
            },
        ))
        .unwrap();
    }

    #[test]
    fn idle_connection_does_not_reserve_unused_input_and_stream_lists() {
        let budget = Budget::unlimited();
        let mut harness = Harness::with_budget(
            fictionet::Seed::from_u64(6),
            Http2::new(&ScopeSource::default(), Limits::default()),
            budget.clone(),
        );
        harness.push(&client_preface()).unwrap();
        harness.take_output();
        let http = harness.layer();
        // What an idle connection is charged: one frame of input (the
        // HPACK table at its bound, a head block, and storage to join
        // split blocks in), the control reserve, the places the pools
        // keep, the places each queue and list of streams keeps, the
        // stream slots it keeps, the list of recent resets at its bound,
        // the dates and the final GOAWAY.
        let places = (HEADS_KEPT + CONTROL) * size_of::<Arc<()>>() + CONTROL * SMALL_SLOT;
        let resets = RESET_MAX * size_of::<(u32, Instant)>();
        let queues = KEEP
            * (size_of::<MuxEvent<HttpExchange, Top, Opening>>()
                + size_of::<Piece>()
                + 5 * size_of::<u32>()
                + size_of::<(u32, ChildId)>()
                + 2 * size_of::<Chunk>());
        let slots = KEEP * (size_of::<(u64, Option<Stream>)>() + size_of::<u32>());
        let model = INPUT + places + resets + queues + slots + http.dates.held() + LAST_WORDS;
        assert!(
            budget.used() <= model,
            "idle charge {} exceeds {model}",
            budget.used()
        );
    }

    /// A request's head is decoded into a block the connection keeps, and
    /// the block comes back when the child is done with the head: the
    /// next request takes the same block, and what the connection is
    /// charged between requests stays where it was.
    #[test]
    fn a_head_block_comes_back_for_the_next_request() {
        use fictionet::stdlib::layer::{Chain, Children};
        let budget = Budget::unlimited();
        let server = Chain::new(
            Http2::new(&ScopeSource::default(), Limits::default()),
            Children::new(8, Http2::WINDOW, |_, _, _| Some(Sink::reading(true))),
        );
        let mut harness =
            Harness::with_budget(fictionet::Seed::from_u64(6), server, budget.clone());
        harness.push(&client_preface()).unwrap();
        harness.take_output();
        let heads = harness.layer().lower().heads.clone().expect("open");
        let kept = heads.charged();
        let mut encoder = hpack::Encoder::new(4096);
        for stream in (1..12).step_by(2) {
            harness.push(&get(&mut encoder, stream, "/")).unwrap();
            harness.take_output();
            // One block, back in the pool and paid for as it was: none
            // was made for this request.
            assert_eq!(heads.free(), 1, "the head block went back");
            assert_eq!(heads.charged(), kept);
        }
        assert_eq!(harness.layer().lower().streams(), 6);
    }

    /// Input and assembly grow during a request and give their storage
    /// back when it ends. The persistent table stays within its reservation.
    #[test]
    fn grown_state_returns_to_the_idle_reservation() {
        use fictionet::stdlib::layer::{Chain, Children};
        let budget = Budget::unlimited();
        let server = Chain::new(
            Http2::new(&ScopeSource::default(), Limits::default()),
            Children::new(8, 1, |_, _, _| Some(Sink::reading(false))),
        );
        let mut harness =
            Harness::with_budget(fictionet::Seed::from_u64(6), server, budget.clone());
        harness.push(&client_preface()).unwrap();
        harness.take_output();
        let opened = budget.used();
        // A head of many small fields, each kept in the server's table, in
        // a HEADERS frame and CONTINUATION frames assembled in turn.
        let mut fields = vec![
            hpack::Field::new(":method", "POST"),
            hpack::Field::new(":scheme", "http"),
            hpack::Field::new(":path", "/"),
        ];
        fields.extend((0..80).map(|i| hpack::Field::new(format!("x-{i}"), format!("{i:08}"))));
        let mut block = Vec::new();
        hpack::Encoder::new(4096)
            .encode_block(&fields, &mut block)
            .unwrap();
        let fragments: Vec<&[u8]> = block.chunks(block.len().div_ceil(3)).collect();
        let mut input = Vec::new();
        for (i, fragment) in fragments.iter().enumerate() {
            let flags = if i + 1 == fragments.len() { 4 } else { 0 };
            if i == 0 {
                let headers = wire::Headers {
                    stream: 1,
                    flags,
                    fragment: fragment.to_vec(),
                    priority: None,
                    padding: None,
                };
                write(&headers, &mut input);
            } else {
                let continuation = wire::Continuation {
                    stream: 1,
                    flags,
                    fragment: fragment.to_vec(),
                };
                write(&continuation, &mut input);
            }
        }
        harness.push(&input).unwrap();
        // A short frame and a largest one in one delivery: the decoder
        // keeps the start of the second while it takes the rest.
        let mut burst = Vec::new();
        let ping = wire::Ping {
            flags: 0,
            opaque: *b"at-bound",
        };
        write(&ping, &mut burst);
        let data = wire::Data {
            stream: 1,
            flags: 0,
            data: vec![b'd'; wire::DEFAULT_FRAME_SIZE],
            padding: None,
        };
        write(&data, &mut burst);
        harness.push(&burst).unwrap();
        let http = harness.layer().lower();
        assert!(
            http.codec.headers.allocated() > 4096,
            "the table holds more than its settings limit"
        );
        // The client gives up on the stream: what it held goes.
        let mut reset = Vec::new();
        let cancel = wire::Reset {
            stream: 1,
            flags: 0,
            code: ErrorCode::Cancel as u32,
        };
        write(&cancel, &mut reset);
        harness.push(&reset).unwrap();
        harness.take_output();
        assert!(!harness.ended());
        assert_eq!(harness.layer().upper().ids().count(), 0);
        let now = budget.used();
        assert!(now <= opened, "{now} charged, {opened} when it opened");
    }

    /// The budget runs out with streams open: GOAWAY goes out, and every
    /// child hears that its stream is gone, so none is left behind.
    #[test]
    fn running_out_of_budget_tells_every_open_stream() {
        use fictionet::stdlib::layer::{Chain, Children};
        let budget = Budget::new(1 << 24);
        let server = Chain::new(
            Http2::new(&ScopeSource::default(), Limits::default()),
            Children::new(16, 1, |_, _, _| Some(Sink::reading(false))),
        );
        let mut harness =
            Harness::with_budget(fictionet::Seed::from_u64(8), server, budget.clone());
        harness.push(&client_preface()).unwrap();
        let mut input = Vec::new();
        for stream in (1..24).step_by(2) {
            input.extend(headers_without_end(stream));
        }
        harness.push(&input).unwrap();
        harness.take_output();
        let open = harness.layer().upper().ids().count();
        assert_eq!(open, 12);
        // The budget runs out, and then the control reserve, while the
        // transport takes nothing and PINGs wait for their answers.
        let _rest = harness.hold(budget.charge(budget.limit() - budget.used()).unwrap());
        let mut ping = Vec::new();
        let overfull = wire::Ping {
            flags: 0,
            opaque: *b"overfull",
        };
        for _ in 0..=CONTROL {
            write(&overfull, &mut ping);
        }
        harness.withhold();
        harness.push(&ping).unwrap();
        harness.allow_all().unwrap();
        let output = frames(&harness.take_output());
        assert!(
            matches!(output.last(), Some(Frame::GoAway(g))
                if g.code == ErrorCode::EnhanceYourCalm as u32),
            "{output:?}"
        );
        assert!(harness.ended());
        assert_eq!(harness.layer().upper().ids().count(), 0);
    }

    /// The budget and the control reserve run out as graceful shutdown
    /// writes its first GOAWAY: the connection ends with GOAWAY
    /// `ENHANCE_YOUR_CALM`, and the shutdown's PING does not follow it (RFC
    /// 9113 section 5.4.1: GOAWAY is the last frame of a connection that
    /// ends for an error).
    #[test]
    fn a_refusal_during_graceful_shutdown_writes_nothing_after_its_goaway() {
        use fictionet::stdlib::layer::{Chain, Children};
        let budget = Budget::new(1 << 24);
        let server = Chain::new(
            Http2::new(&ScopeSource::default(), Limits::default()),
            Children::new(16, 1, |_, _, _| Some(Sink::reading(false))),
        );
        let mut harness =
            Harness::with_budget(fictionet::Seed::from_u64(9), server, budget.clone());
        harness.push(&client_preface()).unwrap();
        let mut input = Vec::new();
        for stream in (1..8).step_by(2) {
            input.extend(headers_without_end(stream));
        }
        harness.push(&input).unwrap();
        harness.take_output();
        let _rest = harness.hold(budget.charge(budget.limit() - budget.used()).unwrap());
        // The control reserve goes to PING answers the transport has not
        // taken, so the shutdown's first GOAWAY finds no room.
        let mut ping = Vec::new();
        for _ in 0..CONTROL {
            write(
                &wire::Ping {
                    flags: 0,
                    opaque: *b"reserved",
                },
                &mut ping,
            );
        }
        harness.withhold();
        harness.push(&ping).unwrap();
        harness.driver(|driver, room| {
            driver.with_layer(room, |layer, _| layer.lower_mut().graceful_shutdown())
        }).unwrap();
        harness.settle().unwrap();
        harness.allow_all().unwrap();
        let output = frames(&harness.take_output());
        let last = output.iter().position(
            |f| matches!(f, Frame::GoAway(g) if g.code == ErrorCode::EnhanceYourCalm as u32),
        );
        let Some(last) = last else {
            panic!("no GOAWAY ENHANCE_YOUR_CALM: {output:?}");
        };
        assert_eq!(last + 1, output.len(), "{output:?}");
        assert!(harness.ended());
    }

    /// A response head larger than several frames goes out as HEADERS and
    /// CONTINUATION frames, each within the frame size, and decodes to
    /// the head the child sent.
    #[test]
    fn a_large_head_is_framed_whole_in_continuations() {
        fn big() -> HeaderMap {
            let mut headers = HeaderMap::new();
            for i in 0..5u8 {
                let value: Vec<u8> = (0..9000)
                    .map(|n| b'!' + ((n * 7 + usize::from(i)) % 90) as u8)
                    .collect();
                headers.insert(
                    HeaderName::from_bytes(format!("x-big-{i}").as_bytes()).unwrap(),
                    HeaderValue::from_bytes(&value).unwrap(),
                );
            }
            // Connection-specific fields never go out over HTTP/2.
            headers.insert("connection", HeaderValue::from_static("close"));
            headers
        }
        let mut harness = sending(
            Http2::new(&ScopeSource::default(), Limits::default()),
            || {
                vec![ExchangeCommand::Head(Box::new(ResponseHead {
                    status: StatusCode::CREATED,
                    headers: big(),
                    end: true,
                }))]
            },
        );
        harness.push(&client_preface()).unwrap();
        harness.take_output();
        let mut encoder = hpack::Encoder::new(4096);
        harness.push(&get(&mut encoder, 1, "/")).unwrap();
        let output: Vec<Frame> = frames(&harness.take_output())
            .into_iter()
            .filter(|f| matches!(f, Frame::Headers(_) | Frame::Continuation(_)))
            .collect();
        assert!(output.len() >= 3, "{} frames", output.len());
        let mut blocks = wire::HeaderBlocks::with_limits(wire::Limits::default());
        let mut block = Fields::new();
        let mut whole = false;
        for (i, frame) in output.iter().enumerate() {
            let last = i + 1 == output.len();
            let (flags, len) = match frame {
                Frame::Headers(h) if i == 0 => (h.flags, h.fragment.len()),
                Frame::Continuation(c) if i > 0 => (c.flags, c.fragment.len()),
                other => panic!("frame {i} is {other:?}"),
            };
            assert!(len <= wire::DEFAULT_FRAME_SIZE);
            assert_eq!(flags & 4 != 0, last, "END_HEADERS on the last frame only");
            whole = blocks
                .read_frame(frame, &mut block, &Budget::unlimited())
                .unwrap()
                .complete;
        }
        assert!(whole, "the block is whole");
        let mut expected = vec![(b":status".to_vec(), b"201".to_vec())];
        expected.extend(
            big()
                .iter()
                .filter(|(name, _)| *name != "connection")
                .map(|(name, value)| {
                    (name.as_str().as_bytes().to_vec(), value.as_bytes().to_vec())
                }),
        );
        let got: Vec<_> = block
            .iter()
            .map(|(name, value)| (name.to_vec(), value.to_vec()))
            .collect();
        assert_eq!(got, expected);
    }

    /// Blocks of every size, framed in place for frame sizes small and
    /// large: the frames carry the block in order, each within the frame
    /// size, only the last ends the headers, and the room counted for
    /// them is never exceeded, so the bytes never move to a new allocation.
    #[test]
    fn a_header_block_is_framed_in_place_within_its_room() {
        use fictionet::{Entropy, Seed, SeededEntropy};
        let rng = SeededEntropy::new(Seed::from_u64(12));
        for _ in 0..500 {
            let max = 1 + rng.random_below(64) as usize;
            let mut block = vec![0; rng.random_below(400) as usize];
            rng.fill_random(&mut block);
            let end = rng.random_below(2) == 0;
            let room = framed_len(block.len(), max).unwrap();
            let mut out = vec![0; room];
            out[wire::HEADER_LEN..wire::HEADER_LEN + block.len()].copy_from_slice(&block);
            let framed = frame_block(&mut out, block.len(), 7, end, max).unwrap();
            assert!(framed <= room);
            assert!(
                frame_block(&mut out[..framed - 1], block.len(), 7, end, max).is_err(),
                "room short of the frames is refused"
            );
            let frames = frames(&out[..framed]);
            let mut fragments = Vec::new();
            for (i, frame) in frames.iter().enumerate() {
                let last = i + 1 == frames.len();
                let (stream, flags, fragment) = match frame {
                    Frame::Headers(h) if i == 0 => (h.stream, h.flags, &h.fragment),
                    Frame::Continuation(c) if i > 0 => (c.stream, c.flags, &c.fragment),
                    other => panic!("frame {i} is {other:?}"),
                };
                assert_eq!(stream, 7);
                assert!(fragment.len() <= max);
                assert_eq!(flags & 4 != 0, last);
                if i == 0 {
                    assert_eq!(flags & 1 != 0, end);
                }
                fragments.extend_from_slice(fragment);
            }
            assert_eq!(fragments, block);
        }
    }
}
