#![no_std]
//! One HTTP/1.1 connection, client or server, over an established byte
//! stream (RFC 9112, with the connection rules of RFC 9110), written rule by
//! rule from `engines/http1/verification/Http1EngineSpec.lean`. No I/O: the
//! engine pulls stream events from below and commands from the application
//! above, and gives stream commands down and events up when asked.
//!
//! State is fixed by the types: at most `PENDING` exchanges, `USER` queued
//! application events and `WIRE` queued writes, with the content octets
//! each queue may hold set in `Config`. The decoder holds one head of at
//! most `HEAD` octets and `LINES` field lines. Each pending server exchange
//! retains its method, version, TE and Upgrade fields, bounded by the decoder's header limit.
//! Content goes up as ranges of the segment it came in.
//!
//! Each rule of the spec's `Move` relation is one function in `rules`,
//! named after its constructor.

// The shapes Aeneas translates without axioms: `&` and `|` in place of the
// short-circuit forms, `match` in place of `?` and the `Option` helpers.
#![allow(
    clippy::collapsible_if,
    clippy::manual_map,
    clippy::question_mark,
    clippy::needless_range_loop,
    clippy::manual_range_contains,
    clippy::len_without_is_empty,
    clippy::too_many_arguments,
    clippy::manual_unwrap_or_default,
    clippy::manual_unwrap_or,
    clippy::implicit_saturating_sub,
    clippy::collapsible_match,
    clippy::redundant_pattern_matching
)]

extern crate alloc;

#[cfg(test)]
extern crate std;

mod fields;
mod rules;
#[cfg(test)]
mod tests;

use alloc::vec::Vec;
use fictionet_codec::parse::Span;
use fictionet_core::{Down, Holds, Queue, Room, SM, Source, Table, Time, Up, Wake};
use fictionet_proto_http1::http1 as proto;

pub use fictionet_proto_http1::http1::{
    BodyKind, Field, Form, Limits, RequestHead, ResponseHead, Version,
};

pub use fictionet_core::byte_stream::service::{
    Command as StreamCommand, Event as StreamEvent, Octets, ReceiveEnd, SHORT, Short,
};
pub use fields::Head;

/// The world's UTC service. A reading is a valid IMF-fixdate for `now`;
/// absence means that this origin has no UTC clock. Tick time alone is
/// not a civil date. The clock provider is responsible for UTC accuracy.
pub trait Clock {
    fn date(&self, now: Time) -> Option<[u8; 29]>;
}

/// An origin with no UTC service.
pub struct NoClock;

impl Clock for NoClock {
    fn date(&self, _: Time) -> Option<[u8; 29]> {
        None
    }
}

/// Application facts the connection cannot infer from a request line.
/// Spans index the command's head storage, including the complete target URI.
#[derive(Clone, Copy)]
pub struct RequestContext {
    pub target_uri: Span,
    pub to_proxy: bool,
    pub server_wide: bool,
    pub server_rejected_higher_version: bool,
}

/// Application facts needed to validate an outgoing response. The engine
/// supplies the original method, version, TE and Upgrade fields itself.
#[derive(Clone, Copy)]
pub struct ResponseContext {
    pub get_length: Option<u64>,
    pub upgrade_acceptable: Span,
    pub client_needs_downgrade: bool,
}

/// What a connection is set up with (`Config` and `QueueLimits`). The
/// descriptor counts are the engine's `PENDING`, `USER` and `WIRE`.
#[derive(Clone, Copy)]
pub struct Config {
    /// The decoder's limits (`DecoderConfig`).
    pub decoder: proto::Config,
    /// Close after this long without transport activity, in clock ticks
    /// (RFC 9112 9.5; `idleTimeout`).
    pub idle_timeout: Option<u64>,
    /// How long a client that asked to wait for 100 waits before the body
    /// may proceed anyway (RFC 9110 10.1.1; `continueWait`).
    pub continue_wait: u64,
    /// The peer is known to be HTTP/1.1 before any message (`peerKnown11`).
    pub peer_known_11: bool,
    /// Content octets the application queue holds (`userOctets`).
    pub user_octets: usize,
    /// Content octets the transport queue holds (`transportOctets`).
    pub transport_octets: usize,
    /// The most octets one `Command::Content` carries. A command is pulled
    /// only when the transport queue has this much octet room.
    pub piece: usize,
    /// Largest owned range on either stream port, agreed with the provider.
    pub stream_segment: usize,
    /// Largest backing buffer retained by an incoming range.
    pub stream_backing: usize,
    /// This connection replaces one whose pipeline failed: no second
    /// request before the first final response (RFC 9112 9.3.2;
    /// `Recovery.failedPipeline`).
    pub failed_pipeline: bool,
}

/// A diagnosis (`Error`; RFC 9112 2.2 to 8).
#[derive(Clone, Copy)]
pub enum Error {
    Malformed,
    BadHost,
    BadTargetPort,
    InvalidLength,
    NonfinalChunked,
    BothFraming,
    RepeatedLength,
    CodingParameters,
    UnknownCoding,
    MethodTooLong,
    TargetTooLong,
    FieldsTooLarge,
    ContentTooLarge,
    BrokenChunked,
    UnsupportedVersion,
    Incomplete,
    InvalidSwitch,
}

/// Why a command the engine pulled was not carried out
/// (`Submission.invalid`, `Submission.closed`). A command the engine has no
/// room for is not pulled at all (`Submission.busy`; see `Http1::admits`).
#[derive(Clone, Copy)]
pub enum Refusal {
    /// No rule allows it in this state, or the encoder refused the message.
    Invalid,
    /// The connection is closed or handed over.
    Closed,
}

/// What the application gets (`UserOut`). A head is read through the
/// engine (`request`, `response`, `field`, `octets`) after its event is
/// pulled and before the next step.
pub enum Event<B> {
    /// Request `number` arrived; its head is the engine's current head.
    RequestHead {
        number: u64,
    },
    /// The final response to request `number`, with the status as received
    /// and as interpreted (RFC 9110 15).
    ResponseHead {
        number: u64,
        status: u16,
        effective: u16,
    },
    /// An informational response to request `number`.
    Interim {
        number: u64,
        status: u16,
        effective: u16,
    },
    /// Content of message `number`, in order.
    Content {
        number: u64,
        bytes: Octets<B>,
    },
    /// Message `number` is complete, with this many trailer fields.
    EndMessage {
        number: u64,
        trailers: usize,
    },
    Error {
        number: u64,
        reason: Error,
    },
    /// The body of request `number` may be sent: 100 arrived or the wait
    /// is over (RFC 9110 10.1.1).
    BodyMayProceed {
        number: u64,
    },
    /// The server closes after its response; the body of request `number`
    /// was stopped (RFC 9112 9.5).
    StoppedBody {
        number: u64,
    },
    /// The connection now belongs to another protocol: a tunnel, or the
    /// protocol a 101 selected (RFC 9110 7.8, 9.3.6). `Http1::rest` has the
    /// octets already received for it.
    HandedOff {
        number: u64,
        tunnel: bool,
    },
    /// The requests `from` up to `until` got no final response on this
    /// connection (`Recovery`; RFC 9112 9.3.1, 9.3.2).
    Recovery {
        from: u64,
        until: u64,
        was_pipelined: bool,
        failed_pipeline: bool,
        explicitly_closed: bool,
    },
    /// A 417 answered request `number`, which had Expect: 100-continue
    /// (RFC 9110 10.1.1).
    RepeatWithoutExpect {
        number: u64,
    },
    Closed,
    /// A command was not carried out. It had no effect.
    Refused {
        reason: Refusal,
    },
}

/// What the application asks for (`Command`). A head is given by its
/// parts, `H`, and `room` the encoder writes it into; spans index
/// `head.octets()`.
pub enum Command<B, H> {
    Request {
        head: H,
        context: RequestContext,
        method: Span,
        target: Span,
        version: Version,
        room: B,
        kind: BodyKind,
        /// Wait for a 100 response before the body (RFC 9110 10.1.1).
        wait: bool,
    },
    /// A response to the oldest request not yet answered.
    Response {
        head: H,
        context: ResponseContext,
        version: Version,
        status: u16,
        reason: Span,
        room: B,
        kind: BodyKind,
        /// Keep reading the request's content after this early response;
        /// otherwise the connection closes after it (RFC 9112 9.3).
        drain: bool,
    },
    /// Content of the message being sent: at least one octet, at most
    /// `Config::piece`.
    Content(Octets<B>),
    /// The body being sent is complete, with no trailer fields.
    Finish,
    /// The chunked body being sent is complete, with these trailer fields.
    FinishWith {
        trailers: H,
        room: B,
    },
    /// The server starts to process request `number` (RFC 9112 9.3.2).
    Process(u64),
    /// The server has processed request `number`.
    Processed(u64),
    Close,
}

/// Whether the engine takes the next command now (`Submission`).
#[derive(Clone, Copy)]
pub enum Admission {
    /// It is pulled and carried out, or answered `Refusal::Invalid`.
    Ready,
    /// It stays with the caller: a queue has no room for what a command
    /// can cause (`Submission.busy`).
    Busy,
    /// It is pulled and answered `Refusal::Closed`.
    Closed,
}

/// Processing of a request (`Work`).
#[derive(Clone, Copy)]
enum Work {
    Waiting,
    Running,
    Finished,
}

/// What later rules read of a request without its final response
/// (`Exchange`). The head is not kept.
#[derive(Clone, Copy)]
struct Info {
    asked: proto::Asked,
    /// HTTP/1.1 or later.
    modern: bool,
    safe: bool,
    idempotent: bool,
    /// The connection closes after this exchange (`mustClose`, or the
    /// request's "close" option).
    close: bool,
    received: bool,
    work: Work,
    continue_due: bool,
    sent100: bool,
    expects: bool,
    /// The request offered an upgrade (`option r.headers "upgrade"`).
    upgrade: bool,
    error: Option<(Error, u16)>,
}

/// One row of the exchange table.
struct Exchange<H> {
    info: Info,
    /// A client's own request head when it offers an upgrade, to check a
    /// 101 against (RFC 9110 7.8).
    head: Option<H>,
    /// Sender validation needs these after the decoder starts another head.
    /// Together they are bounded by the accepted request header size.
    request: RequestFacts,
}

struct RequestFacts {
    method: Vec<u8>,
    version: Version,
    te: Option<Vec<u8>>,
    upgrade: Option<Vec<u8>>,
}

/// The message being read (`Receiving`).
#[derive(Clone, Copy)]
struct Receiving {
    number: u64,
    /// The exchange's row while it is pending.
    row: usize,
    /// The request closes the connection (`afterRequest`).
    close: bool,
    connect: bool,
    close_after: bool,
    /// The body runs to the close (`closeDelimited`).
    to_close: bool,
    discard: bool,
    /// The response has the "close" option.
    explicit: bool,
}

#[derive(Clone, Copy)]
enum Read {
    Head,
    Body(Receiving),
    Paused,
    Discard,
    Ended,
}

/// The message being sent (`Sending`).
#[derive(Clone, Copy)]
struct Sending {
    number: u64,
    row: usize,
    /// Content octets a body of a known length still takes.
    left: Option<u64>,
    to_close: bool,
    closing: bool,
    waiting: Option<u64>,
    content_allowed: bool,
    expects: bool,
    /// Some content was sent.
    sent: bool,
}

#[derive(Clone, Copy)]
enum Write {
    Ready,
    Body(Sending),
    Ended,
}

/// A hand-over that waits for the request's body to be sent (`Handoff`).
#[derive(Clone, Copy)]
struct Handoff {
    number: u64,
    tunnel: bool,
}

/// One queued write (`TransportOut`, after the encoder).
enum Wire<B> {
    /// Octets to write. `content` says they count against
    /// `Config::transport_octets`.
    Octets { bytes: Octets<B>, content: bool },
    /// `TransportOut.halfClose`.
    Finish,
    /// `TransportOut.close`.
    Close,
}

/// The incoming segment owned by the engine.
struct Held<B> {
    bytes: Octets<B>,
    /// Octets of it the reader has taken.
    at: usize,
}

/// How the stream below has ended.
#[derive(Clone, Copy)]
enum Below {
    Open,
    Ended(ReceiveEnd),
    Failed,
}

/// A key of the exchange table: this number.
struct Is(u64);

impl fictionet_core::Matches<u64> for Is {
    fn matches(&self, key: &u64) -> bool {
        *key == self.0
    }
}

/// One HTTP/1.1 connection. `B` is the world's buffer handle and `H` the
/// application's head parts.
pub struct Http1<
    B,
    H,
    const HEAD: usize,
    const LINES: usize,
    const PENDING: usize,
    const USER: usize,
    const WIRE: usize,
    K: proto::Knowledge,
    C: Clock,
> {
    config: Config,
    clock: C,
    server: bool,
    decoder: proto::Decoder<HEAD, LINES>,
    encoder: proto::Encoder<K, LINES>,
    read: Read,
    write: Write,
    /// The pending exchanges, by number. Their numbers are the `pending`
    /// numbers below `next_number`.
    exchanges: Table<u64, Exchange<H>, PENDING>,
    pending: usize,
    /// The row of the oldest pending exchange.
    oldest: usize,
    /// The number of the oldest pending exchange.
    first: u64,
    recovery_gate: bool,
    next_number: u64,
    /// Pending exchanges with an error to answer.
    errors: usize,
    /// Pending exchanges whose request is not idempotent.
    unrepeatable: usize,
    stop_requests: bool,
    process_limit: Option<u64>,
    stop_processing: bool,
    peer11: bool,
    peer_ended: bool,
    live: bool,
    handed: bool,
    pending_handoff: Option<Handoff>,
    now: u64,
    last_activity: u64,
    wire: Queue<Wire<B>, WIRE>,
    /// The write being given to the stream, taken from `wire`.
    front: Option<Wire<B>>,
    /// Content octets in `wire` and `front`.
    wire_octets: usize,
    user: Queue<Event<B>, USER>,
    /// Content octets in `user`.
    user_octets: usize,
    /// Queued events whose head or trailer fields are the decoder's
    /// current ones. The reader waits while there are any.
    parked: usize,
    abandoned: Option<u64>,
    last_complete_closed: bool,
    pipelined: bool,
    segment: Option<Held<B>>,
    /// Content of the segment the decoder has reported and the application
    /// queue had no octet room for.
    carry: Option<Span>,
    /// The decoder is in a message.
    started: bool,
    /// The decoder reported an event without a stop: it may have another.
    again: bool,
    /// Where in the segment the step that reported the current head began.
    head_at: usize,
    /// Field indexes exposed for an absolute-form request. Host is
    /// replaced by its target authority at delivery (RFC 9112 3.2.2).
    field_rows: [usize; LINES],
    visible_fields: Option<usize>,
    below: Below,
    /// The end of the stream has been acted on.
    settled: bool,
    overrun: bool,
}

impl<
    B: AsRef<[u8]> + AsMut<[u8]> + Clone,
    H: Head,
    const HEAD: usize,
    const LINES: usize,
    const PENDING: usize,
    const USER: usize,
    const WIRE: usize,
    K: proto::Knowledge,
    C: Clock,
> Http1<B, H, HEAD, LINES, PENDING, USER, WIRE, K, C>
{
    /// A connection just established (`initial`). There is none unless the
    /// decoder fits its limits and the queues have room for one exchange,
    /// `PENDING + 5` events, one command's writes plus the input response
    /// reservation, and one content piece.
    pub fn new(config: Config, server: bool, knowledge: K, clock: C) -> Option<Self> {
        if (PENDING < 1) | (USER < 6) | (WIRE < rules::RULE_WRITES + rules::READ_WRITES) {
            return None;
        }
        if USER - 5 < PENDING {
            return None;
        }
        if (config.stream_segment < 1)
            | (config.user_octets < 1)
            | (config.piece < 1)
            | (config.transport_octets < config.piece)
        {
            return None;
        }
        let decoder = if server {
            proto::Decoder::server(config.decoder)
        } else {
            proto::Decoder::client(config.decoder)
        };
        let decoder = match decoder {
            Some(decoder) => decoder,
            None => return None,
        };
        Some(Self {
            config,
            clock,
            server,
            decoder,
            encoder: proto::Encoder::new(knowledge),
            read: Read::Head,
            write: Write::Ready,
            exchanges: Table::new(),
            pending: 0,
            oldest: 0,
            first: 0,
            recovery_gate: config.failed_pipeline,
            next_number: 0,
            errors: 0,
            unrepeatable: 0,
            stop_requests: false,
            process_limit: None,
            stop_processing: false,
            peer11: false,
            peer_ended: false,
            live: true,
            handed: false,
            pending_handoff: None,
            now: 0,
            last_activity: 0,
            wire: Queue::new(),
            front: None,
            wire_octets: 0,
            user: Queue::new(),
            user_octets: 0,
            parked: 0,
            abandoned: None,
            last_complete_closed: false,
            pipelined: false,
            segment: None,
            carry: None,
            started: false,
            again: false,
            head_at: 0,
            field_rows: [0; LINES],
            visible_fields: None,
            below: Below::Open,
            settled: false,
            overrun: false,
        })
    }

    /// The head of the last `Event::RequestHead` pulled. Valid until the
    /// next step.
    pub fn request(&self) -> &RequestHead {
        self.decoder.request_head()
    }

    /// The head of the last `Event::ResponseHead` or `Event::Interim`
    /// pulled. Valid until the next step.
    pub fn response(&self) -> &ResponseHead {
        self.decoder.response_head()
    }

    /// How many field lines the current head has; after
    /// `Event::EndMessage`, how many trailer fields.
    pub fn fields(&self) -> usize {
        match self.visible_fields {
            Some(count) => count,
            None => self.decoder.fields(),
        }
    }

    /// Field line `index` of the current head or trailer section.
    pub fn field(&self, index: usize) -> Option<Field> {
        let source = match self.visible_fields {
            Some(count) => {
                if (index >= count) | (index >= LINES) {
                    return None;
                }
                self.field_rows[index]
            }
            None => index,
        };
        self.decoder.field(source)
    }

    /// The octets the spans of the current head or trailer section name.
    pub fn octets(&self) -> &[u8] {
        match &self.segment {
            Some(held) => self
                .decoder
                .octets(fields::tail(held.bytes.bytes(), self.head_at)),
            None => self.decoder.octets(&[]),
        }
    }

    /// Whether the next command is taken now, and if not, why.
    pub fn admits(&self) -> Admission {
        if !self.live {
            return Admission::Closed;
        }
        if self.command_room() {
            Admission::Ready
        } else {
            Admission::Busy
        }
    }

    /// Whether the connection is still HTTP: not closed, not handed over.
    pub fn live(&self) -> bool {
        self.live
    }

    /// Whether an effect did not find the room its rule had reserved, or
    /// the stream or the decoder did what its contract rules out. The rules
    /// reserve before they act, so this stays false.
    pub fn overrun(&self) -> bool {
        self.overrun
    }

    /// After `Event::HandedOff`: transfers the unread owned range once.
    pub fn rest(&mut self) -> Option<Octets<B>> {
        if !self.handed {
            return None;
        }
        match self.segment.take() {
            Some(held) => {
                let end = held.bytes.len();
                Some(held.bytes.part(held.at, end))
            }
            None => None,
        }
    }

    /// Does everything that is enabled and has room, with no new input.
    fn settle(&mut self) -> bool {
        let mut did = false;
        while self.advance() {
            did = true;
        }
        did
    }
}

/// From below: pull only when the held segment slot is free. The provider
/// retains subsequent ranges while parsing or application output is blocked.
impl<
    B: AsRef<[u8]> + AsMut<[u8]> + Clone,
    H: Head,
    const HEAD: usize,
    const LINES: usize,
    const PENDING: usize,
    const USER: usize,
    const WIRE: usize,
    K: proto::Knowledge,
    C: Clock,
> SM<Up<StreamEvent<B>>> for Http1<B, H, HEAD, LINES, PENDING, USER, WIRE, K, C>
{
    fn step<I: Source<Up<StreamEvent<B>>>>(&mut self, now: Time, inputs: &mut I) -> Option<Time> {
        self.time(now);
        let mut did = false;
        while self.room_below() {
            let Some(Up(event)) = inputs.next() else {
                break;
            };
            self.take_below(event);
            self.settle();
            did = true;
        }
        if self.settle() {
            did = true;
        }
        if did { Some(now) } else { self.wake() }
    }
}

/// From above: the application's commands. One is pulled only while the
/// queues have room for everything a command can cause.
impl<
    B: AsRef<[u8]> + AsMut<[u8]> + Clone,
    H: Head,
    const HEAD: usize,
    const LINES: usize,
    const PENDING: usize,
    const USER: usize,
    const WIRE: usize,
    K: proto::Knowledge,
    C: Clock,
> SM<Down<Command<B, H>>> for Http1<B, H, HEAD, LINES, PENDING, USER, WIRE, K, C>
{
    fn step<I: Source<Down<Command<B, H>>>>(&mut self, now: Time, inputs: &mut I) -> Option<Time> {
        self.time(now);
        let mut did = false;
        let mut going = self.takes_command();
        while going {
            match inputs.next() {
                Some(Down(command)) => {
                    self.command(command);
                    did = true;
                    going = self.takes_command();
                }
                None => going = false,
            }
        }
        if self.settle() {
            did = true;
        }
        if did { Some(now) } else { self.wake() }
    }
}

/// Upward: the application's events, oldest first (`drainUser`).
impl<
    B: AsRef<[u8]> + AsMut<[u8]> + Clone,
    H: Head,
    const HEAD: usize,
    const LINES: usize,
    const PENDING: usize,
    const USER: usize,
    const WIRE: usize,
    K: proto::Knowledge,
    C: Clock,
> Source<Up<Event<B>>> for Http1<B, H, HEAD, LINES, PENDING, USER, WIRE, K, C>
{
    fn next(&mut self) -> Option<Up<Event<B>>> {
        let event = match self.user.pop() {
            Some(event) => event,
            None => return None,
        };
        match &event {
            Event::Content { bytes, .. } => {
                let length = bytes.len();
                self.user_octets = if length < self.user_octets {
                    self.user_octets - length
                } else {
                    0
                };
            }
            Event::RequestHead { .. } => self.unpark(),
            Event::ResponseHead { .. } => self.unpark(),
            Event::Interim { .. } => self.unpark(),
            Event::EndMessage { trailers, .. } => {
                if *trailers > 0 {
                    self.unpark();
                }
            }
            _ => {}
        }
        Some(Up(event))
    }
}

/// Downward: what the stream is asked to do (`drainTransport`, as octets).
/// Queued writes and controls in order, transferring one owner per pull.
impl<
    B: AsRef<[u8]> + AsMut<[u8]> + Clone,
    H: Head,
    const HEAD: usize,
    const LINES: usize,
    const PENDING: usize,
    const USER: usize,
    const WIRE: usize,
    K: proto::Knowledge,
    C: Clock,
> Source<Down<StreamCommand<B>>> for Http1<B, H, HEAD, LINES, PENDING, USER, WIRE, K, C>
{
    fn next(&mut self) -> Option<Down<StreamCommand<B>>> {
        self.give_down()
    }
}

impl<
    B: AsRef<[u8]> + AsMut<[u8]> + Clone,
    H: Head,
    const HEAD: usize,
    const LINES: usize,
    const PENDING: usize,
    const USER: usize,
    const WIRE: usize,
    K: proto::Knowledge,
    C: Clock,
> Holds<Up<Event<B>>> for Http1<B, H, HEAD, LINES, PENDING, USER, WIRE, K, C>
{
    fn holds(&self) -> bool {
        self.holds_up()
    }
}

impl<
    B: AsRef<[u8]> + AsMut<[u8]> + Clone,
    H: Head,
    const HEAD: usize,
    const LINES: usize,
    const PENDING: usize,
    const USER: usize,
    const WIRE: usize,
    K: proto::Knowledge,
    C: Clock,
> Holds<Down<StreamCommand<B>>> for Http1<B, H, HEAD, LINES, PENDING, USER, WIRE, K, C>
{
    fn holds(&self) -> bool {
        self.holds_down()
    }
}

impl<
    B: AsRef<[u8]> + AsMut<[u8]> + Clone,
    H: Head,
    const HEAD: usize,
    const LINES: usize,
    const PENDING: usize,
    const USER: usize,
    const WIRE: usize,
    K: proto::Knowledge,
    C: Clock,
> Room<Up<StreamEvent<B>>> for Http1<B, H, HEAD, LINES, PENDING, USER, WIRE, K, C>
{
    fn room(&self) -> bool {
        self.room_below()
    }
}

impl<
    B: AsRef<[u8]> + AsMut<[u8]> + Clone,
    H: Head,
    const HEAD: usize,
    const LINES: usize,
    const PENDING: usize,
    const USER: usize,
    const WIRE: usize,
    K: proto::Knowledge,
    C: Clock,
> Room<Down<Command<B, H>>> for Http1<B, H, HEAD, LINES, PENDING, USER, WIRE, K, C>
{
    fn room(&self) -> bool {
        self.room_above()
    }
}

impl<
    B: AsRef<[u8]> + AsMut<[u8]> + Clone,
    H: Head,
    const HEAD: usize,
    const LINES: usize,
    const PENDING: usize,
    const USER: usize,
    const WIRE: usize,
    K: proto::Knowledge,
    C: Clock,
> Wake for Http1<B, H, HEAD, LINES, PENDING, USER, WIRE, K, C>
{
    fn wake(&self) -> Option<Time> {
        Http1::wake(self)
    }
}
