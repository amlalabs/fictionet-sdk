#![no_std]
#![forbid(unsafe_code)]
//! One HTTP/1.1 connection, client or server, over an established byte
//! stream (RFC 9112, with the connection rules of RFC 9110), written rule by
//! rule from `crates/engines/http1/verification/Http1EngineSpec.lean`. No I/O: the
//! engine pulls stream events from below and commands from the application
//! above, and gives stream commands down and events up when asked.
//!
//! State is fixed by the types: at most `PENDING` exchanges, `USER` queued
//! application events and `WIRE` queued writes, with the content octets
//! each queue may hold set in `Config`. The decoder holds one head of at
//! most `HEAD` octets and `LINES` field lines. The tables of lines take
//! memory from the global allocator as heads need it, and keep it for later
//! heads. Each pending server exchange retains its method, version, TE and
//! Upgrade fields, bounded by the decoder's header limit.
//! Content goes up as ranges of the segment it came in.
//!
//! Each rule of the spec's `Move` relation is one function in `rules`,
//! named after its constructor.
//!
//! # Space for construction
//!
//! [`Http1::new`] returns the connection by value. In a debug build the
//! temporary decoder and queues can take several times the connection's
//! size on the stack. Put the constructor itself on a thread with enough
//! stack, even if the connection will end up in a box.
//!
//! The following measurements are in bytes on x86-64 Linux, rustc 1.101.0,
//! unoptimized, using the `Buf`, `Parts`, `Knowledge` and server settings of
//! `tests/common`, [`NoClock`], `LINES = 270`, `PENDING = 4`, `USER = 12` and
//! `WIRE = 6`. Only the inline head capacity changes.
//!
//! | HEAD | `size_of::<Http1<…>>()` | new | new including its caller |
//! | ---: | ---: | ---: | ---: |
//! | 1,024 | 4,944 | 19,472 | 24,864 |
//! | 8,192 | 12,112 | 59,632 | 72,192 |
//! | 65,536 | 69,456 | 403,696 | 473,600 |
//! | 524,288 | 528,208 | 3,156,208 | 3,684,864 |
//!
//! The stack figures measure the deepest byte changed below the entry
//! stack pointer. A worker first filled its stack with a known byte.
//! GDB compared the bytes at entry and return, once for `new` and once
//! for a caller that builds the configuration and keeps the returned
//! `Option` locally. Compiler options, the calling code and buffer types
//! affect these measurements. Allow room for the rest of the program too.

#![allow(
    // Aeneas leaves Option::map_or and Option::map_or_else opaque.
    clippy::option_if_let_else,
    // Option's Try and residual conversions are opaque to Aeneas.
    clippy::question_mark,
    // Option::as_ref emits an axiom, and a match that joins optional
    // borrows before calling the encoder fails to join in Aeneas.
    clippy::ref_option
)]

extern crate alloc;

#[cfg(test)]
extern crate std;

mod connection;
mod date;
mod fields;
mod rules;
#[cfg(test)]
mod tests;

use alloc::vec::Vec;
use fictionet_codec::parse::Span;
use fictionet_core::byte_stream::octets::{Octets, SHORT, Short};
use fictionet_core::{Queue, Table, Time};
use fictionet_interface_byte_stream::{Command as StreamCommand, Event as StreamEvent, ReceiveEnd};
use fictionet_proto_http1::http1 as proto;
use fictionet_proto_http1::http1::{BodyKind, Field, RequestHead, ResponseHead, Version};

pub use date::http_date;
pub use fields::Head;

/// UTC readings for HTTP date fields.
///
/// A reading is a valid IMF-fixdate for `now`.
/// Absence means that this origin has no UTC clock. Tick time alone is
/// not a civil date. The clock provider is responsible for UTC accuracy.
pub trait Clock {
    /// Returns the current HTTP date when a UTC reading is available.
    /// Use [`http_date`] to format a reading in Unix seconds.
    fn date(&self, now: Time) -> Option<[u8; 29]>;
}

/// An origin with no UTC service.
#[derive(Clone)]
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
    /// Span of the complete target URI in the command's head storage.
    pub target_uri: Span,
    /// Whether this request is addressed to a proxy.
    pub to_proxy: bool,
    /// Whether the request targets the server as a whole.
    pub server_wide: bool,
    /// Whether a previous attempt showed that the peer rejects a higher version.
    pub server_rejected_higher_version: bool,
}

/// Application facts needed to validate an outgoing response. The engine
/// supplies the original method, version, TE and Upgrade fields itself.
#[derive(Clone, Copy)]
pub struct ResponseContext {
    /// Content length that would apply to a GET response, when known.
    pub get_length: Option<u64>,
    /// Span naming the protocols accepted for this upgrade.
    pub upgrade_acceptable: Span,
    /// Whether the response must use a lower protocol version for this client.
    pub client_needs_downgrade: bool,
}

/// What a connection is set up with (`Config` and `QueueLimits`). The
/// descriptor counts are the engine's `PENDING`, `USER` and `WIRE`.
#[derive(Clone, Copy)]
pub struct Config {
    /// The decoder's limits (`DecoderConfig`).
    pub decoder: proto::Config,
    /// Close after this long without transport activity, in clock ticks
    /// (RFC 9112 9.5; `idleTimeout`). A server pauses this deadline while
    /// it waits for the application to answer a complete request or to
    /// finish a response and has no queued output. With no queued output
    /// it also pauses while an error response is owed. Once that request
    /// is first and the writer is ready, the error goes out on the next
    /// step without an application pull. The peer gets as long
    /// again to close its side.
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
#[derive(Clone, Copy, Debug)]
pub enum Error {
    /// The message has invalid HTTP syntax.
    Malformed,
    /// The request's host or authority is invalid.
    BadHost,
    /// The request targets a port invalid for its method.
    BadTargetPort,
    /// A Content-Length field has an invalid value.
    InvalidLength,
    /// Transfer-Encoding does not end in chunked coding where required.
    NonfinalChunked,
    /// Both length and transfer coding were supplied.
    BothFraming,
    /// Multiple Content-Length values are forbidden in this message.
    RepeatedLength,
    /// A transfer coding carries parameters it does not accept.
    CodingParameters,
    /// A transfer coding is unsupported.
    UnknownCoding,
    /// The request method exceeds the configured limit.
    MethodTooLong,
    /// The request target exceeds the configured limit.
    TargetTooLong,
    /// The field or trailer section exceeds its configured limit.
    FieldsTooLarge,
    /// The body exceeds the configured limit.
    ContentTooLarge,
    /// Chunked content has an invalid coding.
    BrokenChunked,
    /// The request asks for an unsupported HTTP version.
    UnsupportedVersion,
    /// The byte stream ended before the message was complete.
    Incomplete,
    /// The switching response does not select an offered protocol.
    InvalidSwitch,
}

/// Why a command the engine pulled was not carried out
/// (`Submission.invalid`, `Submission.closed`). A command the engine has no
/// room for is not pulled at all (`Submission.busy`; see `Http1::admits`).
#[derive(Clone, Copy, Debug)]
pub enum Refusal {
    /// No rule allows it in this state, or the encoder refused the message.
    Invalid,
    /// The connection is closed or handed over.
    Closed,
}

/// A command and why the upper port could not accept it.
pub enum CommandRefused<B, H> {
    /// The engine has no room for another command.
    Busy(Command<B, H>),
    /// The supplied buffer is too small.
    Room {
        /// The original command and its buffer.
        command: Command<B, H>,
        /// The number of octets needed.
        needed: usize,
    },
}

/// What the application gets (`UserOut`). A head is read through the
/// engine (`request`, `response`, `field`, `octets`) after its event is
/// pulled and before the next step.
#[derive(Clone, Debug)]
pub enum Event<B> {
    /// Request `number` arrived; its head is the engine's current head.
    RequestHead {
        /// Exchange number of the request.
        number: u64,
    },
    /// The final response to request `number`, with the status as received
    /// and as interpreted (RFC 9110 15).
    ResponseHead {
        /// Exchange number of the request.
        number: u64,
        /// Status code on the wire.
        status: u16,
        /// Status code used for protocol decisions.
        effective: u16,
    },
    /// An informational response to request `number`.
    Interim {
        /// Exchange number of the request.
        number: u64,
        /// Informational status code on the wire.
        status: u16,
        /// Status code used for protocol decisions.
        effective: u16,
    },
    /// Content of message `number`, in order.
    Content {
        /// Exchange number for this content.
        number: u64,
        /// Owned range of the incoming body data.
        bytes: Octets<B>,
    },
    /// Message `number` is complete, with this many trailer fields.
    EndMessage {
        /// Exchange number of the completed message.
        number: u64,
        /// Number of trailer fields exposed by the decoder.
        trailers: usize,
    },
    /// The message could not be processed.
    Error {
        /// Exchange number of the rejected message.
        number: u64,
        /// Why the message could not be processed.
        reason: Error,
    },
    /// The server refused a request head and owes an error response.
    RequestRejected {
        /// Exchange number of the rejected request.
        number: u64,
        /// Status code of the automatic response.
        status: u16,
        /// Why the request head was refused.
        reason: Error,
    },
    /// The body of request `number` may be sent: 100 arrived or the wait
    /// is over (RFC 9110 10.1.1).
    BodyMayProceed {
        /// Exchange whose body can now be sent.
        number: u64,
    },
    /// The server closes after its response; the body of request `number`
    /// was stopped (RFC 9112 9.5).
    StoppedBody {
        /// Exchange whose body was stopped.
        number: u64,
    },
    /// The connection now belongs to another protocol: a tunnel, or the
    /// protocol a 101 selected (RFC 9110 7.8, 9.3.6). `Http1::rest` has the
    /// octets already received for it.
    HandedOff {
        /// Exchange that triggered the protocol handoff.
        number: u64,
        /// Whether the connection became a tunnel.
        tunnel: bool,
    },
    /// The requests `from` up to `until` got no final response on this
    /// connection (`Recovery`; RFC 9112 9.3.1, 9.3.2).
    Recovery {
        /// First exchange eligible for recovery.
        from: u64,
        /// Exclusive end of the recovery range.
        until: u64,
        /// Whether requests were sent before earlier final responses.
        was_pipelined: bool,
        /// Whether the connection failed while pipelined requests were pending.
        failed_pipeline: bool,
        /// Whether the last complete response explicitly closed the connection.
        explicitly_closed: bool,
    },
    /// A 417 answered request `number`, which had Expect: 100-continue
    /// (RFC 9110 10.1.1).
    RepeatWithoutExpect {
        /// Exchange that may be repeated without the expectation.
        number: u64,
    },
    /// The HTTP connection closed.
    Closed,
    /// A command was not carried out. It had no effect.
    Refused {
        /// Why the engine rejected the command.
        reason: Refusal,
    },
}

/// What the application asks for (`Command`). A head is given by its
/// parts, `H`, and `room` the encoder writes it into; spans index
/// `head.octets()`.
pub enum Command<B, H> {
    /// Sends a request head and selects the body framing.
    Request {
        /// Application-owned parts of the outgoing head.
        head: H,
        /// Facts needed to validate the request head.
        context: RequestContext,
        /// Method span in the head storage.
        method: Span,
        /// Target span in the head storage.
        target: Span,
        /// HTTP version to encode.
        version: Version,
        /// Buffer to receive the encoded head.
        room: B,
        /// Framing of the body to follow.
        kind: BodyKind,
        /// Wait for a 100 response before the body (RFC 9110 10.1.1).
        wait: bool,
    },
    /// A response to the oldest request not yet answered.
    Response {
        /// Application-owned parts of the outgoing head.
        head: H,
        /// Facts needed to validate the response head.
        context: ResponseContext,
        /// HTTP version to encode.
        version: Version,
        /// Status code to send.
        status: u16,
        /// Reason-phrase span in the head storage.
        reason: Span,
        /// Buffer to receive the encoded head. [`Http1::response_length`]
        /// tells how many octets to provide.
        room: B,
        /// Framing of the body to follow.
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
        /// Parts of the trailer field section.
        trailers: H,
        /// Buffer to receive the encoded final chunk and trailers.
        room: B,
    },
    /// The server starts to process request `number` (RFC 9112 9.3.2).
    Process(u64),
    /// The server has processed request `number`.
    Processed(u64),
    /// Close the HTTP connection. The first stops writing, and the peer may
    /// still close its side; the second does not wait for that.
    Close,
}

/// Whether the engine takes the next command now (`Submission`).
#[derive(Clone, Copy, Debug)]
pub enum Admission {
    /// It is pulled and carried out, or answered `Refusal::Invalid`.
    Ready,
    /// It stays with the caller: a queue has no room for what a command
    /// can cause (`Submission.busy`).
    Busy,
    /// It is pulled and answered `Refusal::Closed`.
    Closed,
}

/// One row of the exchange table: what the engine keeps of a pending
/// request beside its rule state (`connection::Rules`).
struct Exchange<H> {
    /// A client's own request head when it offers an upgrade, to check a
    /// 101 against (RFC 9110 7.8).
    head: Option<H>,
    /// Sender validation needs these after the decoder starts another head.
    /// Together they are bounded by the accepted request header size.
    request: RequestFacts,
}

impl<H: Clone> Clone for Exchange<H> {
    fn clone(&self) -> Self {
        Self {
            head: fictionet_core::clone_option(&self.head),
            request: self.request.clone(),
        }
    }
}

struct RequestFacts {
    method: Vec<u8>,
    version: Version,
    te: Option<Vec<u8>>,
    upgrade: Option<Vec<u8>>,
}

impl Clone for RequestFacts {
    fn clone(&self) -> Self {
        Self {
            method: self.method.clone(),
            version: self.version,
            te: fictionet_core::clone_option(&self.te),
            upgrade: fictionet_core::clone_option(&self.upgrade),
        }
    }
}

/// The message being read (`Receiving`).
#[derive(Clone, Copy)]
struct Receiving {
    number: u64,
    /// The request closes the connection (`afterRequest`).
    close: bool,
    /// The body runs to the close (`closeDelimited`).
    to_close: bool,
    discard: bool,
    after: ReceiveBoundary,
}

#[derive(Clone, Copy)]
struct ReceiveBoundary {
    connect: bool,
    close_after: bool,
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
    /// Content octets a body of a known length still takes.
    left: Option<u64>,
    waiting: Option<u64>,
    content_allowed: bool,
    expects: bool,
    /// Some content was sent.
    sent: bool,
    close: SendClose,
}

#[derive(Clone, Copy)]
struct SendClose {
    to_close: bool,
    closing: bool,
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
#[derive(Clone)]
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
#[derive(Clone)]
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

/// One HTTP/1.1 connection. `B` is the caller's buffer handle and `H` the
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
    /// The RFC rule state: the pending requests in order, what each owes,
    /// the stop flags.
    rules: connection::Rules<PENDING>,
    /// The pending exchanges' heads and facts, by number: the numbers
    /// `rules` has pending.
    exchanges: Table<u64, Exchange<H>, PENDING>,
    /// The table row of the oldest pending exchange.
    oldest: usize,
    /// The upper layer has taken ownership of the connection.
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
    segment: Option<Held<B>>,
    /// Content of the segment the decoder has reported and the application
    /// queue had no octet room for.
    carry: Option<Span>,
    /// Where in the segment the step that reported the current head began.
    head_at: usize,
    /// The Host line of an absolute-form request, not shown: the target's
    /// authority replaces it at delivery (RFC 9112 3.2.2).
    hidden_field: Option<usize>,
    below: Below,
    overrun: bool,
    connection: ConnectionStatus,
    reading: ReadActivity,
    history: RecoveryHistory,
}

impl<
    B: Clone,
    H: Clone,
    const HEAD: usize,
    const LINES: usize,
    const PENDING: usize,
    const USER: usize,
    const WIRE: usize,
    K: proto::Knowledge + Clone,
    C: Clock + Clone,
> Clone for Http1<B, H, HEAD, LINES, PENDING, USER, WIRE, K, C>
{
    fn clone(&self) -> Self {
        Self {
            config: self.config,
            clock: self.clock.clone(),
            server: self.server,
            decoder: self.decoder.clone(),
            encoder: self.encoder.clone(),
            read: self.read,
            write: self.write,
            rules: self.rules.clone(),
            exchanges: self.exchanges.clone(),
            oldest: self.oldest,
            handed: self.handed,
            pending_handoff: self.pending_handoff,
            now: self.now,
            last_activity: self.last_activity,
            wire: self.wire.clone(),
            front: fictionet_core::clone_option(&self.front),
            wire_octets: self.wire_octets,
            user: self.user.clone(),
            user_octets: self.user_octets,
            parked: self.parked,
            abandoned: self.abandoned,
            segment: fictionet_core::clone_option(&self.segment),
            carry: self.carry,
            head_at: self.head_at,
            hidden_field: self.hidden_field,
            below: self.below,
            overrun: self.overrun,
            connection: self.connection,
            reading: self.reading,
            history: self.history,
        }
    }
}

#[derive(Clone, Copy)]
struct ConnectionStatus {
    live: bool,
    peer_ended: bool,
    peer11: bool,
}

#[derive(Clone, Copy)]
struct ReadActivity {
    /// The decoder is in a message.
    started: bool,
    /// The decoder reported an event without a stop: it may have another.
    again: bool,
    /// The end of the stream has been acted on.
    settled: bool,
}

#[derive(Clone, Copy)]
struct RecoveryHistory {
    last_complete_closed: bool,
    pipelined: bool,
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
    /// A connection established at `now` on the same clock as `step` and
    /// `wake`. The unit is yours: [`Config`]'s `idle_timeout` and
    /// `continue_wait` count in it too. The first idle interval starts here.
    /// The smallest queues have one pending exchange, six application events
    /// and six queued writes. In general `PENDING >= 1`, `USER >= PENDING + 5`
    /// and `WIRE >= 6`. While HTTP is live, three to five free places in
    /// either queue still mean `Busy`. A six-place queue must be empty.
    ///
    /// Returns `None` if the queues or decoder do not fit, a content piece
    /// cannot fit, or a server cannot send an error for an unreadable request.
    pub fn new(now: Time, config: Config, server: bool, knowledge: K, clock: C) -> Option<Self> {
        if !Self::fits(config, server) {
            return None;
        }
        let decoder = if server {
            proto::Decoder::server(config.decoder)
        } else {
            proto::Decoder::client(config.decoder)
        };
        let Some(decoder) = decoder else { return None };
        Some(Self {
            config,
            clock,
            server,
            decoder,
            encoder: proto::Encoder::new(knowledge, config.decoder.limits),
            read: Read::Head,
            write: Write::Ready,
            rules: connection::Rules::new(config.failed_pipeline),
            exchanges: Table::new(),
            oldest: 0,
            handed: false,
            pending_handoff: None,
            now: now.as_micros(),
            last_activity: now.as_micros(),
            wire: Queue::new(),
            front: None,
            wire_octets: 0,
            user: Queue::new(),
            user_octets: 0,
            parked: 0,
            abandoned: None,
            segment: None,
            carry: None,
            head_at: 0,
            hidden_field: None,
            below: Below::Open,
            overrun: false,
            connection: ConnectionStatus {
                live: true,
                peer_ended: false,
                peer11: false,
            },
            reading: ReadActivity {
                started: false,
                again: false,
                settled: false,
            },
            history: RecoveryHistory {
                last_complete_closed: false,
                pipelined: false,
            },
        })
    }

    /// Check static capacities before constructing any of the queues.
    const fn fits(config: Config, server: bool) -> bool {
        if (PENDING < 1) || (USER < 6) || (WIRE < rules::RULE_WRITES + rules::READ_WRITES) {
            return false;
        }
        if USER - 5 < PENDING {
            return false;
        }
        if (config.stream_segment < 1)
            || (config.user_octets < 1)
            || (config.piece < 1)
            || (config.transport_octets < config.piece)
        {
            return false;
        }
        let limits = &config.decoder.limits;
        !server
            || ((LINES >= 3)
                & (limits.max_field_line >= rules::ERROR_LINE)
                & (limits.max_header >= rules::ERROR_FIELDS))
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
        let read = self.decoder.fields();
        match self.hidden_field {
            Some(_) => read.saturating_sub(1),
            None => read,
        }
    }

    /// Field line `index` of the current head or trailer section.
    pub fn field(&self, index: usize) -> Option<Field> {
        let source = match self.hidden_field {
            Some(host) if index >= host => index.saturating_add(1),
            _ => index,
        };
        self.decoder.field(source)
    }

    /// The first value of `name` in the current head or trailer section.
    /// Field names compare without regard to ASCII case. An empty value
    /// gives `Some(&[])`. To read every occurrence in order use
    /// [`Self::field`] at indices `0..self.fields()` and [`Self::octets`].
    #[must_use]
    pub fn field_value(&self, name: &[u8]) -> Option<&[u8]> {
        let octets = self.octets();
        match self.value_span(octets, name) {
            Some(value) => Some(fields::part(octets, value.start, value.end)),
            None => None,
        }
    }

    fn value_span(&self, octets: &[u8], name: &[u8]) -> Option<Span> {
        let count = self.fields();
        let mut i = 0;
        while i < count {
            let Some(line) = self.field(i) else {
                return None;
            };
            let label = fields::part(octets, line.name.start, line.name.end);
            if fields::same(label, name) {
                return Some(line.value);
            }
            i += 1;
        }
        None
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
    pub const fn admits(&self) -> Admission {
        if !self.connection.live {
            return Admission::Closed;
        }
        if self.command_room() {
            Admission::Ready
        } else {
            Admission::Busy
        }
    }

    /// Whether the connection is still HTTP: not closed, not handed over.
    pub const fn live(&self) -> bool {
        self.connection.live
    }

    /// Whether a received range was larger than the configuration allows, or
    /// could not be read whole. The engine keeps room for everything it puts
    /// out, so nothing else sets this.
    pub const fn overrun(&self) -> bool {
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

    /// From below: one event of the stream, taken only while `room_below`,
    /// so the stream keeps what follows while parsing or the application's
    /// output is blocked. Brings the engine to `now` and does everything
    /// the event enables.
    ///
    /// # Errors
    /// Returns the event untouched if the lower port has no room.
    pub fn take_below(&mut self, now: Time, event: StreamEvent<B>) -> Result<(), StreamEvent<B>> {
        if !self.room_below() {
            return Err(event);
        }
        self.time(now);
        self.receive_stream(event);
        self.settle();
        Ok(())
    }

    /// From above: one of the application's commands, taken only while
    /// `room_above`, so the queues have room for everything it can cause.
    /// Brings the engine to `now`; what the command enables is done by the
    /// next `step`.
    ///
    /// # Errors
    /// While HTTP is live, fewer than six free event places or six free
    /// queued write places means `Busy`, even with three to five places left.
    /// A six-place queue must be empty. This reserves room for timeouts.
    /// Returns the command untouched if the upper port has no room or its
    /// output buffer is too small. The buffer's readable slice is used to
    /// measure its capacity. The encoder writes into the mutable slice of
    /// that same buffer after intake.
    pub fn take_above(
        &mut self,
        now: Time,
        command: Command<B, H>,
    ) -> Result<(), CommandRefused<B, H>> {
        if !self.room_above() {
            return Err(CommandRefused::Busy(command));
        }
        if let Some(needed) = self.short_room(&command) {
            return Err(CommandRefused::Room { command, needed });
        }
        self.time(now);
        self.command(command);
        Ok(())
    }

    /// Brings the engine to `now` and does everything that is enabled and
    /// has room. Whether it did anything.
    pub fn step(&mut self, now: Time) -> bool {
        self.time(now);
        self.settle()
    }

    /// Upward: the application's next event, oldest first (`drainUser`).
    pub fn give_above(&mut self) -> Option<Event<B>> {
        let Some(event) = self.user.pop() else {
            return None;
        };
        match &event {
            Event::Content { bytes, .. } => {
                let length = bytes.len();
                self.user_octets = self.user_octets.saturating_sub(length);
            }
            Event::RequestHead { .. } | Event::ResponseHead { .. } | Event::Interim { .. } => {
                self.unpark();
            }
            Event::EndMessage { trailers, .. } if *trailers > 0 => self.unpark(),
            _ => {}
        }
        Some(event)
    }

    /// Downward: what the stream is asked to do next (`drainTransport`, as
    /// octets). Queued writes and controls in order, transferring one owner
    /// per call.
    pub fn give_below(&mut self) -> Option<StreamCommand<B>> {
        self.give_down()
    }
}
