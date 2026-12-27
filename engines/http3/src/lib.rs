#![no_std]
//! One HTTP/3 connection endpoint over a QUIC stream provider (RFC 9114,
//! with the stream rules of RFC 9000), written transition by transition
//! from `CoreStep` in `engines/http3/verification/Http3EngineSpec.lean`.
//! No I/O: the provider and the application hand the engine one event at a
//! time; the engine queues provider commands (`Lower`) and application
//! notifications (`Upper`), and they take them with `Event::Drain`.
//!
//! This is the connection core: control and QPACK stream startup, local
//! stream allocation, peer stream admission and stream types, unknown
//! streams, terminal stream callbacks on the streams it admits, row
//! retirement, early-data outcome and restart, timers, every kind of
//! connection closure, the frames that carry no field section or content,
//! decoder-stream instructions, a client's MAX_PUSH_ID and the pushes a
//! CANCEL_PUSH names, and the drain of both queues. Events of the spec
//! this engine does not take yet (field sections, DATA, encoder-stream
//! instructions, messages, promises and push streams) have no `Event`
//! variant.
//!
//! Each event is taken in the spec's two stages (`Engine.submit`).
//! `prepare` decides the transition without changing anything: `None` when
//! the spec has no step for the event, else the `Transition` to make and
//! the charge of both queues after it. The charge is checked against the
//! configured `Capacity` exactly as `Output.reserve` checks it; only then
//! does `commit` make the transition. A refused event changes nothing, and
//! `handle` says why (`Output.refusal`). `drive` is the spec's scheduler
//! (`dispatch`): it starts the control stream, picks the finished row to
//! retire and offers the queues for draining.
//!
//! State is fixed by the types: at most `ROWS` stream rows, `LOWER` queued
//! provider commands and `UPPER` queued notifications. `new` refuses a
//! configuration whose credits and capacities they cannot hold, so no push
//! into them ever fails. Nothing allocates after `new`, and no event
//! carries bytes: unknown stream data is counted by length and stays with
//! the provider.

// The shapes Aeneas translates without axioms: `&` and `|` in place of the
// short-circuit forms, `match` in place of `?` and the `Option` helpers,
// and an `if` inside a `match` arm in place of a guard (Charon copies the
// rest of the function at each guarded arm).
#![allow(
    clippy::collapsible_if,
    clippy::collapsible_match,
    clippy::manual_map,
    clippy::question_mark,
    clippy::len_without_is_empty,
    clippy::new_without_default,
    clippy::nonminimal_bool,
    clippy::collapsible_else_if,
    clippy::needless_bool,
    clippy::match_like_matches_macro,
    clippy::redundant_pattern_matching,
    clippy::manual_range_contains,
    clippy::single_match,
    clippy::manual_filter
)]

#[cfg(test)]
extern crate std;

mod rows;
#[cfg(test)]
mod tests;

use fictionet_core::Deque;
pub use fictionet_proto_qpack::qpack::Prefix;
use fictionet_proto_qpack::qpack::required_insert_count;
pub use rows::Rows;

/// The largest variable-length integer, 2^62 - 1 (RFC 9000 section 16).
pub const VARINT_MAX: u64 = 4611686018427387903;

/// The largest application or transport error code a provider reports: the
/// codes below 2^62 (RFC 9000 sections 19.4, 19.5 and 19.19).
pub const CODE_BOUND: u64 = 4611686018427387904;

/// H3_VERSION_FALLBACK (RFC 9114 section 8.1).
pub const VERSION_FALLBACK: u64 = 0x110;

/// Which end of the connection this engine is.
#[derive(Clone, Copy, Debug)]
pub enum Role {
    Client,
    Server,
}

/// A stream direction (RFC 9000 section 2.1).
#[derive(Clone, Copy, Debug)]
pub enum Direction {
    Bidi,
    Uni,
}

/// A request for a new local stream. The provider completes it with the
/// stream's identity, or with a failure (`OpenRequest` in the spec).
#[derive(Clone, Copy, Debug)]
pub struct OpenRequest {
    pub epoch: u64,
    pub ticket: u64,
    pub direction: Direction,
}

/// Why the provider could not open a stream.
#[derive(Clone, Copy, Debug)]
pub enum OpenFailure {
    Closed,
    Exhausted,
}

/// Why the connection closed (RFC 9114 sections 5.4 and 8; RFC 9000
/// sections 10 and 20).
#[derive(Clone, Copy, Debug)]
pub enum CloseCause {
    Application(u64),
    Transport(u64),
    Tls(u8),
    IdleTimeout,
    HandshakeFailure,
    LocalExhaustion,
    ProviderClosed,
}

/// What a codec fault ends (`Scope` in the spec, RFC 9114 section 8).
#[derive(Clone, Copy, Debug)]
pub enum Scope {
    Stream,
    Connection,
}

/// A QPACK decoder-stream instruction the peer sent (`DecoderInstr`, RFC
/// 9204 section 4.4).
#[derive(Clone, Copy, Debug)]
pub enum DecoderInstruction {
    /// Section Acknowledgment for a request stream (section 4.4.1).
    SectionAck(u64),
    /// Stream Cancellation (section 4.4.2).
    StreamCancel(u64),
    /// Insert Count Increment (section 4.4.3).
    InsertCountIncrement(u64),
}

/// A QPACK encoder-stream instruction the peer sent that carries no octets
/// (`EncoderInstr`, RFC 9204 section 4.3). The two inserts carry a name or
/// a value and come with octet storage.
#[derive(Clone, Copy, Debug)]
pub enum EncoderInstruction {
    /// Set Dynamic Table Capacity (section 4.3.1).
    SetCapacity(u64),
    /// Duplicate the dynamic entry that many inserts back (section 4.3.4).
    Duplicate(u64),
}

/// An error the byte reader found on a stream it still reads (`Fault`).
#[derive(Clone, Copy, Debug)]
pub struct Fault {
    pub error: Error,
    pub scope: Scope,
}

/// The HTTP/3 and QPACK error codes (RFC 9114 section 8.1, RFC 9204
/// section 6). `Unknown` carries any other code.
#[derive(Clone, Copy, Debug)]
pub enum Error {
    NoError,
    General,
    Internal,
    StreamCreation,
    ClosedCritical,
    FrameUnexpected,
    Frame,
    ExcessiveLoad,
    Id,
    Settings,
    MissingSettings,
    RequestRejected,
    RequestCancelled,
    RequestIncomplete,
    Message,
    Connect,
    VersionFallback,
    Decompression,
    EncoderStream,
    DecoderStream,
    Unknown(u64),
}

impl Error {
    /// The code on the wire.
    pub fn code(&self) -> u64 {
        match self {
            Error::NoError => 0x100,
            Error::General => 0x101,
            Error::Internal => 0x102,
            Error::StreamCreation => 0x103,
            Error::ClosedCritical => 0x104,
            Error::FrameUnexpected => 0x105,
            Error::Frame => 0x106,
            Error::ExcessiveLoad => 0x107,
            Error::Id => 0x108,
            Error::Settings => 0x109,
            Error::MissingSettings => 0x10a,
            Error::RequestRejected => 0x10b,
            Error::RequestCancelled => 0x10c,
            Error::RequestIncomplete => 0x10d,
            Error::Message => 0x10e,
            Error::Connect => 0x10f,
            Error::VersionFallback => 0x110,
            Error::Decompression => 0x200,
            Error::EncoderStream => 0x201,
            Error::DecoderStream => 0x202,
            Error::Unknown(code) => *code,
        }
    }
}

/// The three local unidirectional streams (RFC 9114 section 6.2.1, RFC
/// 9204 section 4.2).
#[derive(Clone, Copy, Debug)]
pub enum Critical {
    Control,
    Encoder,
    Decoder,
}

impl Critical {
    /// The request ticket reserved for this stream.
    pub fn ticket(&self) -> u64 {
        match self {
            Critical::Control => 0,
            Critical::Encoder => 1,
            Critical::Decoder => 2,
        }
    }

    /// The stream type written as the stream's first bytes.
    pub fn stream_type(&self) -> u64 {
        match self {
            Critical::Control => 0,
            Critical::Encoder => 2,
            Critical::Decoder => 3,
        }
    }
}

/// What a stream row carries (`Kind` in the spec).
#[derive(Clone, Copy, Debug)]
pub enum Kind {
    /// A peer unidirectional stream whose type has not arrived.
    Prefix,
    Request,
    Control,
    Encoder,
    Decoder,
    /// A push stream whose push ID has not arrived.
    PushPrefix,
    /// A stream of a type this endpoint does not use.
    Ignored,
}

/// One stream row. The spec's other row fields keep their initial values
/// on every row this engine creates.
#[derive(Clone, Copy, Debug)]
pub struct Row {
    pub kind: Kind,
    pub local: bool,
    pub receiving_open: bool,
    pub sending_open: bool,
    pub settings_seen: bool,
    /// The peer asked to close this request with H3_REQUEST_REJECTED
    /// (`peerAskedRejected`, RFC 9114 section 4.1.1).
    pub peer_asked_rejected: bool,
    /// The peer reset the receiving half before the message completed
    /// (receiving phase `abandoned`, RFC 9114 section 4.1.2).
    pub receiving_abandoned: bool,
    /// The application was told the stream was cancelled
    /// (`cancellationNotified`).
    pub cancellation_notified: bool,
    /// A Stream Cancellation is owed or sent for this stream
    /// (`decodingAbandoned`, RFC 9204 section 4.4.2).
    pub decoding_abandoned: bool,
    /// The field section begun on this stream whose body the provider
    /// still holds (`pending`).
    pub pending: Pending,
    /// What the response half has sent (`sending`).
    pub sending: Sending,
}

/// How far a row's sending half has got (`sending`, RFC 9114 section 4.1).
#[derive(Clone, Copy, Debug)]
pub enum Sending {
    /// Nothing is sent (phase `initial`).
    Initial,
    /// A whole message is sent (phase `finished`, complete): here the 431
    /// response to an oversized request (`oversizedHeaders`).
    Finished,
}

/// A response status the engine sends on its own (RFC 9114 section 4.3.2).
#[derive(Clone, Copy, Debug)]
pub enum Status {
    /// 431 (Request Header Fields Too Large, RFC 6585 section 5): the
    /// request's field section passes the limit this endpoint advertised
    /// (RFC 9114 section 4.2.2).
    FieldsTooLarge,
}

/// The field section a request stream has begun and not finished
/// (`pending`, RFC 9114 section 4.1 and RFC 9204 section 4.5.1). Only its
/// fixed-size prefix is kept; the provider holds the body.
#[derive(Clone, Copy, Debug)]
pub enum Pending {
    /// No section is begun (`[]`).
    Empty,
    /// The Required Insert Count is read and reconstructed (`.required`).
    Required(RequiredSection),
    /// The whole prefix is read (`.started`).
    Started(StartedSection),
}

/// The Required Insert Count of a section begun (`RequiredSection`).
#[derive(Clone, Copy, Debug)]
pub struct RequiredSection {
    /// The count as encoded on the wire.
    pub encoded: u64,
    /// The count it stands for.
    pub required: u64,
    /// The decoder's insert count when it arrived.
    pub arrival: u64,
    /// The push ID of a PUSH_PROMISE; `None` for HEADERS.
    pub push: Option<u64>,
}

/// The whole prefix of a section begun (`StartedSection`). The Base is
/// not kept: it is `required + delta`, or `required - delta - 1` with the
/// sign set (RFC 9204 section 4.5.1.2), and the first may pass 64 bits.
#[derive(Clone, Copy, Debug)]
pub struct StartedSection {
    /// The Required Insert Count as encoded on the wire.
    pub encoded: u64,
    /// The prefix's sign bit.
    pub sign: bool,
    /// The prefix's Delta Base.
    pub delta: u64,
    /// The Required Insert Count.
    pub required: u64,
    /// The decoder's insert count when the count arrived.
    pub arrival: u64,
    /// The push ID of a PUSH_PROMISE; `None` for HEADERS.
    pub push: Option<u64>,
}

/// A section that needs more inserts than the decoder has had: its stream
/// is blocked (`Blocked`, RFC 9204 section 2.1.2).
fn blocked_by(pending: &Pending, inserted: u64) -> bool {
    match pending {
        Pending::Empty => false,
        Pending::Required(count) => count.required > inserted,
        Pending::Started(head) => head.required > inserted,
    }
}

/// Whether a section is begun on the row (`pending ≠ []`).
fn has_pending(pending: &Pending) -> bool {
    match pending {
        Pending::Empty => false,
        Pending::Required(_) => true,
        Pending::Started(_) => true,
    }
}

/// A push the engine remembers (`Push` in the spec). The spec's other push
/// fields keep their initial values on every push this engine records: a
/// client records a push when the peer's CANCEL_PUSH names a push ID it
/// allowed, before any promise or push stream for it (RFC 9114 section
/// 7.2.3). Promises and push streams come with the push path.
#[derive(Clone, Copy, Debug)]
pub struct Push {
    pub cancelled: bool,
    /// When the push was first seen (`firstSeen`).
    pub first_seen: u64,
}

/// A command for the stream provider (`Lower` in the spec).
#[derive(Clone, Copy, Debug)]
pub enum Lower {
    RequestOpen(OpenRequest),
    /// The stream type that starts a local critical stream.
    Prefix {
        stream: u64,
        critical: Critical,
    },
    /// The local SETTINGS frame, from the configuration's settings.
    Settings {
        stream: u64,
    },
    Reset {
        stream: u64,
        error: Error,
    },
    Stop {
        stream: u64,
        error: Error,
    },
    Close(Error),
    Shutdown(CloseCause),
    Keepalive,
    DiscardEarly {
        old: u64,
        new: u64,
    },
    /// A QPACK Stream Cancellation for `stream` on the local decoder
    /// stream `decoder` (RFC 9204 section 4.4.2).
    StreamCancel {
        decoder: u64,
        stream: u64,
    },
    /// A GOAWAY frame with `bound` on the local control stream `stream`
    /// (RFC 9114 sections 5.2 and 7.2.6).
    Goaway {
        stream: u64,
        bound: u64,
    },
    /// A MAX_PUSH_ID frame with `push` on the local control stream
    /// `stream` (RFC 9114 section 7.2.7).
    MaxPushId {
        stream: u64,
        push: u64,
    },
    /// A HEADERS frame on request stream `stream` whose field section is
    /// the one literal `:status` line of `status` (`statusFields`,
    /// `literalSection`; RFC 9114 section 4.3.2).
    Status {
        stream: u64,
        status: Status,
    },
    /// FIN on `stream` (`finish`).
    Finish(u64),
    /// An encoder instruction on the local encoder stream `stream`
    /// (`Lower.encoder`, RFC 9204 section 4.3).
    Encoder {
        stream: u64,
        instruction: EncoderInstruction,
    },
}

/// A notification for the application (`Upper` in the spec).
#[derive(Clone, Copy, Debug)]
pub enum Upper {
    Allocated {
        request: OpenRequest,
        stream: u64,
    },
    AllocationFailed {
        request: OpenRequest,
        reason: OpenFailure,
    },
    Closed(CloseCause),
    Fallback,
    NewConnection,
    /// The stream was cancelled with `error`; `retry` says the request may
    /// be retried (RFC 9114 sections 4.1.1 and 5.2).
    Cancelled {
        stream: u64,
        error: Error,
        retry: bool,
    },
    /// The peer reset the request it was sending (RFC 9114 section 4.1.2).
    RequestAborted(u64),
    /// The peer's GOAWAY with this bound (RFC 9114 section 5.2).
    Goaway(u64),
}

/// The peer SETTINGS this engine keeps (`Settings` in the spec): the
/// field section size limit, and the QPACK table capacity and blocked
/// streams (RFC 9114 section 7.2.4.1, RFC 9204 section 5).
#[derive(Clone, Copy, Debug)]
pub struct PeerSettings {
    /// SETTINGS_MAX_FIELD_SECTION_SIZE, when the peer sent it.
    pub fields: Option<u64>,
    /// SETTINGS_QPACK_MAX_TABLE_CAPACITY.
    pub table: u64,
    /// SETTINGS_QPACK_BLOCKED_STREAMS.
    pub blocked: u64,
}

/// A peer SETTINGS frame as the frame reader reports its entries: what
/// the engine keeps of them, and the two facts the checks of RFC 9114
/// sections 7.2.4 and 7.2.4.1 need.
#[derive(Clone, Copy, Debug)]
pub struct SettingsFrame {
    /// The first value of each setting the engine keeps (`settingsValues`).
    pub values: PeerSettings,
    /// Some identifier is one HTTP/2 reserved (RFC 9114 section 7.2.4.1).
    /// The reader decoded every identifier and value as a variable-length
    /// integer.
    pub reserved: bool,
    /// No identifier repeats.
    pub distinct: bool,
}

/// A frame the peer sent that carries no field section and no content
/// (RFC 9114 section 7.2). Field sections, DATA and PUSH_PROMISE come with
/// the request receive path.
#[derive(Clone, Copy, Debug)]
pub enum PeerFrame {
    Settings(SettingsFrame),
    Goaway(u64),
    MaxPushId(u64),
    CancelPush(u64),
    /// A frame of type `kind` whose `length` payload octets the engine
    /// does not keep: an unknown type, or one HTTP/2 reserved.
    Unknown {
        kind: u64,
        length: u64,
    },
}

/// An input from the provider, the application or the clock (`Event` in
/// the spec, for the transitions this engine takes).
#[derive(Clone, Copy, Debug)]
pub enum Event {
    SendOpportunity,
    OpenQpack(Critical),
    Allocate(Direction),
    AbandonAllocation {
        direction: Direction,
        stream: u64,
    },
    RetireStream(u64),
    Opened {
        request: OpenRequest,
        stream: u64,
    },
    OpenFailed {
        request: OpenRequest,
        reason: OpenFailure,
    },
    PeerOpen(u64),
    Prefix {
        stream: u64,
        kind: u64,
        stop_unknown: bool,
    },
    /// `length` octets of a stream of unknown type, left with the provider.
    UnknownData {
        stream: u64,
        length: u64,
    },
    /// `length` octets of a DATA frame's payload on `stream` (`dataChunk`,
    /// RFC 9114 section 7.2.1), left with the provider. No row this engine
    /// keeps takes DATA yet: a request row has taken no HEADERS, so DATA
    /// there is H3_FRAME_UNEXPECTED (section 4.1), and on the control
    /// stream it is H3_MISSING_SETTINGS before SETTINGS and
    /// H3_FRAME_UNEXPECTED after (sections 6.2.1 and 7.2.1). The event
    /// carries the octets once request rows take HEADERS.
    DataChunk {
        stream: u64,
        length: u64,
    },
    /// The byte reader found `fault` on `stream` (`malformed`).
    Malformed {
        stream: u64,
        fault: Fault,
    },
    /// The frame reader read a whole `frame` on `stream` (`frame`);
    /// `reject_duplicates` is the reader's choice to reject a SETTINGS
    /// frame that repeats an identifier (RFC 9114 section 7.2.4).
    Frame {
        stream: u64,
        frame: PeerFrame,
        reject_duplicates: bool,
    },
    /// The QPACK reader read a whole `instruction` on the peer's decoder
    /// stream `stream` (`decoder`).
    Decoder {
        stream: u64,
        instruction: DecoderInstruction,
    },
    /// The QPACK reader read a whole `instruction` on the peer's encoder
    /// stream `stream` (`encoder`).
    Encoder {
        stream: u64,
        instruction: EncoderInstruction,
    },
    /// The frame reader read the header of a HEADERS frame on `stream`, or
    /// of a PUSH_PROMISE for `push`, and the QPACK reader its encoded
    /// Required Insert Count (`sectionRequired`, RFC 9204 section 4.5.1.1).
    SectionRequired {
        stream: u64,
        push: Option<u64>,
        encoded: u64,
    },
    /// The QPACK reader read the rest of the section prefix on `stream`:
    /// the sign and Delta Base after the Required Insert Count
    /// (`sectionPrefix`, RFC 9204 section 4.5.1.2).
    SectionPrefix {
        stream: u64,
        push: Option<u64>,
        prefix: Prefix,
    },
    /// The QPACK reader found that the section begun on `stream` needs at
    /// least `minimum` octets of the field section size limit, more than
    /// this endpoint advertised (`sectionTooLarge`, RFC 9114 section
    /// 4.2.2). A reader whose sum passes 64 bits delivers `u64::MAX`.
    SectionTooLarge {
        stream: u64,
        minimum: u64,
    },
    Finish(u64),
    Reset {
        stream: u64,
        error: Error,
    },
    Stop {
        stream: u64,
        error: Error,
    },
    /// The application stops reading a request it still receives
    /// (`stopReading`, server only).
    StopReading(u64),
    /// The application cancels a request (`cancelRequest`). Only a server
    /// keeps request rows, and none is processed yet, so the code is
    /// H3_REQUEST_REJECTED (RFC 9114 section 4.1.1).
    CancelRequest {
        stream: u64,
        error: Error,
    },
    /// The application sends GOAWAY with this bound (`sendGoaway`, RFC
    /// 9114 section 5.2).
    SendGoaway(u64),
    /// The application closes the connection once a GOAWAY has gone out and
    /// every request has ended (`gracefulClose`, RFC 9114 sections 5.2 and
    /// 8).
    GracefulClose,
    /// The application sends one owed decoder instruction on the local
    /// decoder stream (`feedback`, RFC 9204 section 4.4).
    Feedback(DecoderInstruction),
    /// The application sends an encoder instruction on the local encoder
    /// stream (`encode`, RFC 9204 sections 3.2.3 and 4.3).
    Encode(EncoderInstruction),
    /// A client allows the server push IDs up to this one (MAX_PUSH_ID,
    /// `increasePush`, RFC 9114 sections 4.6 and 7.2.7).
    IncreasePush(u64),
    Tick(u64),
    TransportActivity,
    EarlyOutcome {
        epoch: u64,
        accepted: bool,
    },
    EarlyRestarted {
        old: u64,
        new: u64,
    },
    Excessive,
    Keepalive,
    IdleClose,
    AbortConnection,
    TransportClosed(CloseCause),
    OriginInvalid,
    ServiceUnavailable,
    /// The provider took the first `lower` commands and the application
    /// the first `upper` notifications.
    Drain {
        lower: u64,
        upper: u64,
    },
}

/// A chance the driver offers the engine (`Opportunity` in the spec): room
/// in the provider's or the application's outlet, or a service turn. The
/// spec's `resume` and `expire` opportunities wait for retained sections
/// and pushes, which this engine does not hold yet.
#[derive(Clone, Copy, Debug)]
pub enum Opportunity {
    Lower(u64),
    Upper(u64),
    Service,
}

/// Why `handle` refused an event (`Output.Refusal`): an application call
/// with no transition is invalid, one without room is busy, and peer and
/// provider events wait.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Refusal {
    Invalid,
    Busy,
    Pending,
}

/// The output storage the engine may use (`Output.Capacity`): the charge
/// of queued application commands, of queued notifications, of retained
/// QPACK sections, and of commands the engine owes on its own account; and
/// how many application commands and notifications the queues hold at once.
/// The charges count octets; the queues are sized by the item counts.
#[derive(Clone, Copy, Debug)]
pub struct Capacity {
    pub lower: u64,
    pub upper: u64,
    pub outstanding: u64,
    pub mandatory: u64,
    pub lower_items: u64,
    pub upper_items: u64,
}

/// The configuration (`Config` in the spec), with the output capacity. The
/// local SETTINGS are the owner's: the engine names them in
/// `Lower::Settings` and needs only how many there are, whether they
/// advertise a dynamic table, and the field section size they advertise.
#[derive(Clone, Copy, Debug)]
pub struct Config {
    pub role: Role,
    /// SETTINGS_QPACK_MAX_TABLE_CAPACITY is not zero (`DecoderRequired`).
    pub decoder_required: bool,
    /// The number of local settings.
    pub settings_count: u64,
    /// The SETTINGS_MAX_FIELD_SECTION_SIZE the local settings advertise.
    pub field_max: u64,
    pub capacity: Capacity,
    pub max_bidirectional: u64,
    pub bidirectional_credit: u64,
    pub max_unidirectional: u64,
    pub unidirectional_credit: u64,
    pub push_wait: u64,
    pub idle_timeout: u64,
    pub maximum_remembered_pushes: u64,
    pub maximum_unknown_bytes: u64,
    pub maximum_local_streams: u64,
    /// The owner's idempotence policy holds for a request with no fields
    /// (`c.http.idempotent []`): a cancelled request row with no fields
    /// may be retried (RFC 9114 section 4.1.1).
    pub idempotent_empty: bool,
    /// The SETTINGS_QPACK_MAX_TABLE_CAPACITY the local settings advertise
    /// (RFC 9204 section 5).
    pub table_capacity_bytes: u64,
    /// The SETTINGS_QPACK_BLOCKED_STREAMS the local settings advertise
    /// (RFC 9204 section 5).
    pub blocked_streams_max: u64,
}

/// What the connection's setup decided about early data.
#[derive(Clone, Copy, Debug)]
pub struct Setup {
    pub early_attempted: bool,
    pub early_accepted: bool,
    /// The SETTINGS remembered from an earlier connection, or the defaults
    /// when none were (`Negotiated.remembered`, RFC 9114 section 7.2.4.2).
    pub remembered: PeerSettings,
}

/// The charge of both queues after a transition (`Output.reserve` checks
/// it against the capacity): the application and the mandatory share of
/// the provider commands, and the notifications, with the number of
/// application commands and of notifications.
#[derive(Clone, Copy, Debug)]
struct Charge {
    application: u64,
    application_items: u64,
    mandatory: u64,
    upper: u64,
    upper_items: u64,
}

/// What a rejected request sends (`cancelStream` with H3_REQUEST_REJECTED):
/// RESET_STREAM for an open sending half, STOP_SENDING for an open
/// receiving half, a Stream Cancellation owed, and the notice.
#[derive(Clone, Copy, Debug)]
struct Rejection {
    reset: bool,
    stop: bool,
    abandon: bool,
    notify: bool,
}

/// A transition `prepare` decided and `commit` makes. It carries what the
/// commit needs, such as the position of the row the event names, so
/// nothing is looked up twice.
#[derive(Clone, Copy, Debug)]
enum Transition {
    /// The state does not change.
    Nothing,
    /// The peer's encoder set the decoder's dynamic table capacity.
    Capacity(u64),
    /// This encoder sets the peer decoder's dynamic table capacity on the
    /// local encoder stream.
    EncoderCapacity {
        stream: u64,
        capacity: u64,
    },
    /// Ask for a critical stream ahead of queued output (`requestCritical`).
    RequestCritical(Critical),
    /// A send opportunity: ask for the next critical stream, then send the
    /// owed decoder feedback (`flushFeedback (requestStartup s)`).
    RequestStartup(Critical),
    /// A send opportunity with no critical stream to ask for: send the owed
    /// decoder feedback, if the decoder stream is open (`flushFeedback`).
    Flush,
    Allocate(OpenRequest),
    Abandon {
        direction: Direction,
        stream: u64,
    },
    /// Forget the row at this position (`retireStream`).
    Retire(usize),
    /// A critical stream opened (`startup`).
    Startup {
        critical: Critical,
        stream: u64,
    },
    Allocated {
        request: OpenRequest,
        stream: u64,
    },
    StartupFailed(OpenFailure),
    AllocationFailed {
        request: OpenRequest,
        reason: OpenFailure,
    },
    /// A new peer row: a request stream, or a unidirectional stream whose
    /// type has not arrived.
    PeerRow {
        stream: u64,
        bidi: bool,
    },
    /// A new peer request stream at or above a GOAWAY already sent: its
    /// row is added and rejected at once (`peerOpen`, RFC 9114 section 5.2).
    PeerRejected(u64),
    /// GOAWAY with `bound` on the local control stream `stream`; a server
    /// also rejects every request row at or above the bound (`sendGoaway`).
    Goaway {
        stream: u64,
        bound: u64,
    },
    ConnectionError(Error),
    /// The row at this position gets its stream type.
    Typed {
        at: usize,
        stream: u64,
        kind: Kind,
        stop: bool,
    },
    CountUnknown(u64),
    /// The row at this position stops receiving.
    StopReceiving(usize),
    /// A peer STOP_SENDING on a request row: the row becomes `row`, and when
    /// its sending half was open a RESET_STREAM with `code` is queued.
    RequestStop {
        at: usize,
        stream: u64,
        row: Row,
        reset: bool,
        code: Error,
    },
    /// FIN on a request row before its HEADERS (`cancelStream`): the row
    /// becomes `row`; a RESET_STREAM goes out when `reset`, a notice when
    /// `notify`, and a Stream Cancellation is owed when `abandon`.
    Cancel {
        at: usize,
        stream: u64,
        row: Row,
        reset: bool,
        notify: bool,
        abandon: bool,
    },
    /// RESET_STREAM on a server's request row: the row becomes `row`, the
    /// application is told, and a Stream Cancellation is owed when
    /// `abandon`.
    Abort {
        at: usize,
        stream: u64,
        row: Row,
        abandon: bool,
    },
    /// A server rejects the request at `at` (`cancelRequest`): the row
    /// becomes `row`, and `plan` says what goes out.
    Reject {
        at: usize,
        stream: u64,
        row: Row,
        plan: Rejection,
    },
    /// The peer's first SETTINGS, on its control stream at `at`: the row
    /// becomes `row` (`settingsSeen`) and the peer's settings `values`.
    Settings {
        at: usize,
        row: Row,
        values: PeerSettings,
    },
    /// The peer's GOAWAY with this bound. No row this engine keeps is one
    /// GOAWAY cancels: a client keeps no request rows, and a server
    /// remembers no push (`goawayStream`, `rejectPush`).
    PeerGoaway(u64),
    /// The peer's MAX_PUSH_ID.
    PeerMaxPush(u64),
    /// A server stops reading the request at `at` (`stopReading`): the row
    /// becomes `row`, and a Stream Cancellation is owed when `abandon`.
    StopReading {
        at: usize,
        stream: u64,
        row: Row,
        abandon: bool,
    },
    Tick(u64),
    Activity,
    EarlyAccepted,
    /// Every epoch is spent: the connection shuts down.
    EarlyExhausted,
    EarlyRejected,
    Restarted(u64),
    Keepalive,
    IdleClose,
    TransportClosed(CloseCause),
    OriginInvalid,
    Fallback,
    Drain {
        lower: usize,
        upper: usize,
    },
    /// The owed Stream Cancellation for `stream` at position `at` of the
    /// owed feedback leaves it and is queued on the decoder stream
    /// `decoder` (`feedbackOne`).
    Feedback {
        at: usize,
        decoder: u64,
        stream: u64,
    },
    /// MAX_PUSH_ID with `push` on the local control stream `stream`
    /// (`increasePush`).
    IncreasePush {
        stream: u64,
        push: u64,
    },
    /// The peer's CANCEL_PUSH for a push ID a client allowed: the push at
    /// position `at`, or a new push when there is none, is cancelled.
    PushCancelled {
        at: Option<usize>,
        push: u64,
    },
    /// The row at `at` begins a field section: it becomes `row`, which
    /// holds the section's Required Insert Count (`receiveSectionRequired`).
    SectionRequired {
        at: usize,
        row: Row,
    },
    /// FIN inside a field section: the row at `at` becomes `row`, which no
    /// longer receives, and the connection closes with H3_FRAME_ERROR
    /// (`receiveFinish`, RFC 9114 section 7.1).
    Truncated {
        at: usize,
        row: Row,
    },
    /// The row at `at` has read its section's whole prefix: it becomes
    /// `row`, which holds it (`receiveSectionPrefix`).
    SectionPrefix {
        at: usize,
        row: Row,
    },
    /// The request at `at` is refused as too large (`oversizedHeaders`):
    /// it becomes `row`, the 431 response, FIN and STOP_SENDING go out,
    /// and a Stream Cancellation is owed when `abandon`.
    TooLarge {
        at: usize,
        stream: u64,
        row: Row,
        abandon: bool,
    },
}

/// Whether a transition may owe the decoder a Stream Cancellation.
fn may_owe(transition: &Transition) -> bool {
    match transition {
        Transition::PeerRejected(_) => true,
        Transition::Goaway { .. } => true,
        Transition::Cancel { .. } => true,
        Transition::Abort { .. } => true,
        Transition::Reject { .. } => true,
        Transition::StopReading { .. } => true,
        Transition::TooLarge { .. } => true,
        _ => false,
    }
}

/// Whether a stream direction is unidirectional.
fn is_uni(direction: &Direction) -> bool {
    match direction {
        Direction::Uni => true,
        Direction::Bidi => false,
    }
}

/// What a direction adds to the low two bits of a stream identity.
fn uni_offset(direction: &Direction) -> u64 {
    match direction {
        Direction::Uni => 2,
        Direction::Bidi => 0,
    }
}

/// Whether this end is the client.
fn client(role: &Role) -> bool {
    match role {
        Role::Client => true,
        Role::Server => false,
    }
}

/// Whether two open requests are the same request.
fn same_request(a: &OpenRequest, b: &OpenRequest) -> bool {
    let direction = match (a.direction, b.direction) {
        (Direction::Bidi, Direction::Bidi) => true,
        (Direction::Uni, Direction::Uni) => true,
        (Direction::Bidi, Direction::Uni) => false,
        (Direction::Uni, Direction::Bidi) => false,
    };
    (a.epoch == b.epoch) & (a.ticket == b.ticket) & direction
}

/// Whether a pending request slot holds exactly `request`.
fn holds_request(slot: &Option<OpenRequest>, request: &OpenRequest) -> bool {
    match slot {
        Some(held) => same_request(held, request),
        None => false,
    }
}

/// Whether a stream slot holds exactly `stream`.
fn holds_stream(slot: &Option<u64>, stream: u64) -> bool {
    match slot {
        Some(held) => *held == stream,
        None => false,
    }
}

fn holds_some(slot: &Option<u64>) -> bool {
    match slot {
        Some(_) => true,
        None => false,
    }
}

fn holds_any_request(slot: &Option<OpenRequest>) -> bool {
    match slot {
        Some(_) => true,
        None => false,
    }
}

/// A command the provider may take before the control stream exists
/// (`StartupOutput`): stream requests, epoch barriers, closure, and the
/// QUIC stream frames RESET_STREAM and STOP_SENDING, which carry no HTTP/3
/// frame (RFC 9000 sections 19.4 and 19.5). Held back, those two would
/// fill the mandatory budget the control stream's SETTINGS needs.
fn startup_output(out: &Lower) -> bool {
    match out {
        Lower::RequestOpen(_) => true,
        Lower::DiscardEarly { .. } => true,
        Lower::Shutdown(_) => true,
        Lower::Close(_) => true,
        Lower::Reset { .. } => true,
        Lower::Stop { .. } => true,
        _ => false,
    }
}

/// Whether a queued command is the stream request `request`.
fn names_request(out: Option<Lower>, request: &OpenRequest) -> bool {
    match out {
        Some(Lower::RequestOpen(held)) => same_request(&held, request),
        _ => false,
    }
}

/// Whether a queued command is the barrier `DiscardEarly { old, new }`.
fn names_discard(out: Option<Lower>, old: u64, new: u64) -> bool {
    match out {
        Some(Lower::DiscardEarly { old: o, new: n }) => (o == old) & (n == new),
        _ => false,
    }
}

/// Whether a queued command is `target`, a stream request or an epoch
/// barrier.
fn names(out: Option<Lower>, target: &Lower) -> bool {
    match target {
        Lower::RequestOpen(request) => names_request(out, request),
        Lower::DiscardEarly { old, new } => names_discard(out, *old, *new),
        _ => false,
    }
}

/// A copy of the command `k` places from the front of the queue.
fn queued<const N: usize>(lower: &Deque<Lower, N>, k: usize) -> Option<Lower> {
    match lower.get(k) {
        Some(out) => Some(*out),
        None => None,
    }
}

/// Whether no queued command is `target`.
fn unqueued<const N: usize>(lower: &Deque<Lower, N>, target: &Lower) -> bool {
    let mut k = 0;
    let count = lower.len();
    while k < count {
        if names(queued(lower, k), target) {
            return false;
        }
        k += 1;
    }
    true
}

/// The number of leading commands the provider may take before the
/// control stream exists (`startupPrefix`).
fn startup_prefix<const N: usize>(lower: &Deque<Lower, N>) -> usize {
    let mut k = 0;
    let count = lower.len();
    while k < count {
        match queued(lower, k) {
            Some(out) => {
                if !startup_output(&out) {
                    return k;
                }
            }
            None => return k,
        }
        k += 1;
    }
    count
}

/// Whether a command is one the engine owes on its own account
/// (`Output.Mandatory`).
fn mandatory(out: &Lower) -> bool {
    match out {
        Lower::RequestOpen(request) => request.ticket < 3,
        Lower::Status { .. } => false,
        Lower::Finish(_) => false,
        Lower::Encoder { .. } => false,
        _ => true,
    }
}

/// The charge of the 431 response (`Output.lower`): the command, the
/// frame, the section, and its one literal line of `:status` (7 octets)
/// and `431` (3 octets).
const STATUS_CHARGE: u64 = 14;

/// The least size a field line counts toward the field section limit: its
/// name and value, plus 32 (RFC 9114 section 4.2.2).
const LINE_MINIMUM: u64 = 32;

/// One for a set flag, else zero.
fn one_if(flag: bool) -> u64 {
    if flag { 1 } else { 0 }
}

/// The storage charge of a command (`Output.lower`): one descriptor, and
/// for a frame the frame, with each local setting for SETTINGS.
fn lower_charge(out: &Lower, settings: u64) -> u64 {
    match out {
        Lower::Settings { .. } => 2 + settings,
        Lower::Goaway { .. } => 2,
        Lower::MaxPushId { .. } => 2,
        Lower::Status { .. } => STATUS_CHARGE,
        _ => 1,
    }
}

/// The encoder or decoder stream (RFC 9204 section 4.2).
fn is_qpack(kind: &Critical) -> bool {
    match kind {
        Critical::Control => false,
        Critical::Encoder => true,
        Critical::Decoder => true,
    }
}

/// A row of a stream of unknown type.
fn is_ignored(kind: &Kind) -> bool {
    match kind {
        Kind::Ignored => true,
        _ => false,
    }
}

/// A row of a request stream.
fn is_request(kind: &Kind) -> bool {
    match kind {
        Kind::Request => true,
        _ => false,
    }
}

/// A peer stream whose type has not arrived.
fn is_prefix(kind: &Kind) -> bool {
    match kind {
        Kind::Prefix => true,
        _ => false,
    }
}

/// A row kind of the three critical streams.
fn critical_kind(kind: Kind) -> bool {
    match kind {
        Kind::Control => true,
        Kind::Encoder => true,
        Kind::Decoder => true,
        _ => false,
    }
}

/// A row kind that ends quietly at FIN or reset: a peer stream before or
/// after an unused type.
/// A fault the reader of a `kind` stream can report (`CodecFault`): a
/// frame error on the control stream or a request, an encoder or decoder
/// stream error on that stream, or a decompression failure on a request
/// (RFC 9114 section 7.1, RFC 9204 section 6).
fn codec_fault(kind: Kind, fault: Fault) -> bool {
    let connection = match fault.scope {
        Scope::Connection => true,
        Scope::Stream => false,
    };
    match fault.error {
        Error::Frame => connection & (is_request(&kind) | is_control(&kind)),
        Error::EncoderStream => connection & is_encoder(&kind),
        Error::DecoderStream => connection & is_decoder(&kind),
        Error::Decompression => is_request(&kind),
        _ => false,
    }
}

fn is_control(kind: &Kind) -> bool {
    match kind {
        Kind::Control => true,
        _ => false,
    }
}

fn is_encoder(kind: &Kind) -> bool {
    match kind {
        Kind::Encoder => true,
        _ => false,
    }
}

fn is_decoder(kind: &Kind) -> bool {
    match kind {
        Kind::Decoder => true,
        _ => false,
    }
}

fn quiet_kind(kind: Kind) -> bool {
    match kind {
        Kind::Prefix => true,
        Kind::PushPrefix => true,
        Kind::Ignored => true,
        _ => false,
    }
}

/// H3_REQUEST_REJECTED.
fn is_rejected(error: &Error) -> bool {
    match error {
        Error::RequestRejected => true,
        _ => false,
    }
}

/// What a server makes of the code on a peer STOP_SENDING for a request
/// stream whose request fields have not arrived (`peerCode`, RFC 9114
/// sections 4.1.1 and 8). QPACK_DECOMPRESSION_FAILED keeps its meaning; so
/// does a code the RFC uses on a request stream received by a server; any
/// other code, unknown or out of context, means H3_NO_ERROR. A server takes
/// H3_REQUEST_REJECTED only after it asked to close the stream with it.
fn peer_code(code: u64, asked_rejected: bool) -> Error {
    if code == 0x200 {
        return Error::Decompression;
    }
    if code == 0x101 {
        return Error::General;
    }
    if code == 0x102 {
        return Error::Internal;
    }
    if code == 0x107 {
        return Error::ExcessiveLoad;
    }
    if code == 0x10c {
        return Error::RequestCancelled;
    }
    if code == 0x10e {
        return Error::Message;
    }
    if (code == 0x10b) & asked_rejected {
        return Error::RequestRejected;
    }
    Error::NoError
}

/// The critical stream a request ticket names.
fn critical_of_ticket(ticket: u64) -> Option<Critical> {
    if ticket == 0 {
        Some(Critical::Control)
    } else if ticket == 1 {
        Some(Critical::Encoder)
    } else if ticket == 2 {
        Some(Critical::Decoder)
    } else {
        None
    }
}

/// A valid provider close cause (`CloseCause.Valid`).
fn cause_valid(cause: &CloseCause) -> bool {
    match cause {
        CloseCause::Application(code) => *code < CODE_BOUND,
        CloseCause::Transport(code) => *code < CODE_BOUND,
        _ => true,
    }
}

/// A client told by its peer to fall back to an earlier HTTP version
/// (H3_VERSION_FALLBACK, RFC 9114 section 8.1).
fn asks_fallback(role: Role, cause: &CloseCause) -> bool {
    match role {
        Role::Client => match cause {
            CloseCause::Application(code) => is_fallback_code(*code),
            _ => false,
        },
        Role::Server => false,
    }
}

fn is_fallback_code(code: u64) -> bool {
    code == VERSION_FALLBACK
}

/// Whether a stream identity names a direction we receive on
/// (`ProviderReceiveDirection`).
fn receive_direction(role: Role, stream: u64) -> bool {
    let low = stream % 4;
    let peer_uni = match role {
        Role::Client => 3,
        Role::Server => 2,
    };
    (low < 2) | (low == peer_uni)
}

/// Whether a stream identity names a direction we send on
/// (`ProviderSendDirection`).
fn send_direction(role: Role, stream: u64) -> bool {
    let low = stream % 4;
    let local_uni = match role {
        Role::Client => 2,
        Role::Server => 3,
    };
    (low < 2) | (low == local_uni)
}

/// Events only the trusted application submits (`Output.world`): refused
/// as busy when they have a transition but no room, invalid otherwise.
fn world(event: &Event) -> bool {
    match event {
        Event::OpenQpack(_) => true,
        Event::Allocate(_) => true,
        Event::AbandonAllocation { .. } => true,
        Event::AbortConnection => true,
        Event::StopReading(_) => true,
        Event::CancelRequest { .. } => true,
        Event::SendGoaway(_) => true,
        Event::GracefulClose => true,
        Event::Feedback(_) => true,
        Event::Encode(_) => true,
        Event::IncreasePush(_) => true,
        _ => false,
    }
}

/// Events a peer stream delivers: they wait while a client's early data
/// is unresolved (`InputReady`).
fn peer_input(event: &Event) -> bool {
    match event {
        Event::PeerOpen(_) => true,
        Event::Prefix { .. } => true,
        Event::Malformed { .. } => true,
        Event::DataChunk { .. } => true,
        Event::Frame { .. } => true,
        Event::Decoder { .. } => true,
        Event::Encoder { .. } => true,
        Event::SectionRequired { .. } => true,
        Event::SectionPrefix { .. } => true,
        Event::SectionTooLarge { .. } => true,
        Event::Finish(_) => true,
        Event::Reset { .. } => true,
        Event::Stop { .. } => true,
        _ => false,
    }
}

/// The frame types RFC 9114 section 7.2 defines.
fn defined_frame(kind: u64) -> bool {
    (kind == 0x0)
        | (kind == 0x1)
        | (kind == 0x3)
        | (kind == 0x4)
        | (kind == 0x5)
        | (kind == 0x7)
        | (kind == 0xd)
}

/// The frame types HTTP/2 used, reserved in HTTP/3 (RFC 9114 section
/// 7.2.8).
fn reserved_frame(kind: u64) -> bool {
    (kind == 0x2) | (kind == 0x6) | (kind == 0x8) | (kind == 0x9)
}

/// A frame type with no meaning (`UnknownFrame`): neither defined nor
/// reserved.
fn unknown_type(kind: u64) -> bool {
    !defined_frame(kind) & !reserved_frame(kind)
}

/// Whether every kept SETTINGS value is a variable-length integer, as the
/// value of a decoded setting is (RFC 9114 section 7.2.4, RFC 9000 section
/// 16).
fn settings_fit(values: &PeerSettings) -> bool {
    let fields = match values.fields {
        Some(limit) => limit <= VARINT_MAX,
        None => true,
    };
    fields & (values.table <= VARINT_MAX) & (values.blocked <= VARINT_MAX)
}

/// Whether some peer frame decodes to `frame` (`decodePeerFrame`): its
/// integers are variable-length integers, and a frame with an unread
/// payload is of a type with no defined payload.
fn frame_fits(frame: &PeerFrame) -> bool {
    match frame {
        PeerFrame::Settings(settings) => settings_fit(&settings.values),
        PeerFrame::Goaway(bound) => *bound <= VARINT_MAX,
        PeerFrame::MaxPushId(push) => *push <= VARINT_MAX,
        PeerFrame::CancelPush(push) => *push <= VARINT_MAX,
        PeerFrame::Unknown { kind, length } => {
            let kind = *kind;
            (kind <= VARINT_MAX)
                & (*length <= VARINT_MAX)
                & (reserved_frame(kind) | !defined_frame(kind))
        }
    }
}

/// `EarlyCompatible` (RFC 9114 section 7.2.4.2, RFC 9204 section 3.2.3):
/// with early data accepted, the new SETTINGS may not lower a remembered
/// limit or change a remembered table capacity.
fn early_compatible(old: PeerSettings, fresh: PeerSettings) -> bool {
    let fields = match old.fields {
        None => match fresh.fields {
            None => true,
            Some(_) => false,
        },
        Some(n) => match fresh.fields {
            None => false,
            Some(m) => n <= m,
        },
    };
    fields & (old.blocked <= fresh.blocked) & ((old.table == 0) | (fresh.table == old.table))
}

/// Events taken while a rejected attempt waits to restart (`InputReady`).
fn restart_input(event: &Event) -> bool {
    match event {
        Event::EarlyRestarted { .. } => true,
        Event::TransportClosed(_) => true,
        Event::Drain { .. } => true,
        Event::AbortConnection => true,
        _ => false,
    }
}

/// `Retirable`: both halves ended, no section begun, not a critical stream,
/// and on a client a cancelled stream, one of unknown type, or one that
/// ended before its header (RFC 9114 section 6.2). This engine
/// keeps no complete received message, so `receiving.complete` is false on
/// every row.
fn row_retirable(row: Row, server: bool) -> bool {
    !row.receiving_open
        & !row.sending_open
        & !has_pending(&row.pending)
        & !critical_kind(row.kind)
        & (server | row.cancellation_notified | quiet_kind(row.kind))
}

/// The first row, in the spec's order, that may be forgotten
/// (`retireCandidate`). A free function over the rows alone, so its loop
/// carries only the rows.
fn first_retirable<const ROWS: usize>(table: &Rows<Row, ROWS>, server: bool) -> Option<usize> {
    let mut at = 0;
    let count = table.len();
    while at < count {
        if row_retirable(table.get(at), server) {
            return Some(at);
        }
        at += 1;
    }
    None
}

/// Some request row still receiving, or, unless `receiving_only`, still
/// sending. No row this engine keeps has completed receiving a message, so
/// a request row still receiving awaits its message.
fn open_request<const ROWS: usize>(table: &Rows<Row, ROWS>, receiving_only: bool) -> bool {
    let mut at = 0;
    let count = table.len();
    while at < count {
        let row = table.get(at);
        let open = row.receiving_open | (!receiving_only & row.sending_open);
        if is_request(&row.kind) & open {
            return true;
        }
        at += 1;
    }
    false
}

/// The plan of a server's rejection of the request row `found`
/// (`cancelStream` with H3_REQUEST_REJECTED): RESET_STREAM and STOP_SENDING
/// for the open halves, a Stream Cancellation owed when the dynamic table
/// is in use and none is owed yet, and the notice unless one was given.
fn rejection_plan(found: Row, decoder_required: bool) -> Rejection {
    Rejection {
        reset: found.sending_open,
        stop: found.receiving_open,
        abandon: decoder_required & !found.decoding_abandoned,
        notify: !found.cancellation_notified,
    }
}

/// The row after a server's rejection of the request row `found`, and the
/// plan (`rejection_plan`).
fn rejection(found: Row, decoder_required: bool) -> (Row, Rejection) {
    let plan = rejection_plan(found, decoder_required);
    let row = Row {
        receiving_open: false,
        sending_open: false,
        peer_asked_rejected: true,
        cancellation_notified: true,
        decoding_abandoned: found.decoding_abandoned | plan.abandon,
        pending: Pending::Empty,
        ..found
    };
    (row, plan)
}

/// What a server's GOAWAY with `bound` adds to the charge by its
/// rejections (`sendGoaway`): for every request row at or above `bound`,
/// its RESET_STREAM, STOP_SENDING and owed Stream Cancellation to the
/// mandatory charge, and its notice to the notifications. A free function
/// over the rows alone, so its loop carries only the rows and two sums.
fn rejection_cost<const ROWS: usize>(
    table: &Rows<Row, ROWS>,
    bound: u64,
    decoder_required: bool,
) -> (u64, u64) {
    let mut mandatory = 0;
    let mut upper = 0;
    let mut at = 0;
    let count = table.len();
    while at < count {
        let found = table.get(at);
        if is_request(&found.kind) & (bound <= table.id(at)) {
            let plan = rejection_plan(found, decoder_required);
            mandatory += plan_mandatory(&plan);
            upper += one_if(plan.notify);
        }
        at += 1;
    }
    (mandatory, upper)
}

/// The rows whose begun section needs more inserts than `inserted`
/// (`Blocked`, RFC 9204 section 2.1.2). A free function over the rows
/// alone, so its loop carries only them and a count.
fn blocked_rows<const ROWS: usize>(table: &Rows<Row, ROWS>, inserted: u64) -> u64 {
    let mut blocked = 0;
    let mut at = 0;
    let count = table.len();
    while at < count {
        let found = table.get(at);
        if blocked_by(&found.pending, inserted) {
            blocked += 1;
        }
        at += 1;
    }
    blocked
}

/// A PUSH_PROMISE's push ID that is no variable-length integer.
fn push_too_large(push: Option<u64>) -> bool {
    match push {
        Some(push) => push > VARINT_MAX,
        None => false,
    }
}

/// Whether two sections name the same push, or are both HEADERS.
fn same_push(kept: Option<u64>, push: Option<u64>) -> bool {
    match kept {
        Some(kept) => match push {
            Some(push) => kept == push,
            None => false,
        },
        None => match push {
            Some(_) => false,
            None => true,
        },
    }
}

/// `PrefixReady` of a kept count: the prefix continues the same section
/// (its push and encoded count), and the decoder has had every insert it
/// needs (RFC 9204 section 2.2.1).
fn prefix_ready(count: RequiredSection, push: Option<u64>, encoded: u64, inserted: u64) -> bool {
    same_push(count.push, push) && count.encoded == encoded && count.required <= inserted
}

/// A Base below zero: the sign set and a Delta Base at or above the
/// Required Insert Count (`prefixBase` is none, RFC 9204 section 4.5.1.2).
fn base_negative(required: u64, prefix: Prefix) -> bool {
    prefix.sign && required <= prefix.delta_base
}

/// Whether a client allowed `push` with the MAX_PUSH_ID it sent.
fn push_allowed(sent: Option<u64>, push: u64) -> bool {
    match sent {
        Some(maximum) => push <= maximum,
        None => false,
    }
}

/// The mandatory charge a rejection plan adds: its RESET_STREAM, its
/// STOP_SENDING and its owed Stream Cancellation.
fn plan_mandatory(plan: &Rejection) -> u64 {
    one_if(plan.reset) + one_if(plan.stop) + one_if(plan.abandon)
}

/// Queues a Stream Cancellation on `decoder` for every owed stream, oldest
/// first, and forgets them. A free function over the two queues, so its
/// loop carries only them.
fn move_feedback<const F: usize, const L: usize>(
    feedback: &mut Deque<u64, F>,
    lower: &mut Deque<Lower, L>,
    decoder: u64,
) {
    let count = feedback.len();
    let mut k = 0;
    while k < count {
        match feedback.pop_front() {
            Some(stream) => {
                let _ = lower.push_back(Lower::StreamCancel { decoder, stream });
            }
            None => {}
        }
        k += 1;
    }
}

/// The position of the first owed Stream Cancellation for `stream`, or the
/// number owed when there is none.
fn owed_position<const F: usize>(feedback: &Deque<u64, F>, stream: u64) -> usize {
    let count = feedback.len();
    let mut k = 0;
    while k < count {
        match feedback.get(k) {
            Some(owed) => {
                if *owed == stream {
                    return k;
                }
            }
            None => {}
        }
        k += 1;
    }
    count
}

/// Forgets the owed Stream Cancellation at position `at`, keeping the
/// others in order: one turn of the queue that requeues every other entry.
fn erase_owed<const F: usize>(feedback: &mut Deque<u64, F>, at: usize) {
    let count = feedback.len();
    let mut k = 0;
    while k < count {
        match feedback.pop_front() {
            Some(stream) => {
                if k != at {
                    let _ = feedback.push_back(stream);
                }
            }
            None => {}
        }
        k += 1;
    }
}

/// The smaller of a driver's room and a queue's offer.
fn least(room: u64, offer: usize) -> u64 {
    let offer = offer as u64;
    if room < offer { room } else { offer }
}

/// One HTTP/3 connection endpoint: `ROWS` stream rows, `LOWER` queued
/// provider commands and `UPPER` queued notifications.
pub struct Http3<const ROWS: usize, const LOWER: usize, const UPPER: usize> {
    // Read on every event.
    closed: bool,
    restart_pending: Option<u64>,
    early_pending: bool,
    now: u64,
    last_activity: u64,
    config: Config,
    /// The pushes the engine remembers, in the order it first saw them
    /// (`pushes`, `pushIds`). Declared before `rows`: the translation
    /// names the type `rows.Rows`, which a field named `rows` would hide.
    pushes: Rows<Push, ROWS>,
    rows: Rows<Row, ROWS>,
    lower: Deque<Lower, LOWER>,
    upper: Deque<Upper, UPPER>,
    /// The streams owed a QPACK Stream Cancellation, oldest first
    /// (`qpack.feedback`, RFC 9204 section 4.4.2).
    feedback: Deque<u64, LOWER>,
    /// The charge of the queued commands, application and mandatory (with
    /// one for each owed Stream Cancellation, `Output.deferred`), and of the
    /// queued notifications (`Output.Bounded`).
    charge: Charge,
    // Counts the spec computes from the rows.
    peer_bidi: u64,
    peer_uni: u64,
    unknown_bytes: u64,
    // Stream startup and allocation.
    epoch: u64,
    opening: Option<OpenRequest>,
    application_bidi: Option<OpenRequest>,
    application_uni: Option<OpenRequest>,
    available_bidi: Option<u64>,
    available_uni: Option<u64>,
    next_ticket: u64,
    /// Every ticket below 2^64 is spent: the spec's counter is 2^64.
    tickets_spent: bool,
    local_control: Option<u64>,
    local_encoder: Option<u64>,
    local_decoder: Option<u64>,
    peer_control: Option<u64>,
    peer_encoder: Option<u64>,
    peer_decoder: Option<u64>,
    origin_usable: bool,
    /// The setup's early-data facts (`Negotiated`).
    early_attempted: bool,
    early_accepted: bool,
    /// The remembered SETTINGS (`Negotiated.remembered`, or the defaults).
    remembered: PeerSettings,
    // The peer's control stream.
    peer_settings: PeerSettings,
    settings_received: bool,
    peer_goaway: Option<u64>,
    peer_maximum_push: Option<u64>,
    /// The bound of the last GOAWAY sent (`sentGoaway`).
    sent_goaway: Option<u64>,
    // Push (RFC 9114 sections 4.6 and 7.2.7).
    /// The last MAX_PUSH_ID sent (`sentMaximumPush`). A client remembers
    /// every push ID it allowed and has not discarded, so a client that
    /// discards none allows the IDs up to this one.
    sent_maximum_push: Option<u64>,
    /// The inserts the decoder's table has had (`qpack.decoding.insertCount`,
    /// RFC 9204 section 3.2.4). The engine reads no encoder instruction
    /// yet, so it stays zero.
    insert_count: u64,
    /// The capacity the peer's encoder set for the decoder's dynamic table
    /// (`qpack.decoding.capacity`, RFC 9204 section 3.2.3). Zero until a
    /// Set Dynamic Table Capacity arrives.
    decoder_capacity: u64,
    /// The capacity this encoder set for the peer decoder's dynamic table
    /// (`qpack.encoding.capacity`, RFC 9204 section 3.2.3). Zero until the
    /// application sends a Set Dynamic Table Capacity.
    encoder_capacity: u64,
}

impl<const ROWS: usize, const LOWER: usize, const UPPER: usize> Http3<ROWS, LOWER, UPPER> {
    /// A connection in the spec's initial state, or `None` when the
    /// configuration breaks `ConfigValid` or the types cannot hold it.
    pub fn new(config: Config, setup: Setup) -> Option<Self> {
        if !Self::config_ok(&config) {
            return None;
        }
        if !Self::fits(&config) {
            return None;
        }
        let early_pending = client(&config.role) & setup.early_attempted & !setup.early_accepted;
        // A client that attempted early data starts from the remembered
        // SETTINGS (RFC 9114 section 7.2.4.2).
        let peer_settings = if client(&config.role) & setup.early_attempted {
            setup.remembered
        } else {
            PeerSettings {
                fields: None,
                table: 0,
                blocked: 0,
            }
        };
        Some(Self {
            closed: false,
            restart_pending: None,
            early_pending,
            now: 0,
            last_activity: 0,
            config,
            rows: Rows::new(Row {
                kind: Kind::Ignored,
                local: false,
                receiving_open: false,
                sending_open: false,
                settings_seen: false,
                peer_asked_rejected: false,
                receiving_abandoned: false,
                cancellation_notified: false,
                decoding_abandoned: false,
                pending: Pending::Empty,
                sending: Sending::Initial,
            }),
            lower: Deque::new(),
            upper: Deque::new(),
            feedback: Deque::new(),
            charge: Charge {
                application: 0,
                application_items: 0,
                mandatory: 0,
                upper: 0,
                upper_items: 0,
            },
            peer_bidi: 0,
            peer_uni: 0,
            unknown_bytes: 0,
            epoch: 0,
            opening: None,
            application_bidi: None,
            application_uni: None,
            available_bidi: None,
            available_uni: None,
            next_ticket: 3,
            tickets_spent: false,
            local_control: None,
            local_encoder: None,
            local_decoder: None,
            peer_control: None,
            peer_encoder: None,
            peer_decoder: None,
            origin_usable: true,
            early_attempted: setup.early_attempted,
            early_accepted: setup.early_accepted,
            remembered: setup.remembered,
            peer_settings,
            settings_received: false,
            peer_goaway: None,
            peer_maximum_push: None,
            sent_goaway: None,
            sent_maximum_push: None,
            insert_count: 0,
            decoder_capacity: 0,
            encoder_capacity: 0,
            pushes: Rows::new(Push {
                cancelled: false,
                first_seen: 0,
            }),
        })
    }

    /// A server keeps room for at least 100 peer requests (`ConfigValid`).
    fn server_ok(config: &Config) -> bool {
        if client(&config.role) {
            return true;
        }
        (config.max_bidirectional >= 100) & (config.bidirectional_credit > 0)
    }

    /// The scalar parts of `ConfigValid`.
    fn config_ok(config: &Config) -> bool {
        let server = Self::server_ok(config);
        (config.max_unidirectional >= 3)
            & (config.unidirectional_credit >= 1024)
            & server
            & (config.push_wait > 0)
            & (config.idle_timeout > 0)
            & (config.maximum_remembered_pushes > 0)
            & (config.maximum_unknown_bytes > 0)
    }

    /// The types hold every row and queued item the configuration admits,
    /// and the capacity meets the spec's floor (`Output.Floor`): the
    /// startup duties with one decoder instruction, and one advertised
    /// field delivery with a tunnel notice, in charge and in items, and one
    /// request open in application charge and application items. The
    /// command queue holds the application items and the mandatory
    /// commands, each of which charges at least one; the notification
    /// queue holds the notification items. The push table holds every push
    /// a client may remember. The counts stay below 2^62 so no charge sum
    /// overflows.
    fn fits(config: &Config) -> bool {
        let capacity = config.capacity;
        let small = (capacity.lower <= VARINT_MAX)
            & (capacity.mandatory <= VARINT_MAX)
            & (capacity.upper <= VARINT_MAX)
            & (capacity.lower_items <= VARINT_MAX)
            & (capacity.upper_items <= VARINT_MAX)
            & (config.settings_count <= VARINT_MAX)
            & (config.field_max <= VARINT_MAX)
            & (config.max_bidirectional <= VARINT_MAX)
            & (config.max_unidirectional <= VARINT_MAX)
            & (config.maximum_local_streams <= VARINT_MAX)
            & (config.table_capacity_bytes <= VARINT_MAX);
        if !small {
            return false;
        }
        let floor = (config.settings_count + 9 <= capacity.mandatory)
            & (config.field_max + 2 <= capacity.upper)
            & (2 <= capacity.upper_items)
            & (1 <= capacity.lower)
            & (1 <= capacity.lower_items);
        let rows =
            config.max_bidirectional + config.max_unidirectional + config.maximum_local_streams + 3;
        let held = (capacity.lower_items + capacity.mandatory <= LOWER as u64)
            & (capacity.upper_items <= UPPER as u64)
            & (rows <= ROWS as u64)
            & (config.maximum_remembered_pushes <= ROWS as u64);
        floor & held
    }

    /// Takes one event (`Engine.submit`): the transition when the spec has
    /// one and the queues have room for its output, else the refusal, with
    /// nothing changed.
    pub fn handle(&mut self, event: Event) -> Result<(), Refusal> {
        match self.prepare(&event) {
            None => {
                if world(&event) {
                    Err(Refusal::Invalid)
                } else {
                    Err(Refusal::Pending)
                }
            }
            Some((transition, charge)) => {
                if self.reserve(&transition, &charge) {
                    self.commit(transition);
                    Ok(())
                } else if world(&event) {
                    Err(Refusal::Busy)
                } else {
                    Err(Refusal::Pending)
                }
            }
        }
    }

    /// Whether `handle` would take the event now (`Engine.ready`).
    pub fn ready(&self, event: &Event) -> bool {
        match self.prepare(event) {
            None => false,
            Some((transition, charge)) => self.reserve(&transition, &charge),
        }
    }

    /// The queues after a transition fit the capacity (`Output.reserve`).
    /// The mandatory charge counts the owed QPACK feedback; no section is
    /// retained, so that charge is zero. An owed Stream Cancellation keeps
    /// its charge until the decoder stream is open, so what may owe one
    /// leaves the room to open the critical streams.
    fn reserve(&self, transition: &Transition, charge: &Charge) -> bool {
        let capacity = self.config.capacity;
        let room = if may_owe(transition) {
            self.startup_room()
        } else {
            0
        };
        (charge.application <= capacity.lower)
            & (charge.mandatory + room <= capacity.mandatory)
            & (charge.upper <= capacity.upper)
            & (charge.application_items <= capacity.lower_items)
            & (charge.upper_items <= capacity.upper_items)
    }

    /// The charge of the next critical stream this engine has to open.
    fn startup_room(&self) -> u64 {
        if self.missing(Critical::Control) {
            return self.startup_cost(Critical::Control);
        }
        if self.config.decoder_required & self.missing(Critical::Decoder) {
            return self.startup_cost(Critical::Decoder);
        }
        0
    }

    /// The event the spec's scheduler takes for an offered opportunity,
    /// when the engine is ready for it (`Engine.dispatch`).
    pub fn drive(&self, opportunity: Opportunity) -> Option<Event> {
        let chosen = self.schedule(opportunity);
        match chosen {
            Some(event) => {
                if self.ready(&event) {
                    Some(event)
                } else {
                    None
                }
            }
            None => None,
        }
    }

    /// `dispatch`.
    fn schedule(&self, opportunity: Opportunity) -> Option<Event> {
        match opportunity {
            Opportunity::Lower(room) => {
                let count = least(room, self.lower_allowance());
                if count > 0 {
                    Some(Event::Drain {
                        lower: count,
                        upper: 0,
                    })
                } else {
                    None
                }
            }
            Opportunity::Upper(room) => {
                let count = least(room, self.upper.len());
                if count > 0 {
                    Some(Event::Drain {
                        lower: 0,
                        upper: count,
                    })
                } else {
                    None
                }
            }
            Opportunity::Service => self.service(),
        }
    }

    /// A service turn: ask for a critical stream or send owed decoder
    /// feedback, else retire a finished row.
    fn service(&self) -> Option<Event> {
        let live = !self.closed;
        let restarting = holds_some(&self.restart_pending);
        if live & !restarting & self.startup_due() {
            return Some(Event::SendOpportunity);
        }
        if live & !restarting {
            match first_retirable(&self.rows, self.is_server()) {
                Some(at) => return Some(Event::RetireStream(self.rows.id(at))),
                None => return None,
            }
        }
        None
    }

    /// A send opportunity would do something: a critical stream can be
    /// asked for, or the open decoder stream owes feedback.
    fn startup_due(&self) -> bool {
        let start = match self.next_critical() {
            Some(_) => !holds_any_request(&self.opening),
            None => false,
        };
        let flush = holds_some(&self.local_decoder) & (!self.feedback.is_empty());
        start | flush
    }

    /// The commands the provider may take now (`lowerAllowance`).
    fn lower_allowance(&self) -> usize {
        if !self.closed & !holds_some(&self.local_control) {
            return startup_prefix(&self.lower);
        }
        self.lower.len()
    }

    /// The command `k` places from the front, when there is one.
    pub fn lower_at(&self, k: usize) -> Option<Lower> {
        queued(&self.lower, k)
    }

    /// The notification `k` places from the front, when there is one.
    pub fn upper_at(&self, k: usize) -> Option<Upper> {
        match self.upper.get(k) {
            Some(up) => Some(*up),
            None => None,
        }
    }

    /// Takes the next provider command, when the provider may take it:
    /// before the control stream of a live connection exists only the
    /// commands `startup_output` names leave.
    pub fn pop_lower(&mut self) -> Option<Lower> {
        let front = self.lower_at(0);
        match self.handle(Event::Drain { lower: 1, upper: 0 }) {
            Ok(()) => front,
            Err(_) => None,
        }
    }

    /// Takes the next notification.
    pub fn pop_upper(&mut self) -> Option<Upper> {
        let front = self.upper_at(0);
        match self.handle(Event::Drain { lower: 0, upper: 1 }) {
            Ok(()) => front,
            Err(_) => None,
        }
    }

    /// Whether the connection has closed.
    pub fn is_closed(&self) -> bool {
        self.closed
    }

    fn is_server(&self) -> bool {
        !client(&self.config.role)
    }

    // Charges.

    fn settings(&self) -> u64 {
        self.config.settings_count
    }

    /// The charge after adding mandatory commands of total charge `count`.
    fn plus_mandatory(&self, count: u64) -> Charge {
        Charge {
            mandatory: self.charge.mandatory + count,
            ..self.charge
        }
    }

    /// The charge after adding `count` application commands of one unit
    /// each (a stream open request).
    fn plus_application(&self, count: u64) -> Charge {
        Charge {
            application: self.charge.application + count,
            application_items: self.charge.application_items + count,
            ..self.charge
        }
    }

    /// The charge after adding `count` notifications of one unit each
    /// (every `Upper` this engine sends names no octets).
    fn plus_upper(&self, count: u64) -> Charge {
        Charge {
            upper: self.charge.upper + count,
            upper_items: self.charge.upper_items + count,
            ..self.charge
        }
    }

    /// The charge after a connection error: one close command and one
    /// notification.
    fn plus_error(&self) -> Charge {
        Charge {
            application: self.charge.application,
            application_items: self.charge.application_items,
            mandatory: self.charge.mandatory + 1,
            upper: self.charge.upper + 1,
            upper_items: self.charge.upper_items + 1,
        }
    }

    /// The charge after the provider takes the first `lower` commands and
    /// the application the first `upper` notifications.
    fn drained(&self, lower: usize, upper: usize) -> Charge {
        let mut application = self.charge.application;
        let mut application_items = self.charge.application_items;
        let mut owed = self.charge.mandatory;
        let mut k = 0;
        while k < lower {
            match queued(&self.lower, k) {
                Some(out) => {
                    let cost = lower_charge(&out, self.config.settings_count);
                    if mandatory(&out) {
                        owed -= cost;
                    } else {
                        application -= cost;
                        application_items -= 1;
                    }
                }
                None => {}
            }
            k += 1;
        }
        Charge {
            application,
            application_items,
            mandatory: owed,
            upper: self.charge.upper - upper as u64,
            upper_items: self.charge.upper_items - upper as u64,
        }
    }

    // Prepare: the spec's transition for an event, without changing
    // anything.

    /// The transition the spec takes for `event` and the queue charge
    /// after it, or `None` when the spec has no step for it now.
    fn prepare(&self, event: &Event) -> Option<(Transition, Charge)> {
        match event {
            Event::Drain { lower, upper } => return self.prepare_drain(*lower, *upper),
            _ => {}
        }
        if self.closed {
            return None;
        }
        if !self.input_ready(event) {
            return None;
        }
        self.prepare_live(event)
    }

    /// `InputReady`: during a restart only the restart, closure and drain;
    /// otherwise a client's peer input waits for its early-data verdict.
    fn input_ready(&self, event: &Event) -> bool {
        match self.restart_pending {
            Some(_) => restart_input(event),
            None => !peer_input(event) | self.is_server() | !self.early_pending,
        }
    }

    fn prepare_live(&self, event: &Event) -> Option<(Transition, Charge)> {
        match event {
            Event::SendOpportunity => Some(self.prepare_startup()),
            Event::OpenQpack(kind) => self.prepare_qpack(*kind),
            Event::Allocate(direction) => self.prepare_allocate(*direction),
            Event::AbandonAllocation { direction, stream } => {
                self.prepare_abandon(*direction, *stream)
            }
            Event::RetireStream(stream) => self.prepare_retire(*stream),
            Event::Opened { request, stream } => self.prepare_opened(*request, *stream),
            Event::OpenFailed { request, reason } => self.prepare_open_failed(*request, *reason),
            Event::PeerOpen(stream) => self.prepare_peer_open(*stream),
            Event::Prefix {
                stream,
                kind,
                stop_unknown,
            } => self.prepare_prefix(*stream, *kind, *stop_unknown),
            Event::UnknownData { stream, length } => self.prepare_unknown(*stream, *length),
            Event::DataChunk { stream, length } => self.prepare_data_chunk(*stream, *length),
            Event::Malformed { stream, fault } => self.prepare_malformed(*stream, *fault),
            Event::Frame {
                stream,
                frame,
                reject_duplicates,
            } => self.prepare_frame(*stream, *frame, *reject_duplicates),
            Event::Decoder {
                stream,
                instruction,
            } => self.prepare_decoder(*stream, *instruction),
            Event::Encoder {
                stream,
                instruction,
            } => self.prepare_encoder(*stream, *instruction),
            Event::SectionRequired {
                stream,
                push,
                encoded,
            } => self.prepare_section_required(*stream, *push, *encoded),
            Event::SectionPrefix {
                stream,
                push,
                prefix,
            } => self.prepare_section_prefix(*stream, *push, *prefix),
            Event::SectionTooLarge { stream, minimum } => {
                self.prepare_section_too_large(*stream, *minimum)
            }
            Event::Finish(stream) => self.prepare_finish(*stream),
            Event::Reset { stream, error } => self.prepare_reset(*stream, *error),
            Event::Stop { stream, error } => self.prepare_stop(*stream, *error),
            Event::StopReading(stream) => self.prepare_stop_reading(*stream),
            Event::CancelRequest { stream, error } => self.prepare_cancel_request(*stream, *error),
            Event::SendGoaway(bound) => self.prepare_send_goaway(*bound),
            Event::GracefulClose => self.prepare_graceful(),
            Event::Feedback(instruction) => self.prepare_feedback(*instruction),
            Event::Encode(instruction) => self.prepare_encode(*instruction),
            Event::IncreasePush(push) => self.prepare_increase_push(*push),
            Event::Tick(now) => {
                if *now < self.now {
                    return None;
                }
                Some((Transition::Tick(*now), self.charge))
            }
            Event::TransportActivity => Some((Transition::Activity, self.charge)),
            Event::EarlyOutcome { epoch, accepted } => self.prepare_early(*epoch, *accepted),
            Event::EarlyRestarted { old, new } => self.prepare_restarted(*old, *new),
            Event::Excessive => self.prepare_excessive(),
            Event::Keepalive => self.prepare_keepalive(),
            Event::IdleClose => self.prepare_idle(),
            Event::AbortConnection => Some(self.error(Error::NoError)),
            Event::TransportClosed(cause) => self.prepare_closed(*cause),
            Event::OriginInvalid => Some((Transition::OriginInvalid, self.plus_upper(1))),
            Event::ServiceUnavailable => Some((Transition::Fallback, self.plus_upper(1))),
            Event::Drain { .. } => None,
        }
    }

    /// `CoreStep.excessive` (`Excessive`, RFC 9114 section 10.5): a client
    /// remembers more pushes than it may, or unknown input passed its
    /// limit.
    fn prepare_excessive(&self) -> Option<(Transition, Charge)> {
        let remembered = self.pushes.len() as u64;
        let pushes =
            client(&self.config.role) & (self.config.maximum_remembered_pushes < remembered);
        let unknown = self.config.maximum_unknown_bytes < self.unknown_bytes;
        if pushes | unknown {
            return Some(self.error(Error::ExcessiveLoad));
        }
        None
    }

    /// A connection error (`connectionError`).
    fn error(&self, error: Error) -> (Transition, Charge) {
        (Transition::ConnectionError(error), self.plus_error())
    }

    /// `CoreStep.drain`: within both queues, and before the control stream
    /// of a live connection exists only the commands `startup_output`
    /// names leave.
    fn prepare_drain(&self, lower: u64, upper: u64) -> Option<(Transition, Charge)> {
        let held = (lower <= self.lower.len() as u64) & (upper <= self.upper.len() as u64);
        if !held {
            return None;
        }
        let lower = lower as usize;
        let upper = upper as usize;
        if !self.closed & !holds_some(&self.local_control) {
            if startup_prefix(&self.lower) < lower {
                return None;
            }
        }
        Some((
            Transition::Drain { lower, upper },
            self.drained(lower, upper),
        ))
    }

    // Startup (RFC 9114 sections 6.2.1 and 7.2.4.2, RFC 9204 section 4.2).

    /// `CoreStep.startup`: ask for the next critical stream once nothing
    /// else is being opened (`requestStartup`), then send the owed decoder
    /// feedback (`flushFeedback`). The flush moves each owed Stream
    /// Cancellation's reservation to the queued command, so the charge
    /// does not change.
    fn prepare_startup(&self) -> (Transition, Charge) {
        let busy = holds_any_request(&self.opening) | holds_any_request(&self.application_uni);
        if busy {
            return (Transition::Flush, self.charge);
        }
        match self.next_critical() {
            Some(kind) => (Transition::RequestStartup(kind), self.plus_mandatory(1)),
            None => (Transition::Flush, self.charge),
        }
    }

    /// `nextCritical`: the control stream first, then the decoder stream
    /// when feedback is owed.
    fn next_critical(&self) -> Option<Critical> {
        if !holds_some(&self.local_control) {
            return Some(Critical::Control);
        }
        if !holds_some(&self.local_decoder) & (!self.feedback.is_empty()) {
            return Some(Critical::Decoder);
        }
        None
    }

    /// `CoreStep.openQpack`.
    fn prepare_qpack(&self, kind: Critical) -> Option<(Transition, Charge)> {
        let valid = is_qpack(&kind)
            & holds_some(&self.local_control)
            & self.missing(kind)
            & !holds_any_request(&self.opening)
            & !holds_any_request(&self.application_uni);
        if !valid {
            return None;
        }
        Some((Transition::RequestCritical(kind), self.plus_mandatory(1)))
    }

    /// `missingCritical`.
    fn missing(&self, kind: Critical) -> bool {
        match kind {
            Critical::Control => !holds_some(&self.local_control),
            Critical::Encoder => !holds_some(&self.local_encoder),
            Critical::Decoder => !holds_some(&self.local_decoder),
        }
    }

    /// Whether the provider has taken the request for this open: it is no
    /// longer queued (`.requestOpen request ∉ s.lower`).
    fn dispatched(&self, request: &OpenRequest) -> bool {
        unqueued(&self.lower, &Lower::RequestOpen(*request))
    }

    /// Whether `DiscardEarly { old, new }` is no longer queued.
    fn discard_taken(&self, old: u64, new: u64) -> bool {
        unqueued(&self.lower, &Lower::DiscardEarly { old, new })
    }

    /// A fresh local unidirectional identity (`FreshUni`).
    fn fresh_uni(&self, stream: u64) -> bool {
        let parity = if client(&self.config.role) { 2 } else { 3 };
        let absent = self.absent(stream);
        (stream <= VARINT_MAX)
            & absent
            & !holds_stream(&self.available_uni, stream)
            & (stream % 4 == parity)
    }

    // Local stream allocation (RFC 9000 sections 2.1 and 4.6).

    fn pending(&self, direction: Direction) -> Option<OpenRequest> {
        match direction {
            Direction::Bidi => self.application_bidi,
            Direction::Uni => self.application_uni,
        }
    }

    fn available(&self, direction: Direction) -> Option<u64> {
        match direction {
            Direction::Bidi => self.available_bidi,
            Direction::Uni => self.available_uni,
        }
    }

    /// `CoreStep.allocate`.
    fn prepare_allocate(&self, direction: Direction) -> Option<(Transition, Charge)> {
        let common = holds_some(&self.local_control)
            & !self.tickets_spent
            & !holds_any_request(&self.pending(direction))
            & !holds_some(&self.available(direction));
        let by_direction = match direction {
            Direction::Uni => {
                !holds_any_request(&self.opening)
                    & (!self.config.decoder_required | holds_some(&self.local_decoder))
            }
            Direction::Bidi => {
                client(&self.config.role) & !holds_some(&self.peer_goaway) & self.origin_usable
            }
        };
        if !(common & by_direction) {
            return None;
        }
        let request = OpenRequest {
            epoch: self.epoch,
            ticket: self.next_ticket,
            direction,
        };
        Some((Transition::Allocate(request), self.plus_application(1)))
    }

    /// `CoreStep.abandonAllocation`.
    fn prepare_abandon(&self, direction: Direction, stream: u64) -> Option<(Transition, Charge)> {
        let absent = self.absent(stream);
        if !(holds_stream(&self.available(direction), stream) & absent) {
            return None;
        }
        Some((
            Transition::Abandon { direction, stream },
            self.plus_mandatory(1),
        ))
    }

    /// `CoreStep.opened` (a critical stream) and `CoreStep.allocated` (an
    /// application stream).
    fn prepare_opened(&self, request: OpenRequest, stream: u64) -> Option<(Transition, Charge)> {
        match critical_of_ticket(request.ticket) {
            Some(kind) => self.prepare_critical_opened(kind, request, stream),
            None => self.prepare_application_opened(request, stream),
        }
    }

    fn prepare_critical_opened(
        &self,
        kind: Critical,
        request: OpenRequest,
        stream: u64,
    ) -> Option<(Transition, Charge)> {
        let valid = holds_request(&self.opening, &request)
            & (request.epoch == self.epoch)
            & is_uni(&request.direction)
            & self.missing(kind)
            & self.fresh_uni(stream);
        if !valid {
            return None;
        }
        if !self.dispatched(&request) {
            return None;
        }
        Some((
            Transition::Startup {
                critical: kind,
                stream,
            },
            self.plus_mandatory(self.startup_cost(kind)),
        ))
    }

    /// The mandatory charge `startup` queues for a critical stream: its
    /// type, and for the control stream SETTINGS with each local setting.
    fn startup_cost(&self, kind: Critical) -> u64 {
        match kind {
            Critical::Control => 3 + self.settings(),
            Critical::Encoder => 1,
            Critical::Decoder => 1,
        }
    }

    fn prepare_application_opened(
        &self,
        request: OpenRequest,
        stream: u64,
    ) -> Option<(Transition, Charge)> {
        let direction = request.direction;
        let base = if client(&self.config.role) { 0 } else { 1 };
        let offset = uni_offset(&direction);
        let absent = self.absent(stream);
        let valid = holds_request(&self.pending(direction), &request)
            & (request.epoch == self.epoch)
            & (request.ticket >= 3)
            & !holds_some(&self.available(direction))
            & (stream <= VARINT_MAX)
            & absent
            & (stream % 4 == base + offset);
        if !valid {
            return None;
        }
        if !self.dispatched(&request) {
            return None;
        }
        Some((
            Transition::Allocated { request, stream },
            self.plus_upper(1),
        ))
    }

    /// `CoreStep.openFailed` (a critical stream, `startupFailed`) and
    /// `CoreStep.allocationFailed`.
    fn prepare_open_failed(
        &self,
        request: OpenRequest,
        reason: OpenFailure,
    ) -> Option<(Transition, Charge)> {
        if holds_request(&self.opening, &request) & (request.epoch == self.epoch) {
            if !self.dispatched(&request) {
                return None;
            }
            let charge = match reason {
                OpenFailure::Exhausted => self.plus_error(),
                OpenFailure::Closed => self.plus_upper(1),
            };
            return Some((Transition::StartupFailed(reason), charge));
        }
        let direction = request.direction;
        let valid = holds_request(&self.pending(direction), &request)
            & (request.epoch == self.epoch)
            & (request.ticket >= 3);
        if !valid {
            return None;
        }
        if !self.dispatched(&request) {
            return None;
        }
        Some((
            Transition::AllocationFailed { request, reason },
            self.plus_upper(1),
        ))
    }

    // Peer streams (RFC 9114 sections 6.1 and 6.2, RFC 9000 section 4.6).

    /// `CoreStep.peerOpen`.
    fn prepare_peer_open(&self, stream: u64) -> Option<(Transition, Charge)> {
        let peer_parity = self.peer_parity();
        let absent = self.absent(stream);
        let bidi = stream % 4 < 2;
        let credit = self.peer_credit(bidi);
        let valid = (stream <= VARINT_MAX) & (stream % 2 == peer_parity) & absent & credit;
        if !valid {
            return None;
        }
        if stream % 4 == 1 {
            // A server-initiated bidirectional stream (section 6.1).
            return Some(self.error(Error::StreamCreation));
        }
        if bidi & self.goaway_excludes(stream) {
            // A request at or above a GOAWAY already sent is rejected
            // (section 5.2): RESET_STREAM, STOP_SENDING, a Stream
            // Cancellation when the table is in use, and the notice.
            let abandon = one_if(self.config.decoder_required);
            let charge = Charge {
                application: self.charge.application,
                application_items: self.charge.application_items,
                mandatory: self.charge.mandatory + 2 + abandon,
                upper: self.charge.upper + 1,
                upper_items: self.charge.upper_items + 1,
            };
            return Some((Transition::PeerRejected(stream), charge));
        }
        Some((Transition::PeerRow { stream, bidi }, self.charge))
    }

    /// A GOAWAY already sent excludes `stream`: its bound is at most
    /// `stream`.
    fn goaway_excludes(&self, stream: u64) -> bool {
        match self.sent_goaway {
            Some(bound) => bound <= stream,
            None => false,
        }
    }

    /// The peer has credit for one more stream of this direction
    /// (`PeerOpenCredit`).
    fn peer_credit(&self, bidi: bool) -> bool {
        if bidi {
            return self.peer_bidi < self.config.max_bidirectional;
        }
        self.peer_uni < self.config.max_unidirectional
    }

    /// `CoreStep.prefix`: the type of a peer unidirectional stream
    /// (`peerPrefix`).
    fn prepare_prefix(
        &self,
        stream: u64,
        kind: u64,
        stop_unknown: bool,
    ) -> Option<(Transition, Charge)> {
        let at = match self.rows.find(stream) {
            Some(at) => at,
            None => return None,
        };
        let found = self.rows.get(at);
        if !((kind <= VARINT_MAX) & found.receiving_open & is_prefix(&found.kind)) {
            return None;
        }
        if kind == 0 {
            if holds_some(&self.peer_control) {
                return Some(self.error(Error::StreamCreation));
            }
            return Some(self.typed(at, stream, Kind::Control));
        }
        if kind == 1 {
            if self.is_server() {
                return Some(self.error(Error::StreamCreation));
            }
            return Some(self.typed(at, stream, Kind::PushPrefix));
        }
        if kind == 2 {
            if holds_some(&self.peer_encoder) {
                return Some(self.error(Error::StreamCreation));
            }
            return Some(self.typed(at, stream, Kind::Encoder));
        }
        if kind == 3 {
            if holds_some(&self.peer_decoder) {
                return Some(self.error(Error::StreamCreation));
            }
            return Some(self.typed(at, stream, Kind::Decoder));
        }
        let charge = if stop_unknown {
            self.plus_mandatory(1)
        } else {
            self.charge
        };
        Some((
            Transition::Typed {
                at,
                stream,
                kind: Kind::Ignored,
                stop: stop_unknown,
            },
            charge,
        ))
    }

    /// The row at `at` gets a known stream type.
    fn typed(&self, at: usize, stream: u64, kind: Kind) -> (Transition, Charge) {
        (
            Transition::Typed {
                at,
                stream,
                kind,
                stop: false,
            },
            self.charge,
        )
    }

    /// `CoreStep.ignored`: octets of an unknown stream type count toward
    /// H3_EXCESSIVE_LOAD at once (`receiveUnknown`, section 10.5).
    fn prepare_unknown(&self, stream: u64, length: u64) -> Option<(Transition, Charge)> {
        // A chunk of one stream is shorter than any stream offset, a
        // variable-length integer (RFC 9000 section 16).
        if length > VARINT_MAX {
            return None;
        }
        let at = match self.rows.find(stream) {
            Some(at) => at,
            None => return None,
        };
        if !is_ignored(&self.rows.get(at).kind) {
            return None;
        }
        if self.unknown_fits(length) {
            return Some((Transition::CountUnknown(length), self.charge));
        }
        Some(self.error(Error::ExcessiveLoad))
    }

    /// `CoreStep.decoder`: a decoder-stream instruction from the peer, on a
    /// decoder stream the reader still reads (`ParserSource`,
    /// `receiveDecoder`). The local encoder inserts nothing and sends no
    /// section with dynamic references, so no section awaits an
    /// acknowledgment and the Known Received Count is at the Insert Count:
    /// a Section Acknowledgment (RFC 9204 section 4.4.1) or an Insert Count
    /// Increment (section 4.4.3) is H3_QPACK_DECODER_STREAM_ERROR, and a
    /// Stream Cancellation (section 4.4.2) changes nothing.
    fn prepare_decoder(
        &self,
        stream: u64,
        instruction: DecoderInstruction,
    ) -> Option<(Transition, Charge)> {
        let at = match self.rows.find(stream) {
            Some(at) => at,
            None => return None,
        };
        let found = self.rows.get(at);
        if !found.receiving_open {
            return None;
        }
        if !is_decoder(&found.kind) {
            return None;
        }
        if !holds_stream(&self.peer_decoder, stream) {
            return Some(self.error(Error::FrameUnexpected));
        }
        match instruction {
            DecoderInstruction::StreamCancel(_) => Some((Transition::Nothing, self.charge)),
            DecoderInstruction::SectionAck(_) => Some(self.error(Error::DecoderStream)),
            DecoderInstruction::InsertCountIncrement(_) => Some(self.error(Error::DecoderStream)),
        }
    }

    /// `encoder` (RFC 9204 sections 3.2.3 and 4.3, `receiveEncoder`): only on
    /// a stream the reader still reads whose type is the encoder stream.
    /// On another encoder-typed stream it is H3_FRAME_UNEXPECTED. With no
    /// dynamic table allowed every instruction is
    /// QPACK_ENCODER_STREAM_ERROR (section 3.2.3). Set Dynamic Table
    /// Capacity takes a capacity up to the one this endpoint advertised
    /// (section 4.3.1); the table holds no entry, so nothing is evicted.
    /// Duplicate names no entry in an empty table (section 4.3.4).
    fn prepare_encoder(
        &self,
        stream: u64,
        instruction: EncoderInstruction,
    ) -> Option<(Transition, Charge)> {
        let at = match self.rows.find(stream) {
            Some(at) => at,
            None => return None,
        };
        let found = self.rows.get(at);
        if !found.receiving_open {
            return None;
        }
        if !is_encoder(&found.kind) {
            return None;
        }
        if !holds_stream(&self.peer_encoder, stream) {
            return Some(self.error(Error::FrameUnexpected));
        }
        if self.config.table_capacity_bytes == 0 {
            return Some(self.error(Error::EncoderStream));
        }
        match instruction {
            EncoderInstruction::SetCapacity(capacity) => {
                if capacity <= self.config.table_capacity_bytes {
                    Some((Transition::Capacity(capacity), self.charge))
                } else {
                    Some(self.error(Error::EncoderStream))
                }
            }
            EncoderInstruction::Duplicate(_) => Some(self.error(Error::EncoderStream)),
        }
    }

    /// `encode` (RFC 9204 sections 3.2.3 and 4.3): with the local encoder
    /// stream open and a nonzero maximum from the peer, Set Dynamic Table
    /// Capacity up to that maximum resizes the encoder's table and goes out
    /// on the encoder stream. The encoder's table holds no entry (the
    /// engine sends no insert), so a resize evicts nothing and Duplicate
    /// names no entry: no step.
    fn prepare_encode(&self, instruction: EncoderInstruction) -> Option<(Transition, Charge)> {
        let stream = match self.local_encoder {
            Some(stream) => stream,
            None => return None,
        };
        let maximum = self.peer_settings.table;
        if maximum == 0 {
            return None;
        }
        match instruction {
            EncoderInstruction::SetCapacity(capacity) => {
                if capacity <= maximum {
                    let charge = Charge {
                        application: self.charge.application + 1,
                        application_items: self.charge.application_items + 1,
                        mandatory: self.charge.mandatory,
                        upper: self.charge.upper,
                        upper_items: self.charge.upper_items,
                    };
                    Some((Transition::EncoderCapacity { stream, capacity }, charge))
                } else {
                    None
                }
            }
            EncoderInstruction::Duplicate(_) => None,
        }
    }

    /// `feedbackOne` (RFC 9204 section 4.4): with the decoder stream open,
    /// the first owed Stream Cancellation for the stream leaves the owed
    /// feedback and is queued; its reservation moves with it, so the charge
    /// does not change. Only Stream Cancellations are owed (`abandon`,
    /// section 4.4.2): no Section Acknowledgment is owed, and an Insert
    /// Count Increment (section 4.4.3) needs an insertion the decoder has
    /// not reported, which it cannot have before it reads encoder
    /// instructions.
    fn prepare_feedback(&self, instruction: DecoderInstruction) -> Option<(Transition, Charge)> {
        let decoder = match self.local_decoder {
            Some(decoder) => decoder,
            None => return None,
        };
        match instruction {
            DecoderInstruction::StreamCancel(stream) => {
                let at = owed_position(&self.feedback, stream);
                if at < self.feedback.len() {
                    Some((
                        Transition::Feedback {
                            at,
                            decoder,
                            stream,
                        },
                        self.charge,
                    ))
                } else {
                    None
                }
            }
            DecoderInstruction::SectionAck(_) => None,
            DecoderInstruction::InsertCountIncrement(_) => None,
        }
    }

    /// `CoreStep.malformed`: a fault on a stream the reader still reads
    /// (`ReceivingSource`, `CodecFault`). Every fault closes the connection:
    /// RFC 9114 section 8 lets an endpoint escalate a stream error, and RFC
    /// 9204 section 2.2.3 makes a decompression failure a connection error.
    fn prepare_malformed(&self, stream: u64, fault: Fault) -> Option<(Transition, Charge)> {
        let at = match self.rows.find(stream) {
            Some(at) => at,
            None => return None,
        };
        let found = self.rows.get(at);
        if !found.receiving_open {
            return None;
        }
        if !codec_fault(found.kind, fault) {
            return None;
        }
        Some(self.error(fault.error))
    }

    /// `CoreStep.frame` for a frame with no field section or content
    /// (`receiveFrame`): only a row the frame reader reads, a control or a
    /// request stream that still receives (`FramedSource`).
    fn prepare_frame(
        &self,
        stream: u64,
        frame: PeerFrame,
        reject_duplicates: bool,
    ) -> Option<(Transition, Charge)> {
        let at = match self.rows.find(stream) {
            Some(at) => at,
            None => return None,
        };
        let found = self.rows.get(at);
        if !(found.receiving_open & frame_fits(&frame)) {
            return None;
        }
        if is_control(&found.kind) {
            return Some(self.control_frame(at, found, frame, reject_duplicates));
        }
        if is_request(&found.kind) {
            return Some(self.request_frame(frame));
        }
        None
    }

    /// `CoreStep.dataChunk` (`receiveFrame` of DATA): on a row the frame
    /// reader reads (`FramedSource`) with no section begun (`DataReady`).
    /// On the control stream DATA is H3_MISSING_SETTINGS before SETTINGS
    /// and H3_FRAME_UNEXPECTED after (`placementError`, RFC 9114 sections
    /// 6.2.1 and 7.2.1). A request row has taken no HEADERS (its receiving
    /// phase is never `body`), so DATA is H3_FRAME_UNEXPECTED there too
    /// (`messageData`, section 4.1).
    fn prepare_data_chunk(&self, stream: u64, length: u64) -> Option<(Transition, Charge)> {
        if length > VARINT_MAX {
            return None;
        }
        let at = match self.rows.find(stream) {
            Some(at) => at,
            None => return None,
        };
        let found = self.rows.get(at);
        if !found.receiving_open {
            return None;
        }
        if is_control(&found.kind) {
            if found.settings_seen {
                return Some(self.error(Error::FrameUnexpected));
            }
            return Some(self.error(Error::MissingSettings));
        }
        if is_request(&found.kind) & !has_pending(&found.pending) {
            return Some(self.error(Error::FrameUnexpected));
        }
        None
    }

    /// A frame on the peer's control stream (`placementError`, then
    /// `controlFrame`, RFC 9114 sections 6.2.1 and 7.2). SETTINGS must come
    /// first and only once.
    fn control_frame(
        &self,
        at: usize,
        found: Row,
        frame: PeerFrame,
        reject_duplicates: bool,
    ) -> (Transition, Charge) {
        let seen = found.settings_seen;
        match frame {
            PeerFrame::Settings(settings) => {
                if seen {
                    return self.error(Error::FrameUnexpected);
                }
                self.first_settings(at, found, settings, reject_duplicates)
            }
            PeerFrame::Goaway(bound) => {
                if !seen {
                    return self.error(Error::MissingSettings);
                }
                self.goaway(bound)
            }
            PeerFrame::MaxPushId(push) => {
                if !seen {
                    return self.error(Error::MissingSettings);
                }
                self.max_push_id(push)
            }
            PeerFrame::CancelPush(push) => {
                if !seen {
                    return self.error(Error::MissingSettings);
                }
                self.cancel_push(push)
            }
            PeerFrame::Unknown { kind, length } => {
                if !seen {
                    return self.error(Error::MissingSettings);
                }
                self.unknown_frame(kind, length)
            }
        }
    }

    /// The peer's first SETTINGS (RFC 9114 sections 7.2.4 and 7.2.4.1,
    /// RFC 9204 section 3.2.3). A table capacity the peer remembered for
    /// early data cannot change, and a client whose early data was accepted
    /// needs settings no smaller than the remembered ones.
    fn first_settings(
        &self,
        at: usize,
        found: Row,
        settings: SettingsFrame,
        reject_duplicates: bool,
    ) -> (Transition, Charge) {
        if settings.reserved | (reject_duplicates & !settings.distinct) {
            return self.error(Error::Settings);
        }
        let fresh = settings.values;
        let old_table = self.peer_settings.table;
        if (old_table != 0) & (fresh.table != old_table) {
            return self.error(Error::DecoderStream);
        }
        let check_early = client(&self.config.role) & self.early_accepted;
        if check_early & !early_compatible(self.remembered, fresh) {
            return self.error(Error::Settings);
        }
        (
            Transition::Settings {
                at,
                row: Row {
                    settings_seen: true,
                    ..found
                },
                values: fresh,
            },
            self.charge,
        )
    }

    /// GOAWAY (RFC 9114 sections 5.2 and 7.2.6): a client's bound is a
    /// request stream, and a bound never grows.
    fn goaway(&self, bound: u64) -> (Transition, Charge) {
        let client_bad = client(&self.config.role) & !bound.is_multiple_of(4);
        let grows = match self.peer_goaway {
            Some(old) => old < bound,
            None => false,
        };
        if client_bad | grows {
            return self.error(Error::Id);
        }
        (Transition::PeerGoaway(bound), self.plus_upper(1))
    }

    /// MAX_PUSH_ID (RFC 9114 section 7.2.7): only a client sends it, and
    /// the maximum never shrinks.
    fn max_push_id(&self, push: u64) -> (Transition, Charge) {
        if client(&self.config.role) {
            return self.error(Error::FrameUnexpected);
        }
        let shrinks = match self.peer_maximum_push {
            Some(old) => push < old,
            None => false,
        };
        if shrinks {
            return self.error(Error::Id);
        }
        (Transition::PeerMaxPush(push), self.charge)
    }

    /// CANCEL_PUSH (RFC 9114 section 7.2.3). A push ID no MAX_PUSH_ID
    /// allows, or on a server one it never promised, is H3_ID_ERROR; this
    /// engine promises no push yet. A client remembers the push as
    /// cancelled, first seen now when it is new: it has discarded no push
    /// ID it allowed, so each is one it may still receive.
    fn cancel_push(&self, push: u64) -> (Transition, Charge) {
        if self.is_server() {
            return self.error(Error::Id);
        }
        let allowed = match self.sent_maximum_push {
            Some(maximum) => push <= maximum,
            None => false,
        };
        if !allowed {
            return self.error(Error::Id);
        }
        let at = self.pushes.find(push);
        (Transition::PushCancelled { at, push }, self.charge)
    }

    /// A frame of an unknown type has no meaning and counts toward
    /// H3_EXCESSIVE_LOAD (RFC 9114 sections 7.2.8 and 10.5); a type HTTP/2
    /// reserved is H3_FRAME_UNEXPECTED (section 7.2.8).
    fn unknown_frame(&self, kind: u64, length: u64) -> (Transition, Charge) {
        if !unknown_type(kind) {
            return self.error(Error::FrameUnexpected);
        }
        if self.unknown_fits(length) {
            return (Transition::CountUnknown(length), self.charge);
        }
        self.error(Error::ExcessiveLoad)
    }

    /// A frame with no field section or content on a request stream:
    /// only a frame of an unknown type is allowed there (RFC 9114 section
    /// 4.1 and 7.2).
    fn request_frame(&self, frame: PeerFrame) -> (Transition, Charge) {
        match frame {
            PeerFrame::Unknown { kind, length } => self.unknown_frame(kind, length),
            _ => self.error(Error::FrameUnexpected),
        }
    }

    /// Whether `unknown_bytes + length <= maximum_unknown_bytes`.
    fn unknown_fits(&self, length: u64) -> bool {
        let maximum = self.config.maximum_unknown_bytes;
        if self.unknown_bytes > maximum {
            return false;
        }
        length <= maximum - self.unknown_bytes
    }

    /// `CoreStep.finish` (`receiveFinish`). A request row has taken no
    /// HEADERS yet, so its FIN is an incomplete request (RFC 9114 section
    /// 4.1): the stream is cancelled with H3_REQUEST_INCOMPLETE.
    fn prepare_finish(&self, stream: u64) -> Option<(Transition, Charge)> {
        if !((stream <= VARINT_MAX) & receive_direction(self.config.role, stream)) {
            return None;
        }
        let at = match self.rows.find(stream) {
            Some(at) => at,
            None => return Some((Transition::Nothing, self.charge)),
        };
        let found = self.rows.get(at);
        if !found.receiving_open {
            return Some((Transition::Nothing, self.charge));
        }
        if has_pending(&found.pending) {
            return Some(self.truncated(at, found));
        }
        if critical_kind(found.kind) {
            return Some(self.error(Error::ClosedCritical));
        }
        if quiet_kind(found.kind) {
            return Some((Transition::StopReceiving(at), self.charge));
        }
        Some(self.prepare_cancel(at, stream, found))
    }

    /// FIN inside a begun field section: the frame is cut short, so the
    /// row stops receiving and forgets the section, and the connection
    /// closes with H3_FRAME_ERROR (`receiveFinish`, RFC 9114 section 7.1).
    fn truncated(&self, at: usize, found: Row) -> (Transition, Charge) {
        let row = Row {
            receiving_open: false,
            pending: Pending::Empty,
            ..found
        };
        (Transition::Truncated { at, row }, self.plus_error())
    }

    /// `CoreStep.sectionRequired` (`receiveSectionRequired`): on a row the
    /// frame reader reads (`FramedSource`) with no section begun
    /// (`SectionReady`), a HEADERS or PUSH_PROMISE frame where one may
    /// stand (`placementError`) begins a section. Its Required Insert Count
    /// is reconstructed against the decoder's inserts now, before Delta
    /// Base is read (RFC 9204 section 4.5.1.1).
    fn prepare_section_required(
        &self,
        stream: u64,
        push: Option<u64>,
        encoded: u64,
    ) -> Option<(Transition, Charge)> {
        let at = match self.rows.find(stream) {
            Some(at) => at,
            None => return None,
        };
        let found = self.rows.get(at);
        if !found.receiving_open {
            return None;
        }
        if has_pending(&found.pending) {
            return None;
        }
        if push_too_large(push) {
            return None;
        }
        if is_control(&found.kind) {
            if found.settings_seen {
                return Some(self.error(Error::FrameUnexpected));
            }
            return Some(self.error(Error::MissingSettings));
        }
        if !is_request(&found.kind) {
            return None;
        }
        match self.section_placement(found, push) {
            Some(error) => Some(self.error(error)),
            None => Some(self.section_required(at, found, push, encoded)),
        }
    }

    /// `placementError` of a HEADERS frame, or of a PUSH_PROMISE for
    /// `push`, on a request row (RFC 9114 sections 4.1, 4.6 and 7.2.5):
    /// HEADERS after the message ended, or a PUSH_PROMISE a server receives
    /// or one beyond the MAX_PUSH_ID sent.
    fn section_placement(&self, found: Row, push: Option<u64>) -> Option<Error> {
        match push {
            None => {
                if found.receiving_abandoned {
                    return Some(Error::FrameUnexpected);
                }
                None
            }
            Some(push) => {
                if !client(&self.config.role) {
                    return Some(Error::FrameUnexpected);
                }
                if !push_allowed(self.sent_maximum_push, push) {
                    return Some(Error::Id);
                }
                None
            }
        }
    }

    /// The section begins: its Required Insert Count, reconstructed against
    /// the decoder's inserts, is kept with them on the row. A count no
    /// encoder could send, or a blocked stream beyond the local
    /// SETTINGS_QPACK_BLOCKED_STREAMS, closes the connection with
    /// QPACK_DECOMPRESSION_FAILED (RFC 9204 sections 2.1.2, 2.2.1 and
    /// 4.5.1.1).
    fn section_required(
        &self,
        at: usize,
        found: Row,
        push: Option<u64>,
        encoded: u64,
    ) -> (Transition, Charge) {
        let max_entries = self.config.table_capacity_bytes / 32;
        let required = match required_insert_count(encoded, max_entries, self.insert_count) {
            Ok(required) => required,
            Err(_) => return self.error(Error::Decompression),
        };
        let blocked =
            blocked_rows(&self.rows, self.insert_count) + one_if(required > self.insert_count);
        if blocked > self.config.blocked_streams_max {
            return self.error(Error::Decompression);
        }
        let row = Row {
            pending: Pending::Required(RequiredSection {
                encoded,
                required,
                arrival: self.insert_count,
                push,
            }),
            ..found
        };
        (Transition::SectionRequired { at, row }, self.charge)
    }

    /// `CoreStep.sectionPrefix` (`receiveSectionPrefix`): the rest of the
    /// prefix of the section whose Required Insert Count a row holds
    /// (`PrefixReady`: the same push and encoded count, and not blocked).
    /// A sign with a Delta Base at or above the count would put the Base
    /// below zero, which closes the connection with
    /// QPACK_DECOMPRESSION_FAILED (RFC 9204 section 4.5.1.2). The count is
    /// not reconstructed again: the row kept the one its encoding stands
    /// for, against the inserts at its arrival.
    fn prepare_section_prefix(
        &self,
        stream: u64,
        push: Option<u64>,
        prefix: Prefix,
    ) -> Option<(Transition, Charge)> {
        if push_too_large(push) {
            return None;
        }
        let at = match self.rows.find(stream) {
            Some(at) => at,
            None => return None,
        };
        let found = self.rows.get(at);
        if !found.receiving_open {
            return None;
        }
        let count = match found.pending {
            Pending::Required(count) => count,
            Pending::Empty => return None,
            Pending::Started(_) => return None,
        };
        if !prefix_ready(count, push, prefix.insert_count, self.insert_count) {
            return None;
        }
        if base_negative(count.required, prefix) {
            return Some(self.error(Error::Decompression));
        }
        let row = Row {
            pending: Pending::Started(StartedSection {
                encoded: count.encoded,
                sign: prefix.sign,
                delta: prefix.delta_base,
                required: count.required,
                arrival: count.arrival,
                push,
            }),
            ..found
        };
        Some((Transition::SectionPrefix { at, row }, self.charge))
    }

    /// `CoreStep.sectionTooLarge`: the section begun on a request row
    /// needs `minimum` octets of the field section limit this endpoint
    /// advertised, and more than it allows (RFC 9114 sections 4.2.2 and
    /// 10.5.1). Every field line counts at least 32 octets, so a sum below
    /// 32 names no section. A section is begun only on a server's request
    /// row that still receives and has sent nothing, so the refusal is the
    /// 431 response (`oversizedHeaders`): the row ends both halves, the
    /// response, FIN and STOP_SENDING with H3_NO_ERROR go out, and the
    /// decoder owes a Stream Cancellation when the table is in use
    /// (`abandon`, RFC 9204 section 4.4.2). A sending half the client
    /// stopped was reset and carries nothing more (RFC 9000 section 3.3),
    /// so there the server only stops reading.
    fn prepare_section_too_large(&self, stream: u64, minimum: u64) -> Option<(Transition, Charge)> {
        if (minimum <= self.config.field_max) | (minimum < LINE_MINIMUM) {
            return None;
        }
        let at = match self.rows.find(stream) {
            Some(at) => at,
            None => return None,
        };
        let found = self.rows.get(at);
        if !found.receiving_open {
            return None;
        }
        match found.pending {
            Pending::Started(_) => {}
            Pending::Empty => return None,
            Pending::Required(_) => return None,
        }
        if !found.sending_open {
            return self.prepare_stop_reading(stream);
        }
        let abandon = self.config.decoder_required & !found.decoding_abandoned;
        let row = Row {
            receiving_open: false,
            sending_open: false,
            decoding_abandoned: found.decoding_abandoned | abandon,
            pending: Pending::Empty,
            sending: Sending::Finished,
            ..found
        };
        let charge = Charge {
            application: self.charge.application + (STATUS_CHARGE + 1),
            application_items: self.charge.application_items + 2,
            mandatory: self.charge.mandatory + (1 + one_if(abandon)),
            upper: self.charge.upper,
            upper_items: self.charge.upper_items,
        };
        let transition = Transition::TooLarge {
            at,
            stream,
            row,
            abandon,
        };
        Some((transition, charge))
    }

    /// `cancelStream` of a request row whose FIN arrived before its HEADERS
    /// (`processFinish`, phase `initial`). Only a server has request rows,
    /// so the code is H3_REQUEST_INCOMPLETE, never H3_REQUEST_REJECTED: the
    /// row's `peer_asked_rejected` stays. The sending half is reset, the
    /// application is told once, and the decoder owes a Stream Cancellation
    /// when the table is in use (`abandon`, RFC 9204 section 4.4.2).
    fn prepare_cancel(&self, at: usize, stream: u64, found: Row) -> (Transition, Charge) {
        let abandon = self.config.decoder_required & !found.decoding_abandoned;
        let notify = !found.cancellation_notified;
        let row = Row {
            receiving_open: false,
            sending_open: false,
            cancellation_notified: true,
            decoding_abandoned: found.decoding_abandoned | abandon,
            pending: Pending::Empty,
            ..found
        };
        let mandatory = one_if(found.sending_open) + one_if(abandon);
        let charge = Charge {
            application: self.charge.application,
            application_items: self.charge.application_items,
            mandatory: self.charge.mandatory + mandatory,
            upper: self.charge.upper + one_if(notify),
            upper_items: self.charge.upper_items + one_if(notify),
        };
        let transition = Transition::Cancel {
            at,
            stream,
            row,
            reset: found.sending_open,
            notify,
            abandon,
        };
        (transition, charge)
    }

    /// `receiveReset` of a server's request row still receiving: the
    /// request is abandoned, the decoder owes a Stream Cancellation when the
    /// table is in use, and the application is told (RFC 9114 section
    /// 4.1.2). The response half stays open.
    fn prepare_abort(&self, at: usize, stream: u64, found: Row) -> (Transition, Charge) {
        let abandon = self.config.decoder_required & !found.decoding_abandoned;
        let row = Row {
            receiving_open: false,
            receiving_abandoned: true,
            decoding_abandoned: found.decoding_abandoned | abandon,
            pending: Pending::Empty,
            ..found
        };
        let charge = Charge {
            application: self.charge.application,
            application_items: self.charge.application_items,
            mandatory: self.charge.mandatory + one_if(abandon),
            upper: self.charge.upper + 1,
            upper_items: self.charge.upper_items + 1,
        };
        let transition = Transition::Abort {
            at,
            stream,
            row,
            abandon,
        };
        (transition, charge)
    }

    /// `CoreStep.reset` (`receiveReset`).
    fn prepare_reset(&self, stream: u64, error: Error) -> Option<(Transition, Charge)> {
        let valid = (stream <= VARINT_MAX)
            & (error.code() <= VARINT_MAX)
            & receive_direction(self.config.role, stream);
        if !valid {
            return None;
        }
        let at = match self.rows.find(stream) {
            Some(at) => at,
            None => return Some((Transition::Nothing, self.charge)),
        };
        let found = self.rows.get(at);
        if critical_kind(found.kind) {
            return Some(self.error(Error::ClosedCritical));
        }
        if quiet_kind(found.kind) {
            return Some((Transition::StopReceiving(at), self.charge));
        }
        // A request row; only a server has one.
        if !found.receiving_open {
            return Some((Transition::Nothing, self.charge));
        }
        Some(self.prepare_abort(at, stream, found))
    }

    /// `CoreStep.stop` (`receiveStop`): a critical stream's is a connection
    /// error, a stream before or after an unused type ignores it, and a
    /// request row ends its sending half (RFC 9114 sections 4.1.1 and 6.2.1).
    fn prepare_stop(&self, stream: u64, error: Error) -> Option<(Transition, Charge)> {
        let valid = (stream <= VARINT_MAX)
            & (error.code() <= VARINT_MAX)
            & send_direction(self.config.role, stream);
        if !valid {
            return None;
        }
        let at = match self.rows.find(stream) {
            Some(at) => at,
            None => return Some((Transition::Nothing, self.charge)),
        };
        let found = self.rows.get(at);
        if critical_kind(found.kind) {
            return Some(self.error(Error::ClosedCritical));
        }
        if quiet_kind(found.kind) {
            return Some((Transition::Nothing, self.charge));
        }
        // A request row; only a server has one (RFC 9114 section 4.1.1).
        let code = peer_code(error.code(), found.peer_asked_rejected);
        let row = Row {
            sending_open: false,
            peer_asked_rejected: found.peer_asked_rejected | is_rejected(&code),
            ..found
        };
        let charge = if found.sending_open {
            self.plus_mandatory(1)
        } else {
            self.charge
        };
        let transition = Transition::RequestStop {
            at,
            stream,
            row,
            reset: found.sending_open,
            code,
        };
        Some((transition, charge))
    }

    /// `CoreStep.stopReading`: a server stops reading a request it still
    /// receives, without aborting its response (RFC 9114 section 4.1.1).
    /// STOP_SENDING carries H3_NO_ERROR, and the decoder owes a Stream
    /// Cancellation when the table is in use (`abandon`, RFC 9204 section
    /// 4.4.2). Anything else is not a step.
    fn prepare_stop_reading(&self, stream: u64) -> Option<(Transition, Charge)> {
        if !self.is_server() {
            return None;
        }
        let at = match self.rows.find(stream) {
            Some(at) => at,
            None => return None,
        };
        let found = self.rows.get(at);
        if !is_request(&found.kind) {
            return None;
        }
        if !found.receiving_open {
            return None;
        }
        let abandon = self.config.decoder_required & !found.decoding_abandoned;
        let row = Row {
            receiving_open: false,
            decoding_abandoned: found.decoding_abandoned | abandon,
            pending: Pending::Empty,
            ..found
        };
        let charge = Charge {
            application: self.charge.application,
            application_items: self.charge.application_items,
            mandatory: self.charge.mandatory + (1 + one_if(abandon)),
            upper: self.charge.upper,
            upper_items: self.charge.upper_items,
        };
        let transition = Transition::StopReading {
            at,
            stream,
            row,
            abandon,
        };
        Some((transition, charge))
    }

    /// `CoreStep.cancelRequest`: the application cancels a request row
    /// (`cancelStream`, RFC 9114 sections 4.1.1 and 8). Only a server keeps
    /// request rows, and this engine processes none yet, so the only code
    /// `CanCancelRequest` admits is H3_REQUEST_REJECTED. The row ends both
    /// halves and records the rejection (`peerAskedRejected`), the
    /// application is told once, and the decoder owes a Stream Cancellation
    /// when the table is in use.
    fn prepare_cancel_request(&self, stream: u64, error: Error) -> Option<(Transition, Charge)> {
        if !self.is_server() {
            return None;
        }
        if !is_rejected(&error) {
            return None;
        }
        let at = match self.rows.find(stream) {
            Some(at) => at,
            None => return None,
        };
        let found = self.rows.get(at);
        if !is_request(&found.kind) {
            return None;
        }
        let abandon = self.config.decoder_required & !found.decoding_abandoned;
        let plan = Rejection {
            reset: found.sending_open,
            stop: found.receiving_open,
            abandon,
            notify: !found.cancellation_notified,
        };
        let row = Row {
            receiving_open: false,
            sending_open: false,
            peer_asked_rejected: true,
            cancellation_notified: true,
            decoding_abandoned: found.decoding_abandoned | abandon,
            pending: Pending::Empty,
            ..found
        };
        let mandatory = one_if(plan.reset) + one_if(plan.stop) + one_if(abandon);
        let charge = Charge {
            application: self.charge.application,
            application_items: self.charge.application_items,
            mandatory: self.charge.mandatory + mandatory,
            upper: self.charge.upper + one_if(plan.notify),
            upper_items: self.charge.upper_items + one_if(plan.notify),
        };
        let transition = Transition::Reject {
            at,
            stream,
            row,
            plan,
        };
        Some((transition, charge))
    }

    /// `CoreStep.goaway` (`CanGoaway`, `sendGoaway`, RFC 9114 sections 5.2
    /// and 7.2.6): GOAWAY goes out on the open control stream, with a bound
    /// that is a variable-length integer, no larger than a GOAWAY already
    /// sent, and on a server a client-initiated bidirectional stream ID. A
    /// server then rejects every request row at or above the bound, as
    /// `cancelRequest` rejects one; this engine processes no request yet,
    /// so no row is excluded from that and no processed row limits the
    /// bound. A client cancels nothing: every push it remembers is
    /// cancelled already (`rejectPush`).
    fn prepare_send_goaway(&self, bound: u64) -> Option<(Transition, Charge)> {
        let stream = match self.local_control {
            Some(stream) => stream,
            None => return None,
        };
        let server = self.is_server();
        let grows = match self.sent_goaway {
            Some(old) => old < bound,
            None => false,
        };
        let misaligned = server & !bound.is_multiple_of(4);
        if (bound > VARINT_MAX) | misaligned | grows {
            return None;
        }
        let transition = Transition::Goaway { stream, bound };
        if !server {
            return Some((transition, self.plus_mandatory(2)));
        }
        let (mandatory, upper) = rejection_cost(&self.rows, bound, self.config.decoder_required);
        let charge = Charge {
            application: self.charge.application,
            application_items: self.charge.application_items,
            mandatory: self.charge.mandatory + 2 + mandatory,
            upper: self.charge.upper + upper,
            upper_items: self.charge.upper_items + upper,
        };
        Some((transition, charge))
    }

    /// `CoreStep.increasePush` (`CanIncreasePush`, RFC 9114 sections 4.6
    /// and 7.2.7): a client with its control stream open sends MAX_PUSH_ID.
    /// The maximum never shrinks, and the client remembers each push ID it
    /// allows: the IDs up to `push`, which must number at most
    /// `maximum_remembered_pushes`.
    fn prepare_increase_push(&self, push: u64) -> Option<(Transition, Charge)> {
        if self.is_server() {
            return None;
        }
        let stream = match self.local_control {
            Some(stream) => stream,
            None => return None,
        };
        let shrinks = match self.sent_maximum_push {
            Some(old) => push < old,
            None => false,
        };
        let unremembered = push >= self.config.maximum_remembered_pushes;
        if (push > VARINT_MAX) | shrinks | unremembered {
            return None;
        }
        Some((
            Transition::IncreasePush { stream, push },
            self.plus_mandatory(2),
        ))
    }

    /// `CoreStep.gracefulClose` (RFC 9114 sections 5.2 and 8): once a
    /// GOAWAY has gone out and no request has an open half (`Drained`),
    /// the connection closes with H3_NO_ERROR.
    fn prepare_graceful(&self) -> Option<(Transition, Charge)> {
        if !holds_some(&self.sent_goaway) {
            return None;
        }
        if open_request(&self.rows, false) {
            return None;
        }
        Some(self.error(Error::NoError))
    }

    /// `CoreStep.retireStream`: forget a row both of whose halves ended.
    fn prepare_retire(&self, stream: u64) -> Option<(Transition, Charge)> {
        let at = match self.rows.find(stream) {
            Some(at) => at,
            None => return None,
        };
        if !row_retirable(self.rows.get(at), self.is_server()) {
            return None;
        }
        Some((Transition::Retire(at), self.charge))
    }

    /// The low bit of a peer-initiated stream identity.
    fn peer_parity(&self) -> u64 {
        if client(&self.config.role) { 1 } else { 0 }
    }

    /// No row holds `stream`.
    fn absent(&self, stream: u64) -> bool {
        match self.rows.find(stream) {
            Some(_) => false,
            None => true,
        }
    }

    // Time and closure (RFC 9114 sections 5 and 8).

    /// Whether `last_activity + span <= now`.
    fn elapsed(&self, span: u64) -> bool {
        if self.last_activity > self.now {
            return false;
        }
        span <= self.now - self.last_activity
    }

    /// `CoreStep.keepalive`: a client waiting for a response keeps the
    /// connection alive near half the idle timeout. A timer event, so it
    /// may look at every row.
    fn prepare_keepalive(&self) -> Option<(Transition, Charge)> {
        if !client(&self.config.role) {
            return None;
        }
        if !self.elapsed(self.config.idle_timeout / 2) {
            return None;
        }
        if !open_request(&self.rows, true) {
            return None;
        }
        Some((Transition::Keepalive, self.plus_mandatory(1)))
    }

    /// `CoreStep.idleClose`: the idle timeout has passed and no request
    /// has an open half (`Drained`). A timer event, so it may look at every
    /// row.
    fn prepare_idle(&self) -> Option<(Transition, Charge)> {
        if !self.elapsed(self.config.idle_timeout) {
            return None;
        }
        if open_request(&self.rows, false) {
            return None;
        }
        let notices = if client(&self.config.role) { 2 } else { 1 };
        Some((Transition::IdleClose, self.plus_upper(notices)))
    }

    /// `CoreStep.transportClosed` (`providerClosed`).
    fn prepare_closed(&self, cause: CloseCause) -> Option<(Transition, Charge)> {
        if !cause_valid(&cause) {
            return None;
        }
        let notices = if asks_fallback(self.config.role, &cause) {
            2
        } else {
            1
        };
        Some((Transition::TransportClosed(cause), self.plus_upper(notices)))
    }

    // Early data (RFC 9114 section 7.2.4.2, RFC 9001 section 4.6.2).

    /// `CoreStep.earlyOutcome`. A rejection replaces every queued command
    /// with the provider barrier, or with shutdown when no epoch is left.
    fn prepare_early(&self, epoch: u64, accepted: bool) -> Option<(Transition, Charge)> {
        if !(client(&self.config.role) & self.early_pending & (epoch == self.epoch)) {
            return None;
        }
        if accepted {
            return Some((Transition::EarlyAccepted, self.charge));
        }
        // The barrier or shutdown replaces the queued commands; the owed
        // decoder feedback keeps its reservation.
        let charge = Charge {
            application: 0,
            application_items: 0,
            mandatory: 1 + self.feedback.len() as u64,
            upper: self.charge.upper,
            upper_items: self.charge.upper_items,
        };
        if self.epoch == u64::MAX {
            let charge = Charge {
                upper: self.charge.upper + 1,
                upper_items: self.charge.upper_items + 1,
                ..charge
            };
            return Some((Transition::EarlyExhausted, charge));
        }
        Some((Transition::EarlyRejected, charge))
    }

    /// `CoreStep.earlyRestarted`: the provider retired the rejected attempt;
    /// start over in the new epoch. Only a client restarts, and a client's
    /// rows hold no request yet, so no cancellation is reported.
    fn prepare_restarted(&self, old: u64, new: u64) -> Option<(Transition, Charge)> {
        if old == u64::MAX {
            return None;
        }
        let pending = holds_stream(&self.restart_pending, new);
        if !((old == self.epoch) & pending & (new == old + 1)) {
            return None;
        }
        if !self.discard_taken(old, new) {
            return None;
        }
        let charge = Charge {
            application: 0,
            application_items: 0,
            mandatory: 0,
            upper: self.charge.upper,
            upper_items: self.charge.upper_items,
        };
        Some((Transition::Restarted(new), charge))
    }

    // Commit: make the transition `prepare` decided.

    /// Makes `transition`. `prepare` decided it for the current state and
    /// `reserve` found room for its output, so every push succeeds.
    fn commit(&mut self, transition: Transition) {
        match transition {
            Transition::Nothing => {}
            Transition::Capacity(capacity) => self.decoder_capacity = capacity,
            Transition::EncoderCapacity { stream, capacity } => {
                self.encoder_capacity = capacity;
                self.command(Lower::Encoder {
                    stream,
                    instruction: EncoderInstruction::SetCapacity(capacity),
                });
            }
            Transition::RequestCritical(kind) => self.request_critical(kind),
            Transition::RequestStartup(kind) => {
                self.request_critical(kind);
                self.flush_feedback();
            }
            Transition::Flush => self.flush_feedback(),
            Transition::Allocate(request) => {
                self.set_pending(request);
                self.spend_ticket();
                self.command(Lower::RequestOpen(request));
            }
            Transition::Abandon { direction, stream } => {
                self.clear_available(direction);
                self.command(Lower::Reset {
                    stream,
                    error: Error::NoError,
                });
            }
            Transition::Retire(at) => self.retire(at),
            Transition::Startup { critical, stream } => {
                self.startup(critical, stream);
                self.flush_feedback();
            }
            Transition::Allocated { request, stream } => {
                self.complete_allocation(request.direction, stream);
                self.notify(Upper::Allocated { request, stream });
            }
            Transition::StartupFailed(reason) => self.startup_failed(reason),
            Transition::AllocationFailed { request, reason } => {
                self.clear_pending(request.direction);
                self.notify(Upper::AllocationFailed { request, reason });
            }
            Transition::PeerRow { stream, bidi } => self.peer_row(stream, bidi),
            Transition::PeerRejected(stream) => {
                self.peer_row(stream, true);
                let at = self.rows.len() - 1;
                let (row, plan) = rejection(self.rows.get(at), self.config.decoder_required);
                self.reject(at, stream, row, plan);
            }
            Transition::Feedback {
                at,
                decoder,
                stream,
            } => {
                erase_owed(&mut self.feedback, at);
                let _ = self
                    .lower
                    .push_back(Lower::StreamCancel { decoder, stream });
            }
            Transition::Goaway { stream, bound } => {
                self.sent_goaway = Some(bound);
                self.command(Lower::Goaway { stream, bound });
                if self.is_server() {
                    self.reject_from(bound);
                }
            }
            Transition::IncreasePush { stream, push } => {
                self.sent_maximum_push = Some(push);
                self.command(Lower::MaxPushId { stream, push });
            }
            Transition::PushCancelled { at, push } => self.cancel_remembered(at, push),
            Transition::SectionRequired { at, row } => self.rows.set(at, row),
            Transition::SectionPrefix { at, row } => self.rows.set(at, row),
            Transition::TooLarge {
                at,
                stream,
                row,
                abandon,
            } => self.too_large(at, stream, row, abandon),
            Transition::Truncated { at, row } => {
                self.rows.set(at, row);
                self.connection_error(Error::Frame);
            }
            Transition::ConnectionError(error) => self.connection_error(error),
            Transition::Typed {
                at,
                stream,
                kind,
                stop,
            } => self.set_type(at, stream, kind, stop),
            Transition::CountUnknown(length) => self.unknown_bytes += length,
            Transition::StopReceiving(at) => self.stop_receiving(at),
            Transition::RequestStop {
                at,
                stream,
                row,
                reset,
                code,
            } => self.request_stop(at, stream, row, reset, code),
            Transition::Cancel {
                at,
                stream,
                row,
                reset,
                notify,
                abandon,
            } => self.cancel(at, stream, row, reset, notify, abandon),
            Transition::Abort {
                at,
                stream,
                row,
                abandon,
            } => self.abort(at, stream, row, abandon),
            Transition::StopReading {
                at,
                stream,
                row,
                abandon,
            } => self.stop_reading(at, stream, row, abandon),
            Transition::Reject {
                at,
                stream,
                row,
                plan,
            } => self.reject(at, stream, row, plan),
            Transition::Settings { at, row, values } => {
                self.rows.set(at, row);
                self.settings_received = true;
                self.peer_settings = values;
            }
            Transition::PeerGoaway(bound) => {
                self.peer_goaway = Some(bound);
                self.notify(Upper::Goaway(bound));
            }
            Transition::PeerMaxPush(push) => self.peer_maximum_push = Some(push),
            Transition::Tick(now) => self.now = now,
            Transition::Activity => self.last_activity = self.now,
            Transition::EarlyAccepted => {
                self.early_pending = false;
                self.early_accepted = true;
            }
            Transition::EarlyExhausted => {
                self.closed = true;
                self.early_pending = false;
                self.clear_lower();
                self.command(Lower::Shutdown(CloseCause::LocalExhaustion));
                self.notify(Upper::Closed(CloseCause::LocalExhaustion));
            }
            Transition::EarlyRejected => {
                let next = self.epoch + 1;
                self.early_pending = false;
                self.restart_pending = Some(next);
                self.clear_lower();
                self.command(Lower::DiscardEarly {
                    old: self.epoch,
                    new: next,
                });
            }
            Transition::Restarted(new) => self.restart(new),
            Transition::Keepalive => self.command(Lower::Keepalive),
            Transition::IdleClose => {
                self.closed = true;
                self.notify(Upper::Closed(CloseCause::IdleTimeout));
                if client(&self.config.role) {
                    self.notify(Upper::NewConnection);
                }
            }
            Transition::TransportClosed(cause) => {
                let fallback = asks_fallback(self.config.role, &cause);
                self.closed = true;
                self.notify(Upper::Closed(cause));
                if fallback {
                    self.notify(Upper::Fallback);
                }
            }
            Transition::OriginInvalid => {
                self.origin_usable = false;
                self.notify(Upper::NewConnection);
            }
            Transition::Fallback => self.notify(Upper::Fallback),
            Transition::Drain { lower, upper } => self.drain(lower, upper),
        }
    }

    // Queues. `reserve` found room for every push a transition makes.

    fn command(&mut self, out: Lower) {
        self.charge_command(&out);
        let _ = self.lower.push_back(out);
    }

    fn command_first(&mut self, out: Lower) {
        self.charge_command(&out);
        let _ = self.lower.push_front(out);
    }

    /// Adds a queued command's charge.
    fn charge_command(&mut self, out: &Lower) {
        let cost = lower_charge(out, self.config.settings_count);
        if mandatory(out) {
            self.charge.mandatory += cost;
        } else {
            self.charge.application += cost;
            self.charge.application_items += 1;
        }
    }

    fn notify(&mut self, up: Upper) {
        self.charge.upper += 1;
        self.charge.upper_items += 1;
        let _ = self.upper.push_back(up);
    }

    /// Forgets every queued command. Owed feedback keeps its charge.
    fn clear_lower(&mut self) {
        self.lower.clear();
        self.charge.application = 0;
        self.charge.application_items = 0;
        self.charge.mandatory = self.feedback.len() as u64;
    }

    /// The provider took the first `lower` commands and the application
    /// the first `upper` notifications.
    fn drain(&mut self, lower: usize, upper: usize) {
        self.charge = self.drained(lower, upper);
        let mut k = 0;
        while k < lower {
            let _ = self.lower.pop_front();
            k += 1;
        }
        let mut k = 0;
        while k < upper {
            let _ = self.upper.pop_front();
            k += 1;
        }
    }

    /// RFC 9114 section 8: a connection error closes every stream
    /// (`connectionError`).
    fn connection_error(&mut self, error: Error) {
        self.closed = true;
        self.command(Lower::Close(error));
        let code = error.code();
        self.notify(Upper::Closed(CloseCause::Application(code)));
    }

    /// `requestCritical`: ask for a critical stream ahead of queued output.
    fn request_critical(&mut self, kind: Critical) {
        let request = OpenRequest {
            epoch: self.epoch,
            ticket: kind.ticket(),
            direction: Direction::Uni,
        };
        self.opening = Some(request);
        self.command_first(Lower::RequestOpen(request));
    }

    /// `startup`: the critical stream is open; queue its stream type, and
    /// the control stream's SETTINGS, ahead of everything queued.
    fn startup(&mut self, kind: Critical, stream: u64) {
        self.opening = None;
        match kind {
            Critical::Control => {
                self.local_control = Some(stream);
                self.add_local(stream, Kind::Control, true);
                self.command_first(Lower::Settings { stream });
                self.command_first(Lower::Prefix {
                    stream,
                    critical: Critical::Control,
                });
            }
            Critical::Encoder => {
                self.local_encoder = Some(stream);
                self.add_local(stream, Kind::Encoder, false);
                self.command(Lower::Prefix {
                    stream,
                    critical: Critical::Encoder,
                });
            }
            Critical::Decoder => {
                self.local_decoder = Some(stream);
                self.add_local(stream, Kind::Decoder, false);
                self.command(Lower::Prefix {
                    stream,
                    critical: Critical::Decoder,
                });
            }
        }
    }

    /// The row of a local critical stream: sending only.
    fn add_local(&mut self, stream: u64, kind: Kind, settings_seen: bool) {
        let _ = self.rows.push(
            stream,
            Row {
                kind,
                local: true,
                receiving_open: false,
                sending_open: true,
                settings_seen,
                peer_asked_rejected: false,
                receiving_abandoned: false,
                cancellation_notified: false,
                decoding_abandoned: false,
                pending: Pending::Empty,
                sending: Sending::Initial,
            },
        );
    }

    /// `startupFailed`.
    fn startup_failed(&mut self, reason: OpenFailure) {
        self.opening = None;
        match reason {
            OpenFailure::Exhausted => self.connection_error(Error::NoError),
            OpenFailure::Closed => {
                self.closed = true;
                self.notify(Upper::Closed(CloseCause::ProviderClosed));
            }
        }
    }

    /// The application's request waits in its direction's slot.
    fn set_pending(&mut self, request: OpenRequest) {
        match request.direction {
            Direction::Bidi => self.application_bidi = Some(request),
            Direction::Uni => self.application_uni = Some(request),
        }
    }

    /// The next ticket, or every ticket spent after the last one.
    fn spend_ticket(&mut self) {
        if self.next_ticket == u64::MAX {
            self.tickets_spent = true;
        } else {
            self.next_ticket += 1;
        }
    }

    /// The allocation's result slot is free again.
    fn clear_available(&mut self, direction: Direction) {
        match direction {
            Direction::Bidi => self.available_bidi = None,
            Direction::Uni => self.available_uni = None,
        }
    }

    /// The pending request has an answer.
    fn clear_pending(&mut self, direction: Direction) {
        match direction {
            Direction::Bidi => self.application_bidi = None,
            Direction::Uni => self.application_uni = None,
        }
    }

    /// The pending request completed with `stream`, which waits unclaimed.
    fn complete_allocation(&mut self, direction: Direction, stream: u64) {
        match direction {
            Direction::Bidi => {
                self.application_bidi = None;
                self.available_bidi = Some(stream);
            }
            Direction::Uni => {
                self.application_uni = None;
                self.available_uni = Some(stream);
            }
        }
    }

    /// A new peer row (`peerOpen`): a request stream, or a unidirectional
    /// stream whose type has not arrived.
    fn peer_row(&mut self, stream: u64, bidi: bool) {
        if bidi {
            let _ = self.rows.push(
                stream,
                Row {
                    kind: Kind::Request,
                    local: false,
                    receiving_open: true,
                    sending_open: true,
                    settings_seen: false,
                    peer_asked_rejected: false,
                    receiving_abandoned: false,
                    cancellation_notified: false,
                    decoding_abandoned: false,
                    pending: Pending::Empty,
                    sending: Sending::Initial,
                },
            );
            self.peer_bidi += 1;
        } else {
            let _ = self.rows.push(
                stream,
                Row {
                    kind: Kind::Prefix,
                    local: false,
                    receiving_open: true,
                    sending_open: false,
                    settings_seen: false,
                    peer_asked_rejected: false,
                    receiving_abandoned: false,
                    cancellation_notified: false,
                    decoding_abandoned: false,
                    pending: Pending::Empty,
                    sending: Sending::Initial,
                },
            );
            self.peer_uni += 1;
        }
    }

    /// The row at `at` gets its stream type (`peerPrefix`); a critical
    /// type names the peer's stream, and an unknown one may be stopped.
    fn set_type(&mut self, at: usize, stream: u64, kind: Kind, stop: bool) {
        let row = self.rows.get(at);
        self.rows.set(at, Row { kind, ..row });
        match kind {
            Kind::Control => self.peer_control = Some(stream),
            Kind::Encoder => self.peer_encoder = Some(stream),
            Kind::Decoder => self.peer_decoder = Some(stream),
            _ => {}
        }
        if stop {
            self.command(Lower::Stop {
                stream,
                error: Error::StreamCreation,
            });
        }
    }

    /// `receiveStop` on a request row: the row's sending half ends, and a
    /// RESET_STREAM goes out when it was open.
    fn request_stop(&mut self, at: usize, stream: u64, row: Row, reset: bool, code: Error) {
        self.rows.set(at, row);
        if reset {
            self.command(Lower::Reset {
                stream,
                error: code,
            });
        }
    }

    /// `cancelStream` of a request row (`Transition::Cancel`).
    fn cancel(
        &mut self,
        at: usize,
        stream: u64,
        row: Row,
        reset: bool,
        notify: bool,
        abandon: bool,
    ) {
        self.rows.set(at, row);
        if reset {
            self.command(Lower::Reset {
                stream,
                error: Error::RequestIncomplete,
            });
        }
        if abandon {
            self.owe_cancellation(stream);
        }
        if notify {
            self.notify(Upper::Cancelled {
                stream,
                error: Error::RequestIncomplete,
                retry: self.config.idempotent_empty,
            });
        }
    }

    /// `receiveReset` of a server's request row (`Transition::Abort`).
    fn abort(&mut self, at: usize, stream: u64, row: Row, abandon: bool) {
        self.rows.set(at, row);
        if abandon {
            self.owe_cancellation(stream);
        }
        self.notify(Upper::RequestAborted(stream));
    }

    /// `abandon`: the decoder owes a Stream Cancellation for `stream`. It is
    /// charged to the mandatory budget until it is sent.
    fn owe_cancellation(&mut self, stream: u64) {
        self.charge.mandatory += 1;
        let _ = self.feedback.push_back(stream);
    }

    /// `flushFeedback`: with the decoder stream open, every owed Stream
    /// Cancellation is queued in order. Each keeps the reservation it held
    /// while owed, so the charge does not change.
    fn flush_feedback(&mut self) {
        match self.local_decoder {
            Some(decoder) => move_feedback(&mut self.feedback, &mut self.lower, decoder),
            None => {}
        }
    }

    /// `cancelRequest` on the row at `at` (`cancelStream` with
    /// H3_REQUEST_REJECTED): RESET_STREAM and STOP_SENDING for the open
    /// halves, the owed Stream Cancellation when `abandon`, and the notice
    /// when `notify`; the request was not processed, so it may be retried.
    fn reject(&mut self, at: usize, stream: u64, row: Row, plan: Rejection) {
        self.rows.set(at, row);
        if plan.reset {
            self.command(Lower::Reset {
                stream,
                error: Error::RequestRejected,
            });
        }
        if plan.stop {
            self.command(Lower::Stop {
                stream,
                error: Error::RequestRejected,
            });
        }
        if plan.abandon {
            self.owe_cancellation(stream);
        }
        if plan.notify {
            self.notify(Upper::Cancelled {
                stream,
                error: Error::RequestRejected,
                retry: true,
            });
        }
    }

    /// GOAWAY's rejections on a server (`sendGoaway`): every request row at
    /// or above `bound`, in the spec's order, rejected as `cancelRequest`
    /// rejects one. A rejection changes only its own row, so the rows the
    /// loop has yet to visit are as `prepare` saw them.
    fn reject_from(&mut self, bound: u64) {
        let mut at = 0;
        let count = self.rows.len();
        while at < count {
            let found = self.rows.get(at);
            let stream = self.rows.id(at);
            if is_request(&found.kind) & (bound <= stream) {
                let (row, plan) = rejection(found, self.config.decoder_required);
                self.reject(at, stream, row, plan);
            }
            at += 1;
        }
    }

    /// `stopReading` on the row at `at`: it stops receiving, the decoder owes
    /// a Stream Cancellation when `abandon`, and STOP_SENDING with
    /// H3_NO_ERROR goes out (RFC 9114 section 4.1.1).
    fn stop_reading(&mut self, at: usize, stream: u64, row: Row, abandon: bool) {
        self.rows.set(at, row);
        if abandon {
            self.owe_cancellation(stream);
        }
        self.command(Lower::Stop {
            stream,
            error: Error::NoError,
        });
    }

    /// `oversizedHeaders` on the request row at `at`: the decoder owes a
    /// Stream Cancellation when `abandon`, then the 431 response, FIN, and
    /// STOP_SENDING with H3_NO_ERROR go out (RFC 9114 section 4.2.2).
    fn too_large(&mut self, at: usize, stream: u64, row: Row, abandon: bool) {
        self.rows.set(at, row);
        if abandon {
            self.owe_cancellation(stream);
        }
        self.command(Lower::Status {
            stream,
            status: Status::FieldsTooLarge,
        });
        self.command(Lower::Finish(stream));
        self.command(Lower::Stop {
            stream,
            error: Error::NoError,
        });
    }

    /// The row at `at` stops receiving.
    fn stop_receiving(&mut self, at: usize) {
        let row = self.rows.get(at);
        self.rows.set(
            at,
            Row {
                receiving_open: false,
                ..row
            },
        );
    }

    /// Cancels the push at `at`, or remembers `push` as a new cancelled
    /// push first seen now (`putPush` with `cancelled`).
    fn cancel_remembered(&mut self, at: Option<usize>, push: u64) {
        match at {
            Some(at) => {
                let found = self.pushes.get(at);
                self.pushes.set(
                    at,
                    Push {
                        cancelled: true,
                        ..found
                    },
                );
            }
            None => {
                let _ = self.pushes.push(
                    push,
                    Push {
                        cancelled: true,
                        first_seen: self.now,
                    },
                );
            }
        }
    }

    /// Forgets the row at `at` and its counts.
    fn retire(&mut self, at: usize) {
        let stream = self.rows.id(at);
        self.rows.remove(at);
        let peer = stream % 2 == self.peer_parity();
        let bidi = stream % 4 < 2;
        if peer & bidi {
            self.peer_bidi -= 1;
        }
        if peer & !bidi {
            self.peer_uni -= 1;
        }
    }

    /// `earlyRestarted`: everything but the clock, the origin's usability
    /// and the queued notifications starts over in epoch `new`.
    fn restart(&mut self, new: u64) {
        self.epoch = new;
        self.restart_pending = None;
        self.early_pending = false;
        self.early_attempted = false;
        self.early_accepted = false;
        self.rows.clear();
        self.feedback.clear();
        self.clear_lower();
        self.peer_bidi = 0;
        self.peer_uni = 0;
        self.unknown_bytes = 0;
        self.opening = None;
        self.application_bidi = None;
        self.application_uni = None;
        self.available_bidi = None;
        self.available_uni = None;
        self.next_ticket = 3;
        self.tickets_spent = false;
        self.local_control = None;
        self.local_encoder = None;
        self.local_decoder = None;
        self.peer_control = None;
        self.peer_encoder = None;
        self.peer_decoder = None;
        self.peer_settings = PeerSettings {
            fields: None,
            table: 0,
            blocked: 0,
        };
        self.settings_received = false;
        self.peer_goaway = None;
        self.peer_maximum_push = None;
        self.sent_goaway = None;
        self.sent_maximum_push = None;
        self.insert_count = 0;
        self.decoder_capacity = 0;
        self.encoder_capacity = 0;
        self.pushes.clear();
    }
}
