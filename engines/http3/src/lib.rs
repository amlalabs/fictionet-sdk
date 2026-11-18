#![no_std]
//! One HTTP/3 connection endpoint over a QUIC stream provider (RFC 9114,
//! with the stream rules of RFC 9000), written transition by transition
//! from `CoreStep` in `engines/http3/verification/Http3EngineSpec.lean`.
//! No I/O: the provider and the application hand the engine one event at a
//! time; the engine queues provider commands (`Lower`) and application
//! notifications (`Upper`) for them to take.
//!
//! This is the connection core: control and QPACK stream startup, local
//! stream allocation, peer stream admission and stream types, unknown
//! streams, terminal stream callbacks on the streams it admits, row
//! retirement, early-data outcome and restart, timers, and every kind of
//! connection closure. Events of the spec this engine does not take yet
//! (frames, field sections, QPACK instructions, messages and push) have no
//! `Event` variant.
//!
//! Each event is taken in the spec's two stages (`Engine.submit`): `prepare`
//! decides the transition and what it queues, without changing anything;
//! the queued outputs are charged against the configured `Capacity` exactly
//! as `Output.reserve` charges them; only then does `apply` change the
//! state. A refused event changes nothing, and `handle` says why
//! (`Output.refusal`). `drive` is the spec's scheduler (`dispatch`): it
//! starts the control stream and picks the finished row to retire.
//!
//! State is fixed by the types: at most `ROWS` stream rows, `LOWER` queued
//! provider commands and `UPPER` queued notifications, and `new` refuses a
//! configuration whose credits and capacities they cannot hold, so no push
//! is ever refused. Nothing allocates after `new`, and no event carries
//! bytes: unknown stream data is counted by length and stays with the
//! provider.

// The shapes Aeneas translates without axioms: `&` and `|` in place of the
// short-circuit forms, `match` in place of `?` and the `Option` helpers.
#![allow(
    clippy::collapsible_if,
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
    clippy::single_match
)]

#[cfg(test)]
extern crate std;

mod rows;
#[cfg(test)]
mod tests;

use fictionet_core::{Deque, Queue};
pub use rows::Rows;

/// The largest variable-length integer, 2^62 - 1 (RFC 9000 section 16).
pub const VARINT_MAX: u64 = (1 << 62) - 1;

/// The largest application or transport error code a provider reports: the
/// codes below 2^62 (RFC 9000 sections 19.4, 19.5 and 19.19).
pub const CODE_BOUND: u64 = 1 << 62;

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
    Finish(u64),
    Reset {
        stream: u64,
        error: Error,
    },
    Stop {
        stream: u64,
        error: Error,
    },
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
    GracefulClose,
    AbortConnection,
    TransportClosed(CloseCause),
    OriginInvalid,
    ServiceUnavailable,
    /// The provider took the first `lower` commands and the application
    /// the first `upper` notifications (`drain`).
    Drain {
        lower: u64,
        upper: u64,
    },
}

/// A chance the driver offers the engine (`Opportunity` in the spec): room
/// in the provider's or the application's outlet, a service turn, or a
/// chance to resume one stream or expire one push.
#[derive(Clone, Copy, Debug)]
pub enum Opportunity {
    Lower(u64),
    Upper(u64),
    Service,
    Resume {
        stream: u64,
        duplicates: bool,
        excess: bool,
        repair: bool,
    },
    Expire(u64),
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
/// QPACK sections, and of commands the engine owes on its own account.
#[derive(Clone, Copy, Debug)]
pub struct Capacity {
    pub lower: u64,
    pub upper: u64,
    pub outstanding: u64,
    pub mandatory: u64,
}

/// The configuration (`Config` in the spec). The local SETTINGS are the
/// owner's: the engine names them in `Lower::Settings` and needs only how
/// many there are, whether they advertise a dynamic table, and the field
/// section size they advertise.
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
}

/// What the connection's setup decided about early data.
#[derive(Clone, Copy, Debug)]
pub struct Setup {
    pub early_attempted: bool,
    pub early_accepted: bool,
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

/// A command the provider may take before the control stream exists
/// (`StartupOutput`).
fn startup_output(out: &Lower) -> bool {
    match out {
        Lower::RequestOpen(_) => true,
        Lower::DiscardEarly { .. } => true,
        Lower::Shutdown(_) => true,
        Lower::Close(_) => true,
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
fn quiet_kind(kind: Kind) -> bool {
    match kind {
        Kind::Prefix => true,
        Kind::PushPrefix => true,
        Kind::Ignored => true,
        _ => false,
    }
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
    rows: Table<u64, Row, ROWS>,
    lower: Deque<Lower, LOWER>,
    upper: Queue<Upper, UPPER>,
    // Counts the spec computes from the rows.
    peer_bidi: u64,
    peer_uni: u64,
    /// Rows of kind `Request`.
    messages: u64,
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
}

impl<const ROWS: usize, const LOWER: usize, const UPPER: usize> Http3<ROWS, LOWER, UPPER> {
    /// A connection in the spec's initial state, or `None` when the
    /// configuration breaks `ConfigValid`.
    pub fn new(config: Config, setup: Setup) -> Option<Self> {
        if !Self::config_ok(&config) {
            return None;
        }
        let early_pending = client(&config.role) & setup.early_attempted & !setup.early_accepted;
        Some(Self {
            closed: false,
            restart_pending: None,
            early_pending,
            now: 0,
            last_activity: 0,
            config,
            rows: Table::new(),
            lower: Deque::new(),
            upper: Queue::new(),
            peer_bidi: 0,
            peer_uni: 0,
            messages: 0,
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

    /// Takes one event: `true` when it is a transition of the spec and the
    /// state moved, `false` when the event is refused and nothing changed.
    pub fn handle(&mut self, event: Event) -> bool {
        if !self.ready(&event) {
            return false;
        }
        self.dispatch(event)
    }

    /// The live connection takes this event now (`InputReady`), with room
    /// for the two commands and two notifications any transition queues.
    fn ready(&self, event: &Event) -> bool {
        if self.closed {
            return false;
        }
        if self.lower.len() > LOWER {
            return false;
        }
        if self.upper.len() > UPPER {
            return false;
        }
        let room = (LOWER - self.lower.len() >= 2) & (UPPER - self.upper.len() >= 2);
        if !room {
            return false;
        }
        match self.restart_pending {
            Some(_) => match event {
                Event::EarlyRestarted { .. } => true,
                Event::TransportClosed(_) => true,
                Event::AbortConnection => true,
                _ => false,
            },
            None => {
                let peer_input = match event {
                    Event::PeerOpen(_) => true,
                    Event::Prefix { .. } => true,
                    Event::Finish(_) => true,
                    Event::Reset { .. } => true,
                    Event::Stop { .. } => true,
                    _ => false,
                };
                !peer_input | !client(&self.config.role) | !self.early_pending
            }
        }
    }

    fn dispatch(&mut self, event: Event) -> bool {
        match event {
            Event::SendOpportunity => {
                self.request_startup();
                true
            }
            Event::OpenQpack(kind) => self.open_qpack(kind),
            Event::Allocate(direction) => self.allocate(direction),
            Event::AbandonAllocation { direction, stream } => {
                self.abandon_allocation(direction, stream)
            }
            Event::RetireStream(stream) => self.retire_stream(stream),
            Event::Opened { request, stream } => self.opened(request, stream),
            Event::OpenFailed { request, reason } => self.open_failed(request, reason),
            Event::PeerOpen(stream) => self.peer_open(stream),
            Event::Prefix {
                stream,
                kind,
                stop_unknown,
            } => self.prefix(stream, kind, stop_unknown),
            Event::UnknownData { stream, length } => self.unknown_data(stream, length),
            Event::Finish(stream) => self.finish(stream),
            Event::Reset { stream, error } => self.reset(stream, error),
            Event::Stop { stream, error } => self.stop(stream, error),
            Event::Tick(now) => self.tick(now),
            Event::TransportActivity => {
                self.last_activity = self.now;
                true
            }
            Event::EarlyOutcome { epoch, accepted } => self.early_outcome(epoch, accepted),
            Event::EarlyRestarted { old, new } => self.early_restarted(old, new),
            Event::Excessive => self.excessive(),
            Event::Keepalive => self.keepalive(),
            Event::IdleClose => self.idle_close(),
            Event::GracefulClose => false,
            Event::AbortConnection => {
                self.connection_error(Error::NoError);
                true
            }
            Event::TransportClosed(cause) => self.transport_closed(cause),
            Event::OriginInvalid => {
                self.origin_usable = false;
                self.notify(Upper::NewConnection);
                true
            }
            Event::ServiceUnavailable => {
                self.notify(Upper::Fallback);
                true
            }
        }
    }

    /// The next provider command, when the provider may take it: before
    /// the control stream exists only stream requests and closure leave a
    /// live connection (the spec's `drain` of one command).
    pub fn pop_lower(&mut self) -> Option<Lower> {
        let startup = match queued(&self.lower, 0) {
            Some(out) => startup_output(&out),
            None => return None,
        };
        if !(self.closed | holds_some(&self.local_control) | startup) {
            return None;
        }
        self.lower.pop_front()
    }

    /// The next notification (the spec's `drain` of one notification).
    pub fn pop_upper(&mut self) -> Option<Upper> {
        self.upper.pop()
    }

    /// Whether the connection has closed.
    pub fn is_closed(&self) -> bool {
        self.closed
    }

    // Queues. `ready` reserved room for every push a transition makes.

    fn command(&mut self, out: Lower) {
        let _ = self.lower.push_back(out);
    }

    fn command_first(&mut self, out: Lower) {
        let _ = self.lower.push_front(out);
    }

    fn notify(&mut self, up: Upper) {
        let _ = self.upper.push(up);
    }

    /// RFC 9114 section 8: a connection error closes every stream
    /// (`connectionError`).
    fn connection_error(&mut self, error: Error) {
        self.closed = true;
        self.command(Lower::Close(error));
        let code = error.code();
        self.notify(Upper::Closed(CloseCause::Application(code)));
    }

    // Rows.

    fn find(&self, stream: u64) -> Option<usize> {
        self.rows.find(&Id(stream))
    }

    /// No row holds `stream`.
    fn absent(&self, stream: u64) -> bool {
        match self.find(stream) {
            Some(_) => false,
            None => true,
        }
    }

    fn row(&self, stream: u64) -> Option<Row> {
        match self.find(stream) {
            Some(at) => match self.rows.get(at) {
                Some(row) => Some(*row),
                None => None,
            },
            None => None,
        }
    }

    /// Replaces the row of an existing stream (`putStream` on a known id).
    fn set_row(&mut self, stream: u64, row: Row) {
        match self.find(stream) {
            Some(at) => match self.rows.get_mut(at) {
                Some(value) => *value = row,
                None => {}
            },
            None => {}
        }
    }

    fn has_vacancy(&self) -> bool {
        match self.rows.vacant() {
            Some(_) => true,
            None => false,
        }
    }

    /// Adds a new row; the caller found a vacant row first.
    fn add_row(&mut self, stream: u64, row: Row) {
        let _ = self.rows.insert(stream, row);
    }

    fn is_server(&self) -> bool {
        !client(&self.config.role)
    }

    // Startup (RFC 9114 sections 6.2.1 and 7.2.4.2, RFC 9204 section 4.2).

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

    /// `requestStartup` with `flushFeedback`: ask for the control stream
    /// once nothing else is being opened. No decoder feedback is owed
    /// before field sections are taken, so the feedback flush is empty.
    fn request_startup(&mut self) {
        let busy = holds_any_request(&self.opening) | holds_any_request(&self.application_uni);
        if busy {
            return;
        }
        if !holds_some(&self.local_control) {
            self.request_critical(Critical::Control);
        }
    }

    /// `CoreStep.openQpack`.
    fn open_qpack(&mut self, kind: Critical) -> bool {
        let valid = is_qpack(&kind)
            & holds_some(&self.local_control)
            & self.missing(kind)
            & !holds_any_request(&self.opening)
            & !holds_any_request(&self.application_uni);
        if !valid {
            return false;
        }
        self.request_critical(kind);
        true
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

    /// `startup`: the critical stream is open; queue its stream type, and
    /// the control stream's SETTINGS, ahead of everything queued.
    fn startup(&mut self, kind: Critical, stream: u64) {
        self.opening = None;
        match kind {
            Critical::Control => {
                self.local_control = Some(stream);
                self.add_row(
                    stream,
                    Row {
                        kind: Kind::Control,
                        local: true,
                        receiving_open: false,
                        sending_open: true,
                        settings_seen: true,
                    },
                );
                self.command_first(Lower::Settings { stream });
                self.command_first(Lower::Prefix {
                    stream,
                    critical: Critical::Control,
                });
            }
            Critical::Encoder => {
                self.local_encoder = Some(stream);
                self.add_row(
                    stream,
                    Row {
                        kind: Kind::Encoder,
                        local: true,
                        receiving_open: false,
                        sending_open: true,
                        settings_seen: false,
                    },
                );
                self.command(Lower::Prefix {
                    stream,
                    critical: Critical::Encoder,
                });
            }
            Critical::Decoder => {
                self.local_decoder = Some(stream);
                self.add_row(
                    stream,
                    Row {
                        kind: Kind::Decoder,
                        local: true,
                        receiving_open: false,
                        sending_open: true,
                        settings_seen: false,
                    },
                );
                self.command(Lower::Prefix {
                    stream,
                    critical: Critical::Decoder,
                });
            }
        }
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
    fn allocate(&mut self, direction: Direction) -> bool {
        let common = holds_some(&self.local_control)
            & !self.tickets_spent
            & !holds_any_request(&self.pending(direction))
            & !holds_some(&self.available(direction));
        let by_direction = match direction {
            Direction::Uni => {
                !holds_any_request(&self.opening)
                    & (!self.config.decoder_required | holds_some(&self.local_decoder))
            }
            Direction::Bidi => client(&self.config.role) & self.origin_usable,
        };
        if !(common & by_direction) {
            return false;
        }
        let request = OpenRequest {
            epoch: self.epoch,
            ticket: self.next_ticket,
            direction,
        };
        self.set_pending(request);
        self.spend_ticket();
        self.command(Lower::RequestOpen(request));
        true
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

    /// `CoreStep.abandonAllocation`.
    fn abandon_allocation(&mut self, direction: Direction, stream: u64) -> bool {
        let absent = self.absent(stream);
        if !(holds_stream(&self.available(direction), stream) & absent) {
            return false;
        }
        self.clear_available(direction);
        self.command(Lower::Reset {
            stream,
            error: Error::NoError,
        });
        true
    }

    /// `CoreStep.opened` (a critical stream) and `CoreStep.allocated` (an
    /// application stream).
    fn opened(&mut self, request: OpenRequest, stream: u64) -> bool {
        match critical_of_ticket(request.ticket) {
            Some(kind) => self.critical_opened(kind, request, stream),
            None => self.application_opened(request, stream),
        }
    }

    fn critical_opened(&mut self, kind: Critical, request: OpenRequest, stream: u64) -> bool {
        let valid = holds_request(&self.opening, &request)
            & (request.epoch == self.epoch)
            & is_uni(&request.direction)
            & self.missing(kind)
            & self.fresh_uni(stream)
            & self.has_vacancy();
        if !valid {
            return false;
        }
        if !self.dispatched(&request) {
            return false;
        }
        self.startup(kind, stream);
        true
    }

    fn application_opened(&mut self, request: OpenRequest, stream: u64) -> bool {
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
            return false;
        }
        if !self.dispatched(&request) {
            return false;
        }
        self.complete_allocation(direction, stream);
        self.notify(Upper::Allocated { request, stream });
        true
    }

    /// `CoreStep.openFailed` (a critical stream, `startupFailed`) and
    /// `CoreStep.allocationFailed`.
    fn open_failed(&mut self, request: OpenRequest, reason: OpenFailure) -> bool {
        if holds_request(&self.opening, &request) & (request.epoch == self.epoch) {
            if !self.dispatched(&request) {
                return false;
            }
            self.opening = None;
            match reason {
                OpenFailure::Exhausted => self.connection_error(Error::NoError),
                OpenFailure::Closed => {
                    self.closed = true;
                    self.notify(Upper::Closed(CloseCause::ProviderClosed));
                }
            }
            return true;
        }
        let direction = request.direction;
        let valid = holds_request(&self.pending(direction), &request)
            & (request.epoch == self.epoch)
            & (request.ticket >= 3);
        if !valid {
            return false;
        }
        if !self.dispatched(&request) {
            return false;
        }
        self.clear_pending(direction);
        self.notify(Upper::AllocationFailed { request, reason });
        true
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

    // Peer streams (RFC 9114 sections 6.1 and 6.2, RFC 9000 section 4.6).

    /// `CoreStep.peerOpen`.
    fn peer_open(&mut self, stream: u64) -> bool {
        let peer_parity = self.peer_parity();
        let absent = self.absent(stream);
        let bidi = stream % 4 < 2;
        let credit = self.peer_credit(bidi);
        let valid = (stream <= VARINT_MAX) & (stream % 2 == peer_parity) & absent & credit;
        if !valid {
            return false;
        }
        if stream % 4 == 1 {
            // A server-initiated bidirectional stream (section 6.1).
            self.connection_error(Error::StreamCreation);
            return true;
        }
        if !self.has_vacancy() {
            return false;
        }
        if bidi {
            self.add_row(
                stream,
                Row {
                    kind: Kind::Request,
                    local: false,
                    receiving_open: true,
                    sending_open: true,
                    settings_seen: false,
                },
            );
            self.peer_bidi += 1;
            self.messages += 1;
        } else {
            self.add_row(
                stream,
                Row {
                    kind: Kind::Prefix,
                    local: false,
                    receiving_open: true,
                    sending_open: false,
                    settings_seen: false,
                },
            );
            self.peer_uni += 1;
        }
        true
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
    fn prefix(&mut self, stream: u64, kind: u64, stop_unknown: bool) -> bool {
        let found = match self.row(stream) {
            Some(row) => row,
            None => return false,
        };
        let waiting = match found.kind {
            Kind::Prefix => true,
            _ => false,
        };
        if !((kind <= VARINT_MAX) & found.receiving_open & waiting) {
            return false;
        }
        if kind == 0 {
            if holds_some(&self.peer_control) {
                self.connection_error(Error::StreamCreation);
            } else {
                self.set_row(
                    stream,
                    Row {
                        kind: Kind::Control,
                        ..found
                    },
                );
                self.peer_control = Some(stream);
            }
        } else if kind == 1 {
            if self.is_server() {
                self.connection_error(Error::StreamCreation);
            } else {
                self.set_row(
                    stream,
                    Row {
                        kind: Kind::PushPrefix,
                        ..found
                    },
                );
            }
        } else if kind == 2 {
            if holds_some(&self.peer_encoder) {
                self.connection_error(Error::StreamCreation);
            } else {
                self.set_row(
                    stream,
                    Row {
                        kind: Kind::Encoder,
                        ..found
                    },
                );
                self.peer_encoder = Some(stream);
            }
        } else if kind == 3 {
            if holds_some(&self.peer_decoder) {
                self.connection_error(Error::StreamCreation);
            } else {
                self.set_row(
                    stream,
                    Row {
                        kind: Kind::Decoder,
                        ..found
                    },
                );
                self.peer_decoder = Some(stream);
            }
        } else {
            self.set_row(
                stream,
                Row {
                    kind: Kind::Ignored,
                    ..found
                },
            );
            if stop_unknown {
                self.command(Lower::Stop {
                    stream,
                    error: Error::StreamCreation,
                });
            }
        }
        true
    }

    /// `CoreStep.ignored`: octets of an unknown stream type count toward
    /// H3_EXCESSIVE_LOAD at once (`receiveUnknown`, section 10.5).
    fn unknown_data(&mut self, stream: u64, length: u64) -> bool {
        let ignored = match self.row(stream) {
            Some(row) => match row.kind {
                Kind::Ignored => true,
                _ => false,
            },
            None => false,
        };
        if !ignored {
            return false;
        }
        if self.unknown_fits(length) {
            self.unknown_bytes += length;
        } else {
            self.connection_error(Error::ExcessiveLoad);
        }
        true
    }

    /// Whether `unknown_bytes + length <= maximum_unknown_bytes`.
    fn unknown_fits(&self, length: u64) -> bool {
        let maximum = self.config.maximum_unknown_bytes;
        if self.unknown_bytes > maximum {
            return false;
        }
        length <= maximum - self.unknown_bytes
    }

    /// `CoreStep.finish` (`receiveFinish`) on the streams this engine
    /// admits. FIN on a request stream needs message processing and is
    /// refused.
    fn finish(&mut self, stream: u64) -> bool {
        if !((stream <= VARINT_MAX) & receive_direction(self.config.role, stream)) {
            return false;
        }
        let found = match self.row(stream) {
            Some(row) => row,
            None => return true,
        };
        if !found.receiving_open {
            return true;
        }
        if critical_kind(found.kind) {
            self.connection_error(Error::ClosedCritical);
            return true;
        }
        if quiet_kind(found.kind) {
            self.set_row(
                stream,
                Row {
                    receiving_open: false,
                    ..found
                },
            );
            return true;
        }
        false
    }

    /// `CoreStep.reset` (`receiveReset`) on the streams this engine admits.
    fn reset(&mut self, stream: u64, error: Error) -> bool {
        let valid = (stream <= VARINT_MAX)
            & (error.code() <= VARINT_MAX)
            & receive_direction(self.config.role, stream);
        if !valid {
            return false;
        }
        let found = match self.row(stream) {
            Some(row) => row,
            None => return true,
        };
        if critical_kind(found.kind) {
            self.connection_error(Error::ClosedCritical);
            return true;
        }
        if quiet_kind(found.kind) {
            self.set_row(
                stream,
                Row {
                    receiving_open: false,
                    ..found
                },
            );
            return true;
        }
        false
    }

    /// `CoreStep.stop` (`receiveStop`) on the streams this engine admits.
    fn stop(&mut self, stream: u64, error: Error) -> bool {
        let valid = (stream <= VARINT_MAX)
            & (error.code() <= VARINT_MAX)
            & send_direction(self.config.role, stream);
        if !valid {
            return false;
        }
        let found = match self.row(stream) {
            Some(row) => row,
            None => return true,
        };
        if critical_kind(found.kind) {
            self.connection_error(Error::ClosedCritical);
            return true;
        }
        if quiet_kind(found.kind) {
            return true;
        }
        false
    }

    /// `CoreStep.retireStream`: forget a row both of whose halves ended.
    fn retire_stream(&mut self, stream: u64) -> bool {
        let at = match self.find(stream) {
            Some(at) => at,
            None => return false,
        };
        let found = match self.rows.get(at) {
            Some(row) => *row,
            None => return false,
        };
        let ignored = is_ignored(&found.kind);
        let valid = !found.receiving_open
            & !found.sending_open
            & !critical_kind(found.kind)
            & (self.is_server() | ignored);
        if !valid {
            return false;
        }
        let _ = self.rows.remove(at);
        self.forget_row(stream, found);
        true
    }

    /// The counts of a row that left the table.
    fn forget_row(&mut self, stream: u64, found: Row) {
        let peer = stream % 2 == self.peer_parity();
        let bidi = stream % 4 < 2;
        if peer & bidi {
            self.peer_bidi -= 1;
        }
        if peer & !bidi {
            self.peer_uni -= 1;
        }
        if is_request(&found.kind) {
            self.messages -= 1;
        }
    }

    /// The low bit of a peer-initiated stream identity.
    fn peer_parity(&self) -> u64 {
        if client(&self.config.role) { 1 } else { 0 }
    }

    // Time and closure (RFC 9114 sections 5 and 8).

    fn tick(&mut self, now: u64) -> bool {
        if now < self.now {
            return false;
        }
        self.now = now;
        true
    }

    /// `Excessive`: the unknown-octet allowance is exceeded.
    fn excessive(&mut self) -> bool {
        if self.config.maximum_unknown_bytes < self.unknown_bytes {
            self.connection_error(Error::ExcessiveLoad);
            return true;
        }
        false
    }

    /// Whether `last_activity + span <= now`.
    fn elapsed(&self, span: u64) -> bool {
        if self.last_activity > self.now {
            return false;
        }
        span <= self.now - self.last_activity
    }

    /// `CoreStep.keepalive`: a client waiting for a response keeps the
    /// connection alive near half the idle timeout.
    fn keepalive(&mut self) -> bool {
        let valid = client(&self.config.role)
            & (self.messages > 0)
            & self.elapsed(self.config.idle_timeout / 2);
        if !valid {
            return false;
        }
        self.command(Lower::Keepalive);
        true
    }

    /// `CoreStep.idleClose`: no message is open and the idle timeout has
    /// passed (`Drained`).
    fn idle_close(&mut self) -> bool {
        if !((self.messages == 0) & self.elapsed(self.config.idle_timeout)) {
            return false;
        }
        self.closed = true;
        self.notify(Upper::Closed(CloseCause::IdleTimeout));
        if client(&self.config.role) {
            self.notify(Upper::NewConnection);
        }
        true
    }

    /// `CoreStep.transportClosed` (`providerClosed`).
    fn transport_closed(&mut self, cause: CloseCause) -> bool {
        if !cause_valid(&cause) {
            return false;
        }
        let fallback = asks_fallback(self.config.role, &cause);
        self.closed = true;
        self.notify(Upper::Closed(cause));
        if fallback {
            self.notify(Upper::Fallback);
        }
        true
    }

    // Early data (RFC 9114 section 7.2.4.2, RFC 9001 section 4.6.2).

    /// `CoreStep.earlyOutcome`.
    fn early_outcome(&mut self, epoch: u64, accepted: bool) -> bool {
        if !(client(&self.config.role) & self.early_pending & (epoch == self.epoch)) {
            return false;
        }
        self.early_pending = false;
        if accepted {
            return true;
        }
        if self.epoch == u64::MAX {
            self.closed = true;
            self.lower.clear();
            self.command(Lower::Shutdown(CloseCause::LocalExhaustion));
            self.notify(Upper::Closed(CloseCause::LocalExhaustion));
            return true;
        }
        let next = self.epoch + 1;
        self.restart_pending = Some(next);
        self.lower.clear();
        self.command(Lower::DiscardEarly {
            old: self.epoch,
            new: next,
        });
        true
    }

    /// `CoreStep.earlyRestarted`: the provider retired the rejected attempt;
    /// start over in the new epoch. A rejected request would be reported
    /// here; this engine takes no requests, so a restart with one is refused.
    fn early_restarted(&mut self, old: u64, new: u64) -> bool {
        if old == u64::MAX {
            return false;
        }
        let pending = holds_stream(&self.restart_pending, new);
        if !((old == self.epoch) & pending & (new == old + 1) & (self.messages == 0)) {
            return false;
        }
        if !self.discard_taken(old, new) {
            return false;
        }
        self.epoch = new;
        self.restart_pending = None;
        self.early_pending = false;
        self.rows = Table::new();
        self.lower.clear();
        self.peer_bidi = 0;
        self.peer_uni = 0;
        self.messages = 0;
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
        true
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
