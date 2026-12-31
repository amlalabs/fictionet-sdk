#![no_std]
//! One HTTP/2 connection, client or server (RFC 9113), written rule by rule
//! from `crates/engines/http2/verification/Http2EngineSpec.lean`: the spec's
//! `Interface.State` is this engine's state and `Interface.advance` its
//! step. No I/O: the driver steps inputs and takes what the queues hold.
//!
//! All storage is allocated by the constructor and sized from the
//! configuration, so no step allocates:
//! - the stream table holds `stored_stream_limit` records;
//! - each output queue holds the spec's bound on pending descriptors
//!   (`Memory.Bounded`);
//! - received content lives in an arena of fixed chunks
//!   (`receive_buffer_limit` octets, plus two chunks per stored stream for
//!   the partly used chunks at each end);
//! - the octets notices carry (content, fields, SETTINGS entries) live in
//!   one ring of `queued_output_byte_limit` octets, in notice order;
//! - the fragments of an open field block live in a buffer of
//!   `field_block_limit` octets.
//!
//! Inputs handled so far: the connection's clock, timer and drains,
//! connection errors from the reader, PING, and the stream notices the
//! application asks for. The rest of the spec's `Interface.Input` comes
//! with the frame reader.

// The shapes Aeneas translates without axioms: `&` and `|` in place of the
// short-circuit forms, `match` in place of `?` and the `Option` helpers.
#![allow(
    clippy::collapsible_if,
    clippy::collapsible_else_if,
    clippy::manual_map,
    clippy::question_mark,
    clippy::needless_range_loop,
    clippy::manual_range_contains,
    clippy::len_without_is_empty,
    clippy::too_many_arguments,
    clippy::new_without_default,
    clippy::nonminimal_bool,
    clippy::implicit_saturating_sub,
    clippy::collapsible_match,
    clippy::redundant_pattern_matching,
    clippy::bool_comparison,
    clippy::match_like_matches_macro,
    clippy::single_match,
    clippy::manual_div_ceil,
    clippy::manual_memcpy,
    clippy::len_zero,
    clippy::manual_unwrap_or_default,
    clippy::manual_unwrap_or,
    clippy::ptr_arg
)]

extern crate alloc;

#[cfg(test)]
extern crate std;

mod fields;
pub mod hpack;
// Received DATA and field blocks are the first callers of the arena's
// append, drop_front and get.
mod octets;
mod ring;
mod send;
mod streams;
#[cfg(test)]
mod tests;

use alloc::vec;
use alloc::vec::Vec;
use fictionet_core::ByteRing;
use octets::Arena;
use ring::Ring;
use streams::{Place, Streams};

pub use fields::Declared;
pub use octets::CHUNK;
pub use streams::{INITIAL_WINDOW, Phase, State, Stream};

/// RFC 9113 sections 5.1.1 and 6.9.1: the largest window and stream
/// identifier, 2^31 - 1.
pub const MAX_WINDOW: u32 = 0x7fff_ffff;

/// RFC 9113 sections 6.7 and 10.5: PINGs of ours kept outstanding.
pub const PING_LIMIT: usize = 8;

/// The largest storage budgets a configuration may give (2^20): stored
/// stream records, queued output descriptors and outstanding SETTINGS frames.
pub const MAX_RECORDS: usize = 1_048_576;

/// The largest octet budgets a configuration may give (2^28): queued
/// output, receive buffer and field block. Every buffer is allocated at
/// setup. With these bounds both the content arena and the scratch buffer
/// for origin keys stay below 2^31 octets, addressable on a 32-bit target.
pub const MAX_OCTETS: u64 = 268_435_456;

/// RFC 9113 section 2.2.
#[derive(Clone, Copy)]
pub enum Role {
    Client,
    Server,
}

impl Role {
    pub fn server(self) -> bool {
        match self {
            Role::Server => true,
            Role::Client => false,
        }
    }
}

/// RFC 9113 section 7. Unknown codes keep their value.
#[derive(Clone, Copy, Debug)]
pub enum ErrorCode {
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
    Unknown(u32),
}

impl ErrorCode {
    /// An error code that can be sent: `Unknown` only for values RFC 9113
    /// does not define (`Http2.ErrorCode.valid`).
    pub fn valid(self) -> bool {
        match self {
            ErrorCode::Unknown(code) => 13 < code,
            _ => true,
        }
    }
}

/// RFC 9113 section 6.5.2: the values one endpoint has set, the spec's
/// `Settings`. `None` is the initial unlimited value.
#[derive(Clone, Copy, Debug)]
pub struct Settings {
    pub header_table_size: u32,
    pub enable_push: bool,
    pub max_concurrent_streams: Option<u32>,
    pub initial_window_size: u32,
    pub max_frame_size: u32,
    pub max_header_list_size: Option<u32>,
}

impl Settings {
    /// The initial values (RFC 9113 section 6.5.2).
    pub const fn initial() -> Settings {
        Settings {
            header_table_size: 4096,
            enable_push: true,
            max_concurrent_streams: None,
            initial_window_size: 65535,
            max_frame_size: 16384,
            max_header_list_size: None,
        }
    }

    /// Values a sender may set (`Settings.Valid`); the 32-bit limits hold
    /// by type.
    pub fn valid(&self) -> bool {
        (self.initial_window_size <= MAX_WINDOW)
            & (16384 <= self.max_frame_size)
            & (self.max_frame_size <= 0xff_ffff)
    }
}

/// What a connection is set up with: the spec's `Interface.Config`, less
/// the HPACK limits, which belong to the field block decoder.
pub struct Config<B> {
    pub role: Role,
    /// Our SETTINGS, sent first (RFC 9113 section 3.4).
    pub ours: Settings,
    /// Origins this server is authoritative for (RFC 9113 section 8.4).
    pub authorities: Vec<(B, B)>,
    pub rtt_milliseconds: u64,
    /// Allowance beyond the round trip for the peer to process SETTINGS
    /// (RFC 9113 section 6.5.3).
    pub settings_processing_milliseconds: u64,
    pub reserved_stream_limit: u64,
    /// Pending output descriptors a local call may leave (section 10.5).
    pub queued_output_limit: usize,
    pub outstanding_settings_limit: usize,
    pub field_block_limit: u64,
    pub stored_stream_limit: usize,
    pub receive_buffer_limit: u64,
    pub queued_output_byte_limit: u64,
}

/// A queued transmission (`Interface.Transmission`). Frames keep their
/// numbers; content stays in the caller's buffers, each with the number of
/// octets it holds.
#[derive(Clone, Debug)]
pub enum Transmission<B> {
    /// SETTINGS carrying the entries of these values (`Entries`).
    Settings(Settings),
    SettingsAck,
    Ping {
        ack: bool,
        data: [u8; 8],
    },
    /// GOAWAY with no debug data.
    Goaway {
        last: u32,
        code: ErrorCode,
    },
    /// DATA whose content is `data`, `length` octets, and whose padding is
    /// that many zero octets (RFC 9113 section 6.1).
    Data {
        stream: u32,
        end: bool,
        padding: Option<u8>,
        data: B,
        length: u64,
    },
    /// HEADERS carrying a field list of `fields` fields, held in the wire's
    /// field storage in queue order (`wire_field`, `wire_octets`); `bytes`
    /// is the list's `fieldBytes`. An interim response is sent with `end`
    /// false (RFC 9113 section 8.1).
    Headers {
        stream: u32,
        end: bool,
        fields: u32,
        bytes: u64,
    },
    CloseTransport,
}

impl<B> Transmission<B> {
    /// The fields the transmission carries in the wire's field storage,
    /// and their name and value octets.
    fn carried(&self) -> (u32, u64) {
        match self {
            Transmission::Headers { fields, bytes, .. } => (*fields, field_octets(*bytes, *fields)),
            _ => (0, 0),
        }
    }

    /// The payload octets the transmission keeps (`transmissionBytes`).
    fn bytes(&self, role: Role) -> u64 {
        match self {
            Transmission::Headers { bytes, .. } => *bytes,
            Transmission::Settings(values) => 6 * entry_count(role, values),
            Transmission::SettingsAck => 0,
            Transmission::Ping { .. } => 8,
            Transmission::Goaway { .. } => 8,
            Transmission::Data {
                padding, length, ..
            } => match padding {
                Some(pad) => *length + *pad as u64 + 1,
                None => *length,
            },
            Transmission::CloseTransport => 0,
        }
    }
}

/// The payload octets of the queued transmissions after the first `keep`
/// (`transmissionBytes`, summed). A loop over the queue alone, so its
/// translation takes the queue, not the whole engine.
fn bytes_after<B>(wire: &Ring<Transmission<B>>, role: Role, keep: usize) -> u64 {
    let mut at = keep;
    let mut dropped = 0;
    while at < wire.len() {
        dropped += transmission_bytes(wire, role, at);
        at += 1;
    }
    dropped
}

/// The payload octets of the transmission `at` places after the head.
fn transmission_bytes<B>(wire: &Ring<Transmission<B>>, role: Role, at: usize) -> u64 {
    match wire.get(at) {
        Some(transmission) => transmission.bytes(role),
        None => 0,
    }
}

/// The fields carried by the first `keep` queued transmissions, and their
/// name and value octets. A loop over the queue alone.
fn fields_before<B>(wire: &Ring<Transmission<B>>, keep: usize) -> (usize, u64) {
    let mut at = 0;
    let mut fields = 0;
    let mut octets = 0;
    while at < keep {
        let (count, carried) = transmission_carried(wire, at);
        fields += count as usize;
        octets += carried;
        at += 1;
    }
    (fields, octets)
}

/// What the transmission `at` places after the head carries.
fn transmission_carried<B>(wire: &Ring<Transmission<B>>, at: usize) -> (u32, u64) {
    match wire.get(at) {
        Some(transmission) => transmission.carried(),
        None => (0, 0),
    }
}

/// The name and value octets of a field list of `count` fields whose
/// `fieldBytes` is `bytes`.
fn field_octets(bytes: u64, count: u32) -> u64 {
    let overhead = 32 * count as u64;
    if overhead <= bytes {
        bytes - overhead
    } else {
        0
    }
}

/// The number of entries `Entries role values` has.
fn entry_count(role: Role, values: &Settings) -> u64 {
    let push = if role.server() { 0 } else { 1 };
    let streams = match values.max_concurrent_streams {
        Some(_) => 1,
        None => 0,
    };
    let list = match values.max_header_list_size {
        Some(_) => 1,
        None => 0,
    };
    3 + push + streams + list
}

/// RFC 9113 sections 5.4, 6.1, 6.6 and 8.1: why a field block was not
/// delivered (`FieldRejection`).
#[derive(Clone, Copy, Debug)]
pub enum Rejection {
    Malformed,
    IgnoredAfterGoaway,
    CompressionError,
    ResourceLimit,
}

/// A notice for the application (`Interface.Notice`). What a notice
/// carries beyond its numbers is in the notice octets, in notice order:
/// `fields` counts the fields of its list (`None`: no list), each field's
/// lengths in the field ring and its name and value octets in the octet
/// ring; `content` counts content octets; SETTINGS entries take six octets
/// each; the streams of `TransportLost` are in the identifier ring.
#[derive(Clone, Copy, Debug)]
pub enum Event {
    Request {
        stream: u32,
        fields: Option<u32>,
    },
    Opened(u32),
    Promised {
        stream: u32,
        parent: u32,
        fields: Option<u32>,
    },
    Response {
        stream: u32,
        fields: Option<u32>,
    },
    Informational {
        stream: u32,
        status: u32,
        fields: Option<u32>,
    },
    Data {
        stream: u32,
        bytes: u64,
        content: u64,
    },
    EndStream(u32),
    Reset {
        stream: u32,
        code: ErrorCode,
    },
    Closed(u32),
    Goaway {
        last: u32,
        code: ErrorCode,
    },
    PingAck(u64),
    Settings {
        local: Settings,
        peer: Settings,
    },
    Error(ErrorCode),
    Trailers {
        stream: u32,
        fields: Option<u32>,
    },
    EncoderSettings(u32),
    DecoderSettings(u32),
    TransportLost(u32),
    Malformed {
        stream: u32,
        octets: u64,
        reason: Rejection,
    },
    TunnelData {
        stream: u32,
        bytes: u64,
        content: u64,
    },
    TunnelFin(u32),
    TunnelReset(u32),
}

/// The lengths of one field a notice carries.
#[derive(Clone, Copy, Debug)]
pub struct FieldLengths {
    pub name: u32,
    pub value: u32,
}

/// What the queued notices carry beyond their numbers, in notice order.
#[derive(Clone)]
struct Notices {
    octets: ByteRing<Vec<u8>>,
    fields: Ring<FieldLengths>,
    ids: Ring<u32>,
}

impl Notices {
    /// Drops what `event`, the oldest notice, carries, and returns its
    /// octets as `noticeBytes` counts them.
    fn release(&mut self, event: &Event) -> u64 {
        match event {
            Event::Request { fields, .. } => self.release_fields(*fields),
            Event::Promised { fields, .. } => self.release_fields(*fields),
            Event::Response { fields, .. } => self.release_fields(*fields),
            Event::Informational { fields, .. } => self.release_fields(*fields),
            Event::Trailers { fields, .. } => self.release_fields(*fields),
            Event::Data { content, .. } => self.release_octets(*content),
            Event::TunnelData { content, .. } => self.release_octets(*content),
            Event::EncoderSettings(entries) => self.release_octets(6 * *entries as u64),
            Event::DecoderSettings(entries) => self.release_octets(6 * *entries as u64),
            Event::TransportLost(streams) => self.release_ids(*streams),
            _ => 0,
        }
    }

    fn release_octets(&mut self, count: u64) -> u64 {
        self.octets.pop(count as usize);
        count
    }

    fn release_ids(&mut self, count: u32) -> u64 {
        let mut at = 0;
        while at < count {
            let _ = self.ids.pop();
            at += 1;
        }
        8 * count as u64
    }

    /// RFC 9113 section 6.5.2: a field takes its octets plus 32
    /// (`fieldBytes`).
    fn release_fields(&mut self, fields: Option<u32>) -> u64 {
        let count = match fields {
            Some(count) => count,
            None => 0,
        };
        let mut total = 0;
        let mut at = 0;
        while at < count {
            match self.fields.pop() {
                Some(field) => total += field.name as u64 + field.value as u64,
                None => {}
            }
            at += 1;
        }
        self.octets.pop(total as usize);
        total + 32 * count as u64
    }
}

/// The field lists the queued HEADERS carry (`Transmission.headers`), in
/// queue order: each field's lengths, and its name and value octets.
#[derive(Clone)]
struct WireFields {
    octets: ByteRing<Vec<u8>>,
    fields: Ring<FieldLengths>,
}

impl WireFields {
    /// Appends the field list `data`, `lengths`, cut as
    /// `fields::cut` cuts it: `end` octets in all.
    fn push(&mut self, data: &[u8], lengths: &[FieldLengths], end: usize) {
        let mut start = 0;
        let mut i = 0;
        while i < lengths.len() {
            let cut = fields::cut(data, lengths, start, i);
            let _ = self.fields.push(cut.lengths);
            start = cut.end;
            i += 1;
        }
        let _ = self.octets.push(&data[..end]);
    }

    /// Drops what the oldest queued transmission carries.
    fn release(&mut self, fields: u32, count: u64) {
        let mut at = 0;
        while at < fields {
            let _ = self.fields.pop();
            at += 1;
        }
        self.octets.pop(count as usize);
    }
}

/// RFC 9113 sections 4.3 and 6.10: the frames of the field block waiting
/// for CONTINUATION (`fragments`): how many, their payload octets, and the
/// field block octets they carry, in order, in `bytes[..len]`.
#[derive(Clone)]
struct Fragments {
    bytes: Vec<u8>,
    len: usize,
    frames: usize,
    payload: u64,
}

impl Fragments {
    fn clear(&mut self) {
        self.len = 0;
        self.frames = 0;
        self.payload = 0;
    }
}

/// One PING of ours outstanding (`pings`, `pingClosed`): its opaque data
/// as a number, and how many identifiers its closed list holds.
#[derive(Clone, Copy)]
struct Ping {
    key: u64,
    closed: usize,
}

/// RFC 9113 sections 4.3 and 6.10: a field block waiting for CONTINUATION.
#[derive(Clone, Copy)]
pub enum Block {
    Headers { stream: u32, end_stream: bool },
    Promise { stream: u32, promised: u32 },
}

/// What the engine takes (`Interface.Input`, so far). A field list is
/// `octets` and `lengths`: field `i` takes `lengths[i].name` octets of name,
/// then `lengths[i].value` octets of value; a length past the end of
/// `octets` stops there.
#[derive(Clone, Copy)]
pub enum Input<'a> {
    /// RFC 9113 sections 6.2 and 8.1: a request, response, interim response
    /// or trailers on stream `stream`.
    SendHeaders {
        stream: u32,
        end_stream: bool,
        octets: &'a [u8],
        lengths: &'a [FieldLengths],
    },
    Tick(u64),
    RttEstimate(u64),
    SettingsTimeout,
    DrainWire,
    DrainEvent,
    DrainFields,
    DecoderError(ErrorCode),
    CompressionFailure,
    Ping([u8; 8]),
    EndStream(u32),
    Closed(u32),
    TunnelConnected(u32),
}

/// The budgets the configuration gave (`State.outputLimit` and the rest).
#[derive(Clone, Copy)]
struct Limits {
    output: usize,
    block: u64,
    streams: usize,
    receive: u64,
    output_bytes: u64,
}

/// What `fits` measures on a candidate result (`Interface.fits`): pending
/// output descriptors (`outputWork`), stored stream records (`stored`), the
/// open field block's frames and fragment octets, the queued octets
/// (`queuedBytes`) and the receive reservation (`receiveReservation`).
#[derive(Clone, Copy)]
struct Candidate {
    work: usize,
    stored: usize,
    frames: usize,
    fragment_octets: usize,
    queued_bytes: u64,
    reservation: u64,
}

/// What a record's retirement depends on beyond the record itself
/// (`retirable`).
pub(crate) struct Sweep {
    pub(crate) local_high: u32,
    pub(crate) remote_high: u32,
    pub(crate) now: u64,
    pub(crate) rtt: u64,
    pub(crate) settings_acked: u64,
    pub(crate) transport_closed: bool,
    pub(crate) failed: bool,
}

/// One HTTP/2 connection. `B` is the caller's buffer handle.
#[derive(Clone)]
pub struct Http2<B> {
    now: u64,
    send_window: i64,
    recv_window: i64,
    owed: u64,
    /// `queuedBytes`: payload octets held by the three output queues.
    queued_bytes: u64,
    /// `contentBytes`: received content not yet delivered.
    content_bytes: u64,
    role: Role,
    failure: Option<ErrorCode>,
    transport_closed: bool,
    preface_received: bool,
    preface_drained: bool,
    block: Option<Block>,
    local_high: u32,
    remote_high: u32,
    goaway_sent: Option<u32>,
    goaway_received: Option<u32>,
    first_goaway_at: Option<u64>,
    peer: Settings,
    local: Settings,
    /// Our SETTINGS frames waiting for their acknowledgment, oldest first
    /// (`unacked`).
    unacked: Ring<Settings>,
    /// RFC 9113 section 6.5.3: when each of the oldest `stamps.len()`
    /// frames of `unacked` was written to the transport (`settingsSentAt`).
    /// The rest are still queued; their timers have not started.
    stamps: Ring<u64>,
    waiting: Option<Settings>,
    settings_acked: u64,
    rtt: u64,
    settings_delay: u64,
    reserved_limit: u64,
    settings_limit: usize,
    /// Outstanding PINGs, oldest first: `ping_order[..ping_count]` are
    /// slots of `pings`, and `ping_order` always holds every slot once, so
    /// `ping_order[ping_count]` is a free one. Slot `k` lists its closed
    /// streams in `ping_closed[k * limits.streams..]`.
    pings: [Ping; PING_LIMIT],
    ping_order: Vec<usize>,
    ping_count: usize,
    ping_closed: Vec<u32>,
    streams: Streams,
    arena: Arena,
    wire: Ring<Transmission<B>>,
    wire_fields: WireFields,
    events: Ring<Event>,
    notices: Notices,
    /// Room for the origin keys of a field list from either direction.
    scratch: Vec<u8>,
    /// `processFields`: the payload octets of each completed field block.
    blocks: Ring<u64>,
    fragments: Fragments,
    limits: Limits,
    authorities: Vec<(B, B)>,
}

/// Pending output descriptors a reachable state can hold: the local
/// budget, plus a closing report for every stored stream, twice
/// (`Memory.Bounded`).
fn queue_capacity(output: usize, streams: usize) -> usize {
    output + 2 * (streams + 4)
}

/// Arena chunks for `receive` octets of content over `streams` stored
/// streams: each stream's first and last chunk may be partly used.
fn arena_chunks(receive: usize, streams: usize) -> usize {
    (receive + CHUNK - 1) / CHUNK + 2 * streams
}

impl<B> Http2<B> {
    /// A connection just set up (`Interface.initial`): our SETTINGS are
    /// queued first, waiting for their acknowledgment. `None` for invalid
    /// settings, budgets that cannot hold the first transmission, or
    /// budgets above `MAX_RECORDS` and `MAX_OCTETS`.
    pub fn new(config: Config<B>) -> Option<Http2<B>> {
        let usable = config.ours.valid()
            & (0 < config.queued_output_limit)
            & (65535 <= config.receive_buffer_limit)
            & (36 <= config.queued_output_byte_limit)
            & (0 < config.outstanding_settings_limit);
        let addressable = (config.queued_output_limit <= MAX_RECORDS)
            & (config.stored_stream_limit <= MAX_RECORDS)
            & (config.outstanding_settings_limit <= MAX_RECORDS)
            & (config.queued_output_byte_limit <= MAX_OCTETS)
            & (config.receive_buffer_limit <= MAX_OCTETS)
            & (config.field_block_limit <= MAX_OCTETS);
        if !(usable & addressable) {
            return None;
        }
        let streams = config.stored_stream_limit;
        let queues = queue_capacity(config.queued_output_limit, streams);
        let output_bytes = config.queued_output_byte_limit as usize;
        let block_bytes = config.field_block_limit as usize;
        // Each octet takes one place in the normalized authority and at
        // most two in its UTF-8 key. Allow for two expanded IPv6 literals.
        let field_bytes = if output_bytes < block_bytes {
            block_bytes
        } else {
            output_bytes
        };
        let mut unacked = Ring::with_capacity(config.outstanding_settings_limit);
        let _ = unacked.push(config.ours);
        let mut wire = Ring::with_capacity(queues);
        let _ = wire.push(Transmission::Settings(config.ours));
        let queued_bytes = 6 * entry_count(config.role, &config.ours);
        let mut ping_order = Vec::with_capacity(PING_LIMIT);
        let mut slot = 0;
        while slot < PING_LIMIT {
            ping_order.push(slot);
            slot += 1;
        }
        Some(Http2 {
            now: 0,
            send_window: INITIAL_WINDOW,
            recv_window: INITIAL_WINDOW,
            owed: 0,
            queued_bytes,
            content_bytes: 0,
            role: config.role,
            failure: None,
            transport_closed: false,
            preface_received: false,
            preface_drained: false,
            block: None,
            local_high: 0,
            remote_high: 0,
            goaway_sent: None,
            goaway_received: None,
            first_goaway_at: None,
            peer: Settings::initial(),
            local: Settings::initial(),
            unacked,
            stamps: Ring::with_capacity(config.outstanding_settings_limit),
            waiting: None,
            settings_acked: 0,
            rtt: config.rtt_milliseconds,
            settings_delay: config.settings_processing_milliseconds,
            reserved_limit: config.reserved_stream_limit,
            settings_limit: config.outstanding_settings_limit,
            pings: [Ping { key: 0, closed: 0 }; PING_LIMIT],
            ping_order,
            ping_count: 0,
            ping_closed: vec![0; PING_LIMIT * streams],
            streams: Streams::with_capacity(streams, config.role.server()),
            arena: Arena::with_chunks(arena_chunks(config.receive_buffer_limit as usize, streams)),
            wire,
            wire_fields: WireFields {
                octets: ByteRing::new(vec![0; output_bytes]),
                fields: Ring::with_capacity(output_bytes / 32),
            },
            events: Ring::with_capacity(queues),
            notices: Notices {
                octets: ByteRing::new(vec![0; output_bytes]),
                fields: Ring::with_capacity(output_bytes / 32),
                ids: Ring::with_capacity(streams),
            },
            scratch: vec![0; 3 * field_bytes + 128],
            blocks: Ring::with_capacity(queues),
            fragments: Fragments {
                bytes: vec![0; block_bytes],
                len: 0,
                frames: 0,
                payload: 0,
            },
            limits: Limits {
                output: config.queued_output_limit,
                block: config.field_block_limit,
                streams,
                receive: config.receive_buffer_limit,
                output_bytes: config.queued_output_byte_limit,
            },
            authorities: config.authorities,
        })
    }

    /// RFC 9113 section 5.1.1: identifiers this endpoint initiates (`Local`).
    fn local_id(&self, id: u32) -> bool {
        let odd = id % 2 == 1;
        match self.role {
            Role::Client => odd,
            Role::Server => !odd,
        }
    }

    /// The high-water mark of the side that initiates `id`.
    fn high(&self, id: u32) -> u32 {
        if self.local_id(id) {
            self.local_high
        } else {
            self.remote_high
        }
    }

    /// RFC 9113 section 5.1.1 (`Lookup`): the record of `id`; a skipped
    /// identifier below its initiator's high-water mark is closed.
    fn lookup(&self, id: u32) -> Stream {
        self.lookup_at(self.streams.find(id), id)
    }

    /// `Lookup` of `id` at its place in the table (`find`).
    fn lookup_at(&self, place: Place, id: u32) -> Stream {
        let mut stream = self.streams.stored(place);
        if stream.state.idle() & (id <= self.high(id)) {
            stream.state = State::Closed;
        }
        stream
    }

    /// Starts an in-place change of the stored record of `id`, as the
    /// spec's `Put c id {Lookup c id with ..}`: the record leaves the counts
    /// and reads as `Lookup` does. Its position and slot, for `finish`.
    fn edit(&mut self, at: usize) -> usize {
        let slot = self.streams.slot(at);
        let id = self.streams.id(slot);
        let high = self.high(id);
        self.streams.begin(slot);
        let record = self.streams.record_mut(slot);
        if record.state.idle() & (id <= high) {
            record.state = State::Closed;
        }
        slot
    }

    /// RFC 9113 section 6.8 (`LastProcessed`).
    fn last_processed(&self) -> u32 {
        match self.goaway_sent {
            Some(last) => {
                if last < self.remote_high {
                    last
                } else {
                    self.remote_high
                }
            }
            None => self.remote_high,
        }
    }

    /// Pending output descriptors (`outputWork`).
    fn output_work(&self) -> usize {
        self.wire.len() + self.events.len() + self.blocks.len()
    }

    /// `receiveReservation`: stored content and the connection credit the
    /// peer may still use.
    fn receive_reservation(&self) -> u64 {
        let window = if self.recv_window < 0 {
            0
        } else {
            self.recv_window as u64
        };
        self.content_bytes + window
    }

    /// The quantities `fits` measures, read on this state.
    fn current(&self) -> Candidate {
        Candidate {
            work: self.output_work(),
            stored: self.streams.count(),
            frames: self.fragments.frames,
            fragment_octets: self.fragments.len,
            queued_bytes: self.queued_bytes,
            reservation: self.receive_reservation(),
        }
    }

    /// RFC 9113 sections 4.3 and 10.5 (`fits`): a candidate result is
    /// within every budget the configuration gave.
    fn fits(&self, candidate: Candidate) -> bool {
        let descriptors = (candidate.work <= self.limits.output)
            & (candidate.stored <= self.limits.streams)
            & (candidate.frames <= self.limits.output)
            & (candidate.fragment_octets as u64 <= self.limits.block);
        let resources = (candidate.queued_bytes <= self.limits.output_bytes)
            & (candidate.reservation <= self.limits.receive);
        descriptors & resources
    }

    /// `fits` for this state with one more notice (`endStream`, `closed`).
    fn fits_notice(&self) -> bool {
        let mut candidate = self.current();
        candidate.work += 1;
        self.fits(candidate)
    }

    fn queue(&mut self, transmission: Transmission<B>) {
        self.queued_bytes += transmission.bytes(self.role);
        let _ = self.wire.push(transmission);
    }

    fn notify(&mut self, event: Event) {
        let _ = self.events.push(event);
    }

    /// RFC 9113 sections 5.4.1 and 6.8 (`Fail` with `enqueue`): the queue
    /// keeps only a SETTINGS frame not yet started, then GOAWAY and the
    /// close; tunnels are reset and the open field block is dropped.
    fn fail(&mut self, code: ErrorCode) {
        let last = self.last_processed();
        let keep = if self.preface_drained { 0 } else { 1 };
        self.drop_wire_after(keep);
        self.queue(Transmission::Goaway { last, code });
        self.queue(Transmission::CloseTransport);
        self.notify(Event::Error(code));
        if self.role.server() {
            self.streams.tunnel_resets(&mut self.events);
        }
        self.failure = Some(code);
        self.goaway_sent = Some(last);
        self.transport_closed = true;
        self.block = None;
        self.fragments.clear();
    }

    fn drop_wire_after(&mut self, keep: usize) {
        self.queued_bytes -= bytes_after(&self.wire, self.role, keep);
        let (fields, carried) = fields_before(&self.wire, keep);
        self.wire_fields.fields.keep(fields);
        self.wire_fields.octets.keep(carried as usize);
        self.wire.keep(keep);
    }

    /// RFC 9113 section 6.5.3: the oldest SETTINGS of ours written to the
    /// transport is overdue: sent at least the round trip plus the
    /// processing allowance ago.
    fn settings_overdue(&self) -> bool {
        match self.stamps.front() {
            Some(oldest) => {
                let sent = *oldest;
                if self.now < sent {
                    false
                } else {
                    let since = self.now - sent;
                    if since < self.rtt {
                        false
                    } else {
                        self.settings_delay <= since - self.rtt
                    }
                }
            }
            None => false,
        }
    }

    /// §6.5.3: the settings timer (`settingsTimeout`).
    fn settings_timeout(&mut self) {
        if self.failure.is_none() & !self.transport_closed {
            if self.settings_overdue() {
                self.fail(ErrorCode::SettingsTimeout);
            }
        }
    }

    /// RFC 9113 section 5.4.1: a connection error the reader detected
    /// (`decoderError`); a code that cannot be sent is INTERNAL_ERROR.
    fn decoder_error(&mut self, code: ErrorCode) {
        if self.failure.is_none() {
            let sent = if code.valid() {
                code
            } else {
                ErrorCode::InternalError
            };
            self.fail(sent);
        }
    }

    fn drain_wire(&mut self) {
        match self.wire.pop() {
            Some(transmission) => {
                self.queued_bytes -= transmission.bytes(self.role);
                let (fields, carried) = transmission.carried();
                self.wire_fields.release(fields, carried);
                self.stamp_written(&transmission);
            }
            None => {}
        }
        self.preface_drained = true;
    }

    /// RFC 9113 section 6.5.3 (`stampWritten`): the transport took
    /// `transmission`. A SETTINGS frame of ours is the oldest one not yet
    /// written; its acknowledgment timer starts now.
    fn stamp_written(&mut self, transmission: &Transmission<B>) {
        match transmission {
            Transmission::Settings(_) => {
                if self.stamps.len() < self.unacked.len() {
                    let _ = self.stamps.push(self.now);
                }
            }
            _ => {}
        }
    }

    fn drain_event(&mut self) {
        match self.events.pop() {
            Some(event) => {
                self.queued_bytes -= self.notices.release(&event);
            }
            None => {}
        }
    }

    fn drain_fields(&mut self) {
        match self.blocks.pop() {
            Some(payload) => self.queued_bytes -= payload,
            None => {}
        }
    }

    /// `milliseconds` have passed (`tick`). A failed connection's clock
    /// stops. The clock is a 64-bit count of milliseconds (about 584
    /// million years): a tick that would carry it past 2^64 - 1 is outside
    /// the supported domain (`Input.supported`) and is refused before
    /// anything changes.
    fn tick(&mut self, milliseconds: u64) -> bool {
        if self.failure.is_some() {
            return true;
        }
        if milliseconds > u64::MAX - self.now {
            return false;
        }
        self.now += milliseconds;
        true
    }

    /// RFC 9113 section 6.7: a PING of ours (`AcceptFrame` on a sent PING):
    /// it is queued and remembered with the streams closed now, keeping
    /// the newest `PING_LIMIT`. False when the connection cannot send it or
    /// its effects do not fit (`admitted`).
    fn ping(&mut self, data: [u8; 8]) -> bool {
        let ready = self.failure.is_none() & !self.transport_closed;
        if !ready {
            return false;
        }
        let mut candidate = self.current();
        candidate.work += 1;
        candidate.queued_bytes += 8;
        if !self.fits(candidate) {
            return false;
        }
        self.queue(Transmission::Ping { ack: false, data });
        self.remember_ping(u64::from_be_bytes(data));
        true
    }

    /// `pings := Recent (pings ++ [x])` and the same for `pingClosed`.
    fn remember_ping(&mut self, key: u64) {
        let slot = if self.ping_count < PING_LIMIT {
            let slot = self.ping_order[self.ping_count];
            self.ping_count += 1;
            slot
        } else {
            self.forget_oldest_ping()
        };
        let base = slot * self.limits.streams;
        let closed = self.streams.closed_ids(&mut self.ping_closed, base);
        self.pings[slot] = Ping { key, closed };
    }

    /// Moves the oldest PING's slot to the newest place and returns it.
    fn forget_oldest_ping(&mut self) -> usize {
        let oldest = self.ping_order[0];
        let mut at = 1;
        while at < PING_LIMIT {
            self.ping_order[at - 1] = self.ping_order[at];
            at += 1;
        }
        self.ping_order[PING_LIMIT - 1] = oldest;
        oldest
    }

    /// The application has taken the content and asks for the end of
    /// stream `id` (`endStream`). Only a stored record can be due.
    fn end_stream(&mut self, id: u32) -> bool {
        let at = match self.streams.find(id) {
            Place::At(at) => at,
            Place::Before(_) => return self.fits(self.current()),
        };
        let stream = self.streams.record(self.streams.slot(at));
        let due = self.failure.is_none()
            & !stream.failed
            & !stream.end_delivered
            & stream.recv_phase.ended()
            & (stream.delivered == stream.received);
        let tunnel = stream.tunnel;
        if !due {
            return self.fits(self.current());
        }
        if !self.fits_notice() {
            return false;
        }
        let event = if self.role.server() & tunnel {
            Event::TunnelFin(id)
        } else {
            Event::EndStream(id)
        };
        self.notify(event);
        let slot = self.edit(at);
        self.streams.record_mut(slot).end_delivered = true;
        self.streams.finish(at, slot);
        true
    }

    /// The application asks for the close of stream `id` (`closed`). Only
    /// a stored record can be due.
    fn closed(&mut self, id: u32) -> bool {
        let at = match self.streams.find(id) {
            Place::At(at) => at,
            Place::Before(_) => return self.fits(self.current()),
        };
        let high = self.high(id);
        let stream = self.streams.record(self.streams.slot(at));
        // `Lookup` reads a skipped idle identifier as closed.
        let closed = stream.state.same_as_closed() | (stream.state.idle() & (id <= high));
        let due = self.failure.is_none()
            & !stream.failed
            & !stream.closed_delivered
            & closed
            & stream.end_delivered;
        if !due {
            return self.fits(self.current());
        }
        if !self.fits_notice() {
            return false;
        }
        self.notify(Event::Closed(id));
        let slot = self.edit(at);
        self.streams.record_mut(slot).closed_delivered = true;
        self.streams.finish(at, slot);
        true
    }

    /// RFC 9113 section 8.5: the CONNECT target answered
    /// (`tunnelConnected`). Only a stored record can have asked.
    /// The change adds no work and keeps the record stored, so it fits
    /// exactly when the state before it does; a refusal changes nothing.
    fn tunnel_connected(&mut self, id: u32) -> bool {
        if !self.fits(self.current()) {
            return false;
        }
        self.mark_connected(id);
        true
    }

    /// `tunnelConnected` on the record of `id`, when it asked for CONNECT.
    fn mark_connected(&mut self, id: u32) {
        let at = match self.streams.find(id) {
            Place::At(at) => at,
            Place::Before(_) => return,
        };
        let asked = self.streams.record(self.streams.slot(at)).connect_requested;
        let due = self.failure.is_none() & self.role.server() & asked & !self.transport_closed;
        if due {
            let slot = self.edit(at);
            self.streams.record_mut(slot).connect_ready = true;
            self.streams.finish(at, slot);
        }
    }

    /// RFC 9113 sections 5.1 and 5.1.1 (`sweep`): erase every record that
    /// is retirable, once all work has drained and no field block is open.
    fn sweep(&mut self) {
        let idle = (self.wire.len() == 0)
            & (self.events.len() == 0)
            & (self.blocks.len() == 0)
            & (self.fragments.frames == 0)
            & self.block.is_none();
        if !idle {
            return;
        }
        let sweep = Sweep {
            local_high: self.local_high,
            remote_high: self.remote_high,
            now: self.now,
            rtt: self.rtt,
            settings_acked: self.settings_acked,
            transport_closed: self.transport_closed,
            failed: self.failure.is_some(),
        };
        let freed = self.streams.sweep(&mut self.arena, &sweep);
        self.content_bytes -= freed;
    }

    /// One input (`Interface.advance` with the default options). Returns
    /// whether it was accepted: a local call whose effects do not fit is
    /// refused and changes nothing (`admitted`).
    pub fn step(&mut self, input: Input<'_>) -> bool {
        let accepted = match input {
            Input::SendHeaders {
                stream,
                end_stream,
                octets,
                lengths,
            } => self.send_headers(stream, end_stream, octets, lengths),
            Input::Tick(milliseconds) => self.tick(milliseconds),
            Input::RttEstimate(milliseconds) => {
                self.rtt = milliseconds;
                true
            }
            Input::SettingsTimeout => {
                self.settings_timeout();
                true
            }
            Input::DrainWire => {
                self.drain_wire();
                true
            }
            Input::DrainEvent => {
                self.drain_event();
                true
            }
            Input::DrainFields => {
                self.drain_fields();
                true
            }
            Input::DecoderError(code) => {
                self.decoder_error(code);
                true
            }
            Input::CompressionFailure => {
                self.decoder_error(ErrorCode::CompressionError);
                true
            }
            Input::Ping(data) => self.ping(data),
            Input::EndStream(id) => self.end_stream(id),
            Input::Closed(id) => self.closed(id),
            Input::TunnelConnected(id) => self.tunnel_connected(id),
        };
        if accepted {
            self.sweep();
        }
        accepted
    }

    /// The next notice for the application (`event`).
    pub fn event(&self) -> Option<Event> {
        match self.events.front() {
            Some(event) => Some(*event),
            None => None,
        }
    }

    /// The octets the queued notices carry, in notice order: one
    /// contiguous run starting `index` octets after the oldest notice's
    /// first octet. The run ends where storage wraps; read on from its end.
    pub fn notice_octets(&self, index: usize) -> &[u8] {
        self.notices.octets.run(index)
    }

    /// The lengths of the `index`th field the queued notices carry, in
    /// notice order.
    pub fn notice_field(&self, index: usize) -> Option<FieldLengths> {
        match self.notices.fields.get(index) {
            Some(field) => Some(*field),
            None => None,
        }
    }

    /// The `index`th stream identifier the queued notices carry.
    pub fn notice_stream(&self, index: usize) -> Option<u32> {
        match self.notices.ids.get(index) {
            Some(id) => Some(*id),
            None => None,
        }
    }

    /// The transmission at the head of the wire queue.
    pub fn transmission(&self) -> Option<&Transmission<B>> {
        self.wire.front()
    }

    /// The name and value octets the queued HEADERS carry, in queue order:
    /// one contiguous run starting `index` octets after the oldest one's
    /// first octet. The run ends where storage wraps; read on from its end.
    pub fn wire_octets(&self, index: usize) -> &[u8] {
        self.wire_fields.octets.run(index)
    }

    /// The lengths of the `index`th field the queued HEADERS carry, in
    /// queue order.
    pub fn wire_field(&self, index: usize) -> Option<FieldLengths> {
        match self.wire_fields.fields.get(index) {
            Some(field) => Some(*field),
            None => None,
        }
    }

    /// RFC 9113 section 6.5.3 (`settingsTimer`): milliseconds until the
    /// oldest SETTINGS of ours written to the transport is overdue, 0 once
    /// it is; `None` when none written waits or the connection is closed.
    /// The round trip and the allowance may each be any `u64`, so the wait
    /// is a `u128`: it is exact, never wrapped or capped.
    pub fn timer(&self) -> Option<u128> {
        if self.transport_closed | self.failure.is_some() {
            return None;
        }
        match self.stamps.front() {
            Some(oldest) => Some(self.until_overdue(*oldest)),
            None => None,
        }
    }

    /// `sent + rtt + settingsDelay - now`, truncated at 0.
    fn until_overdue(&self, sent: u64) -> u128 {
        let due = sent as u128 + self.rtt as u128 + self.settings_delay as u128;
        let now = self.now as u128;
        if due <= now { 0 } else { due - now }
    }

    /// The record of stream `id` (`Lookup`).
    pub fn stream(&self, id: u32) -> Stream {
        self.lookup(id)
    }

    /// The number of stored stream records (`stored`).
    pub fn stored(&self) -> usize {
        self.streams.count()
    }

    /// Stored active streams this endpoint opened (`local`) or the peer
    /// opened, and stored streams the peer reserved (RFC 9113 sections
    /// 5.1.2 and 8.4).
    pub fn counts(&self) -> (usize, usize, usize) {
        (
            self.streams.active(true),
            self.streams.active(false),
            self.streams.reserved(),
        )
    }

    /// The octets of received content stored, undelivered.
    pub fn content_stored(&self) -> u64 {
        self.content_bytes
    }

    /// Arena chunks free for received content.
    pub fn free_chunks(&self) -> usize {
        self.arena.free()
    }

    /// The connection's flow-control state (RFC 9113 section 6.9): the
    /// send and receive windows and the receive credit owed back.
    pub fn windows(&self) -> (i64, i64, u64) {
        (self.send_window, self.recv_window, self.owed)
    }

    /// The milliseconds the connection's clock reads.
    pub fn now(&self) -> u64 {
        self.now
    }

    /// The values the peer has set and the values of ours in effect
    /// (RFC 9113 section 6.5.3).
    pub fn settings(&self) -> (Settings, Settings) {
        (self.peer, self.local)
    }

    /// Our SETTINGS still waiting for an acknowledgment, oldest first:
    /// the `index`th one's values, and when it was written to the
    /// transport (`None` while it is still queued).
    pub fn unacknowledged(&self, index: usize) -> Option<(Settings, Option<u64>)> {
        match self.unacked.get(index) {
            Some(values) => {
                let sent = match self.stamps.get(index) {
                    Some(at) => Some(*at),
                    None => None,
                };
                Some((*values, sent))
            }
            None => None,
        }
    }

    /// Our outstanding PINGs, oldest first: the `index`th one's opaque
    /// data and how many streams were closed when it was sent.
    pub fn outstanding_ping(&self, index: usize) -> Option<(u64, usize)> {
        if index < self.ping_count {
            let ping = self.pings[self.ping_order[index]];
            Some((ping.key, ping.closed))
        } else {
            None
        }
    }

    /// Where the connection stands: the stream identifier high-water
    /// marks (ours, the peer's), the GOAWAY last-stream identifiers
    /// (sent, received), whether the peer's preface came, and the field
    /// block budget.
    pub fn marks(&self) -> (u32, u32, Option<u32>, Option<u32>, bool, u64) {
        (
            self.local_high,
            self.remote_high,
            self.goaway_sent,
            self.goaway_received,
            self.preface_received,
            self.limits.block,
        )
    }

    /// The settings waiting to be sent, our SETTINGS acknowledged so far,
    /// when our first GOAWAY was sent, and the reserved-stream limit.
    pub fn pending(&self) -> (Option<Settings>, u64, Option<u64>, u64, usize) {
        (
            self.waiting,
            self.settings_acked,
            self.first_goaway_at,
            self.reserved_limit,
            self.settings_limit,
        )
    }

    /// The field block waiting for CONTINUATION frames, and the octets its
    /// fragments carry so far.
    pub fn block(&self) -> (Option<Block>, &[u8]) {
        (self.block, &self.fragments.bytes[..self.fragments.len])
    }

    /// Whether the connection has failed, and with which code.
    pub fn failure(&self) -> Option<ErrorCode> {
        self.failure
    }

    /// The origins this server is authoritative for.
    pub fn authorities(&self) -> &[(B, B)] {
        &self.authorities
    }

    /// Whether `id` is stored (`Place::At`) in the table.
    pub fn holds_record(&self, id: u32) -> bool {
        match self.streams.find(id) {
            Place::At(_) => true,
            Place::Before(_) => false,
        }
    }
}
