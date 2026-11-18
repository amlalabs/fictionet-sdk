#![no_std]
//! One HTTP/2 connection, client or server (RFC 9113), written rule by rule
//! from `engines/http2/verification/Http2EngineSpec.lean`: the spec's
//! `Interface.State` is this engine's state and `Interface.advance` its
//! step. No I/O: the driver steps inputs and takes what the queues hold.
//!
//! All storage is allocated by the constructor and sized from the
//! configuration: the stream table holds `stored_stream_limit` records and
//! each output queue the spec's bound on pending descriptors
//! (`Memory.Bounded`), so no step allocates.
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
    clippy::single_match
)]

extern crate alloc;

#[cfg(test)]
extern crate std;

pub mod hpack;
#[cfg(test)]
mod hpack_tests;
mod ring;
mod streams;
#[cfg(test)]
mod tests;

use alloc::vec::Vec;
use ring::Ring;
use streams::{Place, Streams};

pub use streams::{INITIAL_WINDOW, Phase, State, Stream};

/// RFC 9113 sections 5.1.1 and 6.9.1: the largest window and stream
/// identifier, 2^31 - 1.
pub const MAX_WINDOW: u32 = 0x7fff_ffff;

/// RFC 9113 sections 6.7 and 10.5: PINGs of ours kept outstanding.
pub const PING_LIMIT: usize = 8;

/// The largest storage budgets a configuration may give (2^24): stored
/// stream records, queued output descriptors and outstanding SETTINGS frames.
/// Every table is allocated at setup, so these keep its size addressable
/// on a 32-bit target.
pub const MAX_RECORDS: usize = 16_777_216;

/// The largest octet budgets a configuration may give (2^60): queued output,
/// receive buffer and field block. Below this, every sum of octets the
/// engine keeps stays below 2^64.
pub const MAX_OCTETS: u64 = 1_152_921_504_606_846_976;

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
#[derive(Clone, Copy)]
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
#[derive(Clone, Copy)]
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
/// numbers; content stays in the caller's buffers.
pub enum Transmission {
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
    CloseTransport,
}

impl Transmission {
    /// The payload octets the transmission keeps (`transmissionBytes`).
    fn bytes(&self, role: Role) -> u64 {
        match self {
            Transmission::Settings(values) => 6 * entry_count(role, values),
            Transmission::SettingsAck => 0,
            Transmission::Ping { .. } => 8,
            Transmission::Goaway { .. } => 8,
            Transmission::CloseTransport => 0,
        }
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

/// A notice for the application (`Interface.Notice` with no fields or
/// content).
#[derive(Clone, Copy)]
pub enum Event {
    EndStream(u32),
    Closed(u32),
    Error(ErrorCode),
    TunnelFin(u32),
    TunnelReset(u32),
}

/// One SETTINGS frame of ours waiting for its acknowledgment: its values
/// and when it was sent (`unacked`, `settingsSentAt`).
#[derive(Clone, Copy)]
struct Unacked {
    values: Settings,
    sent_at: u64,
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

/// What the engine takes (`Interface.Input`, so far).
#[derive(Clone, Copy)]
pub enum Input {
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

/// One HTTP/2 connection. `B` is the world's buffer handle.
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
    unacked: Ring<Unacked>,
    waiting: Option<Settings>,
    settings_acked: u64,
    rtt: u64,
    settings_delay: u64,
    reserved_limit: u64,
    settings_limit: usize,
    /// Outstanding PINGs, oldest first: `ping_order[..ping_count]` are
    /// slots of `pings`; slot `k` lists its closed streams in
    /// `ping_closed[k * limits.streams..]`.
    pings: [Ping; PING_LIMIT],
    ping_order: Vec<usize>,
    ping_count: usize,
    ping_closed: Vec<u32>,
    streams: Streams,
    wire: Ring<Transmission>,
    events: Ring<Event>,
    limits: Limits,
    authorities: Vec<(B, B)>,
}

/// Pending output descriptors a reachable state can hold: the local
/// budget, plus a closing report for every stored stream, twice
/// (`Memory.Bounded`).
fn queue_capacity(output: usize, streams: usize) -> usize {
    output + 2 * (streams + 4)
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
        let queues = queue_capacity(config.queued_output_limit, config.stored_stream_limit);
        let mut unacked = Ring::with_capacity(config.outstanding_settings_limit);
        let _ = unacked.push(Unacked {
            values: config.ours,
            sent_at: 0,
        });
        let mut wire = Ring::with_capacity(queues);
        let _ = wire.push(Transmission::Settings(config.ours));
        let queued_bytes = 6 * entry_count(config.role, &config.ours);
        let mut ping_order = Vec::with_capacity(PING_LIMIT);
        while ping_order.len() < PING_LIMIT {
            ping_order.push(0);
        }
        let mut ping_closed = Vec::with_capacity(PING_LIMIT * config.stored_stream_limit);
        let mut at = 0;
        while at < PING_LIMIT * config.stored_stream_limit {
            ping_closed.push(0);
            at += 1;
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
            waiting: None,
            settings_acked: 0,
            rtt: config.rtt_milliseconds,
            settings_delay: config.settings_processing_milliseconds,
            reserved_limit: config.reserved_stream_limit,
            settings_limit: config.outstanding_settings_limit,
            pings: [Ping { key: 0, closed: 0 }; PING_LIMIT],
            ping_order,
            ping_count: 0,
            ping_closed,
            streams: Streams::with_capacity(config.stored_stream_limit),
            wire,
            events: Ring::with_capacity(queues),
            limits: Limits {
                output: config.queued_output_limit,
                block: config.field_block_limit,
                streams: config.stored_stream_limit,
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

    /// RFC 9113 section 5.1.1 (`Lookup`): the record of `id`; a skipped
    /// identifier below its initiator's high-water mark is closed.
    fn lookup(&self, id: u32) -> Stream {
        let mut stream = self.streams.get(id);
        let high = if self.local_id(id) {
            self.local_high
        } else {
            self.remote_high
        };
        if stream.state.idle() & (id <= high) {
            stream.state = State::Closed;
        }
        stream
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
        self.wire.len() + self.events.len()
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

    /// `fits` for a state with `work` descriptors and `bytes` queued
    /// octets and this state's streams, fragments and content.
    fn fits(&self, work: usize, bytes: u64) -> bool {
        (work <= self.limits.output)
            & (self.streams.count() <= self.limits.streams)
            & (bytes <= self.limits.output_bytes)
            & (self.receive_reservation() <= self.limits.receive)
    }

    fn queue(&mut self, transmission: Transmission) {
        self.queued_bytes += transmission.bytes(self.role);
        let _ = self.wire.push(transmission);
    }

    fn notify(&mut self, event: Event) {
        let _ = self.events.push(event);
    }

    /// RFC 9113 sections 5.4.1 and 6.8 (`Fail` with `enqueue`): the queue
    /// keeps only a SETTINGS frame not yet started, then GOAWAY and the
    /// close; tunnels are reset.
    fn fail(&mut self, code: ErrorCode) {
        let last = self.last_processed();
        let keep = if self.preface_drained { 0 } else { 1 };
        self.drop_wire_after(keep);
        self.queue(Transmission::Goaway { last, code });
        self.queue(Transmission::CloseTransport);
        self.notify(Event::Error(code));
        if self.role.server() {
            self.reset_tunnels();
        }
        self.failure = Some(code);
        self.goaway_sent = Some(last);
        self.transport_closed = true;
        self.block = None;
    }

    fn drop_wire_after(&mut self, keep: usize) {
        let mut at = keep;
        let mut dropped = 0;
        while at < self.wire.len() {
            dropped += self.wire_bytes(at);
            at += 1;
        }
        self.queued_bytes -= dropped;
        self.wire.keep(keep);
    }

    /// The payload octets of the transmission `at` places after the head.
    fn wire_bytes(&self, at: usize) -> u64 {
        match self.wire.get(at) {
            Some(transmission) => transmission.bytes(self.role),
            None => 0,
        }
    }

    /// RFC 9113 section 8.5: a tunnel reset for every active tunnel, in
    /// identifier order.
    fn reset_tunnels(&mut self) {
        let mut at = 0;
        while at < self.streams.count() {
            let row = self.streams.row(at);
            if row.stream.tunnel & row.stream.state.active() {
                self.notify(Event::TunnelReset(row.id));
            }
            at += 1;
        }
    }

    /// RFC 9113 section 6.5.3: the oldest SETTINGS of ours is overdue:
    /// sent at least the round trip plus the processing allowance ago.
    fn settings_overdue(&self) -> bool {
        match self.unacked.front() {
            Some(oldest) => {
                let sent = oldest.sent_at;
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
            }
            None => {}
        }
        self.preface_drained = true;
    }

    fn drain_event(&mut self) {
        let _ = self.events.pop();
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
        if !self.fits(self.output_work() + 1, self.queued_bytes + 8) {
            return false;
        }
        self.queue(Transmission::Ping { ack: false, data });
        self.remember_ping(u64::from_be_bytes(data));
        true
    }

    /// `pings := Recent (pings ++ [x])` and the same for `pingClosed`.
    fn remember_ping(&mut self, key: u64) {
        let slot = if self.ping_count < PING_LIMIT {
            let slot = self.ping_count;
            self.ping_order[slot] = slot;
            self.ping_count += 1;
            slot
        } else {
            self.forget_oldest_ping()
        };
        let base = slot * self.limits.streams;
        let mut closed = 0;
        let mut at = 0;
        while at < self.streams.count() {
            let row = self.streams.row(at);
            if !row.stream.state.idle() & row.stream.state.closed() {
                self.ping_closed[base + closed] = row.id;
                closed += 1;
            }
            at += 1;
        }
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
    /// stream `id` (`endStream`).
    fn end_stream(&mut self, id: u32) -> bool {
        let live = self.failure.is_none();
        let stream = self.lookup(id);
        let due = live
            & !stream.failed
            & !stream.end_delivered
            & stream.recv_phase.ended()
            & (stream.delivered == stream.received);
        if !due {
            return self.fits(self.output_work(), self.queued_bytes);
        }
        if !self.fits(self.output_work() + 1, self.queued_bytes) {
            return false;
        }
        let event = if self.role.server() & stream.tunnel {
            Event::TunnelFin(id)
        } else {
            Event::EndStream(id)
        };
        self.notify(event);
        let mut next = stream;
        next.end_delivered = true;
        let _ = self.streams.put(id, next);
        true
    }

    /// The application asks for the close of stream `id` (`closed`).
    fn closed(&mut self, id: u32) -> bool {
        let live = self.failure.is_none();
        let stream = self.lookup(id);
        let due = live
            & !stream.failed
            & !stream.closed_delivered
            & stream.state.same_as_closed()
            & stream.end_delivered;
        if !due {
            return self.fits(self.output_work(), self.queued_bytes);
        }
        if !self.fits(self.output_work() + 1, self.queued_bytes) {
            return false;
        }
        self.notify(Event::Closed(id));
        let mut next = stream;
        next.closed_delivered = true;
        let _ = self.streams.put(id, next);
        true
    }

    /// RFC 9113 section 8.5: the CONNECT target answered
    /// (`tunnelConnected`).
    fn tunnel_connected(&mut self, id: u32) -> bool {
        let stream = self.lookup(id);
        let due = self.failure.is_none()
            & self.role.server()
            & stream.connect_requested
            & !self.transport_closed;
        if due {
            let mut next = stream;
            next.connect_ready = true;
            let _ = self.streams.put(id, next);
        }
        self.fits(self.output_work(), self.queued_bytes)
    }

    /// RFC 9113 sections 5.1 and 5.1.1 (`retirable`), with the queues
    /// already known to be empty and no field block open.
    fn retirable(&self, id: u32, stream: &Stream) -> bool {
        let high = if self.local_id(id) {
            self.local_high
        } else {
            self.remote_high
        };
        let named = (0 < id) & (id <= high) & !stream.state.idle();
        let done = stream.failed | stream.closed_delivered;
        let lost = self.transport_closed & (self.failure.is_some() | done);
        let quiet = match stream.reset_at {
            Some(sent) => self.reset_quiet(sent),
            None => true,
        };
        let seen = stream.peer_saw | (stream.closed_at < self.settings_acked);
        let finished = stream.state.closed() & seen & done & quiet;
        named & (lost | finished)
    }

    /// RFC 9113 section 5.4.2: a reset sent at `sent` is more than a round
    /// trip old (`sent + rtt < now`).
    fn reset_quiet(&self, sent: u64) -> bool {
        if sent < self.now {
            self.rtt < self.now - sent
        } else {
            false
        }
    }

    /// RFC 9113 sections 5.1 and 5.1.1 (`sweep`): erase every record that
    /// is retirable once all work has drained.
    fn sweep(&mut self) {
        let idle = (self.wire.len() == 0) & (self.events.len() == 0) & self.block.is_none();
        if !idle {
            return;
        }
        let mut at = 0;
        while at < self.streams.count() {
            let row = self.streams.row(at);
            if self.retirable(row.id, &row.stream) {
                self.streams.remove(at);
            } else {
                at += 1;
            }
        }
    }

    /// One input (`Interface.advance` with the default options). Returns
    /// whether it was accepted: a local call whose effects do not fit is
    /// refused and changes nothing (`admitted`).
    pub fn step(&mut self, input: Input) -> bool {
        let accepted = match input {
            Input::Tick(milliseconds) => {
                if self.failure.is_none() {
                    self.now += milliseconds;
                }
                true
            }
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
            Input::DrainFields => true,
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

    /// The transmission at the head of the wire queue.
    pub fn transmission(&self) -> Option<&Transmission> {
        self.wire.front()
    }

    /// RFC 9113 section 6.5.3 (`settingsTimer`): milliseconds until the
    /// oldest SETTINGS of ours is overdue, 0 once it is; `None` when none
    /// waits or the connection is closed.
    pub fn timer(&self) -> Option<u64> {
        if self.transport_closed | self.failure.is_some() {
            return None;
        }
        match self.unacked.front() {
            Some(oldest) => Some(self.until_overdue(oldest.sent_at)),
            None => None,
        }
    }

    /// `sent + rtt + settingsDelay - now`, truncated at 0. The sum is a
    /// moment on the clock, below 2^64 like every moment the engine keeps.
    fn until_overdue(&self, sent: u64) -> u64 {
        if self.now < sent {
            (sent - self.now) + self.rtt + self.settings_delay
        } else {
            let since = self.now - sent;
            if since < self.rtt {
                (self.rtt - since) + self.settings_delay
            } else if since - self.rtt < self.settings_delay {
                self.settings_delay - (since - self.rtt)
            } else {
                0
            }
        }
    }

    /// The record of stream `id` (`Lookup`).
    pub fn stream(&self, id: u32) -> Stream {
        self.lookup(id)
    }

    /// The number of stored stream records (`stored`).
    pub fn stored(&self) -> usize {
        self.streams.count()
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
    /// the `index`th one's values and when it was sent.
    pub fn unacknowledged(&self, index: usize) -> Option<(Settings, u64)> {
        match self.unacked.get(index) {
            Some(pending) => Some((pending.values, pending.sent_at)),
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

    /// The field block waiting for CONTINUATION frames.
    pub fn block(&self) -> Option<Block> {
        self.block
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

impl State {
    fn same_as_closed(self) -> bool {
        match self {
            State::Closed => true,
            _ => false,
        }
    }
}
