//! HTTP/2 connections after frame syntax and field compression.
//! Buffers contain DATA payloads. Padding consumes wire credit but is discarded.
//! The table includes one spare row for a refused stream's unsent reset.

use crate::shape::{Due, Gives, Row, Takes, Timed, drive, each, earliest, offer, sweep};
use alloc::vec::Vec;
use fictionet_core::{SM, Source, Time};
use fictionet_protocols::http2::ErrorCode;

const WINDOW: u32 = 65_535;
const MAX_WINDOW: u32 = 0x7fff_ffff;
const MIN_FRAME: u32 = 16_384;
const MAX_FRAME: u32 = 0xff_ffff;

/// One entry of a SETTINGS frame (RFC 9113 section 6.5.2), with its value
/// as sent. Unknown entries are carried and ignored.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Setting {
    HeaderTableSize(u32),
    EnablePush(u32),
    MaxConcurrentStreams(u32),
    InitialWindowSize(u32),
    MaxFrameSize(u32),
    MaxHeaderListSize(u32),
    Unknown { id: u16, value: u32 },
}

/// The values one endpoint has set (RFC 9113 section 6.5.2). `None` is the
/// initial unlimited value.
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct Settings {
    pub header_table_size: u32,
    pub enable_push: bool,
    pub max_concurrent_streams: Option<u32>,
    pub initial_window_size: u32,
    pub max_frame_size: u32,
    pub max_header_list_size: Option<u32>,
}

impl Settings {
    /// The initial values every endpoint starts from.
    pub const DEFAULT: Self = Self {
        header_table_size: 4_096,
        enable_push: true,
        max_concurrent_streams: None,
        initial_window_size: WINDOW,
        max_frame_size: MIN_FRAME,
        max_header_list_size: None,
    };

    /// Whether every value is one RFC 9113 section 6.5.2 allows.
    pub fn valid(&self) -> bool {
        self.initial_window_size <= MAX_WINDOW
            && self.max_frame_size >= MIN_FRAME
            && self.max_frame_size <= MAX_FRAME
    }

    /// The entries a SETTINGS frame carries for these values. A server
    /// leaves out ENABLE_PUSH, which it may only set to zero.
    fn entries(&self, role: Role) -> Vec<Setting> {
        let mut entries = Vec::new();
        entries.push(Setting::HeaderTableSize(self.header_table_size));
        if role == Role::Client {
            entries.push(Setting::EnablePush(u32::from(self.enable_push)));
        }
        if let Some(limit) = self.max_concurrent_streams {
            entries.push(Setting::MaxConcurrentStreams(limit));
        }
        entries.push(Setting::InitialWindowSize(self.initial_window_size));
        entries.push(Setting::MaxFrameSize(self.max_frame_size));
        if let Some(size) = self.max_header_list_size {
            entries.push(Setting::MaxHeaderListSize(size));
        }
        entries
    }
}

/// Whether one more stream fits under a concurrency limit.
fn under(count: u32, limit: Option<u32>) -> bool {
    match limit {
        Some(limit) => count < limit,
        None => true,
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Role {
    Client,
    Server,
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum State {
    Idle,
    ReservedLocal,
    ReservedRemote,
    Open,
    HalfClosedLocal,
    HalfClosedRemote,
    Closed,
    Refused,
}

/// How a frame carrying a field block fragment ends it (RFC 9113 sections
/// 4.3 and 6.10). The fields themselves are decoded outside the engine.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Fields {
    /// END_HEADERS is clear: CONTINUATION frames follow.
    More,
    /// END_HEADERS is set: the block is complete.
    End,
    /// END_HEADERS is set, and the block is an informational (1xx) response
    /// head with this status (RFC 9113 section 8.1).
    Informational(u16),
}

/// An RFC 7540 priority signal, from a PRIORITY frame or a HEADERS priority
/// field. RFC 9113 section 5.3.2 deprecates the scheme: it is checked (a
/// stream cannot depend on itself) and otherwise ignored.
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct Priority {
    pub depends: u32,
    pub exclusive: bool,
    pub weight: u8,
}

/// Typed frames. Padding is the total discarded flow-controlled octet count,
/// including the pad length octet, or zero for an unpadded frame.
pub enum Message {
    Headers {
        end_stream: bool,
        priority: Option<Priority>,
        fields: Fields,
    },
    Data {
        bytes: Vec<u8>,
        padding: u16,
        end_stream: bool,
    },
    PushPromise {
        promised: u32,
        fields: Fields,
    },
    /// The rest of the field block a HEADERS or PUSH_PROMISE started.
    Continuation {
        fields: Fields,
    },
    Reset {
        error: ErrorCode,
    },
    Priority(Priority),
    WindowUpdate {
        more: u32,
    },
    /// On stream zero. The last stream is the highest stream started by the
    /// receiver of this frame that its sender might have processed.
    Goaway {
        last_stream: u32,
        error: ErrorCode,
    },
    /// On stream zero. Asks the peer to answer with the same opaque data.
    Ping {
        data: [u8; 8],
    },
    /// On stream zero. Answers a PING with its opaque data.
    PingAck {
        data: [u8; 8],
    },
    /// On stream zero. Values the sender sets, applied in order.
    Settings(Vec<Setting>),
    /// On stream zero. Acknowledges the oldest unacknowledged SETTINGS.
    SettingsAck,
}

/// Frames that only stream zero may carry.
fn connection_only(message: &Message) -> bool {
    matches!(
        message,
        Message::Goaway { .. }
            | Message::Ping { .. }
            | Message::PingAck { .. }
            | Message::Settings(_)
            | Message::SettingsAck
    )
}

pub enum Input {
    Frame { stream: u32, message: Message },
}

/// Commands for dead names are consumed without effect. Open and Promise
/// allocate names; if admission is unavailable they leave the table unchanged.
pub enum Command {
    /// Sends these values (RFC 9113 section 6.5.3). They take effect when the
    /// peer acknowledges them. Values that break section 6.5.2 are refused.
    Settings(Settings),
    Open {
        end_stream: bool,
    },
    Promise {
        stream: u32,
    },
    Answer {
        stream: u32,
        end_stream: bool,
    },
    Accept {
        stream: u32,
    },
    Reject {
        stream: u32,
    },
    Write {
        stream: u32,
        bytes: Vec<u8>,
    },
    Read {
        stream: u32,
        more: usize,
    },
    Close {
        stream: u32,
    },
    Trailers {
        stream: u32,
    },
    Reset {
        stream: u32,
    },
    /// Graceful shutdown (RFC 9113 section 6.8): sends GOAWAY with NO_ERROR,
    /// ignores streams the peer starts after it, and finishes the others.
    Shutdown,
    /// Sends a PING (RFC 9113 section 6.7). Its answer is `Event::PingAck`.
    Ping {
        data: [u8; 8],
    },
}

pub enum Event {
    Request {
        stream: u32,
    },
    Opened {
        stream: u32,
    },
    Promised {
        stream: u32,
        parent: u32,
    },
    Response {
        stream: u32,
    },
    Writable {
        stream: u32,
        more: u32,
    },
    Data {
        stream: u32,
        bytes: Vec<u8>,
    },
    End {
        stream: u32,
    },
    Reset {
        stream: u32,
        error: ErrorCode,
    },
    Closed {
        stream: u32,
    },
    /// An informational (1xx) response head before the final response
    /// (RFC 9113 section 8.1). A later one replaces one not yet given: RFC 9110
    /// section 15.2 lets a client ignore 1xx responses.
    Informational {
        stream: u32,
        status: u16,
    },
    /// The peer sent GOAWAY. Streams this endpoint started above
    /// `last_stream` were not processed and end with REFUSED_STREAM.
    Goaway {
        last_stream: u32,
        error: ErrorCode,
    },
    /// The peer answered a PING this endpoint sent with this data.
    PingAck {
        data: [u8; 8],
    },
    /// The values in effect changed: the peer's after its SETTINGS, ours
    /// after the peer acknowledged them.
    Settings {
        local: Settings,
        peer: Settings,
    },
    Error(ErrorCode),
}

pub enum Wire {
    Frame {
        stream: u32,
        message: Message,
    },
    /// Close the transport. Given after an error GOAWAY, and after a GOAWAY
    /// in either direction once no stream is left.
    Close,
}

/// A field block waiting for CONTINUATION frames.
#[derive(Clone, Copy)]
enum Block {
    Headers {
        stream: u32,
        end_stream: bool,
        priority: Option<Priority>,
    },
    Promise { stream: u32, promised: u32 },
}

impl Block {
    fn stream(self) -> u32 {
        match self {
            Block::Headers { stream, .. } | Block::Promise { stream, .. } => stream,
        }
    }

    /// The frame the whole block amounts to.
    fn complete(self, fields: Fields) -> Message {
        match self {
            Block::Headers {
                end_stream,
                priority,
                ..
            } => Message::Headers {
                end_stream,
                priority,
                fields,
            },
            Block::Promise { promised, .. } => Message::PushPromise { promised, fields },
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Direction {
    Send,
    Receive,
}

#[derive(Clone, Copy)]
enum Signal {
    Headers(bool),
    Data(bool),
    Promise,
    Reset,
    Priority,
    Window,
}

fn active(state: State) -> bool {
    matches!(
        state,
        State::Open | State::HalfClosedLocal | State::HalfClosedRemote
    )
}

fn end(state: State, direction: Direction, flag: bool) -> State {
    if !flag {
        return state;
    }
    match (state, direction) {
        (State::Open, Direction::Send) => State::HalfClosedLocal,
        (State::Open, Direction::Receive) => State::HalfClosedRemote,
        (State::HalfClosedLocal, Direction::Receive)
        | (State::HalfClosedRemote, Direction::Send) => State::Closed,
        _ => state,
    }
}

fn transition(state: State, direction: Direction, signal: Signal) -> Result<State, ErrorCode> {
    match signal {
        Signal::Priority => Ok(state),
        Signal::Reset => match (state, direction) {
            (State::Idle, _) => Err(ErrorCode::ProtocolError),
            (State::Closed | State::Refused, Direction::Send) => Err(ErrorCode::StreamClosed),
            _ => Ok(State::Closed),
        },
        Signal::Window => match (state, direction) {
            (State::Idle, _)
            | (State::ReservedLocal, Direction::Send)
            | (State::ReservedRemote, Direction::Receive) => Err(ErrorCode::ProtocolError),
            (State::Closed | State::Refused, Direction::Send) => Err(ErrorCode::StreamClosed),
            _ => Ok(state),
        },
        Signal::Headers(flag) => {
            let opened = match (state, direction) {
                (State::Idle, _) => State::Open,
                (State::ReservedLocal, Direction::Send) => State::HalfClosedRemote,
                (State::ReservedRemote, Direction::Receive) => State::HalfClosedLocal,
                (State::Open, _)
                | (State::HalfClosedLocal, Direction::Receive)
                | (State::HalfClosedRemote, Direction::Send) => state,
                (State::Closed | State::Refused, Direction::Receive) => return Ok(state),
                (State::HalfClosedLocal, Direction::Send)
                | (State::HalfClosedRemote, Direction::Receive)
                | (State::Closed | State::Refused, Direction::Send) => {
                    return Err(ErrorCode::StreamClosed);
                }
                _ => return Err(ErrorCode::ProtocolError),
            };
            Ok(end(opened, direction, flag))
        }
        Signal::Data(flag) => match (state, direction) {
            (State::Open, _)
            | (State::HalfClosedLocal, Direction::Receive)
            | (State::HalfClosedRemote, Direction::Send) => Ok(end(state, direction, flag)),
            (State::Closed | State::Refused, Direction::Receive) => Ok(state),
            (State::HalfClosedLocal, Direction::Send)
            | (State::HalfClosedRemote, Direction::Receive)
            | (State::Closed | State::Refused, Direction::Send) => Err(ErrorCode::StreamClosed),
            _ => Err(ErrorCode::ProtocolError),
        },
        Signal::Promise => match (state, direction) {
            (State::Open, _)
            | (State::HalfClosedLocal, Direction::Receive)
            | (State::HalfClosedRemote, Direction::Send)
            | (State::Closed | State::Refused, Direction::Receive) => Ok(state),
            (State::HalfClosedLocal, Direction::Send)
            | (State::HalfClosedRemote, Direction::Receive)
            | (State::Closed | State::Refused, Direction::Send) => Err(ErrorCode::StreamClosed),
            _ => Err(ErrorCode::ProtocolError),
        },
    }
}

// Credit reserves both windows before a writer can offer bytes.
fn grant(queued: u32, credit: u32, window: i64, connection: u32) -> u32 {
    let used = queued.saturating_add(credit);
    let positive = window.clamp(0, MAX_WINDOW as i64) as u32;
    WINDOW
        .saturating_sub(used)
        .min(positive.saturating_sub(used))
        .min(connection)
}

fn written(credit: u32, bytes: usize) -> Option<u32> {
    if bytes > credit as usize {
        None
    } else {
        Some(credit.saturating_sub(bytes as u32))
    }
}

fn window_update(window: i64, more: u32) -> Result<i64, ErrorCode> {
    if more == 0 || more > MAX_WINDOW {
        return Err(ErrorCode::ProtocolError);
    }
    let next = match window.checked_add(more as i64) {
        Some(next) => next,
        None => return Err(ErrorCode::FlowControlError),
    };
    if next > MAX_WINDOW as i64 {
        Err(ErrorCode::FlowControlError)
    } else {
        Ok(next)
    }
}

fn initial_window(window: i64, old: u32, new: u32) -> Result<i64, ErrorCode> {
    if new > MAX_WINDOW {
        return Err(ErrorCode::FlowControlError);
    }
    let delta = (new as i64).saturating_sub(old as i64);
    let next = match window.checked_add(delta) {
        Some(next) => next,
        None => return Err(ErrorCode::FlowControlError),
    };
    if next > MAX_WINDOW as i64 {
        Err(ErrorCode::FlowControlError)
    } else {
        Ok(next)
    }
}

fn received(window: i64, bytes: usize, padding: u16) -> Result<i64, ErrorCode> {
    if padding > 256 {
        return Err(ErrorCode::FrameSizeError);
    }
    let size = match i64::try_from(bytes) {
        Ok(n) => n.saturating_add(i64::from(padding)),
        Err(_) => return Err(ErrorCode::FlowControlError),
    };
    if size == 0 {
        Ok(window)
    } else if size > window {
        Err(ErrorCode::FlowControlError)
    } else {
        Ok(window.saturating_sub(size))
    }
}

/// The WINDOW_UPDATE increment that brings `window` back to `room`.
fn replenish(room: i64, window: i64) -> u32 {
    let more = room.saturating_sub(window);
    if more <= 0 {
        0
    } else {
        u32::try_from(more).unwrap_or(MAX_WINDOW)
    }
}

/// PING frames each queue holds (RFC 9113 section 10.5): answers to the
/// peer's PINGs, our PINGs waiting for an ACK, and matched ACKs waiting to be
/// reported.
const PINGS: usize = 8;

/// SETTINGS frames of ours waiting for an ACK. Values set beyond these wait,
/// and newer values replace them.
const UNACKED: usize = 4;

/// At most K items, oldest first.
#[derive(Clone, Copy)]
struct Queue<T: Copy, const K: usize> {
    items: [T; K],
    len: usize,
}

impl<T: Copy, const K: usize> Queue<T, K> {
    fn new(fill: T) -> Self {
        Self {
            items: [fill; K],
            len: 0,
        }
    }

    fn full(&self) -> bool {
        self.len >= K
    }

    fn get(&self, at: usize) -> Option<T> {
        if at >= self.len {
            return None;
        }
        match self.items.get(at) {
            Some(&item) => Some(item),
            None => None,
        }
    }

    fn set(&mut self, at: usize, item: T) {
        if let Some(entry) = self.items.get_mut(at) {
            *entry = item;
        }
    }

    /// Adds `item` last. A full queue is left as it is; callers check `full`.
    fn push(&mut self, item: T) {
        if self.len < K {
            self.set(self.len, item);
            self.len = self.len.saturating_add(1);
        }
    }

    /// Removes the item at `at`, keeping the order of the rest.
    fn remove(&mut self, at: usize) {
        if at >= self.len {
            return;
        }
        let last = self.len.saturating_sub(1);
        let mut i = at;
        while i < last {
            let j = i.saturating_add(1);
            if let Some(item) = self.get(j) {
                self.set(i, item);
            }
            i = j;
        }
        self.len = last;
    }

    fn pop(&mut self) -> Option<T> {
        let item = self.get(0)?;
        self.remove(0);
        Some(item)
    }
}

#[derive(Clone, Copy)]
struct Slot {
    id: u32,
    state: State,
    parent: u32,
    pending: bool,
    request: bool,
    deadline: u64,
    opened: bool,
    promised: bool,
    promise_out: bool,
    response: bool,
    head_in: bool,
    informational: Option<u16>,
    headers_out: Option<bool>,
    end_in: bool,
    end_out: bool,
    trailers: bool,
    reset_out: Option<ErrorCode>,
    reset_event: Option<ErrorCode>,
    write_credit: u32,
    read_credit: usize,
    send_window: i64,
    recv_window: i64,
}

impl Slot {
    const EMPTY: Self = Self {
        id: 0,
        state: State::Closed,
        parent: 0,
        pending: false,
        request: false,
        deadline: 0,
        opened: false,
        promised: false,
        promise_out: false,
        response: false,
        head_in: false,
        informational: None,
        headers_out: None,
        end_in: false,
        end_out: false,
        trailers: false,
        reset_out: None,
        reset_event: None,
        write_credit: 0,
        read_credit: 0,
        send_window: 0,
        recv_window: WINDOW as i64,
    };
}

#[derive(Clone, Copy)]
enum RowSignal {
    Initialize {
        direction: Direction,
        end: bool,
        reserved: bool,
        refused: bool,
    },
    Protocol {
        direction: Direction,
        signal: Signal,
    },
    Reset {
        error: ErrorCode,
        send: bool,
    },
    Release,
}
impl Row<RowSignal> for Slot {
    fn on(mut self, signal: RowSignal) -> (Self, bool) {
        match signal {
            RowSignal::Initialize {
                direction,
                end: flag,
                reserved,
                refused,
            } => {
                self.state = if reserved {
                    match direction {
                        Direction::Send => State::ReservedLocal,
                        Direction::Receive => State::ReservedRemote,
                    }
                } else {
                    match transition(State::Idle, direction, Signal::Headers(flag)) {
                        Ok(next) => next,
                        Err(_) => return (self, false),
                    }
                };
                if refused {
                    self.state = match transition(self.state, Direction::Send, Signal::Reset) {
                        Ok(State::Closed) => State::Refused,
                        Ok(next) => next,
                        Err(_) => return (self, false),
                    };
                }
            }
            RowSignal::Protocol { direction, signal } => {
                match transition(self.state, direction, signal) {
                    Ok(next) => self.state = next,
                    Err(_) => return (self, false),
                }
            }
            RowSignal::Reset { error, send } => {
                self = Slot {
                    id: self.id,
                    reset_out: if send { Some(error) } else { None },
                    reset_event: Some(error),
                    ..Slot::EMPTY
                };
            }
            RowSignal::Release => self = Slot::EMPTY,
        }
        (self, true)
    }
}

/// A bounded table for one connection. At most N minus one streams are
/// admitted; the remaining row carries a refusal until its reset is pulled.
/// Each direction buffers at most the initial window per stream; receive
/// buffering across the connection is also bounded by the initial window.
/// PING and SETTINGS queues hold at most PINGS and UNACKED frames.
pub struct Http2<const N: usize> {
    role: Role,
    slots: [Slot; N],
    rx: Vec<Vec<u8>>,
    tx: Vec<Vec<u8>>,
    local_high: u32,
    remote_high: u32,
    peer: Settings,
    local: Settings,
    sent: Queue<Settings, UNACKED>,
    settings_written: usize,
    prefaced: bool,
    waiting: Option<Settings>,
    acks_out: u32,
    settings_event: bool,
    timeout: u64,
    send_window: u32,
    reserved: u32,
    recv_window: i64,
    buffered: u32,
    error: Option<ErrorCode>,
    event_error: bool,
    sent_goaway: Option<u32>,
    goaway_out: bool,
    received_goaway: Option<u32>,
    goaway_event: Option<(u32, ErrorCode)>,
    closed: bool,
    wire_cursor: usize,
    event_cursor: usize,
    answers: Queue<[u8; 8], PINGS>,
    pings: Queue<[u8; 8], PINGS>,
    pings_sent: usize,
    pongs: Queue<[u8; 8], PINGS>,
    block: Option<Block>,
}

impl<const N: usize> Http2<N> {
    /// `settings` go out first, in the connection preface. Settings that
    /// break RFC 9113 section 6.5.2 are refused and the initial values stay.
    pub fn new(role: Role, settings: Settings, timeout: u64) -> Self {
        let mut rx = Vec::new();
        let mut tx = Vec::new();
        let mut sent = Queue::new(Settings::DEFAULT);
        sent.push(if settings.valid() {
            settings
        } else {
            Settings::DEFAULT
        });
        let mut i = 0usize;
        while i < N {
            rx.push(Vec::new());
            tx.push(Vec::new());
            i = i.saturating_add(1);
        }
        Self {
            role,
            slots: [Slot::EMPTY; N],
            rx,
            tx,
            local_high: 0,
            remote_high: 0,
            peer: Settings::DEFAULT,
            local: Settings::DEFAULT,
            sent,
            settings_written: 0,
            prefaced: false,
            waiting: None,
            acks_out: 0,
            settings_event: false,
            timeout,
            send_window: WINDOW,
            reserved: 0,
            recv_window: WINDOW as i64,
            buffered: 0,
            error: None,
            event_error: false,
            sent_goaway: None,
            goaway_out: false,
            received_goaway: None,
            goaway_event: None,
            closed: false,
            wire_cursor: 0,
            event_cursor: 0,
            answers: Queue::new([0; 8]),
            pings: Queue::new([0; 8]),
            pings_sent: 0,
            pongs: Queue::new([0; 8]),
            block: None,
        }
    }

    fn local(&self, id: u32) -> bool {
        match self.role {
            Role::Client => id % 2 == 1,
            Role::Server => id % 2 == 0,
        }
    }

    fn find(&self, id: u32) -> Option<usize> {
        if id == 0 {
            return None;
        }
        let mut i = 0usize;
        while i < N {
            let slot = *self.slots.get(i)?;
            if slot.id == id {
                return Some(i);
            }
            i = i.saturating_add(1);
        }
        None
    }

    fn vacancy(&self) -> (Option<usize>, usize) {
        let mut first = None;
        let mut count = 0usize;
        let mut i = 0usize;
        while i < N {
            if let Some(&slot) = self.slots.get(i) {
                if slot.id == 0 {
                    if first.is_none() {
                        first = Some(i);
                    }
                    count = count.saturating_add(1);
                }
            }
            i = i.saturating_add(1);
        }
        (first, count)
    }

    pub fn state(&self, id: u32) -> Result<State, ErrorCode> {
        if id == 0 || id > MAX_WINDOW {
            return Err(ErrorCode::ProtocolError);
        }
        if let Some(i) = self.find(id) {
            if let Some(&slot) = self.slots.get(i) {
                return Ok(slot.state);
            }
        }
        let high = if self.local(id) {
            self.local_high
        } else {
            self.remote_high
        };
        Ok(if id <= high {
            State::Closed
        } else {
            State::Idle
        })
    }

    pub fn active_streams(&self, local: bool) -> u32 {
        let mut count = 0u32;
        let mut i = 0usize;
        while i < N {
            if let Some(&slot) = self.slots.get(i) {
                if slot.id != 0 && self.local(slot.id) == local && active(slot.state) {
                    count = count.saturating_add(1);
                }
            }
            i = i.saturating_add(1);
        }
        count
    }

    fn put(&mut self, i: usize, slot: Slot) {
        if let Some(entry) = self.slots.get_mut(i) {
            *entry = slot;
        }
    }

    fn release(&mut self, i: usize) {
        if let Some(&slot) = self.slots.get(i) {
            self.reserved = self.reserved.saturating_sub(slot.write_credit);
        }
        if let Some(bytes) = self.rx.get_mut(i) {
            self.buffered = self.buffered.saturating_sub(bytes.len() as u32);
            bytes.clear();
        }
        if let Some(bytes) = self.tx.get_mut(i) {
            self.reserved = self.reserved.saturating_sub(bytes.len() as u32);
            bytes.clear();
        }
        if let Some(row) = self.slots.get_mut(i..i.saturating_add(1)) {
            offer(row, RowSignal::Release);
        }
    }

    fn reset(&mut self, i: usize, error: ErrorCode, send: bool) {
        if let Some(mut slot) = self.slots.get(i).copied() {
            self.release(i);
            slot = slot.on(RowSignal::Reset { error, send }).0;
            self.put(i, slot);
        }
    }

    /// A NO_ERROR reset after a complete response (RFC 9113 section 8.1):
    /// the request stops, and the response stays readable.
    fn stop_sending(&mut self, i: usize) {
        let Some(mut slot) = self.slots.get(i).copied() else {
            return;
        };
        self.reserved = self.reserved.saturating_sub(slot.write_credit);
        if let Some(bytes) = self.tx.get_mut(i) {
            self.reserved = self.reserved.saturating_sub(bytes.len() as u32);
            bytes.clear();
        }
        slot = slot
            .on(RowSignal::Protocol {
                direction: Direction::Receive,
                signal: Signal::Reset,
            })
            .0;
        slot.write_credit = 0;
        slot.end_out = false;
        slot.trailers = false;
        slot.headers_out = None;
        self.put(i, slot);
    }

    fn fail(&mut self, error: ErrorCode) {
        if self.error.is_some() {
            return;
        }
        self.error = Some(error);
        self.event_error = true;
        self.sent_goaway = Some(match self.sent_goaway {
            Some(last) => last.min(self.remote_high),
            None => self.remote_high,
        });
        self.goaway_out = true;
        self.pings = Queue::new([0; 8]);
        self.pings_sent = 0;
        self.reserved = 0;
        self.buffered = 0;
        for bytes in &mut self.rx {
            bytes.clear();
        }
        for bytes in &mut self.tx {
            bytes.clear();
        }
        each(&mut self.slots, RowSignal::Release);
    }

    /// Cancels every pending stream whose deadline has come.
    fn expire(&mut self, now: Time) -> bool {
        let mut did = false;
        let mut i = 0usize;
        while i < N {
            if let Some(slot) = self.slots.get(i).copied() {
                if slot.id != 0 && slot.pending && now.0 >= slot.deadline {
                    self.reset(i, ErrorCode::Cancel, true);
                    did = true;
                }
            }
            i = i.saturating_add(1);
        }
        did
    }

    fn refuse(&mut self, i: usize, id: u32) {
        self.remote_high = self.remote_high.max(id);
        self.put(
            i,
            Slot {
                id,
                reset_out: Some(ErrorCode::RefusedStream),
                ..Slot::EMPTY
            }
            .on(RowSignal::Initialize {
                direction: Direction::Receive,
                end: false,
                reserved: false,
                refused: true,
            })
            .0,
        );
    }

    fn open(&mut self, end_stream: bool, parent: u32) -> bool {
        let (vacant, free) = self.vacancy();
        if free <= 1
            || (parent == 0 && !under(self.active_streams(true), self.peer.max_concurrent_streams))
            || (parent != 0 && !self.peer.enable_push)
        {
            return false;
        }
        let Some(i) = vacant else {
            return false;
        };
        let id = if self.local_high == 0 {
            match self.role {
                Role::Client => 1,
                Role::Server => 2,
            }
        } else {
            let Some(id) = self.local_high.checked_add(2) else {
                return false;
            };
            id
        };
        if id > MAX_WINDOW || self.sent_goaway.is_some() || self.received_goaway.is_some() {
            return false;
        }
        if parent == 0 && self.role != Role::Client {
            return false;
        }
        if parent != 0 {
            if self.role != Role::Server || parent % 2 == 0 {
                return false;
            }
            let Some(p) = self.find(parent) else {
                return false;
            };
            let Some(&slot) = self.slots.get(p) else {
                return false;
            };
            if transition(slot.state, Direction::Send, Signal::Promise).is_err() {
                return false;
            }
        }
        self.local_high = id;
        self.put(
            i,
            Slot {
                id,
                parent,
                opened: true,
                headers_out: if parent == 0 { Some(end_stream) } else { None },
                promise_out: parent != 0,
                send_window: i64::from(self.peer.initial_window_size),
                recv_window: i64::from(self.local.initial_window_size),
                ..Slot::EMPTY
            }
            .on(RowSignal::Initialize {
                direction: Direction::Send,
                end: end_stream,
                reserved: parent != 0,
                refused: false,
            })
            .0,
        );
        true
    }

    fn peer_headers(&mut self, now: Time, id: u32, flag: bool, fields: Fields) {
        let state = match self.state(id) {
            Ok(s) => s,
            Err(e) => {
                self.fail(e);
                return;
            }
        };
        let status = match fields {
            Fields::Informational(status) => Some(status),
            Fields::More | Fields::End => None,
        };
        if state == State::Idle {
            if self.role != Role::Server || id % 2 == 0 || status.is_some() {
                self.fail(ErrorCode::ProtocolError);
                return;
            }
            let (vacant, free) = self.vacancy();
            let Some(i) = vacant else {
                return;
            };
            if free <= 1
                || !under(
                    self.active_streams(false),
                    self.local.max_concurrent_streams,
                )
            {
                self.refuse(i, id);
                return;
            }
            self.remote_high = id;
            self.put(
                i,
                Slot {
                    id,
                    pending: true,
                    request: true,
                    head_in: true,
                    deadline: now.0.saturating_add(self.timeout),
                    end_in: flag,
                    send_window: i64::from(self.peer.initial_window_size),
                    recv_window: i64::from(self.local.initial_window_size),
                    ..Slot::EMPTY
                }
                .on(RowSignal::Initialize {
                    direction: Direction::Receive,
                    end: flag,
                    reserved: false,
                    refused: false,
                })
                .0,
            );
            return;
        }
        let _next = match transition(state, Direction::Receive, Signal::Headers(flag)) {
            Ok(s) => s,
            Err(ErrorCode::StreamClosed) => {
                if let Some(i) = self.find(id) {
                    self.reset(i, ErrorCode::StreamClosed, true);
                }
                return;
            }
            Err(e) => {
                self.fail(e);
                return;
            }
        };
        if let Some(i) = self.find(id) {
            if let Some(mut slot) = self.slots.get(i).copied() {
                if matches!(state, State::Closed | State::Refused) {
                    return;
                }
                // RFC 9113 sections 8.1 and 8.6: a 1xx head comes only from a
                // server, before the final head, without END_STREAM, and is
                // never 101. After the final head, HEADERS must end the stream.
                let malformed = match status {
                    Some(code) => {
                        self.role == Role::Server
                            || flag
                            || slot.head_in
                            || code == 101
                            || !(100..200).contains(&code)
                    }
                    None => slot.head_in && !flag,
                };
                if malformed {
                    self.protocol_fault(id);
                    return;
                }
                if state == State::ReservedRemote
                    && !under(
                        self.active_streams(false),
                        self.local.max_concurrent_streams,
                    )
                {
                    self.release(i);
                    self.refuse(i, id);
                    return;
                }
                slot = slot
                    .on(RowSignal::Protocol {
                        direction: Direction::Receive,
                        signal: Signal::Headers(flag),
                    })
                    .0;
                match status {
                    Some(code) => slot.informational = Some(code),
                    None => {
                        slot.response = !slot.head_in;
                        slot.head_in = true;
                    }
                }
                slot.end_in |= flag;
                self.put(i, slot);
            }
        }
    }

    fn peer_data(&mut self, id: u32, bytes: Vec<u8>, padding: u16, flag: bool) {
        let remaining = match received(self.recv_window, bytes.len(), padding) {
            Ok(n) => n,
            Err(e) => {
                self.fail(e);
                return;
            }
        };
        self.recv_window = remaining;
        let state = match self.state(id) {
            Ok(s) => s,
            Err(e) => {
                self.fail(e);
                return;
            }
        };
        let _next = match transition(state, Direction::Receive, Signal::Data(flag)) {
            Ok(s) => s,
            Err(ErrorCode::StreamClosed) => {
                if let Some(i) = self.find(id) {
                    self.reset(i, ErrorCode::StreamClosed, true);
                }
                return;
            }
            Err(e) => {
                self.fail(e);
                return;
            }
        };
        if matches!(state, State::Closed | State::Refused) {
            return;
        }
        if let Some(i) = self.find(id) {
            if let Some(mut slot) = self.slots.get(i).copied() {
                slot.recv_window = match received(slot.recv_window, bytes.len(), padding) {
                    Ok(n) => n,
                    Err(e) => {
                        self.reset(i, e, true);
                        return;
                    }
                };
                if let Some(buffer) = self.rx.get_mut(i) {
                    buffer.extend_from_slice(&bytes);
                }
                self.buffered = self.buffered.saturating_add(bytes.len() as u32);
                slot = slot
                    .on(RowSignal::Protocol {
                        direction: Direction::Receive,
                        signal: Signal::Data(flag),
                    })
                    .0;
                slot.end_in |= flag;
                self.put(i, slot);
            }
        }
    }

    /// RFC 9113 sections 4.3 and 6.10. A field block is a contiguous run of
    /// frames: HEADERS or PUSH_PROMISE without END_HEADERS is followed only by
    /// CONTINUATION on the same stream until END_HEADERS. Anything else is a
    /// connection PROTOCOL_ERROR. The whole block is then one frame.
    fn peer(&mut self, now: Time, input: Input) {
        let Input::Frame { stream, message } = input;
        match (self.block, message) {
            (Some(block), Message::Continuation { fields }) if block.stream() == stream => {
                if fields != Fields::More {
                    self.block = None;
                    self.whole(now, stream, block.complete(fields));
                }
            }
            (Some(_), _) | (None, Message::Continuation { .. }) => {
                self.fail(ErrorCode::ProtocolError)
            }
            (
                None,
                Message::Headers {
                    end_stream,
                    priority,
                    fields: Fields::More,
                },
            ) if stream != 0 => {
                self.block = Some(Block::Headers {
                    stream,
                    end_stream,
                    priority,
                })
            }
            (
                None,
                Message::PushPromise {
                    promised,
                    fields: Fields::More,
                },
            ) if stream != 0 => self.block = Some(Block::Promise { stream, promised }),
            (None, message) => self.whole(now, stream, message),
        }
    }

    /// One frame or one whole field block. RFC 9113 section 5.3.1: a stream
    /// that depends on itself is a stream error, checked once the block is
    /// whole so that its CONTINUATION frames are still taken.
    fn whole(&mut self, now: Time, stream: u32, message: Message) {
        let dependent = match &message {
            Message::Priority(priority)
            | Message::Headers {
                priority: Some(priority),
                ..
            } => priority.depends == stream,
            _ => false,
        };
        if dependent && stream != 0 {
            self.protocol_fault(stream);
        } else {
            self.frame(now, stream, message);
        }
    }

    /// A stream PROTOCOL_ERROR: a self-dependency (RFC 9113 section 5.3.1) or
    /// a malformed message (section 8.1.1). A stream with no live state cannot
    /// be reset, so the error is then a connection error (section 5.4.1).
    fn protocol_fault(&mut self, stream: u32) {
        let live = match self.find(stream) {
            Some(i) => match self.slots.get(i) {
                Some(&slot) if !matches!(slot.state, State::Closed | State::Refused) => Some(i),
                _ => None,
            },
            None => None,
        };
        match live {
            Some(i) => self.reset(i, ErrorCode::ProtocolError, true),
            None => self.fail(ErrorCode::ProtocolError),
        }
    }

    fn frame(&mut self, now: Time, stream: u32, message: Message) {
        if stream == 0 {
            match message {
                Message::WindowUpdate { more } => {
                    match window_update(i64::from(self.send_window), more) {
                        Ok(n) => self.send_window = n as u32,
                        Err(e) => self.fail(e),
                    }
                }
                Message::Goaway { last_stream, error } => self.peer_goaway(last_stream, error),
                Message::Ping { data } => self.answers.push(data),
                Message::Settings(entries) => self.peer_settings(&entries),
                Message::SettingsAck => self.settings_ack(),
                Message::PingAck { data } => self.peer_ping_ack(data),
                _ => self.fail(ErrorCode::ProtocolError),
            }
            return;
        }
        if stream > MAX_WINDOW || connection_only(&message) {
            self.fail(ErrorCode::ProtocolError);
            return;
        }
        if self.ignored(stream) {
            // RFC 9113 section 6.8: DATA on an ignored stream still
            // counts toward the connection window.
            if let Message::Data { bytes, padding, .. } = message {
                match received(self.recv_window, bytes.len(), padding) {
                    Ok(n) => self.recv_window = n,
                    Err(e) => self.fail(e),
                }
            }
            return;
        }
        match message {
            Message::Headers {
                end_stream, fields, ..
            } => self.peer_headers(now, stream, end_stream, fields),
            Message::Continuation { .. } => self.fail(ErrorCode::ProtocolError),
            Message::Data {
                bytes,
                padding,
                end_stream,
            } => self.peer_data(stream, bytes, padding, end_stream),
            Message::Priority(_) => {
                if let Ok(state) = self.state(stream) {
                    if let Err(e) = transition(state, Direction::Receive, Signal::Priority) {
                        self.fail(e);
                    }
                }
            }
            Message::Reset { error } => {
                let state = match self.state(stream) {
                    Ok(s) => s,
                    Err(e) => {
                        self.fail(e);
                        return;
                    }
                };
                if let Err(e) = transition(state, Direction::Receive, Signal::Reset) {
                    self.fail(e);
                } else if let Some(i) = self.find(stream) {
                    if let Some(&slot) = self.slots.get(i) {
                        let complete = error == ErrorCode::NoError
                            && self.role == Role::Client
                            && slot.state == State::HalfClosedRemote;
                        if complete {
                            self.stop_sending(i);
                        } else if !matches!(slot.state, State::Closed | State::Refused) {
                            self.reset(i, error, false);
                        }
                    }
                }
            }
            Message::WindowUpdate { more } => {
                let state = match self.state(stream) {
                    Ok(s) => s,
                    Err(e) => {
                        self.fail(e);
                        return;
                    }
                };
                if let Err(e) = transition(state, Direction::Receive, Signal::Window) {
                    self.fail(e);
                    return;
                }
                if let Some(i) = self.find(stream) {
                    if let Some(mut slot) = self.slots.get(i).copied() {
                        if matches!(slot.state, State::Closed | State::Refused) {
                            return;
                        }
                        match window_update(slot.send_window, more) {
                            Ok(n) => {
                                slot.send_window = n;
                                self.put(i, slot);
                            }
                            Err(e) => self.reset(i, e, true),
                        }
                    }
                }
            }
            Message::PushPromise { promised, fields } => {
                // A promised request carries no response status (section 8.4).
                if matches!(fields, Fields::Informational(_)) {
                    self.fail(ErrorCode::ProtocolError);
                    return;
                }
                let state = match self.state(stream) {
                    Ok(s) => s,
                    Err(e) => {
                        self.fail(e);
                        return;
                    }
                };
                if self.ignored(promised) {
                    return;
                }
                if self.role != Role::Client
                    || !self.local.enable_push
                    || !self.local(stream)
                    || self.local(promised)
                    || !matches!(self.state(promised), Ok(State::Idle))
                    || transition(state, Direction::Receive, Signal::Promise).is_err()
                {
                    self.fail(ErrorCode::ProtocolError);
                    return;
                }
                let (vacant, free) = self.vacancy();
                if let Some(i) = vacant {
                    if free <= 1 {
                        self.refuse(i, promised);
                    } else {
                        self.remote_high = promised;
                        self.put(
                            i,
                            Slot {
                                id: promised,
                                parent: stream,
                                promised: true,
                                pending: true,
                                deadline: now.0.saturating_add(self.timeout),
                                send_window: i64::from(self.peer.initial_window_size),
                                recv_window: i64::from(self.local.initial_window_size),
                                ..Slot::EMPTY
                            }
                            .on(RowSignal::Initialize {
                                direction: Direction::Receive,
                                end: false,
                                reserved: true,
                                refused: false,
                            })
                            .0,
                        );
                    }
                }
            }
            Message::Goaway { .. }
            | Message::Ping { .. }
            | Message::PingAck { .. }
            | Message::Settings(_)
            | Message::SettingsAck => {}
        }
    }

    /// After this endpoint sent GOAWAY, frames on streams the peer started
    /// above the last stream are ignored (RFC 9113 section 6.8).
    fn ignored(&self, id: u32) -> bool {
        match self.sent_goaway {
            Some(last) => !self.local(id) && id > last,
            None => false,
        }
    }

    /// RFC 9113 section 6.8. Streams this endpoint started above the last
    /// stream were not processed: they end with REFUSED_STREAM and no reset
    /// is sent. The last stream never increases.
    fn peer_goaway(&mut self, last_stream: u32, error: ErrorCode) {
        let last = match self.received_goaway {
            Some(before) => before.min(last_stream),
            None => last_stream,
        };
        self.received_goaway = Some(last);
        self.goaway_event = Some((last, error));
        let mut i = 0usize;
        while i < N {
            let unprocessed = match self.slots.get(i) {
                Some(&slot) => {
                    slot.id != 0
                        && self.local(slot.id)
                        && slot.id > last
                        && !matches!(slot.state, State::Closed | State::Refused)
                }
                None => false,
            };
            if unprocessed {
                self.reset(i, ErrorCode::RefusedStream, false);
            }
            i = i.saturating_add(1);
        }
    }

    /// RFC 9113 sections 6.5.2 and 6.5.3. Each entry is applied in order;
    /// an invalid value is a connection error. Once all are applied, an ACK
    /// is owed.
    fn peer_settings(&mut self, entries: &[Setting]) {
        let mut i = 0usize;
        while i < entries.len() && self.error.is_none() {
            if let Some(&entry) = entries.get(i) {
                self.peer_setting(entry);
            }
            i = i.saturating_add(1);
        }
        if self.error.is_none() {
            self.acks_out = self.acks_out.saturating_add(1);
            self.settings_event = true;
        }
    }

    fn peer_setting(&mut self, entry: Setting) {
        match entry {
            Setting::HeaderTableSize(size) => self.peer.header_table_size = size,
            Setting::EnablePush(value) => {
                if value > 1 || (value == 1 && self.role == Role::Client) {
                    self.fail(ErrorCode::ProtocolError);
                } else {
                    self.peer.enable_push = value == 1;
                }
            }
            Setting::MaxConcurrentStreams(limit) => self.peer.max_concurrent_streams = Some(limit),
            Setting::InitialWindowSize(new) => self.peer_initial_window(new),
            Setting::MaxFrameSize(size) => {
                if (MIN_FRAME..=MAX_FRAME).contains(&size) {
                    self.peer.max_frame_size = size;
                } else {
                    self.fail(ErrorCode::ProtocolError);
                }
            }
            Setting::MaxHeaderListSize(size) => self.peer.max_header_list_size = Some(size),
            Setting::Unknown { .. } => {}
        }
    }

    /// RFC 9113 section 6.9.2. Every stream's send window moves by the
    /// difference; a window above the maximum is a connection error.
    fn peer_initial_window(&mut self, new: u32) {
        if new > MAX_WINDOW {
            self.fail(ErrorCode::FlowControlError);
            return;
        }
        let old = self.peer.initial_window_size;
        let mut i = 0usize;
        while i < N && self.error.is_none() {
            if let Some(mut slot) = self.slots.get(i).copied() {
                if slot.id != 0 {
                    match initial_window(slot.send_window, old, new) {
                        Ok(n) => {
                            slot.send_window = n;
                            self.put(i, slot);
                        }
                        Err(e) => self.fail(e),
                    }
                }
            }
            i = i.saturating_add(1);
        }
        self.peer.initial_window_size = new;
    }

    /// RFC 9113 section 6.5.3. The oldest SETTINGS this endpoint sent takes
    /// effect. Every stream's receive window moves by the difference in
    /// initial window size (section 6.9.2). An ACK for nothing is ignored.
    fn settings_ack(&mut self) {
        if self.settings_written == 0 {
            return;
        }
        let Some(next) = self.sent.pop() else {
            return;
        };
        self.settings_written = self.settings_written.saturating_sub(1);
        let delta = i64::from(next.initial_window_size)
            .saturating_sub(i64::from(self.local.initial_window_size));
        let mut i = 0usize;
        while i < N {
            match self.slots.get(i).copied() {
                Some(mut slot) if slot.id != 0 => {
                    slot.recv_window = slot.recv_window.saturating_add(delta);
                    self.put(i, slot);
                }
                _ => {}
            }
            i = i.saturating_add(1);
        }
        self.local = next;
        self.settings_event = true;
        if let Some(settings) = self.waiting {
            self.waiting = None;
            self.sent.push(settings);
        }
    }

    /// RFC 9113 section 6.7. An ACK matches a PING this endpoint sent; an
    /// ACK that matches none is ignored.
    fn peer_ping_ack(&mut self, data: [u8; 8]) {
        let mut i = 0usize;
        while i < self.pings_sent {
            if self.pings.get(i) == Some(data) {
                self.pings.remove(i);
                self.pings_sent = self.pings_sent.saturating_sub(1);
                self.pongs.push(data);
                return;
            }
            i = i.saturating_add(1);
        }
    }

    /// The oldest SETTINGS of ours not yet written, if any.
    fn write_settings(&mut self) -> Option<Wire> {
        let settings = self.sent.get(self.settings_written)?;
        self.settings_written = self.settings_written.saturating_add(1);
        Some(Wire::Frame {
            stream: 0,
            message: Message::Settings(settings.entries(self.role)),
        })
    }

    fn quiet(&self) -> bool {
        self.vacancy().1 == N
    }

    fn command(&mut self, command: Command) {
        match command {
            Command::Settings(settings) => {
                if settings.valid() {
                    if self.sent.full() {
                        self.waiting = Some(settings);
                    } else {
                        self.sent.push(settings);
                    }
                }
            }
            Command::Open { end_stream } => {
                self.open(end_stream, 0);
            }
            Command::Promise { stream } => {
                if self.role == Role::Server && stream != 0 {
                    self.open(false, stream);
                }
            }
            Command::Ping { data } => {
                // The oldest PING still unanswered is forgotten; its late
                // ACK is then ignored like any unmatched one.
                if self.pings.full() && self.pings_sent != 0 {
                    self.pings.remove(0);
                    self.pings_sent = self.pings_sent.saturating_sub(1);
                }
                self.pings.push(data);
            }
            Command::Shutdown => {
                if self.sent_goaway.is_none() {
                    self.sent_goaway = Some(self.remote_high);
                    self.goaway_out = true;
                }
            }
            command => {
                let id = match &command {
                    Command::Answer { stream, .. }
                    | Command::Accept { stream }
                    | Command::Reject { stream }
                    | Command::Write { stream, .. }
                    | Command::Read { stream, .. }
                    | Command::Close { stream }
                    | Command::Trailers { stream }
                    | Command::Reset { stream } => *stream,
                    _ => return,
                };
                let Some(i) = self.find(id) else {
                    return;
                };
                let Some(mut slot) = self.slots.get(i).copied() else {
                    return;
                };
                if matches!(command, Command::Accept { .. }) {
                    if slot.pending && slot.parent != 0 && !self.local(id) && !slot.promised {
                        slot.pending = false;
                        self.put(i, slot);
                    }
                    return;
                }
                if matches!(command, Command::Reject { .. }) {
                    if slot.pending {
                        self.reset(i, ErrorCode::RefusedStream, true);
                    }
                    return;
                }
                if matches!(slot.state, State::Closed | State::Refused) {
                    // A naturally closed stream may still have unread bytes.
                    if let Command::Read { more, .. } = command {
                        if slot.reset_event.is_none()
                            && slot.reset_out.is_none()
                            && slot.state != State::Refused
                        {
                            slot.read_credit = slot.read_credit.saturating_add(more);
                            self.put(i, slot);
                        }
                    }
                    return;
                }
                match command {
                    Command::Answer { end_stream, .. } => {
                        if slot.request || slot.headers_out.is_some() {
                            return;
                        }
                        if !slot.pending && slot.state != State::ReservedLocal {
                            return;
                        }
                        if slot.state == State::ReservedLocal
                            && !under(self.active_streams(true), self.peer.max_concurrent_streams)
                        {
                            return;
                        }
                        if let (next, true) = slot.on(RowSignal::Protocol {
                            direction: Direction::Send,
                            signal: Signal::Headers(end_stream),
                        }) {
                            slot = next;
                            slot.pending = false;
                            slot.headers_out = Some(end_stream);
                        }
                    }
                    Command::Reset { .. } => {
                        self.reset(i, ErrorCode::Cancel, true);
                        return;
                    }
                    Command::Read { more, .. } => {
                        slot.read_credit = slot.read_credit.saturating_add(more)
                    }
                    Command::Write { bytes, .. } => {
                        if slot.pending
                            || slot.end_out
                            || slot.trailers
                            || transition(slot.state, Direction::Send, Signal::Data(false)).is_err()
                        {
                            self.reset(i, ErrorCode::StreamClosed, true);
                            return;
                        }
                        let Some(credit) = written(slot.write_credit, bytes.len()) else {
                            self.reset(i, ErrorCode::FlowControlError, true);
                            return;
                        };
                        slot.write_credit = credit;
                        if let Some(buffer) = self.tx.get_mut(i) {
                            buffer.extend_from_slice(&bytes);
                        }
                    }
                    Command::Close { .. } | Command::Trailers { .. } => {
                        if slot.pending || slot.state == State::ReservedLocal {
                            return;
                        }
                        if transition(slot.state, Direction::Send, Signal::Data(true)).is_ok() {
                            slot.end_out = true;
                            slot.trailers = matches!(command, Command::Trailers { .. });
                            self.reserved = self.reserved.saturating_sub(slot.write_credit);
                            slot.write_credit = 0;
                        }
                    }
                    _ => return,
                }
                self.put(i, slot);
            }
        }
    }

    fn wire(&mut self, i: usize) -> Option<Wire> {
        let mut slot = *self.slots.get(i)?;
        if slot.id == 0 {
            return None;
        }
        let stream = slot.id;
        let message;
        if let Some(error) = slot.reset_out {
            slot.reset_out = None;
            if slot.state == State::Refused || slot.reset_event.is_none() {
                self.release(i);
            } else {
                self.put(i, slot);
            }
            return Some(Wire::Frame {
                stream,
                message: Message::Reset { error },
            });
        } else if slot.promise_out {
            slot.promise_out = false;
            self.put(i, slot);
            return Some(Wire::Frame {
                stream: slot.parent,
                message: Message::PushPromise {
                    promised: stream,
                    fields: Fields::End,
                },
            });
        } else if let Some(flag) = slot.headers_out {
            slot.headers_out = None;
            message = Message::Headers {
                end_stream: flag,
                priority: None,
                fields: Fields::End,
            };
        } else {
            let queued = self.tx.get(i)?.len();
            if queued != 0 && slot.send_window > 0 && self.send_window > 0 {
                let count = queued
                    .min(self.peer.max_frame_size as usize)
                    .min(slot.send_window as usize)
                    .min(self.send_window as usize);
                let tx = match self.tx.get_mut(i) {
                    Some(tx) => tx,
                    None => return None,
                };
                let mut bytes = core::mem::take(tx);
                *tx = bytes.split_off(count);
                slot.send_window = slot.send_window.saturating_sub(count as i64);
                self.send_window = self.send_window.saturating_sub(count as u32);
                self.reserved = self.reserved.saturating_sub(count as u32);
                message = Message::Data {
                    bytes,
                    padding: 0,
                    end_stream: false,
                };
            } else if queued == 0 && slot.end_out {
                slot.end_out = false;
                slot = slot
                    .on(RowSignal::Protocol {
                        direction: Direction::Send,
                        signal: if slot.trailers {
                            Signal::Headers(true)
                        } else {
                            Signal::Data(true)
                        },
                    })
                    .0;
                self.put(i, slot);
                if slot.trailers {
                    return Some(Wire::Frame {
                        stream,
                        message: Message::Headers {
                            end_stream: true,
                            priority: None,
                            fields: Fields::End,
                        },
                    });
                }
                return Some(Wire::Frame {
                    stream,
                    message: Message::Data {
                        bytes: Vec::new(),
                        padding: 0,
                        end_stream: true,
                    },
                });
            } else {
                let unread = i64::try_from(self.rx.get(i)?.len()).unwrap_or(i64::MAX);
                let room = i64::from(self.local.initial_window_size).saturating_sub(unread);
                let more = replenish(room, slot.recv_window);
                if more == 0 || !active(slot.state) || slot.state == State::HalfClosedRemote {
                    return None;
                }
                slot.recv_window = slot.recv_window.saturating_add(i64::from(more));
                message = Message::WindowUpdate { more };
            }
        }
        self.put(i, slot);
        Some(Wire::Frame { stream, message })
    }

    fn event(&mut self, i: usize) -> Option<Event> {
        let mut slot = *self.slots.get(i)?;
        if slot.id == 0 || slot.state == State::Refused {
            return None;
        }
        let stream = slot.id;
        let event;
        if let Some(error) = slot.reset_event {
            slot.reset_event = None;
            self.put(i, slot);
            if slot.reset_out.is_none() {
                self.release(i);
            }
            return Some(Event::Reset { stream, error });
        } else if slot.request {
            slot.request = false;
            event = Event::Request { stream };
        } else if slot.opened {
            slot.opened = false;
            event = Event::Opened { stream };
        } else if slot.promised {
            slot.promised = false;
            event = Event::Promised {
                stream,
                parent: slot.parent,
            };
        } else if slot.pending && slot.parent != 0 {
            return None;
        } else if let Some(status) = slot.informational {
            slot.informational = None;
            event = Event::Informational { stream, status };
        } else if slot.response {
            slot.response = false;
            event = Event::Response { stream };
        } else {
            let unread = self.rx.get(i)?.len();
            if unread != 0 && slot.read_credit != 0 {
                let count = unread.min(slot.read_credit);
                let rx = match self.rx.get_mut(i) {
                    Some(rx) => rx,
                    None => return None,
                };
                let mut bytes = core::mem::take(rx);
                *rx = bytes.split_off(count);
                slot.read_credit = slot.read_credit.saturating_sub(count);
                self.buffered = self.buffered.saturating_sub(count as u32);
                event = Event::Data { stream, bytes };
            } else if unread == 0 && slot.end_in {
                slot.end_in = false;
                event = Event::End { stream };
            } else if slot.state == State::Closed
                && unread == 0
                && self.tx.get(i)?.is_empty()
                && slot.headers_out.is_none()
                && slot.reset_out.is_none()
            {
                self.release(i);
                return Some(Event::Closed { stream });
            } else {
                if slot.pending || slot.end_out || slot.trailers || slot.headers_out.is_some() {
                    return None;
                }
                if !active(slot.state) || slot.state == State::HalfClosedLocal {
                    return None;
                }
                let more = grant(
                    self.tx.get(i)?.len() as u32,
                    slot.write_credit,
                    slot.send_window,
                    self.send_window.saturating_sub(self.reserved),
                );
                if more == 0 {
                    return None;
                }
                slot.write_credit = slot.write_credit.saturating_add(more);
                self.reserved = self.reserved.saturating_add(more);
                event = Event::Writable { stream, more };
            }
        }
        self.put(i, slot);
        Some(event)
    }
}

impl Due for Slot {
    fn due(&self) -> Option<Time> {
        if self.id != 0 && self.pending {
            Some(Time(self.deadline))
        } else {
            None
        }
    }
}

impl<const N: usize> Timed for Http2<N> {
    fn tick(&mut self, now: Time) -> bool {
        self.expire(now)
    }

    fn wake(&self) -> Option<Time> {
        earliest(&self.slots)
    }
}

impl<const N: usize> Takes<Input> for Http2<N> {
    /// Each frame queues at most one PING answer or one matched ACK, so a
    /// full queue waits for the wire or the events to be pulled.
    fn room(&self) -> bool {
        self.error.is_none()
            && !self.closed
            && self.vacancy().0.is_some()
            && !self.answers.full()
            && !self.pongs.full()
    }

    fn take(&mut self, now: Time, item: Input) {
        self.peer(now, item);
    }
}

impl<const N: usize> Takes<Command> for Http2<N> {
    /// A Command::Ping needs a free place or a written PING to forget; PINGs
    /// not yet written wait for the wire to be pulled.
    fn room(&self) -> bool {
        !self.pings.full() || self.pings_sent != 0
    }

    fn take(&mut self, _now: Time, item: Command) {
        if self.error.is_none() && !self.closed {
            self.command(item);
        }
    }
}

impl<const N: usize> SM<Input> for Http2<N> {
    fn step<I: Source<Input>>(&mut self, now: Time, inputs: &mut I) -> Option<Time> {
        drive(self, now, inputs)
    }
}

impl<const N: usize> SM<Command> for Http2<N> {
    fn step<I: Source<Command>>(&mut self, now: Time, inputs: &mut I) -> Option<Time> {
        drive(self, now, inputs)
    }
}

impl<const N: usize> Gives<Wire> for Http2<N> {
    fn rows(&self) -> usize {
        N
    }

    fn give(&mut self, row: usize) -> Option<Wire> {
        self.wire(row)
    }
}

impl<const N: usize> Gives<Event> for Http2<N> {
    fn rows(&self) -> usize {
        N
    }

    fn give(&mut self, row: usize) -> Option<Event> {
        self.event(row)
    }
}

/// The row after `row`, going round.
fn after(row: usize, rows: usize) -> usize {
    if row.saturating_add(1) >= rows {
        0
    } else {
        row.saturating_add(1)
    }
}

impl<const N: usize> Source<Wire> for Http2<N> {
    fn next(&mut self) -> Option<Wire> {
        // RFC 9113 section 3.4: the preface SETTINGS is the first frame,
        // even when a GOAWAY is already due.
        if !self.prefaced {
            self.prefaced = true;
            return self.write_settings();
        }
        // RFC 9113 section 6.8: nothing follows the transport close.
        if self.closed {
            return None;
        }
        if self.goaway_out {
            self.goaway_out = false;
            return Some(Wire::Frame {
                stream: 0,
                message: Message::Goaway {
                    last_stream: self.sent_goaway.unwrap_or(self.remote_high),
                    error: self.error.unwrap_or(ErrorCode::NoError),
                },
            });
        }
        if self.error.is_some() {
            self.closed = true;
            return Some(Wire::Close);
        }
        // RFC 9113 section 6.5.3: our later SETTINGS, in order.
        if let Some(wire) = self.write_settings() {
            return Some(wire);
        }
        if self.acks_out != 0 {
            self.acks_out = self.acks_out.saturating_sub(1);
            return Some(Wire::Frame {
                stream: 0,
                message: Message::SettingsAck,
            });
        }
        // RFC 9113 section 6.7: answers go before other frames.
        if let Some(data) = self.answers.pop() {
            return Some(Wire::Frame {
                stream: 0,
                message: Message::PingAck { data },
            });
        }
        if let Some(data) = self.pings.get(self.pings_sent) {
            self.pings_sent = self.pings_sent.saturating_add(1);
            return Some(Wire::Frame {
                stream: 0,
                message: Message::Ping { data },
            });
        }
        let unread = self.recv_window.saturating_add(i64::from(self.buffered));
        let more = replenish(i64::from(WINDOW), unread);
        if more != 0 {
            self.recv_window = self.recv_window.saturating_add(i64::from(more));
            return Some(Wire::Frame {
                stream: 0,
                message: Message::WindowUpdate { more },
            });
        }
        match sweep(self, self.wire_cursor) {
            Some((row, wire)) => {
                self.wire_cursor = after(row, N);
                Some(wire)
            }
            None => {
                let goaway = self.sent_goaway.is_some() || self.received_goaway.is_some();
                if goaway && self.quiet() {
                    self.closed = true;
                    Some(Wire::Close)
                } else {
                    None
                }
            }
        }
    }
}

impl<const N: usize> Source<Event> for Http2<N> {
    fn next(&mut self) -> Option<Event> {
        if let Some(error) = self.error {
            if !self.event_error {
                return None;
            }
            self.event_error = false;
            return Some(Event::Error(error));
        }
        if let Some((last_stream, error)) = self.goaway_event {
            self.goaway_event = None;
            return Some(Event::Goaway { last_stream, error });
        }
        if let Some(data) = self.pongs.pop() {
            return Some(Event::PingAck { data });
        }
        if self.settings_event {
            self.settings_event = false;
            return Some(Event::Settings {
                local: self.local,
                peer: self.peer,
            });
        }
        match sweep(self, self.event_cursor) {
            Some((row, event)) => {
                self.event_cursor = after(row, N);
                Some(event)
            }
            None => None,
        }
    }
}

#[cfg(test)]
mod tests;
