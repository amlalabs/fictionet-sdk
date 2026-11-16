//! HTTP/2 streams after frame syntax, field compression and settings exchange.
//! Buffers contain DATA payloads. Padding consumes wire credit but is discarded.
//! The table includes one spare row for a refused stream's unsent reset.

use crate::shape::{Due, Gives, Row, Takes, Timed, drive, each, earliest, offer, sweep};
use alloc::vec::Vec;
use fictionet_core::{SM, Source, Time};
use fictionet_protocols::http2::ErrorCode;

const WINDOW: u32 = 65_535;
const MAX_WINDOW: u32 = 0x7fff_ffff;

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

/// Typed frames. Padding is the total discarded flow-controlled octet count,
/// including the pad length octet, or zero for an unpadded frame.
pub enum Message {
    Headers {
        end_stream: bool,
    },
    Data {
        bytes: Vec<u8>,
        padding: u16,
        end_stream: bool,
    },
    PushPromise {
        promised: u32,
    },
    Reset {
        error: ErrorCode,
    },
    Priority,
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
}

/// Frames that only stream zero may carry.
fn connection_only(message: &Message) -> bool {
    matches!(
        message,
        Message::Goaway { .. } | Message::Ping { .. } | Message::PingAck { .. }
    )
}

pub enum Input {
    PeerLimit(u32),
    InitialWindow(u32),
    Frame { stream: u32, message: Message },
}

/// Commands for dead names are consumed without effect. Open and Promise
/// allocate names; if admission is unavailable they leave the table unchanged.
pub enum Command {
    LocalLimit(u32),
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

fn received(window: u32, bytes: usize, padding: u16) -> Result<u32, ErrorCode> {
    if padding > 256 {
        return Err(ErrorCode::FrameSizeError);
    }
    if bytes > window as usize {
        return Err(ErrorCode::FlowControlError);
    }
    match window
        .saturating_sub(bytes as u32)
        .checked_sub(padding as u32)
    {
        Some(next) => Ok(next),
        None => Err(ErrorCode::FlowControlError),
    }
}

/// PING data waiting to be given, in arrival order.
struct Pings {
    items: Vec<[u8; 8]>,
    given: usize,
}

impl Pings {
    fn new() -> Self {
        Self {
            items: Vec::new(),
            given: 0,
        }
    }

    fn push(&mut self, data: [u8; 8]) {
        self.items.push(data);
    }

    fn pull(&mut self) -> Option<[u8; 8]> {
        let data = *self.items.get(self.given)?;
        self.given = self.given.saturating_add(1);
        if self.given == self.items.len() {
            self.items.clear();
            self.given = 0;
        }
        Some(data)
    }
}

/// Removes the item at `at`, keeping the order of the rest.
fn remove_at(items: &mut Vec<[u8; 8]>, at: usize) {
    let mut kept = Vec::new();
    let mut i = 0usize;
    while i < items.len() {
        match items.get(i) {
            Some(&item) if i != at => kept.push(item),
            _ => {}
        }
        i = i.saturating_add(1);
    }
    *items = kept;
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
    headers_out: Option<bool>,
    end_in: bool,
    end_out: bool,
    trailers: bool,
    reset_out: Option<ErrorCode>,
    reset_event: Option<ErrorCode>,
    write_credit: u32,
    read_credit: usize,
    send_window: i64,
    recv_window: u32,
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
        headers_out: None,
        end_in: false,
        end_out: false,
        trailers: false,
        reset_out: None,
        reset_event: None,
        write_credit: 0,
        read_credit: 0,
        send_window: 0,
        recv_window: WINDOW,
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
pub struct Http2<const N: usize> {
    role: Role,
    slots: [Slot; N],
    rx: Vec<Vec<u8>>,
    tx: Vec<Vec<u8>>,
    local_high: u32,
    remote_high: u32,
    peer_limit: u32,
    local_limit: u32,
    timeout: u64,
    initial_send: u32,
    send_window: u32,
    reserved: u32,
    recv_window: u32,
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
    answers: Pings,
    pings: Vec<[u8; 8]>,
    pings_sent: usize,
    pongs: Pings,
}

impl<const N: usize> Http2<N> {
    pub fn new(role: Role, local_limit: u32, timeout: u64) -> Self {
        let mut rx = Vec::new();
        let mut tx = Vec::new();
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
            peer_limit: u32::MAX,
            local_limit,
            timeout,
            initial_send: WINDOW,
            send_window: WINDOW,
            reserved: 0,
            recv_window: WINDOW,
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
            answers: Pings::new(),
            pings: Vec::new(),
            pings_sent: 0,
            pongs: Pings::new(),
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
        if free <= 1 || (parent == 0 && self.active_streams(true) >= self.peer_limit) {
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
                send_window: i64::from(self.initial_send),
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

    fn peer_headers(&mut self, now: Time, id: u32, flag: bool) {
        let state = match self.state(id) {
            Ok(s) => s,
            Err(e) => {
                self.fail(e);
                return;
            }
        };
        if state == State::Idle {
            if self.role != Role::Server || id % 2 == 0 {
                self.fail(ErrorCode::ProtocolError);
                return;
            }
            let (vacant, free) = self.vacancy();
            let Some(i) = vacant else {
                return;
            };
            if free <= 1 || self.active_streams(false) >= self.local_limit {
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
                    deadline: now.0.saturating_add(self.timeout),
                    end_in: flag,
                    send_window: i64::from(self.initial_send),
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
                if state == State::ReservedRemote && self.active_streams(false) >= self.local_limit
                {
                    self.release(i);
                    self.refuse(i, id);
                    return;
                }
                if matches!(state, State::Closed | State::Refused) {
                    return;
                }
                slot = slot
                    .on(RowSignal::Protocol {
                        direction: Direction::Receive,
                        signal: Signal::Headers(flag),
                    })
                    .0;
                slot.response = true;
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

    fn peer(&mut self, now: Time, input: Input) {
        match input {
            Input::PeerLimit(limit) => self.peer_limit = limit,
            Input::InitialWindow(new) => {
                if new > MAX_WINDOW {
                    self.fail(ErrorCode::FlowControlError);
                    return;
                }
                let mut i = 0usize;
                while i < N && self.error.is_none() {
                    if let Some(mut slot) = self.slots.get(i).copied() {
                        if slot.id != 0 {
                            match initial_window(slot.send_window, self.initial_send, new) {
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
                self.initial_send = new;
            }
            Input::Frame { stream, message } => {
                if stream == 0 {
                    match message {
                        Message::WindowUpdate { more } => {
                            match window_update(i64::from(self.send_window), more) {
                                Ok(n) => self.send_window = n as u32,
                                Err(e) => self.fail(e),
                            }
                        }
                        Message::Goaway { last_stream, error } => {
                            self.peer_goaway(last_stream, error)
                        }
                        Message::Ping { data } => self.answers.push(data),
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
                    Message::Headers { end_stream } => self.peer_headers(now, stream, end_stream),
                    Message::Data {
                        bytes,
                        padding,
                        end_stream,
                    } => self.peer_data(stream, bytes, padding, end_stream),
                    Message::Priority => {
                        if let Ok(state) = self.state(stream) {
                            if let Err(e) = transition(state, Direction::Receive, Signal::Priority)
                            {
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
                    Message::PushPromise { promised } => {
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
                            || stream % 2 == 0
                            || promised % 2 != 0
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
                                        send_window: i64::from(self.initial_send),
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
                    Message::Goaway { .. } | Message::Ping { .. } | Message::PingAck { .. } => {}
                }
            }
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

    /// RFC 9113 section 6.7. An ACK matches a PING this endpoint sent; an
    /// ACK that matches none is ignored.
    fn peer_ping_ack(&mut self, data: [u8; 8]) {
        let mut i = 0usize;
        while i < self.pings_sent {
            if self.pings.get(i) == Some(&data) {
                remove_at(&mut self.pings, i);
                self.pings_sent = self.pings_sent.saturating_sub(1);
                self.pongs.push(data);
                return;
            }
            i = i.saturating_add(1);
        }
    }

    fn quiet(&self) -> bool {
        self.vacancy().1 == N
    }

    fn command(&mut self, command: Command) {
        match command {
            Command::LocalLimit(limit) => self.local_limit = limit,
            Command::Open { end_stream } => {
                self.open(end_stream, 0);
            }
            Command::Promise { stream } => {
                if self.role == Role::Server && stream != 0 {
                    self.open(false, stream);
                }
            }
            Command::Ping { data } => self.pings.push(data),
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
                            && self.active_streams(true) >= self.peer_limit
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
                message: Message::PushPromise { promised: stream },
            });
        } else if let Some(flag) = slot.headers_out {
            slot.headers_out = None;
            message = Message::Headers { end_stream: flag };
        } else {
            let queued = self.tx.get(i)?.len();
            if queued != 0 && slot.send_window > 0 && self.send_window > 0 {
                let count = queued
                    .min(16_384)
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
                        message: Message::Headers { end_stream: true },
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
                let room = WINDOW.saturating_sub(self.rx.get(i)?.len() as u32);
                let more = room.saturating_sub(slot.recv_window);
                if more == 0 || !active(slot.state) || slot.state == State::HalfClosedRemote {
                    return None;
                }
                slot.recv_window = slot.recv_window.saturating_add(more);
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
    fn room(&self) -> bool {
        self.error.is_none() && !self.closed && self.vacancy().0.is_some()
    }

    fn take(&mut self, now: Time, item: Input) {
        self.peer(now, item);
    }
}

impl<const N: usize> Takes<Command> for Http2<N> {
    fn room(&self) -> bool {
        true
    }

    fn take(&mut self, _now: Time, item: Command) {
        if self.error.is_none() {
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
        if self.closed {
            return None;
        }
        if self.error.is_some() {
            self.closed = true;
            return Some(Wire::Close);
        }
        // RFC 9113 section 6.7: answers go before other frames.
        if let Some(data) = self.answers.pull() {
            return Some(Wire::Frame {
                stream: 0,
                message: Message::PingAck { data },
            });
        }
        if let Some(&data) = self.pings.get(self.pings_sent) {
            self.pings_sent = self.pings_sent.saturating_add(1);
            return Some(Wire::Frame {
                stream: 0,
                message: Message::Ping { data },
            });
        }
        let more = WINDOW.saturating_sub(self.recv_window.saturating_add(self.buffered));
        if more != 0 {
            self.recv_window = self.recv_window.saturating_add(more);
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
        if let Some(data) = self.pongs.pull() {
            return Some(Event::PingAck { data });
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
