//! HTTP/3 server on QUIC streams, RFC 9114. QPACK capacity is zero.
//! The world closes the QUIC connection on `Event::Error`; the stream
//! neighbor has no connection-close command. Stream resets retain their
//! table row until QUIC reports closure, including while reset delivery stalls.

mod front;
use fictionet_codec::layout::Layout;
use front::{append, encode, frame};
#[cfg(test)]
use front::{decode, emit, integer, literal};

use crate::shape::{Gives, Takes, Timed, drive, sweep};
use alloc::collections::VecDeque;
use alloc::vec::Vec;
use fictionet_codec::parse::Span;
#[cfg(test)]
use fictionet_core::FromIter;
use fictionet_core::{Piece, SM, Source, Time, TimerList, Timers, take};
use fictionet_protocols::http3::{FrameHeader, StreamHeader, error_code as code};
use fictionet_protocols::qpack;

use crate::quic_streams::{Command as QuicCommand, Event as QuicEvent};

/// Construction of owned wire bytes. Implementations must preserve the bytes
/// and return an error on allocation failure. Incoming body pieces are moved.
pub trait Bytes: AsRef<[u8]> + Clone {
    fn copy(bytes: &[u8]) -> Result<Self, u64>;
}

impl Bytes for Vec<u8> {
    fn copy(bytes: &[u8]) -> Result<Self, u64> {
        let mut out = Vec::new();
        out.try_reserve_exact(bytes.len())
            .or(Err(code::INTERNAL_ERROR))?;
        out.extend_from_slice(bytes);
        Ok(out)
    }
}

pub struct Settings {
    pub requests: usize,
    pub pending: usize,
    pub buffer: usize,
    pub timeout: u64,
}

pub struct Field {
    pub name: Vec<u8>,
    pub value: Vec<u8>,
}

pub enum Command<B> {
    Answer { stream: u64, fields: Vec<Field> },
    Write { stream: u64, bytes: Piece<B> },
    Read { stream: u64, more: usize },
    Finish { stream: u64 },
    Reject { stream: u64 },
}

pub enum Event<B> {
    Request { stream: u64, fields: Vec<Field> },
    Trailers { stream: u64, fields: Vec<Field> },
    Writable { stream: u64, more: usize },
    Data { stream: u64, bytes: Piece<B> },
    End { stream: u64 },
    Reset { stream: u64, error: u64 },
    Closed { stream: u64 },
    Error { error: u64 },
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum State {
    Headers,
    Body,
    Trailers,
    Finished,
    Resetting,
}

#[derive(Clone, Copy)]
enum Signal {
    Headers,
    Data,
    Extension,
    Finish,
    Reset,
}

fn transition(state: State, signal: Signal) -> Result<State, u64> {
    match (state, signal) {
        (_, Signal::Reset) => Ok(State::Resetting),
        (State::Headers, Signal::Headers) => Ok(State::Body),
        (State::Body, Signal::Headers) => Ok(State::Trailers),
        (State::Body, Signal::Data) => Ok(State::Body),
        (State::Body | State::Trailers, Signal::Finish) => Ok(State::Finished),
        (State::Headers | State::Body | State::Trailers, Signal::Extension) => Ok(state),
        (_, Signal::Finish) => Err(code::REQUEST_INCOMPLETE),
        _ => Err(code::FRAME_UNEXPECTED),
    }
}

impl State {
    fn advance(&mut self, signal: Signal) -> Result<(), u64> {
        *self = transition(*self, signal)?;
        Ok(())
    }
}

fn admit(active: usize, pending: usize, settings: &Settings) -> bool {
    active < settings.requests && pending < settings.pending
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Kind {
    Prefix,
    Request,
    Control,
    Encoder,
    Decoder,
    Ignore,
    LocalControl,
}

struct Slot<B> {
    vacant: bool,
    id: u64,
    kind: Kind,
    state: State,
    head: <FrameHeader as Layout<'static>>::Parser,
    prefix: <StreamHeader as Layout<'static>>::Parser,
    encoder: qpack::EncoderStream,
    decoder: qpack::DecoderStream,
    frame: bool,
    frame_kind: u64,
    left: usize,
    assembled: Vec<u8>,
    rx: VecDeque<Piece<B>>,
    held: usize,
    lower_credit: usize,
    read_more: usize,
    read: usize,
    tx: Vec<u8>,
    sent: usize,
    wire_credit: usize,
    credit: usize,
    fields: Vec<Field>,
    request: bool,
    trailers: bool,
    pending: bool,
    answered: bool,
    finish: bool,
    finish_sent: bool,
    peer_end: bool,
    end: bool,
    reset: bool,
    stop: bool,
    error: u64,
    reset_event: bool,
    closed: bool,
    settings: bool,
    content_length: Option<u64>,
    received: u64,
    response_length: Option<u64>,
    written: u64,
    head_request: bool,
    body_allowed: bool,
}

impl<B> Slot<B> {
    fn reset(&mut self, error: u64) {
        if self.state == State::Resetting {
            return;
        }
        if self.state.advance(Signal::Reset).is_err() {
            return;
        }
        self.pending = false;
        self.request = false;
        self.trailers = false;
        self.fields.clear();
        self.rx.clear();
        self.held = 0;
        self.assembled.clear();
        self.tx.clear();
        self.sent = 0;
        self.credit = 0;
        self.read_more = 0;
        self.end = false;
        self.finish = false;
        self.error = error;
        self.reset = self.id % 4 == 0;
        self.stop = self.id % 4 != 3;
        self.reset_event = true;
    }
}

/// One server connection. QUIC owns stream identities and never reuses them.
/// `requests` counts resetting requests until transport closure. The table
/// has three critical-stream rows, one unknown-stream row and one refusal row.
pub struct Http3<B> {
    settings: Settings,
    slots: Vec<Slot<B>>,
    timers: TimerList<u64>,
    deadline: Option<Time>,
    control: bool,
    encoder: bool,
    decoder: bool,
    open_control: bool,
    opening_control: bool,
    error: Option<u64>,
    error_event: bool,
    cursor: usize,
    wire_cursor: usize,
    goaway: Option<u64>,
    max_push: Option<u64>,
    peer_fields: Option<u64>,
}

fn decimal(bytes: &[u8]) -> Result<u64, u64> {
    if bytes.is_empty() {
        return Err(code::MESSAGE_ERROR);
    }
    let mut value = 0u64;
    let mut valid = true;
    for byte in bytes {
        valid &= byte.is_ascii_digit();
        if valid {
            match value.checked_mul(10) {
                Some(next) => match next.checked_add(u64::from(byte.saturating_sub(b'0'))) {
                    Some(next) => value = next,
                    None => valid = false,
                },
                None => valid = false,
            }
        }
    }
    if !valid {
        return Err(code::MESSAGE_ERROR);
    }
    Ok(value)
}

#[derive(Clone, Copy)]
struct FieldState {
    regular: bool,
    pseudo: u8,
    connect: bool,
    length: Option<u64>,
}

fn token_valid(bytes: &[u8], lowercase: bool) -> bool {
    let mut valid = !bytes.is_empty();
    for byte in bytes {
        let value = *byte;
        let letter = if lowercase {
            value.is_ascii_lowercase()
        } else {
            value.is_ascii_alphabetic()
        };
        valid &= letter | value.is_ascii_digit() | b"!#$%&'*+-.^_`|~".contains(&value);
    }
    valid
}

fn field_valid(
    mut state: FieldState,
    field: &Field,
    trailers: bool,
    response: bool,
) -> Result<FieldState, u64> {
    let name = field.name.as_slice();
    let is_pseudo = name.first() == Some(&b':');
    let token = if is_pseudo {
        name.get(1..).ok_or(code::MESSAGE_ERROR)?
    } else {
        name
    };
    if !token_valid(token, true)
        || field.value.contains(&0)
        || field.value.contains(&b'\r')
        || field.value.contains(&b'\n')
    {
        return Err(code::MESSAGE_ERROR);
    }
    let first = field.value.first();
    let last = field.value.last();
    if first == Some(&b' ') || first == Some(&b'\t') || last == Some(&b' ') || last == Some(&b'\t')
    {
        return Err(code::MESSAGE_ERROR);
    }
    if is_pseudo {
        if state.regular || trailers {
            return Err(code::MESSAGE_ERROR);
        }
        let bit = if name == b":method" && !response {
            if !token_valid(&field.value, false) {
                return Err(code::MESSAGE_ERROR);
            }
            state.connect = field.value == b"CONNECT";
            1
        } else if name == b":scheme" && !response {
            2
        } else if name == b":path" && !response {
            4
        } else if name == b":authority" && !response {
            8
        } else if name == b":status" && response {
            let status = decimal(&field.value)?;
            if field.value.len() != 3 || !(200..=599).contains(&status) {
                return Err(code::MESSAGE_ERROR);
            }
            16
        } else {
            return Err(code::MESSAGE_ERROR);
        };
        if state.pseudo & bit != 0 || field.value.is_empty() {
            return Err(code::MESSAGE_ERROR);
        }
        state.pseudo |= bit;
    } else {
        state.regular = true;
        if name == b"connection"
            || name == b"proxy-connection"
            || name == b"keep-alive"
            || name == b"transfer-encoding"
            || name == b"upgrade"
            || (name == b"te" && !field.value.eq_ignore_ascii_case(b"trailers"))
        {
            return Err(code::MESSAGE_ERROR);
        }
        if name == b"content-length" {
            if trailers || state.length.is_some() {
                return Err(code::MESSAGE_ERROR);
            }
            state.length = Some(decimal(&field.value)?);
        }
    }
    Ok(state)
}

// HTTP control data is validated before exposing a request to its author.
fn fields_valid(fields: &[Field], trailers: bool, response: bool) -> Result<Option<u64>, u64> {
    let mut state = FieldState {
        regular: false,
        pseudo: 0,
        connect: false,
        length: None,
    };
    let mut position = 0usize;
    let mut error = None;
    while position < fields.len() && error.is_none() {
        if let Some(field) = fields.get(position) {
            match field_valid(state, field, trailers, response) {
                Ok(next) => state = next,
                Err(failure) => error = Some(failure),
            }
        }
        position = position.saturating_add(1);
    }
    if let Some(error) = error {
        return Err(error);
    }
    if !trailers
        && (if response {
            state.pseudo != 16
        } else if state.connect {
            state.pseudo != 9
        } else {
            state.pseudo & 7 != 7
        })
    {
        return Err(code::MESSAGE_ERROR);
    }
    let mut forbidden_length = false;
    if response && state.length.is_some() {
        let mut at = 0usize;
        while at < fields.len() {
            if let Some(field) = fields.get(at)
                && field.name == b":status"
                && field.value == b"204"
            {
                forbidden_length = true;
            }
            at = at.saturating_add(1);
        }
    }
    if forbidden_length {
        return Err(code::MESSAGE_ERROR);
    }
    Ok(state.length)
}

fn field_size(fields: &[Field]) -> Result<u64, u64> {
    let mut size = Some(0u64);
    let mut at = 0usize;
    while at < fields.len() {
        if let Some(field) = fields.get(at) {
            if let Some(total) = size {
                size = total.checked_add(field.name.len() as u64);
            }
            if let Some(total) = size {
                size = total.checked_add(field.value.len() as u64);
            }
            if let Some(total) = size {
                size = total.checked_add(32);
            }
        }
        at = at.saturating_add(1);
    }
    size.ok_or(code::EXCESSIVE_LOAD)
}

impl<B: Bytes> Http3<B> {
    pub fn new(settings: Settings) -> Result<Self, u64> {
        if settings.buffer < 64
            || settings.buffer > fictionet_protocols::http3::MAX_FRAME_PAYLOAD
            || settings.requests == 0
            || settings.pending == 0
        {
            return Err(code::EXCESSIVE_LOAD);
        }
        let capacity = settings
            .requests
            .checked_add(5)
            .ok_or(code::EXCESSIVE_LOAD)?;
        let mut slots = Vec::new();
        slots
            .try_reserve_exact(capacity)
            .or(Err(code::INTERNAL_ERROR))?;
        Ok(Self {
            settings,
            slots,
            timers: TimerList::default(),
            deadline: None,
            control: false,
            encoder: false,
            decoder: false,
            open_control: true,
            opening_control: false,
            error: None,
            error_event: false,
            cursor: 0,
            wire_cursor: 0,
            goaway: None,
            max_push: None,
            peer_fields: None,
        })
    }

    fn fail(&mut self, error: u64) {
        if self.error.is_none() {
            self.error = Some(error);
            self.error_event = true;
            for slot in self.slots.iter_mut().filter(|slot| !slot.vacant) {
                self.timers.cancel(&slot.id);
                slot.reset(error);
            }
        }
    }

    fn counts(&self) -> (usize, usize) {
        let mut active = 0usize;
        let mut pending = 0usize;
        for slot in self.slots.iter().filter(|slot| !slot.vacant) {
            if slot.kind == Kind::Request {
                active = active.saturating_add(1);
                if slot.pending {
                    pending = pending.saturating_add(1);
                }
            }
        }
        (active, pending)
    }

    fn find(&self, id: u64) -> Option<usize> {
        let mut found = None;
        let mut i = 0usize;
        while i < self.slots.len() {
            if let Some(slot) = self.slots.get(i) {
                if !slot.vacant && slot.id == id {
                    found = Some(i);
                }
            }
            i = i.saturating_add(1);
        }
        found
    }

    fn opened(&mut self, now: Time, id: u64, local: bool) -> Result<(), u64> {
        if self.find(id).is_some() {
            return Ok(());
        }
        let vacant = self.slots.iter().position(|slot| slot.vacant);
        if vacant.is_none() && self.slots.len() >= self.settings.requests.saturating_add(5) {
            return Err(code::EXCESSIVE_LOAD);
        }
        let kind = if local {
            if !self.opening_control || id % 4 != 3 {
                return Err(code::STREAM_CREATION_ERROR);
            }
            self.opening_control = false;
            Kind::LocalControl
        } else {
            match id % 4 {
                0 => Kind::Request,
                2 => Kind::Prefix,
                _ => return Err(code::STREAM_CREATION_ERROR),
            }
        };
        let mut slot = Slot::new(id, kind, self.settings.buffer);
        if kind == Kind::Request {
            let (active, pending) = self.counts();
            if !admit(active, pending, &self.settings) {
                // A refusal waits for transport closure just like any reset.
                slot.reset(code::REQUEST_REJECTED);
            } else {
                slot.pending = true;
                self.timers
                    .set(id, Time(now.0.saturating_add(self.settings.timeout)));
            }
        }
        if kind == Kind::LocalControl {
            slot.read_more = 0;
            append(&mut slot.tx, &[0], self.settings.buffer)?;
            frame(4, &[], &mut slot.tx, self.settings.buffer)?;
        }
        match vacant {
            Some(i) => *self.slots.get_mut(i).ok_or(code::INTERNAL_ERROR)? = slot,
            None => self.slots.push(slot),
        }
        Ok(())
    }

    fn expire(&mut self, now: Time) -> bool {
        let mut changed = false;
        while let Some(id) = self.timers.pop_due(now) {
            if let Some(i) = self.find(id) {
                if let Some(slot) = self.slots.get_mut(i) {
                    if slot.pending {
                        slot.reset(code::REQUEST_CANCELLED);
                        changed = true;
                    }
                }
            }
        }
        changed
    }

    fn input(&mut self, now: Time, event: QuicEvent<B>) -> Result<(), u64> {
        match event {
            QuicEvent::Opened { stream, local } => self.opened(now, stream, local)?,
            QuicEvent::ConnectionClosed { .. } => self.fail(code::NO_ERROR),
            QuicEvent::Blocked { unidirectional } => {
                if unidirectional && self.opening_control {
                    return Err(code::STREAM_CREATION_ERROR);
                }
            }
            event => {
                let id = match &event {
                    QuicEvent::Writable { stream, .. }
                    | QuicEvent::Data { stream, .. }
                    | QuicEvent::End { stream }
                    | QuicEvent::Reset { stream, .. }
                    | QuicEvent::Closed { stream } => *stream,
                    _ => return Ok(()),
                };
                if let Some(i) = self.find(id) {
                    let slot = self.slots.get_mut(i).ok_or(code::INTERNAL_ERROR)?;
                    match event {
                        QuicEvent::Writable { more, .. } => {
                            slot.wire_credit = slot.wire_credit.saturating_add(more)
                        }
                        QuicEvent::Data { bytes, length, .. } => {
                            if slot.state != State::Resetting {
                                if length > bytes.as_ref().len() || length > slot.lower_credit {
                                    return Err(code::GENERAL_PROTOCOL_ERROR);
                                }
                                slot.lower_credit = slot.lower_credit.saturating_sub(length);
                                slot.held =
                                    slot.held.checked_add(length).ok_or(code::EXCESSIVE_LOAD)?;
                                if slot.held > self.settings.buffer {
                                    return Err(code::EXCESSIVE_LOAD);
                                }
                                if length != 0 {
                                    let mut piece = Piece::new(bytes);
                                    piece.truncate(length);
                                    slot.rx.try_reserve(1).or(Err(code::INTERNAL_ERROR))?;
                                    slot.rx.push_back(piece);
                                }
                            }
                        }
                        QuicEvent::End { .. } => slot.peer_end = true,
                        QuicEvent::Reset { error, .. } => {
                            if matches!(
                                slot.kind,
                                Kind::Control | Kind::Encoder | Kind::Decoder | Kind::LocalControl
                            ) {
                                return Err(code::CLOSED_CRITICAL_STREAM);
                            }
                            self.timers.cancel(&id);
                            slot.reset(error);
                        }
                        QuicEvent::Closed { .. } => {
                            if matches!(
                                slot.kind,
                                Kind::Control | Kind::Encoder | Kind::Decoder | Kind::LocalControl
                            ) {
                                return Err(code::CLOSED_CRITICAL_STREAM);
                            }
                            self.timers.cancel(&id);
                            slot.closed = true;
                        }
                        _ => {}
                    }
                    self.process(i)?;
                }
            }
        }
        Ok(())
    }

    fn command(&mut self, command: Command<B>) -> Result<(), u64> {
        let id = match &command {
            Command::Answer { stream, .. }
            | Command::Write { stream, .. }
            | Command::Read { stream, .. }
            | Command::Finish { stream }
            | Command::Reject { stream } => *stream,
        };
        if let Some(i) = self.find(id) {
            let slot = self.slots.get_mut(i).ok_or(code::INTERNAL_ERROR)?;
            if slot.kind != Kind::Request || slot.closed || slot.state == State::Resetting {
                return Ok(());
            }
            match command {
                Command::Answer { fields, .. } => {
                    if slot.pending && !slot.request && slot.state != State::Headers {
                        let maximum = match self.peer_fields {
                            Some(maximum) => maximum,
                            None => u64::MAX,
                        };
                        let size = field_size(&fields)?;
                        let validity = if size > maximum {
                            Err(code::EXCESSIVE_LOAD)
                        } else {
                            fields_valid(&fields, false, true)
                        };
                        match validity {
                            Err(error) => slot.reset(error),
                            Ok(length) => {
                                slot.response_length = length;
                                slot.body_allowed = !slot.head_request;
                                for field in &fields {
                                    if field.name == b":status"
                                        && (field.value == b"204" || field.value == b"304")
                                    {
                                        slot.body_allowed = false;
                                    }
                                }
                                let section = encode(&fields, self.settings.buffer)?;
                                frame(1, &section, &mut slot.tx, self.settings.buffer)?;
                                slot.pending = false;
                                slot.answered = true;
                            }
                        }
                        self.timers.cancel(&id);
                    }
                }
                Command::Read { more, .. } => slot.read = slot.read.saturating_add(more),
                Command::Write { bytes, .. } => {
                    if bytes.len() > slot.credit || !slot.answered || slot.finish {
                        slot.reset(code::GENERAL_PROTOCOL_ERROR);
                        self.timers.cancel(&id);
                    } else if !bytes.is_empty() {
                        let written = slot
                            .written
                            .checked_add(bytes.len() as u64)
                            .ok_or(code::EXCESSIVE_LOAD)?;
                        let maximum = match slot.response_length {
                            Some(length) => length,
                            None => u64::MAX,
                        };
                        if !slot.body_allowed || written > maximum {
                            slot.reset(code::MESSAGE_ERROR);
                        } else {
                            let mut wire = Vec::new();
                            frame(0, bytes.as_ref(), &mut wire, self.settings.buffer)?;
                            append(&mut slot.tx, &wire, self.settings.buffer)?;
                            slot.credit = slot.credit.saturating_sub(bytes.len());
                            slot.written = written;
                        }
                    }
                }
                Command::Finish { .. } => {
                    if slot.answered {
                        let complete = match slot.response_length {
                            Some(length) => !slot.body_allowed || slot.written == length,
                            None => true,
                        };
                        if complete {
                            slot.finish = true;
                            slot.credit = 0;
                        } else {
                            slot.reset(code::MESSAGE_ERROR);
                        }
                    }
                }
                Command::Reject { .. } => {
                    slot.reset(code::REQUEST_REJECTED);
                    self.timers.cancel(&id);
                }
            }
        }
        Ok(())
    }
}

impl<B: Bytes> Timed for Http3<B> {
    fn tick(&mut self, now: Time) -> bool {
        let changed = self.expire(now);
        self.deadline = self.timers.next_deadline();
        changed
    }
    fn wake(&self) -> Option<Time> {
        self.deadline
    }
}
impl<B: Bytes> Takes<QuicEvent<B>> for Http3<B> {
    fn room(&self) -> bool {
        true
    }
    fn take(&mut self, now: Time, event: QuicEvent<B>) {
        if self.error.is_none()
            && let Err(error) = self.input(now, event)
        {
            self.fail(error);
        }
        self.deadline = self.timers.next_deadline();
    }
}
impl<B: Bytes> SM<QuicEvent<B>> for Http3<B> {
    fn step<I: Source<QuicEvent<B>>>(&mut self, now: Time, inputs: &mut I) -> Option<Time> {
        drive(self, now, inputs)
    }
}
impl<B: Bytes> Takes<Command<B>> for Http3<B> {
    fn room(&self) -> bool {
        true
    }
    fn take(&mut self, _now: Time, command: Command<B>) {
        if self.error.is_none()
            && let Err(error) = self.command(command)
        {
            self.fail(error);
        }
        self.deadline = self.timers.next_deadline();
    }
}
impl<B: Bytes> SM<Command<B>> for Http3<B> {
    fn step<I: Source<Command<B>>>(&mut self, now: Time, inputs: &mut I) -> Option<Time> {
        drive(self, now, inputs)
    }
}
impl<B: Bytes> Source<QuicCommand<B>> for Http3<B> {
    fn next(&mut self) -> Option<QuicCommand<B>> {
        if self.error.is_some() {
            return None;
        }
        if self.open_control {
            self.open_control = false;
            self.opening_control = true;
            return Some(QuicCommand::Open {
                unidirectional: true,
            });
        }
        let (row, out) = sweep(self, self.wire_cursor)?;
        self.wire_cursor = row.saturating_add(1);
        Some(out)
    }
}
impl<B: Bytes> Gives<QuicCommand<B>> for Http3<B> {
    fn rows(&self) -> usize {
        self.slots.len()
    }
    fn give(&mut self, i: usize) -> Option<QuicCommand<B>> {
        if self.slots.get(i)?.vacant {
            return None;
        }
        if self.error.is_some() {
            return None;
        }
        let mut out = None;
        if let Some(slot) = self.slots.get_mut(i) {
            if slot.reset {
                slot.reset = false;
                out = Some(QuicCommand::Reset {
                    stream: slot.id,
                    error: slot.error,
                });
            } else if slot.stop {
                slot.stop = false;
                out = Some(QuicCommand::Stop {
                    stream: slot.id,
                    error: slot.error,
                });
            } else if slot.read_more != 0
                && !slot.peer_end
                && !slot.closed
                && slot.state != State::Resetting
            {
                let more = slot.read_more;
                slot.read_more = 0;
                slot.lower_credit = slot.lower_credit.saturating_add(more);
                out = Some(QuicCommand::Read {
                    stream: slot.id,
                    more,
                });
            } else if slot.sent < slot.tx.len() && slot.wire_credit != 0 {
                let amount = slot
                    .tx
                    .len()
                    .saturating_sub(slot.sent)
                    .min(slot.wire_credit);
                let end = slot.sent.saturating_add(amount);
                if let Some(bytes) = slot.tx.get(slot.sent..end) {
                    match B::copy(bytes) {
                        Ok(bytes) => {
                            slot.sent = end;
                            slot.wire_credit = slot.wire_credit.saturating_sub(amount);
                            out = Some(QuicCommand::Write {
                                stream: slot.id,
                                bytes: Piece::new(bytes),
                            });
                            if slot.sent == slot.tx.len() {
                                slot.tx.clear();
                                slot.sent = 0;
                            }
                        }
                        Err(error) => self.fail(error),
                    }
                }
            } else if slot.finish && !slot.finish_sent && slot.tx.is_empty() {
                slot.finish_sent = true;
                out = Some(QuicCommand::Finish { stream: slot.id });
            }
        }
        out
    }
}

impl<B: Bytes> Source<Event<B>> for Http3<B> {
    fn next(&mut self) -> Option<Event<B>> {
        if self.error_event {
            self.error_event = false;
            return Some(Event::Error { error: self.error? });
        }
        if self.error.is_some() {
            return None;
        }
        let found = sweep(self, self.cursor);
        let mut out = None;
        if let Some((row, event)) = found {
            self.cursor = row.saturating_add(1);
            out = Some(event);
        }
        if out.is_none() && self.error_event {
            self.error_event = false;
            out = Some(Event::Error { error: self.error? });
        }
        out
    }
}
impl<B: Bytes> Gives<Event<B>> for Http3<B> {
    fn rows(&self) -> usize {
        self.slots.len()
    }
    fn give(&mut self, i: usize) -> Option<Event<B>> {
        if self.error.is_some() {
            return None;
        }
        if self.slots.get(i)?.vacant {
            return None;
        }
        let mut out = None;
        if let Err(error) = self.process(i) {
            self.fail(error);
        }
        if self.error.is_none() {
            if let Some(slot) = self.slots.get_mut(i) {
                if slot.reset_event {
                    slot.reset_event = false;
                    out = Some(Event::Reset {
                        stream: slot.id,
                        error: slot.error,
                    });
                } else if slot.request {
                    slot.request = false;
                    out = Some(Event::Request {
                        stream: slot.id,
                        fields: core::mem::replace(&mut slot.fields, Vec::new()),
                    });
                } else if slot.trailers {
                    slot.trailers = false;
                    out = Some(Event::Trailers {
                        stream: slot.id,
                        fields: core::mem::replace(&mut slot.fields, Vec::new()),
                    });
                } else if slot.kind == Kind::Request
                    && slot.frame
                    && slot.frame_kind == 0
                    && slot.read != 0
                    && slot.held != 0
                {
                    if let Some(piece) = slot.rx.pop_front() {
                        let amount = piece.len().min(slot.left).min(slot.read);
                        let mut held = Some(piece);
                        if let Some(bytes) = take(&mut held, amount) {
                            if let Some(rest) = held {
                                slot.rx.push_front(rest);
                            }
                            slot.held = slot.held.saturating_sub(amount);
                            slot.read_more = slot.read_more.saturating_add(amount);
                            slot.read = slot.read.saturating_sub(amount);
                            slot.left = slot.left.saturating_sub(amount);
                            slot.received = slot.received.saturating_add(amount as u64);
                            out = Some(Event::Data {
                                stream: slot.id,
                                bytes,
                            });
                            if slot.left == 0 {
                                slot.frame = false;
                                slot.next_frame();
                            }
                        }
                    }
                } else if slot.end {
                    slot.end = false;
                    out = Some(Event::End { stream: slot.id });
                } else if slot.closed && slot.held == 0 && !slot.request && !slot.trailers {
                    if slot.state != State::Resetting {
                        out = Some(Event::Closed { stream: slot.id });
                    }
                    if let Some(place) = self.slots.get_mut(i) {
                        place.vacant = true;
                    }
                } else if slot.answered
                    && !slot.finish
                    && slot.body_allowed
                    && slot.state != State::Resetting
                    && slot.tx.is_empty()
                    && slot.credit == 0
                {
                    // Even one-byte writes fit: each body byte reserves two
                    // framing bytes. Larger writes use less framing room.
                    let more = self.settings.buffer / 3;
                    slot.credit = more;
                    out = Some(Event::Writable {
                        stream: slot.id,
                        more,
                    });
                }
            }
        }
        out
    }
}

#[cfg(test)]
mod tests;
