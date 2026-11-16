//! Modbus transactions and expiring application decisions.
use crate::shape::{Due, Gives, Row, Takes, Timed, drive, each, earliest, offer, sweep};
use fictionet_core::{Piece, SM, Source, Time};
use fictionet_protocols::modbus::{self as wire, Exception};
mod front;
#[cfg(test)]
use fictionet_codec::{Flaw, Layout};
#[cfg(test)]
use fictionet_protocols::modbus::{Frame, Response};
use front::Receiver;
#[cfg(test)]
use front::parse;

/// A complete ADU, bounded by the Modbus/TCP maximum.
pub type Packet = Piece<[u8; wire::MAX_FRAME]>;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Error {
    Protocol(wire::Error),
    Closed,
    Timeout,
    Exhausted,
}

impl From<wire::Error> for Error {
    fn from(error: wire::Error) -> Self {
        Self::Protocol(error)
    }
}

/// Ordered bytes and end of the machine's one connection.
pub enum WireInput<B> {
    Bytes(Piece<B>),
    Close,
}

/// Pulled by the connection. A close is terminal.
pub enum WireOutput {
    Send(Packet),
    Closed(Error),
}

pub enum ClientCommand<B> {
    Request(Piece<B>),
    Close,
}

pub enum ClientEvent {
    Reply(Packet),
    Rejected(Error),
    Closed(Error),
}

pub enum ServerCommand<B> {
    /// One matching response ADU for a previously delivered request.
    /// Invalid responses leave the request pending; late answers do nothing.
    Answer {
        id: u64,
        bytes: Piece<B>,
    },
    Close,
}

pub enum ServerEvent {
    Request { id: u64, packet: Packet },
    Closed(Error),
}

/// What an answer must match, from the request it answers.
#[derive(Clone, Copy, PartialEq, Eq)]
struct Pending {
    transaction: u16,
    unit: u8,
    function: u8,
    address: u16,
    quantity: u16,
    value: u16,
}

/// What a response ADU says, after syntax.
#[derive(Clone, Copy)]
struct Heard {
    transaction: u16,
    unit: u8,
    function: u8,
    body: Body,
}

#[derive(Clone, Copy)]
enum Body {
    Exception,
    Bits { count: usize, last: u8 },
    Registers(usize),
    Written { address: u16, value: u16 },
}

fn matches_header(pending: Pending, transaction: u16, unit: u8, function: u8) -> bool {
    pending.transaction == transaction
        && pending.unit == unit
        && (function == pending.function || function == (pending.function | 0x80))
}

fn matches_write(pending: Pending, address: u16, value: u16) -> bool {
    pending.address == address && pending.value == value
}

fn matches_bits(quantity: u16, count: usize, last: u8) -> bool {
    let padding = quantity % 8;
    count == usize::from(quantity.div_ceil(8)) && (padding == 0 || u16::from(last) >> padding == 0)
}

// Application protocol section 4.1 and messaging guide section 4.4.2: a
// response answers a request when its header, function and data fit it.
fn fits(pending: Pending, heard: Heard) -> bool {
    matches_header(pending, heard.transaction, heard.unit, heard.function)
        && match heard.body {
            Body::Exception => true,
            Body::Bits { count, last } => matches_bits(pending.quantity, count, last),
            Body::Registers(count) => count == usize::from(pending.quantity),
            Body::Written { address, value } => matches_write(pending, address, value),
        }
}

fn packet(bytes: [u8; wire::MAX_FRAME], len: usize) -> Packet {
    let mut packet = Piece::new(bytes);
    packet.truncate(len);
    packet
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Phase {
    Idle,
    Sending { deadline: Time, pending: Pending },
    Waiting { deadline: Time, pending: Pending },
    Reply,
    Closed,
}

#[derive(Clone, Copy)]
enum Event {
    Submit { deadline: Time, pending: Pending },
    Sent,
    Accept,
    Deliver,
    Close,
}

// Messaging guide sections 4.4.1 and 4.4.2: a transaction is pending
// between transmission and confirmation; connection loss terminates it.
fn advance(phase: Phase, event: Event) -> Option<Phase> {
    match (phase, event) {
        (_, Event::Close) => Some(Phase::Closed),
        (Phase::Idle, Event::Submit { deadline, pending }) => {
            Some(Phase::Sending { deadline, pending })
        }
        (Phase::Sending { deadline, pending }, Event::Sent) => {
            Some(Phase::Waiting { deadline, pending })
        }
        (Phase::Waiting { .. }, Event::Accept) => Some(Phase::Reply),
        (Phase::Reply, Event::Deliver) => Some(Phase::Idle),
        _ => None,
    }
}

fn deadline(phase: Phase) -> Option<Time> {
    match phase {
        Phase::Sending { deadline, .. } | Phase::Waiting { deadline, .. } => Some(deadline),
        _ => None,
    }
}

enum Submitted {
    Request { pending: Pending, packet: Packet },
    Rejected(Error),
    Close,
}
enum Reply {
    Message { packet: Packet, heard: Heard },
    Close(Error),
}

pub struct Client<B> {
    phase: Phase,
    receiver: Receiver<B>,
    packet: Packet,
    rejected: Option<Error>,
    closed: Option<Error>,
    wire_notified: bool,
    app_notified: bool,
    timeout: u64,
}
impl<B: AsRef<[u8]>> Client<B> {
    pub fn new(timeout: u64) -> Self {
        Self {
            phase: Phase::Idle,
            receiver: Receiver::new(),
            packet: packet([0; wire::MAX_FRAME], 0),
            rejected: None,
            closed: None,
            wire_notified: false,
            app_notified: false,
            timeout,
        }
    }
    fn transition(&mut self, event: Event) {
        if let Some(phase) = advance(self.phase, event) {
            self.phase = phase;
        }
    }
    fn close(&mut self, error: Error) {
        self.transition(Event::Close);
        if self.closed.is_none() {
            self.closed = Some(error);
        }
        self.receiver.clear();
        self.rejected = None;
    }
    fn expire(&mut self, now: Time) -> bool {
        match deadline(self.phase) {
            Some(deadline) if now >= deadline => {
                self.close(Error::Timeout);
                true
            }
            _ => false,
        }
    }
}
impl<B: AsRef<[u8]>> Takes<Submitted> for Client<B> {
    fn room(&self) -> bool {
        self.phase == Phase::Idle && self.rejected.is_none()
    }
    fn take(&mut self, now: Time, input: Submitted) {
        match input {
            Submitted::Request { pending, packet } => {
                self.packet = packet;
                self.transition(Event::Submit {
                    deadline: Time(now.0.saturating_add(self.timeout)),
                    pending,
                });
            }
            Submitted::Rejected(error) => self.rejected = Some(error),
            Submitted::Close => self.close(Error::Closed),
        }
    }
}
impl<B: AsRef<[u8]>> Takes<Reply> for Client<B> {
    fn room(&self) -> bool {
        !matches!(self.phase, Phase::Closed | Phase::Reply)
    }
    fn take(&mut self, _now: Time, reply: Reply) {
        match reply {
            Reply::Message { packet, heard } => match self.phase {
                Phase::Waiting { pending, .. } if fits(pending, heard) => {
                    self.packet = packet;
                    self.transition(Event::Accept);
                }
                _ => {}
            },
            Reply::Close(error) => self.close(error),
        }
    }
}
impl<B: AsRef<[u8]>> Source<WireOutput> for Client<B> {
    fn next(&mut self) -> Option<WireOutput> {
        if let Some(error) = self.closed {
            if self.wire_notified {
                return None;
            }
            self.wire_notified = true;
            return Some(WireOutput::Closed(error));
        }
        if !matches!(self.phase, Phase::Sending { .. }) {
            return None;
        }
        self.transition(Event::Sent);
        Some(WireOutput::Send(self.packet.clone()))
    }
}

impl<B: AsRef<[u8]>> Source<ClientEvent> for Client<B> {
    fn next(&mut self) -> Option<ClientEvent> {
        if let Some(error) = self.closed {
            if self.app_notified {
                return None;
            }
            self.app_notified = true;
            return Some(ClientEvent::Closed(error));
        }
        if let Some(error) = self.rejected.take() {
            return Some(ClientEvent::Rejected(error));
        }
        if self.phase != Phase::Reply {
            return None;
        }
        self.transition(Event::Deliver);
        Some(ClientEvent::Reply(self.packet.clone()))
    }
}

/// A response for the wire: an application's bytes, or an exception made
/// from the request's header.
#[derive(Clone, Copy)]
enum Answer {
    Bytes {
        bytes: [u8; wire::MAX_FRAME],
        len: usize,
    },
    Refused {
        pending: Pending,
        exception: Exception,
    },
}

/// One row of the server's table. A question waits for the application
/// until its deadline; `told` once the application has been given it.
#[derive(Clone, Copy)]
enum Slot {
    Empty,
    Question {
        id: u64,
        deadline: Time,
        told: bool,
        pending: Pending,
        bytes: [u8; wire::MAX_FRAME],
        len: usize,
    },
    Answer(Answer),
}

fn answerable(told: bool, name: u64, id: u64, deadline: u64, now: u64) -> bool {
    told && name == id && now < deadline
}

fn fresh(name: u64) -> Option<u64> {
    name.checked_add(1)
}

#[derive(Clone, Copy)]
struct Asked {
    pending: Pending,
    bytes: [u8; wire::MAX_FRAME],
    len: usize,
    exception: Option<Exception>,
}
#[derive(Clone, Copy)]
struct Answered {
    id: u64,
    heard: Heard,
    bytes: [u8; wire::MAX_FRAME],
    len: usize,
}
#[derive(Clone, Copy)]
enum Signal {
    Place {
        id: u64,
        deadline: Time,
        asked: Asked,
    },
    Answer {
        now: Time,
        answer: Answered,
    },
    Expire(Time),
    Clear,
}
impl Row<Signal> for Slot {
    fn on(self, signal: Signal) -> (Self, bool) {
        match (self, signal) {
            (
                Slot::Empty,
                Signal::Place {
                    id,
                    deadline,
                    asked,
                },
            ) => {
                let Asked {
                    pending,
                    bytes,
                    len,
                    exception,
                } = asked;
                let placed = match exception {
                    Some(exception) => Slot::Answer(Answer::Refused { pending, exception }),
                    None => Slot::Question {
                        id,
                        deadline,
                        told: false,
                        pending,
                        bytes,
                        len,
                    },
                };
                (placed, true)
            }
            (
                Slot::Question {
                    id,
                    deadline,
                    told,
                    pending,
                    ..
                },
                Signal::Answer { now, answer },
            ) if answerable(told, id, answer.id, deadline.0, now.0)
                && fits(pending, answer.heard) =>
            {
                (
                    Slot::Answer(Answer::Bytes {
                        bytes: answer.bytes,
                        len: answer.len,
                    }),
                    true,
                )
            }
            (
                Slot::Question {
                    deadline, pending, ..
                },
                Signal::Expire(now),
            ) if now >= deadline => (
                Slot::Answer(Answer::Refused {
                    pending,
                    exception: Exception::ServerDeviceFailure,
                }),
                true,
            ),
            (_, Signal::Clear) => (Slot::Empty, true),
            _ => (self, false),
        }
    }
}
impl Slot {
    /// Gives a question to the application once.
    fn tell(self) -> (Self, Option<ServerEvent>) {
        match self {
            Slot::Question {
                id,
                deadline,
                told: false,
                pending,
                bytes,
                len,
            } => (
                Slot::Question {
                    id,
                    deadline,
                    told: true,
                    pending,
                    bytes,
                    len,
                },
                Some(ServerEvent::Request {
                    id,
                    packet: packet(bytes, len),
                }),
            ),
            _ => (self, None),
        }
    }

    /// Gives an answer to the wire and frees the row.
    fn say(self) -> (Self, Option<Said>) {
        match self {
            Slot::Answer(answer) => (Slot::Empty, Some(Said::Send(answer))),
            _ => (self, None),
        }
    }
}
impl Due for Slot {
    fn due(&self) -> Option<Time> {
        match self {
            Slot::Question { deadline, .. } => Some(*deadline),
            _ => None,
        }
    }
}
enum Said {
    Send(Answer),
    Closed(Error),
}

pub struct Server<B, const N: usize> {
    receiver: Receiver<B>,
    slots: [Slot; N],
    next_id: Option<u64>,
    timeout: u64,
    closed: Option<Error>,
    wire_notified: bool,
    app_notified: bool,
}
impl<B: AsRef<[u8]>, const N: usize> Server<B, N> {
    pub fn new(timeout: u64) -> Self {
        Self {
            receiver: Receiver::new(),
            slots: [Slot::Empty; N],
            next_id: Some(0),
            timeout,
            closed: None,
            wire_notified: false,
            app_notified: false,
        }
    }
    fn close(&mut self, error: Error) {
        if self.closed.is_none() {
            self.closed = Some(error);
        }
        each(&mut self.slots, Signal::Clear);
        self.receiver.clear();
    }
    fn expire(&mut self, now: Time) -> bool {
        each(&mut self.slots, Signal::Expire(now)) != 0
    }
    fn vacancy(&self) -> bool {
        self.slots.iter().any(|slot| matches!(slot, Slot::Empty))
    }
}
impl<B: AsRef<[u8]>, const N: usize> Takes<Asked> for Server<B, N> {
    fn room(&self) -> bool {
        self.closed.is_none() && self.vacancy()
    }
    fn take(&mut self, now: Time, asked: Asked) {
        let Some(id) = self.next_id else {
            self.close(Error::Exhausted);
            return;
        };
        if offer(
            &mut self.slots,
            Signal::Place {
                id,
                deadline: Time(now.0.saturating_add(self.timeout)),
                asked,
            },
        ) {
            self.next_id = fresh(id);
        }
    }
}
impl<B: AsRef<[u8]>, const N: usize> Takes<Answered> for Server<B, N> {
    fn room(&self) -> bool {
        true
    }
    fn take(&mut self, now: Time, answer: Answered) {
        offer(&mut self.slots, Signal::Answer { now, answer });
    }
}
impl<B: AsRef<[u8]>, const N: usize> Gives<ServerEvent> for Server<B, N> {
    fn rows(&self) -> usize {
        N
    }
    fn give(&mut self, row: usize) -> Option<ServerEvent> {
        let place = self.slots.get_mut(row)?;
        let (next, event) = place.tell();
        *place = next;
        event
    }
}
impl<B: AsRef<[u8]>, const N: usize> Gives<Said> for Server<B, N> {
    fn rows(&self) -> usize {
        N
    }
    fn give(&mut self, row: usize) -> Option<Said> {
        let place = self.slots.get_mut(row)?;
        let (next, said) = place.say();
        *place = next;
        said
    }
}
impl<B: AsRef<[u8]>, const N: usize> Source<ServerEvent> for Server<B, N> {
    fn next(&mut self) -> Option<ServerEvent> {
        if let Some(error) = self.closed {
            if self.app_notified {
                return None;
            }
            self.app_notified = true;
            return Some(ServerEvent::Closed(error));
        }
        sweep(self, 0).map(|(_, event)| event)
    }
}
impl<B: AsRef<[u8]>, const N: usize> Source<Said> for Server<B, N> {
    fn next(&mut self) -> Option<Said> {
        if let Some(error) = self.closed {
            if self.wire_notified {
                return None;
            }
            self.wire_notified = true;
            return Some(Said::Closed(error));
        }
        sweep(self, 0).map(|(_, said)| said)
    }
}
#[cfg(test)]
mod tests;
