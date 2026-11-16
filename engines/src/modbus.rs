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

#[derive(Clone, Copy, PartialEq, Eq)]
enum Phase {
    Idle,
    Sending,
    Waiting,
    Reply,
    Closed,
}

#[derive(Clone, Copy)]
enum Event {
    Submit,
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
        (Phase::Idle, Event::Submit) => Some(Phase::Sending),
        (Phase::Sending, Event::Sent) => Some(Phase::Waiting),
        (Phase::Waiting, Event::Accept) => Some(Phase::Reply),
        (Phase::Reply, Event::Deliver) => Some(Phase::Idle),
        _ => None,
    }
}

#[derive(Clone, Copy)]
struct Pending {
    transaction: u16,
    unit: u8,
    function: u8,
    address: u16,
    quantity: u16,
    value: u16,
}

fn matches_header(pending: Pending, transaction: u16, unit: u8, function: u8) -> bool {
    pending.transaction == transaction
        && pending.unit == unit
        && (function == pending.function || function == (pending.function | 0x80))
}

fn matches_write(pending: Pending, address: u16, value: u16) -> bool {
    pending.address == address && pending.value == value
}

fn packet(bytes: [u8; wire::MAX_FRAME], len: usize) -> Packet {
    let mut packet = Piece::new(bytes);
    packet.truncate(len);
    packet
}

impl Pending {
    const fn empty() -> Self {
        Self {
            transaction: 0,
            unit: 0,
            function: 0,
            address: 0,
            quantity: 0,
            value: 0,
        }
    }
}

enum Submitted {
    Request { pending: Pending, packet: Packet },
    Rejected(Error),
    Close,
}
enum Reply {
    Message { packet: Packet, accepted: bool },
    Close(Error),
}

pub struct Client<B> {
    phase: Phase,
    receiver: Receiver<B>,
    pending: Pending,
    packet: Packet,
    rejected: Option<Error>,
    closed: Option<Error>,
    wire_notified: bool,
    app_notified: bool,
    timeout: u64,
    deadline: Time,
}
impl<B: AsRef<[u8]>> Client<B> {
    pub fn new(timeout: u64) -> Self {
        Self {
            phase: Phase::Idle,
            receiver: Receiver::new(),
            pending: Pending::empty(),
            packet: packet([0; wire::MAX_FRAME], 0),
            rejected: None,
            closed: None,
            wire_notified: false,
            app_notified: false,
            timeout,
            deadline: Time(0),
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
        if matches!(self.phase, Phase::Sending | Phase::Waiting) && now >= self.deadline {
            self.close(Error::Timeout);
            true
        } else {
            false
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
                self.pending = pending;
                self.deadline = Time(now.0.saturating_add(self.timeout));
                self.transition(Event::Submit);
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
            Reply::Message { packet, accepted } => {
                if self.phase == Phase::Waiting && accepted {
                    self.packet = packet;
                    self.transition(Event::Accept);
                }
            }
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
        if self.phase != Phase::Sending {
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

#[derive(Clone, Copy, PartialEq, Eq)]
enum SlotPhase {
    Empty,
    Offered,
    Waiting,
    Answer,
}

#[derive(Clone, Copy)]
struct Slot {
    phase: SlotPhase,
    id: u64,
    deadline: Time,
    pending: Pending,
    bytes: [u8; wire::MAX_FRAME],
    len: usize,
    exception: Option<Exception>,
}

impl Slot {
    const fn empty() -> Self {
        Self {
            phase: SlotPhase::Empty,
            id: 0,
            deadline: Time(0),
            pending: Pending::empty(),
            bytes: [0; wire::MAX_FRAME],
            len: 0,
            exception: None,
        }
    }

    fn exception(&mut self, exception: Exception) {
        self.exception = Some(exception);
        self.phase = SlotPhase::Answer;
    }
}

fn answerable(phase: SlotPhase, name: u64, id: u64, deadline: u64, now: u64) -> bool {
    phase == SlotPhase::Waiting && name == id && now < deadline
}

fn expired(phase: SlotPhase, deadline: u64, now: u64) -> bool {
    matches!(phase, SlotPhase::Offered | SlotPhase::Waiting) && now >= deadline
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
    Report(u64),
    Sent(u64),
    Clear,
}
impl Row<Signal> for Slot {
    fn on(mut self, signal: Signal) -> (Self, bool) {
        match signal {
            Signal::Place {
                id,
                deadline,
                asked,
            } if self.phase == SlotPhase::Empty => {
                self = Slot {
                    phase: SlotPhase::Offered,
                    id,
                    deadline,
                    pending: asked.pending,
                    bytes: asked.bytes,
                    len: asked.len,
                    exception: asked.exception,
                };
                if let Some(exception) = asked.exception {
                    self.exception(exception);
                }
            }
            Signal::Answer { now, answer }
                if answerable(self.phase, self.id, answer.id, self.deadline.0, now.0) =>
            {
                self.bytes = answer.bytes;
                self.len = answer.len;
                self.exception = None;
                self.phase = SlotPhase::Answer;
            }
            Signal::Expire(now) if expired(self.phase, self.deadline.0, now.0) => {
                self.exception(Exception::ServerDeviceFailure)
            }
            Signal::Report(id) if self.id == id && self.phase == SlotPhase::Offered => {
                self.phase = SlotPhase::Waiting
            }
            Signal::Sent(id) if self.id == id && self.phase == SlotPhase::Answer => {
                self = Slot::empty()
            }
            Signal::Clear => self = Slot::empty(),
            _ => return (self, false),
        }
        (self, true)
    }
}
impl Due for Slot {
    fn due(&self) -> Option<Time> {
        if matches!(self.phase, SlotPhase::Offered | SlotPhase::Waiting) {
            Some(self.deadline)
        } else {
            None
        }
    }
}
enum Said {
    Send(Slot),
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
            slots: [Slot::empty(); N],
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
        self.slots.iter().any(|slot| slot.phase == SlotPhase::Empty)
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
    fn give(&mut self, i: usize) -> Option<ServerEvent> {
        let slot = *self.slots.get(i)?;
        if slot.phase != SlotPhase::Offered {
            return None;
        }
        if !offer(&mut self.slots, Signal::Report(slot.id)) {
            return None;
        }
        Some(ServerEvent::Request {
            id: slot.id,
            packet: packet(slot.bytes, slot.len),
        })
    }
}
impl<B: AsRef<[u8]>, const N: usize> Gives<Said> for Server<B, N> {
    fn rows(&self) -> usize {
        N
    }
    fn give(&mut self, i: usize) -> Option<Said> {
        let slot = *self.slots.get(i)?;
        if slot.phase != SlotPhase::Answer {
            return None;
        }
        if !offer(&mut self.slots, Signal::Sent(slot.id)) {
            return None;
        }
        Some(Said::Send(slot))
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
