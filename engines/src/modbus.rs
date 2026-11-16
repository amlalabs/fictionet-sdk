//! Bounded Modbus/TCP machines, each owning one established byte flow.
//!
//! Wire and application neighbors are pulled separately. Server requests wait
//! in a fixed table for one application answer. No step or storage allocates.

use fictionet_codec::{Fed, Flaw, Layout, Parse};
use fictionet_core::{Piece, SM, Source, Time};
use fictionet_protocols::modbus::{self as wire, Exception, Frame, Request, Response};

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

fn parse<P: Parse>(mut parser: P, bytes: &[u8]) -> Result<P::Out, wire::Error>
where
    P::Error: Into<wire::Error>,
{
    let mut piece = Piece::new(bytes);
    parser.step(Time(0), &mut piece);
    if let Err(error) = parser.end() {
        return Err(error.into());
    }
    if !piece.is_empty() {
        return Err(Flaw::Spare.into());
    }
    match parser.next() {
        Some(Ok(Fed::Last(value))) => Ok(value),
        Some(Err(error)) => Err(error.into()),
        _ => Err(Flaw::Cut.into()),
    }
}

enum Held<B> {
    Empty,
    Bytes(Piece<B>),
}

struct Receiver<B> {
    out: Option<Result<(Frame, Packet), wire::Error>>,
    parser: <Frame as Layout<'static>>::Parser,
    held: Held<B>,
    bytes: [u8; wire::MAX_FRAME],
    used: usize,
}

impl<B: AsRef<[u8]>> Receiver<B> {
    fn new() -> Self {
        Self {
            out: None,
            parser: Frame::parser(),
            held: Held::Empty,
            bytes: [0; wire::MAX_FRAME],
            used: 0,
        }
    }
}

fn request(frame: Frame, function: u8, parsed: Request) -> Result<Pending, wire::Error> {
    let mut pending = Pending {
        transaction: frame.transaction,
        unit: frame.unit,
        function,
        address: 0,
        quantity: 0,
        value: 0,
    };
    let (address, quantity, value) = match parsed {
        Request::ReadCoils(r) | Request::ReadDiscreteInputs(r) => (r.address, r.quantity, 0),
        Request::ReadHoldingRegisters(r) | Request::ReadInputRegisters(r) => {
            (r.address, r.quantity, 0)
        }
        Request::WriteSingleCoil(r) => (r.address, 1, r.value),
        Request::WriteSingleRegister(r) => (r.address, 1, r.value),
        Request::WriteMultipleCoils(r) => (r.address, r.quantity, r.quantity),
        Request::WriteMultipleRegisters(r) => (r.address, r.quantity, r.quantity),
        _ => return Err(Flaw::Tag.into()),
    };
    pending.address = address;
    pending.quantity = quantity;
    pending.value = value;
    Ok(pending)
}

fn accepts(pending: Pending, frame: Frame, pdu: &[u8]) -> Result<bool, wire::Error> {
    let function = *pdu.first().ok_or(Flaw::Cut)?;
    if !matches_header(pending, frame.transaction, frame.unit, function) {
        return Ok(false);
    }
    let accepted = match parse(Response::parser(), pdu)? {
        Response::Exception(_, _) => true,
        Response::ReadCoils(r) | Response::ReadDiscreteInputs(r) => {
            let count = pending.quantity.div_ceil(8);
            let padding = pending.quantity % 8;
            let values = r.status.of(pdu).ok_or(Flaw::Span)?;
            let last = *values.last().ok_or(Flaw::Cut)?;
            r.status.len() == usize::from(count)
                && (padding == 0 || u16::from(last) >> padding == 0)
        }
        Response::ReadHoldingRegisters(r) | Response::ReadInputRegisters(r) => {
            r.values.count == usize::from(pending.quantity)
        }
        Response::WriteSingleCoil(r) => matches_write(pending, r.address, r.value),
        Response::WriteSingleRegister(r) => matches_write(pending, r.address, r.value),
        Response::WriteMultipleCoils(r) => matches_write(pending, r.address, r.quantity),
        Response::WriteMultipleRegisters(r) => matches_write(pending, r.address, r.quantity),
        _ => false,
    };
    Ok(accepted)
}

fn packet(bytes: [u8; wire::MAX_FRAME], len: usize) -> Packet {
    let mut packet = Piece::new(bytes);
    packet.truncate(len);
    packet
}

fn copy_packet(bytes: &[u8]) -> Result<Packet, wire::Error> {
    let mut buffer = [0; wire::MAX_FRAME];
    buffer
        .get_mut(..bytes.len())
        .ok_or(wire::Error::Length)?
        .copy_from_slice(bytes);
    Ok(packet(buffer, bytes.len()))
}

/// One outstanding client transaction. While occupied, the application
/// command source keeps ownership of its next request.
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
    /// Timeout uses the world's clock units and starts at submission.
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
        self.receiver.held = Held::Empty;
        self.rejected = None;
    }

    fn tick(&mut self, now: Time) -> bool {
        if matches!(self.phase, Phase::Sending | Phase::Waiting) && now >= self.deadline {
            self.close(Error::Timeout);
            true
        } else {
            false
        }
    }

    fn schedule(&self, now: Time, did: bool) -> Option<Time> {
        if did {
            Some(now)
        } else if matches!(self.phase, Phase::Sending | Phase::Waiting) {
            Some(self.deadline)
        } else {
            None
        }
    }

    fn submit(&mut self, piece: Piece<B>, now: Time) -> Result<(), wire::Error> {
        let bytes = piece.as_ref();
        let frame = parse(Frame::parser(), bytes)?;
        let pdu = frame.pdu.of(bytes).ok_or(Flaw::Span)?;
        let pending = request(
            frame,
            *pdu.first().ok_or(Flaw::Cut)?,
            parse(Request::parser(), pdu)?,
        )?;
        self.packet = copy_packet(bytes)?;
        self.pending = pending;
        self.deadline = Time(now.0.saturating_add(self.timeout));
        self.transition(Event::Submit);
        Ok(())
    }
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

impl<B: AsRef<[u8]>> SM<ClientCommand<B>> for Client<B> {
    fn step<I: Source<ClientCommand<B>>>(&mut self, now: Time, inputs: &mut I) -> Option<Time> {
        let mut did = self.tick(now);
        if self.phase == Phase::Idle
            && self.rejected.is_none()
            && let Some(input) = inputs.next()
        {
            did = true;
            match input {
                ClientCommand::Request(piece) => {
                    if let Err(error) = self.submit(piece, now) {
                        self.rejected = Some(error.into());
                    }
                }
                ClientCommand::Close => self.close(Error::Closed),
            }
        }
        self.schedule(now, did)
    }
}

impl<B: AsRef<[u8]>> SM<WireInput<B>> for Client<B> {
    fn step<I: Source<WireInput<B>>>(&mut self, now: Time, inputs: &mut I) -> Option<Time> {
        let mut did = self.tick(now);
        if self.phase == Phase::Closed || self.phase == Phase::Reply {
            return self.schedule(now, did);
        }
        if matches!(self.receiver.held, Held::Empty)
            && let Some(input) = inputs.next()
        {
            did = true;
            match input {
                WireInput::Bytes(piece) => {
                    self.receiver
                        .step(now, &mut fictionet_core::FromIter(core::iter::once(piece)));
                }
                WireInput::Close => self.close(Error::Closed),
            }
        }
        if matches!(self.receiver.held, Held::Bytes(_)) || self.receiver.out.is_some() {
            did = true;
            self.receiver
                .step(now, &mut fictionet_core::FromIter(core::iter::empty()));
            match self.receiver.next().transpose() {
                Ok(Some((frame, packet))) => {
                    if self.phase == Phase::Waiting
                        && let Some(pdu) = frame.pdu.of(packet.as_ref())
                        && accepts(self.pending, frame, pdu) == Ok(true)
                    {
                        self.packet = packet;
                        self.transition(Event::Accept);
                    }
                }
                Err(error) => self.close(error.into()),
                Ok(None) => {}
            }
        }
        self.schedule(now, did)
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
        }
    }

    fn exception(&mut self, exception: Exception) {
        let [high, low] = self.pending.transaction.to_be_bytes();
        self.bytes = [0; wire::MAX_FRAME];
        if let Some(header) = self.bytes.get_mut(..9) {
            header.copy_from_slice(&[
                high,
                low,
                0,
                0,
                0,
                3,
                self.pending.unit,
                self.pending.function | 0x80,
                exception.code(),
            ]);
        }
        self.len = 9;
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

/// A bounded table of requests on one connection. Names are never reused.
/// Full tables stop pulling bytes; application commands always drain.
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
        self.slots = [Slot::empty(); N];
        self.receiver.held = Held::Empty;
    }

    fn tick(&mut self, now: Time) -> bool {
        let mut did = false;
        for entry in &mut self.slots {
            let slot = *entry;
            if expired(slot.phase, slot.deadline.0, now.0) {
                entry.exception(Exception::ServerDeviceFailure);
                did = true;
            }
        }
        did
    }

    fn schedule(&self, now: Time, did: bool) -> Option<Time> {
        if did {
            return Some(now);
        }
        let mut next = None;
        for entry in &self.slots {
            let slot = *entry;
            if matches!(slot.phase, SlotPhase::Offered | SlotPhase::Waiting) {
                next = match next {
                    Some(time) if time <= slot.deadline => Some(time),
                    _ => Some(slot.deadline),
                };
            }
        }
        next
    }

    fn receive(&mut self, frame: Frame, packet: Packet, now: Time) -> Result<(), wire::Error> {
        let Some(id) = self.next_id else {
            self.close(Error::Exhausted);
            return Ok(());
        };
        let pdu = frame.pdu.of(packet.as_ref()).ok_or(Flaw::Span)?;
        let function = *pdu.first().ok_or(Flaw::Cut)?;
        let mut slot = Slot {
            phase: SlotPhase::Offered,
            id,
            deadline: Time(now.0.saturating_add(self.timeout)),
            pending: Pending {
                transaction: frame.transaction,
                unit: frame.unit,
                function,
                ..Pending::empty()
            },
            bytes: *packet.buffer(),
            len: packet.len(),
        };
        match parse(Request::parser(), pdu) {
            Ok(parsed) => match request(frame, function, parsed) {
                Ok(pending) => slot.pending = pending,
                Err(_) => slot.exception(Exception::IllegalFunction),
            },
            Err(error) => slot.exception(error.exception().ok_or(error)?),
        }
        for entry in &mut self.slots {
            let current = *entry;
            if current.phase == SlotPhase::Empty {
                *entry = slot;
                self.next_id = fresh(id);
                return Ok(());
            }
        }
        Ok(())
    }

    fn answer(&mut self, id: u64, bytes: Piece<B>, now: Time) {
        for entry in &mut self.slots {
            let slot = *entry;
            if answerable(slot.phase, slot.id, id, slot.deadline.0, now.0) {
                let data = bytes.as_ref();
                if let Ok(frame) = parse(Frame::parser(), data)
                    && let Some(pdu) = frame.pdu.of(data)
                    && accepts(slot.pending, frame, pdu) == Ok(true)
                    && let Ok(packet) = copy_packet(data)
                {
                    entry.bytes = *packet.buffer();
                    entry.len = packet.len();
                    entry.phase = SlotPhase::Answer;
                }
                return;
            }
        }
    }
}

impl<B: AsRef<[u8]>, const N: usize> SM<WireInput<B>> for Server<B, N> {
    fn step<I: Source<WireInput<B>>>(&mut self, now: Time, inputs: &mut I) -> Option<Time> {
        let mut did = self.tick(now);
        if self.closed.is_some() {
            return self.schedule(now, did);
        }
        let mut room = false;
        for entry in &self.slots {
            let slot = *entry;
            if slot.phase == SlotPhase::Empty {
                room = true;
                break;
            }
        }
        if !room {
            return self.schedule(now, did);
        }
        if matches!(self.receiver.held, Held::Empty)
            && let Some(input) = inputs.next()
        {
            did = true;
            match input {
                WireInput::Bytes(piece) => {
                    self.receiver
                        .step(now, &mut fictionet_core::FromIter(core::iter::once(piece)));
                }
                WireInput::Close => self.close(Error::Closed),
            }
        }
        if matches!(self.receiver.held, Held::Bytes(_)) || self.receiver.out.is_some() {
            did = true;
            self.receiver
                .step(now, &mut fictionet_core::FromIter(core::iter::empty()));
            match self.receiver.next().transpose() {
                Ok(Some((frame, packet))) => {
                    if let Err(error) = self.receive(frame, packet, now) {
                        self.close(error.into());
                    }
                }
                Err(error) => self.close(error.into()),
                Ok(None) => {}
            }
        }
        self.schedule(now, did)
    }
}

impl<B: AsRef<[u8]>, const N: usize> SM<ServerCommand<B>> for Server<B, N> {
    fn step<I: Source<ServerCommand<B>>>(&mut self, now: Time, inputs: &mut I) -> Option<Time> {
        let mut did = self.tick(now);
        while let Some(input) = inputs.next() {
            did = true;
            match input {
                ServerCommand::Answer { id, bytes } => self.answer(id, bytes, now),
                ServerCommand::Close => self.close(Error::Closed),
            }
        }
        self.schedule(now, did)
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
        for entry in &mut self.slots {
            let slot = *entry;
            if slot.phase == SlotPhase::Offered {
                entry.phase = SlotPhase::Waiting;
                return Some(ServerEvent::Request {
                    id: slot.id,
                    packet: packet(slot.bytes, slot.len),
                });
            }
        }
        None
    }
}

impl<B: AsRef<[u8]>, const N: usize> Source<WireOutput> for Server<B, N> {
    fn next(&mut self) -> Option<WireOutput> {
        if let Some(error) = self.closed {
            if self.wire_notified {
                return None;
            }
            self.wire_notified = true;
            return Some(WireOutput::Closed(error));
        }
        for entry in &mut self.slots {
            let slot = *entry;
            if slot.phase == SlotPhase::Answer {
                *entry = Slot::empty();
                return Some(WireOutput::Send(packet(slot.bytes, slot.len)));
            }
        }
        None
    }
}

impl<B: AsRef<[u8]>> SM<Piece<B>> for Receiver<B> {
    fn step<I: Source<Piece<B>>>(&mut self, now: Time, inputs: &mut I) -> Option<Time> {
        if self.out.is_some() {
            return None;
        }
        if matches!(self.held, Held::Empty) {
            self.held = Held::Bytes(inputs.next()?);
        }
        let result = (|| {
            let held = core::mem::replace(&mut self.held, Held::Empty);
            let Held::Bytes(mut piece) = held else {
                return Ok(None);
            };
            let start = piece.start();
            self.parser.step(now, &mut piece);
            let consumed = piece.start().saturating_sub(start);
            let end = self.used.checked_add(consumed).ok_or(wire::Error::Length)?;
            let from = piece
                .buffer()
                .as_ref()
                .get(start..piece.start())
                .ok_or(Flaw::Span)?;
            let to = self
                .bytes
                .get_mut(self.used..end)
                .ok_or(wire::Error::Length)?;
            to.copy_from_slice(from);
            self.used = end;
            if !piece.is_empty() {
                self.held = Held::Bytes(piece);
            }
            match self.parser.next() {
                Some(Ok(Fed::Last(frame))) => {
                    let mut packet = Piece::new(self.bytes);
                    packet.truncate(self.used);
                    self.used = 0;
                    self.parser.reset();
                    Ok(Some((frame, packet)))
                }
                Some(Err(error)) => Err(error),
                Some(Ok(Fed::More(_))) => Err(Flaw::Tag.into()),
                None => Ok(None),
            }
        })();
        self.out = match result {
            Ok(Some(value)) => Some(Ok(value)),
            Ok(None) => None,
            Err(error) => Some(Err(error)),
        };
        Some(now)
    }
}
impl<B> Source<Result<(Frame, Packet), wire::Error>> for Receiver<B> {
    fn next(&mut self) -> Option<Result<(Frame, Packet), wire::Error>> {
        self.out.take()
    }
}

#[cfg(test)]
mod tests;
