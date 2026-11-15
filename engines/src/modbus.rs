//! Bounded Modbus/TCP client and server, one connection per machine.
//!
//! The world supplies ordered TCP payload pieces and closes the connection
//! after a framing error. Functions 1 through 6, 15 and 16 are supported.
//! Other functions receive Illegal Function. No storage or step allocates.

use fictionet_codec::{Fed, Flaw, Layout, Parse};
use fictionet_core::{Piece, SM, Source, Time};
use fictionet_protocols::modbus::{self as wire, Exception, Frame, Request, Response};

/// A complete ADU, bounded by the Modbus/TCP maximum.
pub type Packet = Piece<[u8; wire::MAX_FRAME]>;

/// A local failure. An invalid MBAP header makes the connection unusable.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Error {
    Protocol(wire::Error),
    Busy,
    Closed,
}

impl From<wire::Error> for Error {
    fn from(error: wire::Error) -> Self {
        Self::Protocol(error)
    }
}

/// Client commands and ordered bytes from its one TCP connection.
pub enum ClientInput<B> {
    /// Exactly one complete request ADU. A busy client rejects the command.
    Request(Piece<B>),
    Bytes(Piece<B>),
    Close,
}

/// The world sends ADUs, delivers confirmations, and closes failed connections.
pub enum ClientOutput {
    Send(Packet),
    Reply(Packet),
    Rejected(Error),
    Closed(Error),
}

/// Ordered TCP payload or a connection close.
pub enum ServerInput<B> {
    Bytes(Piece<B>),
    Close,
}

/// A server response or a request to close its connection.
pub enum ServerOutput {
    Send(Packet),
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
    parser.end().map_err(Into::into)?;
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
    parser: <Frame as Layout>::Parser,
    held: Held<B>,
    bytes: [u8; wire::MAX_FRAME],
    used: usize,
}

impl<B: AsRef<[u8]>> Receiver<B> {
    fn new() -> Self {
        Self {
            parser: Frame::parser(),
            held: Held::Empty,
            bytes: [0; wire::MAX_FRAME],
            used: 0,
        }
    }

    // Processes at most one piece and one ADU. Unconsumed bytes keep their owner.
    fn read(&mut self, now: Time) -> Result<Option<(Frame, Packet)>, wire::Error> {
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
    }
}

fn request(frame: Frame, pdu: &[u8]) -> Result<Pending, wire::Error> {
    let function = *pdu.first().ok_or(Flaw::Cut)?;
    let mut pending = Pending {
        transaction: frame.transaction,
        unit: frame.unit,
        function,
        address: 0,
        quantity: 0,
        value: 0,
    };
    let (address, quantity, value) = match parse(Request::parser(), pdu)? {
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
            let last = r
                .status
                .of(pdu)
                .and_then(|values| values.last())
                .copied()
                .ok_or(Flaw::Cut)?;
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

/// One outstanding transaction. Drain outputs before stepping again.
/// The world manages connection lifetime and request deadlines.
pub struct Client<B> {
    phase: Phase,
    receiver: Receiver<B>,
    pending: Pending,
    output: Option<ClientOutput>,
}

impl<B: AsRef<[u8]>> Default for Client<B> {
    fn default() -> Self {
        Self::new()
    }
}

impl<B: AsRef<[u8]>> Client<B> {
    pub fn new() -> Self {
        Self {
            phase: Phase::Idle,
            receiver: Receiver::new(),
            pending: Pending {
                transaction: 0,
                unit: 0,
                function: 0,
                address: 0,
                quantity: 0,
                value: 0,
            },
            output: None,
        }
    }

    fn transition(&mut self, event: Event) {
        if let Some(phase) = advance(self.phase, event) {
            self.phase = phase;
        }
    }

    fn submit(&mut self, piece: Piece<B>) -> Result<Packet, wire::Error> {
        let bytes = piece.as_ref();
        let frame = parse(Frame::parser(), bytes)?;
        let pdu = frame.pdu.of(bytes).ok_or(Flaw::Span)?;
        let pending = request(frame, pdu)?;
        let mut buffer = [0; wire::MAX_FRAME];
        buffer
            .get_mut(..bytes.len())
            .ok_or(wire::Error::Length)?
            .copy_from_slice(bytes);
        let mut packet = Piece::new(buffer);
        packet.truncate(bytes.len());
        self.pending = pending;
        self.transition(Event::Submit);
        Ok(packet)
    }
}

impl<B: AsRef<[u8]>> SM<ClientInput<B>> for Client<B> {
    fn step<I: Source<ClientInput<B>>>(&mut self, now: Time, inputs: &mut I) -> Option<Time> {
        if self.output.is_some() || self.phase == Phase::Closed {
            return None;
        }
        let mut did = false;
        if matches!(self.receiver.held, Held::Empty) {
            if let Some(input) = inputs.next() {
                did = true;
                match input {
                    ClientInput::Request(piece) => {
                        if self.phase == Phase::Idle {
                            self.output = Some(match self.submit(piece) {
                                Ok(packet) => ClientOutput::Send(packet),
                                Err(error) => ClientOutput::Rejected(error.into()),
                            });
                        } else {
                            self.output = Some(ClientOutput::Rejected(Error::Busy));
                        }
                    }
                    ClientInput::Bytes(piece) => self.receiver.held = Held::Bytes(piece),
                    ClientInput::Close => {
                        self.transition(Event::Close);
                        self.output = Some(ClientOutput::Closed(Error::Closed));
                    }
                }
            }
        }
        if self.output.is_none() && matches!(self.receiver.held, Held::Bytes(_)) {
            did = true;
            match self.receiver.read(now) {
                Ok(Some((frame, packet))) => {
                    let accepted = frame.pdu.of(packet.as_ref()).is_some_and(|pdu| {
                        self.phase == Phase::Waiting
                            && accepts(self.pending, frame, pdu) == Ok(true)
                    });
                    if accepted {
                        self.transition(Event::Accept);
                        self.output = Some(ClientOutput::Reply(packet));
                    }
                }
                Err(error) => {
                    self.transition(Event::Close);
                    self.output = Some(ClientOutput::Closed(error.into()));
                }
                Ok(None) => {}
            }
        }
        if did { Some(now) } else { None }
    }
}

impl<B: AsRef<[u8]>> Source<ClientOutput> for Client<B> {
    fn next(&mut self) -> Option<ClientOutput> {
        let output = self.output.take();
        match &output {
            Some(ClientOutput::Send(_)) => self.transition(Event::Sent),
            Some(ClientOutput::Reply(_)) => self.transition(Event::Deliver),
            _ => {}
        }
        output
    }
}

// A bounded output cursor. All offsets are checked before access.
struct Writer {
    bytes: [u8; wire::MAX_FRAME],
    used: usize,
}

impl Writer {
    fn new() -> Self {
        Self {
            bytes: [0; wire::MAX_FRAME],
            used: 0,
        }
    }

    fn byte(&mut self, byte: u8) -> Result<(), wire::Error> {
        *self.bytes.get_mut(self.used).ok_or(wire::Error::Length)? = byte;
        self.used = self.used.checked_add(1).ok_or(wire::Error::Length)?;
        Ok(())
    }

    fn word(&mut self, word: u16) -> Result<(), wire::Error> {
        self.byte((word >> 8) as u8)?;
        self.byte(word as u8)
    }

    fn header(&mut self, frame: Frame, function: u8) -> Result<(), wire::Error> {
        self.word(frame.transaction)?;
        self.word(0)?;
        self.word(0)?;
        self.byte(frame.unit)?;
        self.byte(function)
    }

    fn finish(mut self) -> Result<Packet, wire::Error> {
        let length = u16::try_from(self.used.saturating_sub(6)).map_err(|_| wire::Error::Length)?;
        let slot = self.bytes.get_mut(4..6).ok_or(wire::Error::Length)?;
        slot.copy_from_slice(&length.to_be_bytes());
        let mut packet = Piece::new(self.bytes);
        packet.truncate(self.used);
        Ok(packet)
    }
}

/// Four independent address spaces, each containing `N` zero-based cells.
/// The world may read or update the process image between steps.
pub struct Server<B, const N: usize> {
    pub coils: [bool; N],
    pub discrete_inputs: [bool; N],
    pub holding_registers: [u16; N],
    pub input_registers: [u16; N],
    receiver: Receiver<B>,
    output: Option<ServerOutput>,
    closed: bool,
}

impl<B: AsRef<[u8]>, const N: usize> Default for Server<B, N> {
    fn default() -> Self {
        Self::new()
    }
}

impl<B: AsRef<[u8]>, const N: usize> Server<B, N> {
    pub fn new() -> Self {
        Self {
            coils: [false; N],
            discrete_inputs: [false; N],
            holding_registers: [0; N],
            input_registers: [0; N],
            receiver: Receiver::new(),
            output: None,
            closed: false,
        }
    }

    fn execute(&mut self, frame: Frame, pdu: &[u8]) -> Result<Packet, wire::Error> {
        let function = *pdu.first().ok_or(Flaw::Cut)?;
        let mut writer = Writer::new();
        let parsed = parse(Request::parser(), pdu);
        let exception = match parsed {
            Err(error) => error.exception(),
            Ok(Request::Other(_, _) | Request::Encapsulated(_)) => Some(Exception::IllegalFunction),
            Ok(_) => {
                let pending = request(frame, pdu)?;
                let end = usize::from(pending.address).checked_add(usize::from(pending.quantity));
                if end.is_none_or(|end| end > N) {
                    Some(Exception::IllegalDataAddress)
                } else {
                    None
                }
            }
        };
        if let Some(exception) = exception {
            writer.header(frame, function | 0x80)?;
            writer.byte(exception.code())?;
        } else {
            writer.header(frame, function)?;
            match parsed? {
                Request::ReadCoils(r) | Request::ReadDiscreteInputs(r) => {
                    writer.byte(r.quantity.div_ceil(8) as u8)?;
                    let cells = if function == 1 {
                        &self.coils
                    } else {
                        &self.discrete_inputs
                    };
                    let mut offset = 0u16;
                    let mut byte = 0u8;
                    let mut result = Ok(());
                    while offset < r.quantity && result.is_ok() {
                        let at = usize::from(r.address).saturating_add(usize::from(offset));
                        match cells.get(at) {
                            Some(true) => byte |= 1u8 << (offset % 8),
                            Some(false) => {}
                            None => result = Err(wire::Error::Address),
                        }
                        offset = offset.saturating_add(1);
                        if result.is_ok() && (offset.is_multiple_of(8) || offset == r.quantity) {
                            result = writer.byte(byte);
                            byte = 0;
                        }
                    }
                    result?;
                }
                Request::ReadHoldingRegisters(r) | Request::ReadInputRegisters(r) => {
                    writer.byte(r.quantity.saturating_mul(2) as u8)?;
                    let cells = if function == 3 {
                        &self.holding_registers
                    } else {
                        &self.input_registers
                    };
                    let mut offset = 0u16;
                    let mut result = Ok(());
                    while offset < r.quantity && result.is_ok() {
                        let at = usize::from(r.address).saturating_add(usize::from(offset));
                        result = match cells.get(at) {
                            Some(value) => writer.word(*value),
                            None => Err(wire::Error::Address),
                        };
                        offset = offset.saturating_add(1);
                    }
                    result?;
                }
                Request::WriteSingleCoil(r) => {
                    *self
                        .coils
                        .get_mut(usize::from(r.address))
                        .ok_or(wire::Error::Address)? = r.value == wire::COIL_ON;
                    writer.word(r.address)?;
                    writer.word(r.value)?;
                }
                Request::WriteSingleRegister(r) => {
                    *self
                        .holding_registers
                        .get_mut(usize::from(r.address))
                        .ok_or(wire::Error::Address)? = r.value;
                    writer.word(r.address)?;
                    writer.word(r.value)?;
                }
                Request::WriteMultipleCoils(r) => {
                    let values = r.values.of(pdu).ok_or(Flaw::Span)?;
                    let mut offset = 0u16;
                    let mut valid = true;
                    while offset < r.quantity && valid {
                        let at = usize::from(r.address).saturating_add(usize::from(offset));
                        match (self.coils.get_mut(at), values.get(usize::from(offset / 8))) {
                            (Some(cell), Some(byte)) => *cell = byte & (1u8 << (offset % 8)) != 0,
                            _ => valid = false,
                        }
                        offset = offset.saturating_add(1);
                    }
                    if !valid {
                        return Err(Flaw::Span.into());
                    }
                    writer.word(r.address)?;
                    writer.word(r.quantity)?;
                }
                Request::WriteMultipleRegisters(r) => {
                    let mut values = r.values.items(pdu);
                    let mut offset = 0u16;
                    let mut valid = true;
                    while offset < r.quantity && valid {
                        let at = usize::from(r.address).saturating_add(usize::from(offset));
                        match (self.holding_registers.get_mut(at), values.next()) {
                            (Some(cell), Some(value)) => *cell = value,
                            _ => valid = false,
                        }
                        offset = offset.saturating_add(1);
                    }
                    if !valid {
                        return Err(Flaw::Span.into());
                    }
                    writer.word(r.address)?;
                    writer.word(r.quantity)?;
                }
                _ => return Err(Flaw::Tag.into()),
            }
        }
        writer.finish()
    }
}

impl<B: AsRef<[u8]>, const N: usize> SM<ServerInput<B>> for Server<B, N> {
    fn step<I: Source<ServerInput<B>>>(&mut self, now: Time, inputs: &mut I) -> Option<Time> {
        if self.output.is_some() || self.closed {
            return None;
        }
        let mut did = false;
        if matches!(self.receiver.held, Held::Empty) {
            if let Some(input) = inputs.next() {
                did = true;
                match input {
                    ServerInput::Bytes(piece) => self.receiver.held = Held::Bytes(piece),
                    ServerInput::Close => {
                        self.closed = true;
                        self.output = Some(ServerOutput::Closed(Error::Closed));
                    }
                }
            }
        }
        if self.output.is_none() && matches!(self.receiver.held, Held::Bytes(_)) {
            did = true;
            let result = match self.receiver.read(now) {
                Ok(Some((frame, packet))) => match frame.pdu.of(packet.as_ref()) {
                    Some(pdu) => self.execute(frame, pdu).map(Some),
                    None => Err(Flaw::Span.into()),
                },
                Ok(None) => Ok(None),
                Err(error) => Err(error),
            };
            match result {
                Ok(Some(packet)) => self.output = Some(ServerOutput::Send(packet)),
                Err(error) => {
                    self.closed = true;
                    self.output = Some(ServerOutput::Closed(error.into()));
                }
                Ok(None) => {}
            }
        }
        if did { Some(now) } else { None }
    }
}

impl<B, const N: usize> Source<ServerOutput> for Server<B, N> {
    fn next(&mut self) -> Option<ServerOutput> {
        self.output.take()
    }
}

#[cfg(test)]
mod tests;
