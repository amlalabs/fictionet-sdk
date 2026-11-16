use super::*;
use fictionet_codec::{Fed, Flaw, Layout, Parse};
use fictionet_protocols::modbus::{Frame, Request, Response};

pub(super) fn parse<P: Parse>(mut parser: P, now: Time, bytes: &[u8]) -> Result<P::Out, wire::Error>
where
    P::Error: Into<wire::Error>,
{
    let mut piece = Piece::new(bytes);
    parser.step(now, &mut piece);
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

pub(super) struct Receiver<B> {
    parser: <Frame as Layout<'static>>::Parser,
    held: Held<B>,
    bytes: [u8; wire::MAX_FRAME],
    used: usize,
}

impl<B: AsRef<[u8]>> Receiver<B> {
    pub(super) fn clear(&mut self) {
        self.held = Held::Empty;
    }
    pub(super) fn new() -> Self {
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

fn request(frame: Frame, function: u8, parsed: Request) -> Result<Pending, wire::Error> {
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
    Ok(Pending {
        transaction: frame.transaction,
        unit: frame.unit,
        function,
        address,
        quantity,
        value,
    })
}

// What a response ADU says, for the engine to match against its request.
// None for a PDU that is not a response this engine reads.
fn heard(now: Time, frame: Frame, pdu: &[u8]) -> Option<Heard> {
    let body = match parse(Response::parser(), now, pdu).ok()? {
        Response::Exception(_, _) => Body::Exception,
        Response::ReadCoils(r) | Response::ReadDiscreteInputs(r) => Body::Bits {
            count: r.status.len(),
            last: *r.status.of(pdu)?.last()?,
        },
        Response::ReadHoldingRegisters(r) | Response::ReadInputRegisters(r) => {
            Body::Registers(r.values.count)
        }
        Response::WriteSingleCoil(r) => Body::Written {
            address: r.address,
            value: r.value,
        },
        Response::WriteSingleRegister(r) => Body::Written {
            address: r.address,
            value: r.value,
        },
        Response::WriteMultipleCoils(r) => Body::Written {
            address: r.address,
            value: r.quantity,
        },
        Response::WriteMultipleRegisters(r) => Body::Written {
            address: r.address,
            value: r.quantity,
        },
        _ => return None,
    };
    Some(Heard {
        transaction: frame.transaction,
        unit: frame.unit,
        function: *pdu.first()?,
        body,
    })
}

fn copy_packet(bytes: &[u8]) -> Result<Packet, wire::Error> {
    let mut buffer = [0; wire::MAX_FRAME];
    buffer
        .get_mut(..bytes.len())
        .ok_or(wire::Error::Length)?
        .copy_from_slice(bytes);
    Ok(packet(buffer, bytes.len()))
}

fn submitted<B: AsRef<[u8]>>(now: Time, piece: Piece<B>) -> Result<Submitted, wire::Error> {
    let bytes = piece.as_ref();
    let frame = parse(Frame::parser(), now, bytes)?;
    let pdu = frame.pdu.of(bytes).ok_or(Flaw::Span)?;
    let pending = request(
        frame,
        *pdu.first().ok_or(Flaw::Cut)?,
        parse(Request::parser(), now, pdu)?,
    )?;
    Ok(Submitted::Request {
        pending,
        packet: copy_packet(bytes)?,
    })
}
impl<B: AsRef<[u8]>> Client<B> {
    fn pump(&mut self, now: Time) -> bool {
        if !Takes::<Reply>::room(self) || matches!(self.receiver.held, Held::Empty) {
            return false;
        }
        match self.receiver.read(now) {
            Ok(Some((frame, packet))) => {
                let said = frame
                    .pdu
                    .of(packet.as_ref())
                    .and_then(|pdu| heard(now, frame, pdu));
                if let Some(heard) = said {
                    Takes::take(self, now, Reply::Message { packet, heard });
                }
            }
            Ok(None) => {}
            Err(error) => Takes::take(self, now, Reply::Close(error.into())),
        }
        true
    }
}
impl<B: AsRef<[u8]>> Timed for Client<B> {
    fn tick(&mut self, now: Time) -> bool {
        let expired = self.expire(now);
        self.pump(now) || expired
    }
    fn wake(&self) -> Option<Time> {
        deadline(self.phase)
    }
}
impl<B: AsRef<[u8]>> Takes<ClientCommand<B>> for Client<B> {
    fn room(&self) -> bool {
        Takes::<Submitted>::room(self)
    }
    fn take(&mut self, now: Time, command: ClientCommand<B>) {
        let input = match command {
            ClientCommand::Request(piece) => match submitted(now, piece) {
                Ok(input) => input,
                Err(error) => Submitted::Rejected(error.into()),
            },
            ClientCommand::Close => Submitted::Close,
        };
        Takes::take(self, now, input);
    }
}
impl<B: AsRef<[u8]>> Takes<WireInput<B>> for Client<B> {
    fn room(&self) -> bool {
        Takes::<Reply>::room(self) && matches!(self.receiver.held, Held::Empty)
    }
    fn take(&mut self, now: Time, input: WireInput<B>) {
        match input {
            WireInput::Bytes(piece) => {
                self.receiver.held = Held::Bytes(piece);
                self.pump(now);
            }
            WireInput::Close => Takes::take(self, now, Reply::Close(Error::Closed)),
        }
    }
}
impl<B: AsRef<[u8]>> SM<ClientCommand<B>> for Client<B> {
    fn step<I: Source<ClientCommand<B>>>(&mut self, now: Time, inputs: &mut I) -> Option<Time> {
        drive(self, now, inputs)
    }
}
impl<B: AsRef<[u8]>> SM<WireInput<B>> for Client<B> {
    fn step<I: Source<WireInput<B>>>(&mut self, now: Time, inputs: &mut I) -> Option<Time> {
        drive(self, now, inputs)
    }
}
fn asked(now: Time, frame: Frame, packet: Packet) -> Result<Asked, wire::Error> {
    let pdu = frame.pdu.of(packet.as_ref()).ok_or(Flaw::Span)?;
    let function = *pdu.first().ok_or(Flaw::Cut)?;
    let mut pending = Pending {
        transaction: frame.transaction,
        unit: frame.unit,
        function,
        address: 0,
        quantity: 0,
        value: 0,
    };
    let exception = match parse(Request::parser(), now, pdu) {
        Ok(parsed) => match request(frame, function, parsed) {
            Ok(value) => {
                pending = value;
                None
            }
            Err(_) => Some(Exception::IllegalFunction),
        },
        Err(error) => Some(error.exception().ok_or(error)?),
    };
    Ok(Asked {
        pending,
        bytes: *packet.buffer(),
        len: packet.len(),
        exception,
    })
}
impl<B: AsRef<[u8]>, const N: usize> Server<B, N> {
    fn pump(&mut self, now: Time) -> bool {
        if !Takes::<Asked>::room(self) || matches!(self.receiver.held, Held::Empty) {
            return false;
        }
        match self.receiver.read(now).and_then(|read| match read {
            Some((frame, packet)) => asked(now, frame, packet).map(Some),
            None => Ok(None),
        }) {
            Ok(Some(message)) => Takes::take(self, now, message),
            Ok(None) => {}
            Err(error) => self.close(error.into()),
        }
        true
    }
    fn answer(&mut self, now: Time, id: u64, bytes: Piece<B>) {
        let data = bytes.as_ref();
        if let Ok(frame) = parse(Frame::parser(), now, data)
            && let Some(heard) = frame.pdu.of(data).and_then(|pdu| heard(now, frame, pdu))
            && let Ok(packet) = copy_packet(data)
        {
            Takes::take(
                self,
                now,
                Answered {
                    id,
                    heard,
                    bytes: *packet.buffer(),
                    len: packet.len(),
                },
            );
        }
    }
}
impl<B: AsRef<[u8]>, const N: usize> Timed for Server<B, N> {
    fn tick(&mut self, now: Time) -> bool {
        let expired = self.expire(now);
        self.pump(now) || expired
    }
    fn wake(&self) -> Option<Time> {
        earliest(&self.slots)
    }
}
impl<B: AsRef<[u8]>, const N: usize> Takes<WireInput<B>> for Server<B, N> {
    fn room(&self) -> bool {
        Takes::<Asked>::room(self) && matches!(self.receiver.held, Held::Empty)
    }
    fn take(&mut self, now: Time, input: WireInput<B>) {
        match input {
            WireInput::Bytes(piece) => {
                self.receiver.held = Held::Bytes(piece);
                self.pump(now);
            }
            WireInput::Close => self.close(Error::Closed),
        }
    }
}
impl<B: AsRef<[u8]>, const N: usize> Takes<ServerCommand<B>> for Server<B, N> {
    fn room(&self) -> bool {
        true
    }
    fn take(&mut self, now: Time, command: ServerCommand<B>) {
        match command {
            ServerCommand::Answer { id, bytes } => self.answer(now, id, bytes),
            ServerCommand::Close => self.close(Error::Closed),
        }
    }
}
impl<B: AsRef<[u8]>, const N: usize> SM<WireInput<B>> for Server<B, N> {
    fn step<I: Source<WireInput<B>>>(&mut self, now: Time, inputs: &mut I) -> Option<Time> {
        drive(self, now, inputs)
    }
}
impl<B: AsRef<[u8]>, const N: usize> SM<ServerCommand<B>> for Server<B, N> {
    fn step<I: Source<ServerCommand<B>>>(&mut self, now: Time, inputs: &mut I) -> Option<Time> {
        drive(self, now, inputs)
    }
}
impl<B: AsRef<[u8]>, const N: usize> Source<WireOutput> for Server<B, N> {
    fn next(&mut self) -> Option<WireOutput> {
        match Source::<Said>::next(self)? {
            Said::Closed(error) => Some(WireOutput::Closed(error)),
            Said::Send(Answer::Bytes { bytes, len }) => Some(WireOutput::Send(packet(bytes, len))),
            Said::Send(Answer::Refused { pending, exception }) => {
                let [high, low] = pending.transaction.to_be_bytes();
                let mut bytes = [0; wire::MAX_FRAME];
                bytes.get_mut(..9)?.copy_from_slice(&[
                    high,
                    low,
                    0,
                    0,
                    0,
                    3,
                    pending.unit,
                    pending.function | 0x80,
                    exception.code(),
                ]);
                Some(WireOutput::Send(packet(bytes, 9)))
            }
        }
    }
}
