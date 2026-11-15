//! Bounded UDP address authority and stub resolver.
//!
//! RFC 1035 sections 4 and 7 define messages and resolver exchanges;
//! RFC 5452 section 9.1 requires matching both endpoints and the question.
//! The world supplies unpredictable IDs and ports, clocks and routing.
//! One lookup is outstanding; there is no cache or automatic retry.

mod state;
pub use state::{Address, Endpoint, Failure, Name, Query, Resolution};
use state::{Reply, State};

use fictionet_codec::{Emit, Layout, Parse, parse::Span};
use fictionet_core::{Piece, SM, Source, Time};
use fictionet_protocols::dns_message::{self as wire, Event, Section};

/// A complete UDP payload and its transport endpoints.
pub struct Datagram<B> {
    pub source: Endpoint,
    pub destination: Endpoint,
    pub bytes: Piece<B>,
}

impl Name {
    /// Accepts an uncompressed wire name, including its terminating root.
    pub fn new(bytes: &[u8]) -> Result<Self, Failure> {
        if bytes.len() > 255 {
            return Err(Failure::Name);
        }
        Self::read(
            wire::Name {
                wire: Span {
                    start: 0,
                    end: bytes.len(),
                },
            },
            bytes,
        )
    }

    fn read(name: wire::Name, bytes: &[u8]) -> Result<Self, Failure> {
        let labels = name.labels(bytes).map_err(|_| Failure::Name)?;
        let mut result = Self {
            bytes: [0; 255],
            len: 0,
        };
        let mut valid = true;
        for label in labels {
            if let (Some(slot), Ok(length)) =
                (result.bytes.get_mut(result.len), u8::try_from(label.len()))
            {
                *slot = length;
            } else {
                valid = false;
            }
            result.len = result.len.saturating_add(1);
            for byte in label {
                if let Some(slot) = result.bytes.get_mut(result.len) {
                    *slot = byte.to_ascii_lowercase();
                } else {
                    valid = false;
                }
                result.len = result.len.saturating_add(1);
            }
        }
        result.len = result.len.saturating_add(1);
        if valid && result.len <= 255 {
            Ok(result)
        } else {
            Err(Failure::Name)
        }
    }

    pub fn as_wire(&self) -> &[u8] {
        match self.bytes.get(..self.len) {
            Some(bytes) => bytes,
            None => &[],
        }
    }
}

impl Address {
    pub const fn kind(self) -> u16 {
        match self {
            Self::V4(_) => 1,
            Self::V6(_) => 28,
        }
    }
}

struct Message {
    id: u16,
    flags: u16,
    name: Name,
    kind: u16,
    address: Option<Address>,
}

fn parse<B: AsRef<[u8]>>(mut piece: Piece<B>) -> Result<Message, Failure> {
    if piece.start() != 0 || piece.len() > 512 {
        return Err(Failure::Message);
    }
    let mut parser = wire::Message::parser();
    let mut header = None;
    let mut question = None;
    let mut address = None;
    let mut complete = false;
    let mut valid = true;
    let mut running = true;
    while running {
        parser.step(Time(0), &mut piece);
        match parser.next() {
            Some(Ok(event)) => {
                complete = event.is_last();
                let bytes = piece.buffer().as_ref();
                match event.found() {
                    Event::Header(value) => {
                        valid = value.questions == 1 && value.flags & 0x7800 == 0;
                        header = Some(value);
                    }
                    Event::Question(value) => match Name::read(value.name, bytes) {
                        Ok(name) if value.class == 1 => question = Some((name, value.kind)),
                        _ => valid = false,
                    },
                    Event::Record(Section::Answer, value) => {
                        if let (Some((name, kind)), Ok(owner)) =
                            (question, Name::read(value.name, bytes))
                            && owner == name
                            && value.kind == kind
                            && value.class == 1
                        {
                            let data = value.data.of(bytes);
                            match (kind, data) {
                                (1, Some(data)) => {
                                    if let Ok(value) = <[u8; 4]>::try_from(data) {
                                        address = Some(Address::V4(value));
                                    }
                                }
                                (28, Some(data)) => {
                                    if let Ok(value) = <[u8; 16]>::try_from(data) {
                                        address = Some(Address::V6(value));
                                    }
                                }
                                _ => {}
                            }
                        }
                    }
                    _ => {}
                }
                running = valid && !complete;
            }
            _ => {
                valid = false;
                running = false;
            }
        }
    }
    if !valid || !complete || !piece.is_empty() || parser.end().is_err() {
        return Err(Failure::Message);
    }
    match (header, question) {
        (Some(header), Some((name, kind))) => Ok(Message {
            id: header.id,
            flags: header.flags,
            name,
            kind,
            address,
        }),
        _ => Err(Failure::Message),
    }
}

fn write(out: &mut [u8], at: usize, bytes: &[u8]) -> Result<usize, Failure> {
    let end = at.checked_add(bytes.len()).ok_or(Failure::Message)?;
    let room = out.get_mut(at..end).ok_or(Failure::Message)?;
    room.copy_from_slice(bytes);
    Ok(end)
}

fn encode(
    source: Endpoint,
    destination: Endpoint,
    message: Message,
    ttl: u32,
) -> Result<Datagram<[u8; 512]>, Failure> {
    let mut bytes = [0; 512];
    let header = wire::Header {
        id: message.id,
        flags: message.flags,
        questions: 1,
        answers: u16::from(message.address.is_some()),
        authorities: 0,
        additionals: 0,
    };
    let mut emitter = wire::Header::emitter(&header, &[]).map_err(|_| Failure::Message)?;
    let (mut at, done) = emitter.emit(&mut bytes);
    if !done {
        return Err(Failure::Message);
    }
    at = write(&mut bytes, at, message.name.as_wire())?;
    at = write(&mut bytes, at, &message.kind.to_be_bytes())?;
    at = write(&mut bytes, at, &1u16.to_be_bytes())?;
    if let Some(address) = message.address {
        at = write(&mut bytes, at, &[0xc0, 12])?;
        at = write(&mut bytes, at, &address.kind().to_be_bytes())?;
        at = write(&mut bytes, at, &1u16.to_be_bytes())?;
        at = write(&mut bytes, at, &ttl.to_be_bytes())?;
        let data = match &address {
            Address::V4(data) => data.as_slice(),
            Address::V6(data) => data.as_slice(),
        };
        let length = u16::try_from(data.len()).map_err(|_| Failure::Message)?;
        at = write(&mut bytes, at, &length.to_be_bytes())?;
        at = write(&mut bytes, at, data)?;
    }
    let mut bytes = Piece::new(bytes);
    bytes.truncate(at);
    Ok(Datagram {
        source,
        destination,
        bytes,
    })
}

/// A configured positive authoritative record. Names must be unique per type.
pub struct Record {
    pub name: Name,
    pub address: Address,
    pub ttl: u32,
}

/// A positive address authority. Unserved names and types receive REFUSED.
pub struct Authority<'a> {
    local: Endpoint,
    records: &'a [Record],
    output: Option<Datagram<[u8; 512]>>,
}

impl<'a> Authority<'a> {
    pub fn new(local: Endpoint, records: &'a [Record]) -> Self {
        Self {
            local,
            records,
            output: None,
        }
    }
}

impl<B: AsRef<[u8]>> SM<Datagram<B>> for Authority<'_> {
    fn step<I: Source<Datagram<B>>>(&mut self, now: Time, inputs: &mut I) -> Option<Time> {
        if self.output.is_some() {
            return None;
        }
        if let Some(packet) = inputs.next() {
            if packet.destination == self.local
                && let Ok(message) = parse(packet.bytes)
                && message.flags & 0x8200 == 0
            {
                let mut answer = None;
                let mut ttl = 0;
                for record in self.records {
                    if record.name == message.name && record.address.kind() == message.kind {
                        answer = Some(record.address);
                        ttl = record.ttl;
                    }
                }
                let response = Message {
                    flags: 0x8000
                        | (message.flags & 0x0100)
                        | if answer.is_some() { 0x0400 } else { 5 },
                    address: answer,
                    ..message
                };
                if let Ok(packet) = encode(self.local, packet.source, response, ttl) {
                    self.output = Some(packet);
                }
            }
            Some(now)
        } else {
            None
        }
    }
}

impl Source<Datagram<[u8; 512]>> for Authority<'_> {
    fn next(&mut self) -> Option<Datagram<[u8; 512]>> {
        self.output.take()
    }
}

/// A single outstanding UDP address lookup with bounded output backpressure.
pub struct Resolver {
    state: State,
    output: Option<Datagram<[u8; 512]>>,
}

impl Default for Resolver {
    fn default() -> Self {
        Self::new()
    }
}

impl Resolver {
    pub const fn new() -> Self {
        Self {
            state: State::Idle,
            output: None,
        }
    }

    fn expire(&mut self, now: Time) -> bool {
        let waiting = matches!(self.state, State::Waiting(_));
        self.state = self.state.expire(now);
        let expired = waiting && matches!(self.state, State::Complete(_));
        if expired {
            self.output = None;
        }
        expired
    }

    fn wake(&self) -> Option<Time> {
        match self.state {
            State::Waiting(query) => Some(query.deadline),
            _ => None,
        }
    }
}

impl SM<Query> for Resolver {
    fn step<I: Source<Query>>(&mut self, now: Time, inputs: &mut I) -> Option<Time> {
        if self.expire(now) {
            return Some(now);
        }
        if matches!(self.state, State::Idle)
            && let Some(query) = inputs.next()
        {
            let result = if query.kind != 1 && query.kind != 28 {
                Err(Failure::Unsupported)
            } else if now.0 >= query.deadline.0 {
                Err(Failure::Timeout)
            } else {
                encode(
                    query.local,
                    query.server,
                    Message {
                        id: query.id,
                        flags: 0x0100,
                        name: query.name,
                        kind: query.kind,
                        address: None,
                    },
                    0,
                )
            };
            match result {
                Ok(packet) => {
                    self.state = State::Waiting(query);
                    self.output = Some(packet);
                }
                Err(error) => {
                    self.state = State::Complete(Resolution {
                        query,
                        result: Err(error),
                    });
                }
            }
            return Some(now);
        }
        self.wake()
    }
}

impl<B: AsRef<[u8]>> SM<Datagram<B>> for Resolver {
    fn step<I: Source<Datagram<B>>>(&mut self, now: Time, inputs: &mut I) -> Option<Time> {
        if self.expire(now) {
            return Some(now);
        }
        if matches!(self.state, State::Waiting(_))
            && let Some(packet) = inputs.next()
        {
            if let Ok(message) = parse(packet.bytes)
                && message.flags & 0xfa00 == 0x8000
            {
                let code = (message.flags & 15) as u8;
                let result = if code != 0 {
                    Err(Failure::Response(code))
                } else {
                    message.address.ok_or(Failure::NoAddress)
                };
                self.state = self.state.receive(
                    now,
                    Reply {
                        id: message.id,
                        name: message.name,
                        kind: message.kind,
                        source: packet.source,
                        destination: packet.destination,
                        result,
                    },
                );
                if matches!(self.state, State::Complete(_)) {
                    self.output = None;
                }
            }
            return Some(now);
        }
        self.wake()
    }
}

impl Source<Datagram<[u8; 512]>> for Resolver {
    fn next(&mut self) -> Option<Datagram<[u8; 512]>> {
        self.output.take()
    }
}

impl Source<Resolution> for Resolver {
    fn next(&mut self) -> Option<Resolution> {
        match self.state {
            State::Complete(result) => {
                self.state = State::Idle;
                Some(result)
            }
            _ => None,
        }
    }
}

#[cfg(test)]
mod tests;
