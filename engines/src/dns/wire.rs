//! Reads and writes the UDP payloads of the DNS engines. The engines in
//! `dns.rs` take and give read messages; this file is the only place bytes
//! and the wire parser appear.

use crate::dns::{Address, Authority, Endpoint, Failure, Heard, Message, Name, Resolver, Said};
use crate::shape::{Takes, drive};
use fictionet_codec::{Emit, Layout, Parse, parse::Span};
use fictionet_core::{Piece, SM, Source, Time};
use fictionet_protocols::dns_message::{self as wire, Event as WireEvent, Section};

/// One UDP payload and its transport endpoints.
pub enum Datagram<B> {
    Packet {
        source: Endpoint,
        destination: Endpoint,
        bytes: Piece<B>,
    },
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
        let labels = match name.labels(bytes) {
            Ok(labels) => labels,
            Err(_) => return Err(Failure::Name),
        };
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

fn answer(kind: u16, bytes: &[u8]) -> Option<Address> {
    match kind {
        1 => match <[u8; 4]>::try_from(bytes) {
            Ok(value) => Some(Address::V4(value)),
            Err(_) => None,
        },
        28 => match <[u8; 16]>::try_from(bytes) {
            Ok(value) => Some(Address::V6(value)),
            Err(_) => None,
        },
        _ => None,
    }
}

pub(crate) fn parse<B: AsRef<[u8]>>(piece: Piece<B>) -> Result<Message, Failure> {
    if piece.start() != 0 || piece.len() > 512 {
        return Err(Failure::Message);
    }
    read_message(wire::Message::parser(), piece)
}

fn read_message<P: Parse<Out = WireEvent>, B: AsRef<[u8]>>(
    mut parser: P,
    mut piece: Piece<B>,
) -> Result<Message, Failure> {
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
                    WireEvent::Header(value) => {
                        valid = value.questions == 1 && value.flags & 0x7800 == 0;
                        header = Some(value);
                    }
                    WireEvent::Question(value) => match Name::read(value.name, bytes) {
                        Ok(name) if value.class == 1 => question = Some((name, value.kind)),
                        _ => valid = false,
                    },
                    WireEvent::Record(Section::Answer, value) => {
                        if let (Some((name, kind)), Ok(owner)) =
                            (question, Name::read(value.name, bytes))
                            && owner == name
                            && value.kind == kind
                            && value.class == 1
                        {
                            if let Some(data) = value.data.of(bytes)
                                && let Some(found) = answer(kind, data)
                            {
                                address = Some(found);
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

pub(crate) fn encode(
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
    let mut emitter = match wire::Header::emitter(&header, &[]) {
        Ok(emitter) => emitter,
        Err(_) => return Err(Failure::Message),
    };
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
        let length = match u16::try_from(data.len()) {
            Ok(length) => length,
            Err(_) => return Err(Failure::Message),
        };
        at = write(&mut bytes, at, &length.to_be_bytes())?;
        at = write(&mut bytes, at, data)?;
    }
    let mut bytes = Piece::new(bytes);
    bytes.truncate(at);
    Ok(Datagram::Packet {
        source,
        destination,
        bytes,
    })
}

fn hear<B: AsRef<[u8]>>(datagram: Datagram<B>) -> Heard {
    let Datagram::Packet {
        source,
        destination,
        bytes,
    } = datagram;
    match parse(bytes) {
        Ok(message) => Heard::Message {
            source,
            destination,
            message,
        },
        Err(_) => Heard::Junk,
    }
}

fn say(said: Said) -> Result<Datagram<[u8; 512]>, Failure> {
    encode(said.source, said.destination, said.message, said.ttl)
}

impl<B: AsRef<[u8]>, const N: usize> Takes<Datagram<B>> for Authority<N> {
    fn room(&self) -> bool {
        Takes::<Heard>::room(self)
    }

    fn take(&mut self, now: Time, item: Datagram<B>) {
        Takes::<Heard>::take(self, now, hear(item));
    }
}

impl<B: AsRef<[u8]>, const N: usize> SM<Datagram<B>> for Authority<N> {
    fn step<I: Source<Datagram<B>>>(&mut self, now: Time, inputs: &mut I) -> Option<Time> {
        drive(self, now, inputs)
    }
}

impl<const N: usize> Source<Datagram<[u8; 512]>> for Authority<N> {
    fn next(&mut self) -> Option<Datagram<[u8; 512]>> {
        while let Some(said) = Source::<Said>::next(self) {
            match say(said) {
                Ok(packet) => return Some(packet),
                Err(_) => self.drop_one(),
            }
        }
        None
    }
}

impl<B: AsRef<[u8]>> Takes<Datagram<B>> for Resolver {
    fn room(&self) -> bool {
        Takes::<Heard>::room(self)
    }

    fn take(&mut self, now: Time, item: Datagram<B>) {
        Takes::<Heard>::take(self, now, hear(item));
    }
}

impl<B: AsRef<[u8]>> SM<Datagram<B>> for Resolver {
    fn step<I: Source<Datagram<B>>>(&mut self, now: Time, inputs: &mut I) -> Option<Time> {
        drive(self, now, inputs)
    }
}

impl Source<Datagram<[u8; 512]>> for Resolver {
    fn next(&mut self) -> Option<Datagram<[u8; 512]>> {
        match Source::<Said>::next(self) {
            Some(said) => match say(said) {
                Ok(packet) => Some(packet),
                Err(error) => {
                    self.fail(error);
                    None
                }
            },
            None => None,
        }
    }
}
