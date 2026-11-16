//! Bounded UDP address authority and single-lookup resolver.
//! The world supplies clocks, routing, unpredictable IDs and ports.
//! Authority decisions arrive as commands for retained, expiring questions.

mod state;
pub use state::{
    Address, AuthorityCommand, AuthorityEvent, Endpoint, Failure, Name, Query, Resolution,
    ResolverCommand, ResolverEvent,
};
use state::{Reply, Slot, State};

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

/// An owned authority table. Capacity and question lifetime are explicit.
/// Answers are encoded only when the transport pulls them.
pub struct Authority<const N: usize> {
    local: Endpoint,
    timeout: u64,
    serial: Option<u64>,
    slots: [Slot; N],
    dropped: u64,
}

impl<const N: usize> Authority<N> {
    pub const fn new(local: Endpoint, timeout: u64) -> Self {
        Self {
            local,
            timeout,
            serial: Some(0),
            slots: [Slot::Empty; N],
            dropped: 0,
        }
    }

    pub const fn dropped(&self) -> u64 {
        self.dropped
    }

    fn expire(&mut self, now: Time) -> Option<Time> {
        let mut wake: Option<Time> = None;
        for place in &mut self.slots {
            let slot = *place;
            place.step(now, &mut fictionet_core::FromIter(core::iter::empty()));
            if !matches!(slot, Slot::Empty) && matches!(*place, Slot::Empty) {
                self.dropped = self.dropped.saturating_add(1);
            }
            if let Some(deadline) = place.deadline() {
                wake = Some(match wake {
                    Some(previous) if previous < deadline => previous,
                    _ => deadline,
                });
            }
        }
        wake
    }

    fn receive(&mut self, now: Time, source: Endpoint, message: Message) {
        let (Some(question), Some(deadline)) = (self.serial, now.0.checked_add(self.timeout))
        else {
            self.dropped = self.dropped.saturating_add(1);
            return;
        };
        if deadline <= now.0 {
            self.dropped = self.dropped.saturating_add(1);
            return;
        }
        for place in &mut self.slots {
            let slot = *place;
            if matches!(slot, Slot::Empty) {
                *place = Slot::Question {
                    question,
                    query: Query {
                        id: message.id,
                        name: message.name,
                        kind: message.kind,
                        local: source,
                        server: self.local,
                        deadline: Time(deadline),
                    },
                    recursion: message.flags & 0x0100 != 0,
                    announced: false,
                };
                self.serial = question.checked_add(1);
                return;
            }
        }
        self.dropped = self.dropped.saturating_add(1);
    }
}

impl<B: AsRef<[u8]>, const N: usize> SM<Datagram<B>> for Authority<N> {
    fn step<I: Source<Datagram<B>>>(&mut self, now: Time, inputs: &mut I) -> Option<Time> {
        let wake = self.expire(now);
        let mut taken = false;
        while let Some(Datagram::Packet {
            source,
            destination,
            bytes,
        }) = inputs.next()
        {
            taken = true;
            if destination == self.local
                && let Ok(message) = parse(bytes)
                && message.flags & 0x8200 == 0
            {
                self.receive(now, source, message);
            } else {
                self.dropped = self.dropped.saturating_add(1);
            }
        }
        if taken { Some(now) } else { wake }
    }
}

impl<const N: usize> SM<AuthorityCommand> for Authority<N> {
    fn step<I: Source<AuthorityCommand>>(&mut self, now: Time, inputs: &mut I) -> Option<Time> {
        let wake = self.expire(now);
        let mut taken = false;
        while let Some(AuthorityCommand::Answer {
            question,
            address,
            ttl,
        }) = inputs.next()
        {
            taken = true;
            for place in &mut self.slots {
                place.step(
                    now,
                    &mut fictionet_core::FromIter(core::iter::once((question, address, ttl))),
                );
            }
        }
        if taken { Some(now) } else { wake }
    }
}

impl<const N: usize> Source<AuthorityEvent> for Authority<N> {
    fn next(&mut self) -> Option<AuthorityEvent> {
        for place in &mut self.slots {
            let slot = *place;
            let (next, event) = slot.announce();
            *place = next;
            if event.is_some() {
                return event;
            }
        }
        None
    }
}

impl<const N: usize> Source<Datagram<[u8; 512]>> for Authority<N> {
    fn next(&mut self) -> Option<Datagram<[u8; 512]>> {
        for place in &mut self.slots {
            let slot = *place;
            if let Slot::Answer {
                query,
                recursion,
                address,
                ttl,
            } = slot
            {
                *place = Slot::Empty;
                match encode(
                    self.local,
                    query.local,
                    Message {
                        id: query.id,
                        flags: 0x8000
                            | if recursion { 0x0100 } else { 0 }
                            | if address.is_some() { 0x0400 } else { 5 },
                        name: query.name,
                        kind: query.kind,
                        address,
                    },
                    ttl,
                ) {
                    Ok(packet) => return Some(packet),
                    Err(_) => self.dropped = self.dropped.saturating_add(1),
                }
            }
        }
        None
    }
}

/// One lookup. Plain pulling preserves application backpressure.
pub struct Resolver {
    state: State,
    sent: bool,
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
            sent: false,
        }
    }

    fn expire(&mut self, now: Time) -> bool {
        let waiting = matches!(self.state, State::Waiting(_));
        self.state
            .step(now, &mut fictionet_core::FromIter(core::iter::empty()));
        waiting && matches!(self.state, State::Complete(_))
    }

    fn wake(&self) -> Option<Time> {
        match self.state {
            State::Waiting(query) => Some(query.deadline),
            _ => None,
        }
    }
}

impl SM<ResolverCommand> for Resolver {
    fn step<I: Source<ResolverCommand>>(&mut self, now: Time, inputs: &mut I) -> Option<Time> {
        if self.expire(now) {
            return Some(now);
        }
        if matches!(self.state, State::Idle)
            && let Some(ResolverCommand::Query(query)) = inputs.next()
        {
            self.sent = false;
            self.state = if query.kind != 1 && query.kind != 28 {
                State::Complete(Resolution {
                    query,
                    result: Err(Failure::Unsupported),
                })
            } else if now.0 >= query.deadline.0 {
                State::Complete(Resolution {
                    query,
                    result: Err(Failure::Timeout),
                })
            } else {
                State::Waiting(query)
            };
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
            && let Some(Datagram::Packet {
                source,
                destination,
                bytes,
            }) = inputs.next()
        {
            if let Ok(message) = parse(bytes)
                && message.flags & 0xfa00 == 0x8000
            {
                let code = (message.flags & 15) as u8;
                let result = if code != 0 {
                    Err(Failure::Response(code))
                } else {
                    message.address.ok_or(Failure::NoAddress)
                };
                self.state.step(
                    now,
                    &mut fictionet_core::FromIter(core::iter::once(Reply {
                        id: message.id,
                        name: message.name,
                        kind: message.kind,
                        source,
                        destination,
                        result,
                    })),
                );
            }
            return Some(now);
        }
        self.wake()
    }
}

impl Source<Datagram<[u8; 512]>> for Resolver {
    fn next(&mut self) -> Option<Datagram<[u8; 512]>> {
        if let State::Waiting(query) = self.state
            && !self.sent
        {
            self.sent = true;
            return match encode(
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
            ) {
                Ok(packet) => Some(packet),
                Err(error) => {
                    self.state = State::Complete(Resolution {
                        query,
                        result: Err(error),
                    });
                    None
                }
            };
        }
        None
    }
}

impl Source<ResolverEvent> for Resolver {
    fn next(&mut self) -> Option<ResolverEvent> {
        match self.state {
            State::Complete(result) => {
                self.state = State::Idle;
                Some(ResolverEvent::Resolution(result))
            }
            _ => None,
        }
    }
}

#[cfg(test)]
mod tests;
