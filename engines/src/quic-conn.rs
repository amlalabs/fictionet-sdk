//! One QUIC connection. TLS and recovery are neighbors driven by the world.
//! CRYPTO storage is bounded for the lifetime of each encryption level.

#[path = "quic-conn/packet.rs"]
mod packet;
#[path = "quic-conn/state.rs"]
mod state;

pub use fictionet_quic::recovery::{Role, Space};
pub use state::State;

use crate::quic_endpoint::Id;
use crate::quic_streams::{Frame, Input as StreamInput};
use alloc::vec::Vec;
use fictionet_codec::{
    emit::Emit,
    layout::Layout,
    parse::{Fed, Parse, Span},
};
use fictionet_core::{Piece, SM, Source, Time};
use fictionet_crypto::{Aead, Hash, quic, tls13};
use fictionet_protocols::quic as wire;
use fictionet_quic::recovery;
use packet::Keys;
use state::{Signal, transition};

/// Local resource failure, malformed input, or a QUIC transport error.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Error {
    Capacity,
    Encoding,
    Protection,
    Protocol,
    CryptoBuffer,
    Credit,
    Keys,
    TransportParameter,
    Exhausted,
}

impl Error {
    fn code(self) -> u64 {
        match self {
            Self::Encoding => 7,
            Self::TransportParameter => 8,
            Self::Protocol => 10,
            Self::CryptoBuffer => 13,
            Self::Keys | Self::Protection => 0x100 + 80,
            Self::Exhausted => 15,
            Self::Capacity | Self::Credit => 1,
        }
    }
}

/// Connection identifiers are selected by the world that demultiplexes UDP.
pub struct Settings {
    pub role: Role,
    pub version: u32,
    pub local_id: Id,
    pub peer_id: Id,
    pub initial_id: Id,
    pub original_id: Id,
    pub retry_id: Option<Id>,
    pub send_capacity: usize,
    pub sent_capacity: usize,
    /// At least three current probe timeouts, in the world's time units.
    pub closing_period: u64,
}

/// UDP input and returned UDP transmit storage.
pub enum Network<B> {
    Datagram(Piece<B>),
    Restart {
        version: u32,
        peer_id: Id,
        token: Piece<B>,
    },
    Buffer(B),
}

/// A protected datagram made when UDP asks for it.
pub struct Datagram<B> {
    pub bytes: B,
    pub length: usize,
}

/// TLS exchanges raw handshake messages and traffic secrets, never records.
pub use crate::tls::handshake::{Input as HandshakeEvent, Output as Handshake};

pub enum Command {
    Close { application: bool, error: u64 },
}

pub enum Event {
    Authenticated,
    Established,
    Closed { error: u64 },
}

struct Receive<B> {
    bytes: B,
    present: Vec<bool>,
    delivered: usize,
    credit: usize,
}

struct Transmit<B> {
    bytes: B,
    length: usize,
    offset: u64,
    sent: Vec<bool>,
    acked: Vec<bool>,
}

impl<B> Transmit<B> {
    fn complete(&self) -> bool {
        let mut complete = true;
        for acked in &self.acked {
            complete &= *acked;
        }
        complete
    }

    fn pending(&self) -> Option<(usize, usize)> {
        let mut start = 0usize;
        let mut end = 0usize;
        let mut found = false;
        let mut running = true;
        for (at, (sent, acked)) in self.sent.iter().zip(&self.acked).enumerate() {
            let free = !*sent && !*acked;
            if running {
                if free {
                    if !found {
                        start = at;
                        found = true;
                    }
                    end = at.saturating_add(1);
                    running = end.saturating_sub(start) < 1000;
                } else if found {
                    running = false;
                }
            }
        }
        if found { Some((start, end)) } else { None }
    }
}

struct NumberSpace<B, A: Aead> {
    read: Option<Keys<A>>,
    write: Option<Keys<A>>,
    next: u64,
    largest: Option<u64>,
    received: Vec<u64>,
    ack_pending: bool,
    receive: Receive<B>,
    transmit: Vec<Transmit<B>>,
    offset: u64,
    credit: usize,
    grant: usize,
    ack_largest: Option<u64>,
    ack_delay: u64,
    ack_ce: Option<u64>,
    ack_started: bool,
    discard: bool,
    discard_pending: bool,
}

struct Sent<B> {
    space: Space,
    number: u64,
    bytes: u16,
    offset: u64,
    length: usize,
    eliciting: bool,
    done: bool,
    reported: bool,
    acknowledged: bool,
    ack_reported: bool,
    frame: Option<Frame<B>>,
    feedback: Option<bool>,
}

/// Fixed connection identity, three number spaces, and bounded retained bytes.
pub struct Connection<B, A: Aead, H: Hash> {
    settings: Settings,
    state: State,
    spaces: [NumberSpace<B, A>; 3],
    sent: Vec<Sent<B>>,
    stream_send: Option<Frame<B>>,
    stream_receive: Option<Piece<B>>,
    stream_cursor: usize,
    stream_closed: bool,
    initial_token: Option<Piece<B>>,
    application_close: bool,
    authenticated: bool,
    authenticated_pending: bool,
    network_buffer: Option<B>,
    handshake_buffer: Option<B>,
    peer_parameters: Option<(B, usize)>,
    ack_delay_exponent: u8,
    now: Time,
    deadline: Option<Time>,
    recovery_deadline: Option<Time>,
    window: u64,
    in_flight: u64,
    received_bytes: u64,
    sent_bytes: u64,
    validated: bool,
    error: u64,
    close_pending: bool,
    established_pending: bool,
    terminal_reported: bool,
    handshake_keys_pending: bool,
    confirmed_pending: bool,
    time_pending: bool,
    done_pending: bool,
    probe: Option<Space>,
    drops: u64,
    hash: core::marker::PhantomData<H>,
}

fn index(space: Space) -> usize {
    match space {
        Space::Initial => 0,
        Space::Handshake => 1,
        Space::Application => 2,
    }
}

fn parse<P: Parse>(mut parser: P, bytes: &[u8]) -> Result<(P::Out, usize), Error> {
    let mut piece = Piece::new(bytes);
    parser.step(Time(0), &mut piece);
    let result = match parser.next() {
        Some(Ok(Fed::Last(value))) => Some(value),
        Some(Err(_)) | Some(Ok(Fed::More(_))) => return Err(Error::Encoding),
        None => None,
    };
    let value = match result {
        Some(value) => value,
        None => {
            parser.end().or(Err(Error::Encoding))?;
            match parser.next() {
                Some(Ok(Fed::Last(value))) => value,
                _ => return Err(Error::Encoding),
            }
        }
    };
    Ok((value, piece.start()))
}

fn parameter(bytes: &mut [u8], at: usize, id: u8, value: &[u8]) -> Result<usize, Error> {
    let length = u8::try_from(value.len()).or(Err(Error::Capacity))?;
    let header = at.checked_add(2).ok_or(Error::Capacity)?;
    bytes
        .get_mut(at..header)
        .ok_or(Error::Capacity)?
        .copy_from_slice(&[id, length]);
    let end = header.checked_add(value.len()).ok_or(Error::Capacity)?;
    bytes
        .get_mut(header..end)
        .ok_or(Error::Capacity)?
        .copy_from_slice(value);
    Ok(end)
}

fn integer(value: u64) -> Result<wire::VarInt, Error> {
    wire::VarInt::new(value).or(Err(Error::Encoding))
}

fn span(start: usize, length: usize) -> Result<Span, Error> {
    Ok(Span {
        start,
        end: start.checked_add(length).ok_or(Error::Capacity)?,
    })
}

fn flags(length: usize) -> Result<Vec<bool>, Error> {
    let mut flags = Vec::new();
    flags.try_reserve_exact(length).or(Err(Error::Capacity))?;
    flags.resize(length, false);
    Ok(flags)
}

impl<B: AsRef<[u8]> + AsMut<[u8]> + Clone, A: Aead, H: Hash> Connection<B, A, H> {
    /// Receive buffers bound CRYPTO offsets independently in all three spaces.
    pub fn new(settings: Settings, receive: [B; 3]) -> Result<Self, Error> {
        if A::KEY != 16
            || H::LEN != 32
            || settings.send_capacity == 0
            || settings.sent_capacity == 0
            || settings.closing_period == 0
        {
            return Err(Error::Capacity);
        }
        let [initial, handshake, application] = receive;
        let mut connection = Self {
            settings,
            state: State::Handshaking,
            spaces: [
                Self::space(initial)?,
                Self::space(handshake)?,
                Self::space(application)?,
            ],
            sent: Vec::new(),
            stream_send: None,
            stream_receive: None,
            stream_cursor: 0,
            stream_closed: false,
            initial_token: None,
            application_close: false,
            authenticated: false,
            authenticated_pending: false,
            network_buffer: None,
            handshake_buffer: None,
            peer_parameters: None,
            ack_delay_exponent: 3,
            now: Time(0),
            deadline: None,
            recovery_deadline: None,
            window: 12000,
            in_flight: 0,
            received_bytes: 0,
            sent_bytes: 0,
            validated: false,
            error: 0,
            close_pending: false,
            established_pending: false,
            terminal_reported: false,
            handshake_keys_pending: false,
            confirmed_pending: false,
            time_pending: false,
            done_pending: false,
            probe: None,
            drops: 0,
            hash: core::marker::PhantomData,
        };
        connection.initial_keys()?;
        Ok(connection)
    }

    fn initial_keys(&mut self) -> Result<(), Error> {
        let salt = match self.settings.version {
            wire::VERSION_1 => [
                0x38, 0x76, 0x2c, 0xf7, 0xf5, 0x59, 0x34, 0xb3, 0x4d, 0x17, 0x9a, 0xe6, 0xa4, 0xc8,
                0x0c, 0xad, 0xcc, 0xbb, 0x7f, 0x0a,
            ],
            wire::VERSION_2 => [
                0x0d, 0xed, 0xe3, 0xde, 0xf7, 0x00, 0xa6, 0xdb, 0x81, 0x93, 0x81, 0xbe, 0x6e, 0x26,
                0x9d, 0xcb, 0xf9, 0xbd, 0x2e, 0xd9,
            ],
            _ => return Err(Error::Protocol),
        };
        let initial = H::hkdf_extract(&salt, self.settings.initial_id.bytes());
        let mut client = H::ZERO;
        let mut server = H::ZERO;
        tls13::expand_label::<H>(initial.as_ref(), b"client in", &[], client.as_mut())
            .or(Err(Error::Keys))?;
        tls13::expand_label::<H>(initial.as_ref(), b"server in", &[], server.as_mut())
            .or(Err(Error::Keys))?;
        let (read, write) = match self.settings.role {
            Role::Server => (client, server),
            Role::Client => (server, client),
        };
        self.install(Space::Initial, &read, &write)?;
        Ok(())
    }

    fn restart(&mut self, version: u32, peer_id: Id, token: Piece<B>) -> Result<(), Error> {
        if self.settings.role != Role::Client
            || self.state != State::Handshaking
            || self.authenticated
        {
            return Err(Error::Protocol);
        }
        let retry = !token.is_empty();
        if retry && (self.settings.retry_id.is_some() || version != self.settings.version) {
            return Err(Error::Protocol);
        }
        let slot = self.space_mut(Space::Initial)?;
        let (credit, grant) = (slot.credit, slot.grant);
        slot.read = None;
        slot.write = None;
        slot.largest = None;
        slot.received.clear();
        slot.ack_pending = false;
        slot.ack_largest = None;
        slot.ack_started = false;
        slot.receive.present.fill(false);
        slot.receive.delivered = 0;
        for transmit in &mut slot.transmit {
            transmit.sent.fill(false);
            transmit.acked.fill(false);
        }
        if !retry {
            slot.next = 0;
        }
        self.sent.clear();
        self.in_flight = 0;
        self.window = 12000;
        self.recovery_deadline = None;
        self.settings.version = version;
        self.settings.peer_id = peer_id;
        self.settings.initial_id = peer_id;
        if !retry {
            self.settings.original_id = peer_id;
        }
        self.settings.retry_id = if retry { Some(peer_id) } else { None };
        self.initial_token = if retry { Some(token) } else { None };
        self.initial_keys()?;
        let slot = self.space_mut(Space::Initial)?;
        slot.credit = credit;
        slot.grant = grant;
        Ok(())
    }

    fn space(bytes: B) -> Result<NumberSpace<B, A>, Error> {
        let capacity = bytes.as_ref().len();
        if capacity == 0 || capacity > wire::MAX_REASSEMBLY {
            return Err(Error::Capacity);
        }
        Ok(NumberSpace {
            read: None,
            write: None,
            next: 0,
            largest: None,
            received: Vec::new(),
            ack_pending: false,
            receive: Receive {
                bytes,
                present: flags(capacity)?,
                delivered: 0,
                credit: 0,
            },
            transmit: Vec::new(),
            offset: 0,
            credit: 0,
            grant: 0,
            ack_largest: None,
            ack_delay: 0,
            ack_ce: None,
            ack_started: false,
            discard: false,
            discard_pending: false,
        })
    }

    pub fn state(&self) -> State {
        self.state
    }
    pub fn dropped(&self) -> u64 {
        self.drops
    }

    /// Local transport parameters for the TLS extension. Retry is not used.
    pub fn parameters(&self, bytes: &mut [u8]) -> Result<usize, Error> {
        let mut at = 0;
        if self.settings.role == Role::Server {
            at = parameter(bytes, at, 0, self.settings.original_id.bytes())?;
        }
        at = parameter(bytes, at, 15, self.settings.local_id.bytes())?;
        if self.settings.role == Role::Server
            && let Some(id) = self.settings.retry_id.as_ref()
        {
            at = parameter(bytes, at, 16, id.bytes())?;
        }
        parameter(bytes, at, 12, &[])
    }

    pub fn peer_parameters(&self) -> Option<&[u8]> {
        if !matches!(self.state, State::Active | State::Confirmed) {
            return None;
        }
        let (bytes, length) = self.peer_parameters.as_ref()?;
        bytes.as_ref().get(..*length)
    }

    fn check_parameters(&self, bytes: &[u8]) -> Result<u8, Error> {
        let mut at = 0usize;
        let mut exponent = 3u8;
        let mut source_id = false;
        let mut original_id = false;
        let mut retry_id = false;
        let mut identifiers = Vec::new();
        while at < bytes.len() {
            let rest = bytes.get(at..).ok_or(Error::TransportParameter)?;
            let (parameter, used) = parse(wire::TransportParameter::parser(), rest)
                .or(Err(Error::TransportParameter))?;
            if used == 0 {
                return Err(Error::TransportParameter);
            }
            let id = parameter.id.value;
            identifiers.try_reserve(1).or(Err(Error::Capacity))?;
            identifiers.push(id);
            if self.settings.role == Role::Server && matches!(id, 0 | 2 | 13 | 16) {
                return Err(Error::TransportParameter);
            }
            if id == 10
                && let wire::ParameterValue::Number(value) = parameter.value
            {
                exponent = u8::try_from(value.value).or(Err(Error::TransportParameter))?;
            }
            if id == 0 || id == 15 || id == 16 {
                let data = match parameter.value {
                    wire::ParameterValue::Bytes(span) => {
                        span.of(rest).ok_or(Error::TransportParameter)?
                    }
                    _ => return Err(Error::TransportParameter),
                };
                let expected = if id == 0 {
                    self.settings.original_id.bytes()
                } else if id == 15 {
                    self.settings.peer_id.bytes()
                } else {
                    self.settings
                        .retry_id
                        .as_ref()
                        .ok_or(Error::TransportParameter)?
                        .bytes()
                };
                if data != expected {
                    return Err(Error::TransportParameter);
                }
                source_id |= id == 15;
                original_id |= id == 0;
                retry_id |= id == 16;
            }
            at = at.checked_add(used).ok_or(Error::TransportParameter)?;
        }
        if !source_id
            || self.settings.role == Role::Client
                && (!original_id || retry_id != self.settings.retry_id.is_some())
        {
            return Err(Error::TransportParameter);
        }
        identifiers.sort_unstable();
        let mut previous = None;
        let mut unique = true;
        for id in identifiers {
            unique &= previous != Some(id);
            previous = Some(id);
        }
        if !unique {
            return Err(Error::TransportParameter);
        }
        Ok(exponent)
    }

    fn space_ref(&self, space: Space) -> Result<&NumberSpace<B, A>, Error> {
        self.spaces.get(index(space)).ok_or(Error::Protocol)
    }

    fn space_mut(&mut self, space: Space) -> Result<&mut NumberSpace<B, A>, Error> {
        self.spaces.get_mut(index(space)).ok_or(Error::Protocol)
    }

    fn install(&mut self, space: Space, read: &H::Out, write: &H::Out) -> Result<(), Error> {
        let capacity = self.settings.send_capacity;
        let version = self.version()?;
        let slot = self.space_mut(space)?;
        if slot.read.is_some() || slot.write.is_some() || slot.discard {
            return Err(Error::Keys);
        }
        slot.read = Some(Keys::new::<H>(version, read)?);
        slot.write = Some(Keys::new::<H>(version, write)?);
        slot.grant = capacity;
        Ok(())
    }

    fn version(&self) -> Result<quic::Version, Error> {
        match self.settings.version {
            wire::VERSION_1 => Ok(quic::Version::V1),
            wire::VERSION_2 => Ok(quic::Version::V2),
            _ => Err(Error::Protocol),
        }
    }

    fn advance(&mut self, signal: Signal) {
        let next = transition(self.state, signal, self.settings.role == Role::Server);
        if next != self.state {
            if matches!(next, State::Closing | State::Draining) && self.deadline.is_none() {
                self.deadline = Some(Time(
                    self.now.0.saturating_add(self.settings.closing_period),
                ));
            }
            self.state = next;
        }
    }

    fn close(&mut self, error: u64) {
        if state::receiving(self.state) {
            self.error = error.min(wire::MAX_VARINT);
            self.advance(Signal::Close);
            self.close_pending = true;
        }
    }

    fn fail(&mut self, error: Error) {
        self.close(error.code());
    }

    fn clock(&mut self, now: Time) {
        if now > self.now {
            self.now = now;
        }
        if let Some(deadline) = self.deadline
            && self.now >= deadline
        {
            self.advance(Signal::Expire);
        }
        if let Some(deadline) = self.recovery_deadline
            && self.now >= deadline
        {
            self.time_pending = true;
        }
    }

    fn wake(&self, did: bool) -> Option<Time> {
        if did {
            Some(self.now)
        } else {
            match (self.deadline, self.recovery_deadline) {
                (Some(a), Some(b)) => Some(a.min(b)),
                (a, b) => a.or(b),
            }
        }
    }

    fn receive_crypto(&mut self, space: Space, offset: u64, bytes: &[u8]) -> Result<(), Error> {
        let offset = usize::try_from(offset).or(Err(Error::CryptoBuffer))?;
        let end = offset.checked_add(bytes.len()).ok_or(Error::CryptoBuffer)?;
        let receive = &mut self.space_mut(space)?.receive;
        if end > receive.present.len() {
            return Err(Error::CryptoBuffer);
        }
        let mut at = offset;
        let mut result = Ok(());
        for incoming in bytes {
            if result.is_ok() {
                match (
                    receive.present.get_mut(at),
                    receive.bytes.as_mut().get_mut(at),
                ) {
                    (Some(present), Some(byte)) => {
                        *byte = state::accept_byte(*present, *byte, *incoming);
                        *present = true;
                    }
                    _ => result = Err(Error::Capacity),
                }
                at = at.saturating_add(1);
            }
        }
        result
    }

    fn write_crypto(&mut self, space: Space, bytes: B, length: usize) -> Result<(), Error> {
        let slot = self.space_mut(space)?;
        if length > bytes.as_ref().len() {
            return Err(Error::Encoding);
        }
        if length > slot.credit {
            return Err(Error::Credit);
        }
        let end = slot
            .offset
            .checked_add(u64::try_from(length).or(Err(Error::Capacity))?)
            .ok_or(Error::Exhausted)?;
        if end > wire::MAX_VARINT {
            return Err(Error::Exhausted);
        }
        if length > 0 {
            slot.transmit.try_reserve(1).or(Err(Error::Capacity))?;
            slot.transmit.push(Transmit {
                bytes,
                length,
                offset: slot.offset,
                sent: flags(length)?,
                acked: flags(length)?,
            });
        }
        slot.offset = end;
        slot.credit = slot.credit.checked_sub(length).ok_or(Error::Credit)?;
        Ok(())
    }

    fn acknowledge(
        &mut self,
        space: Space,
        ack: wire::Ack,
        bytes: &[u8],
        ce: Option<u64>,
    ) -> Result<(), Error> {
        if ack.head.largest.value >= self.space_ref(space)?.next {
            return Err(Error::Protocol);
        }
        let mut high = ack.head.largest.value;
        let low = high
            .checked_sub(ack.head.first_range.value)
            .ok_or(Error::Encoding)?;
        self.ack_range(space, low, high);
        let mut low = low;
        let mut result = Ok(());
        for range in ack.ranges.items(bytes) {
            if result.is_ok() {
                let base = low.checked_sub(2);
                let next = match base {
                    Some(n) => n.checked_sub(range.gap.value),
                    None => None,
                };
                match next {
                    Some(value) => {
                        high = value;
                        match high.checked_sub(range.len.value) {
                            Some(value) => {
                                low = value;
                                self.ack_range(space, low, high);
                            }
                            None => result = Err(Error::Encoding),
                        }
                    }
                    None => result = Err(Error::Encoding),
                }
            }
        }
        result?;
        let exponent = self.ack_delay_exponent;
        let slot = self.space_mut(space)?;
        slot.ack_largest = Some(match slot.ack_largest {
            Some(n) => n.max(ack.head.largest.value),
            None => ack.head.largest.value,
        });
        slot.ack_delay = ack.head.delay.value.saturating_mul(
            1000u64
                .checked_shl(u32::from(exponent))
                .ok_or(Error::TransportParameter)?,
        );
        slot.ack_ce = ce;
        Ok(())
    }

    fn ack_range(&mut self, space: Space, first: u64, last: u64) {
        for sent in &mut self.sent {
            if sent.space == space && sent.number >= first && sent.number <= last {
                sent.acknowledged = true;
                sent.ack_reported = false;
            }
        }
    }

    fn frames(&mut self, space: Space, bytes: &[u8]) -> Result<bool, Error> {
        let mut at = 0;
        let mut eliciting = false;
        let mut result = Ok(());
        while at < bytes.len() && result.is_ok() && state::receiving(self.state) {
            let remaining = bytes.get(at..).ok_or(Error::Encoding)?;
            match parse(wire::Frame::parser(), remaining) {
                Ok((frame, used)) if used > 0 => {
                    eliciting |= !matches!(
                        frame,
                        wire::Frame::Padding(_)
                            | wire::Frame::Ack(_)
                            | wire::Frame::AckEcn(_)
                            | wire::Frame::ConnectionClose(_)
                            | wire::Frame::ApplicationClose(_)
                    );
                    result = match frame {
                        wire::Frame::Padding(_) | wire::Frame::Ping(_) => Ok(()),
                        wire::Frame::Crypto(crypto) => self.receive_crypto(
                            space,
                            crypto.offset.value,
                            crypto.data.data.of(remaining).ok_or(Error::Encoding)?,
                        ),
                        wire::Frame::Ack(ack) => self.acknowledge(space, ack, remaining, None),
                        wire::Frame::AckEcn(ack) => {
                            self.acknowledge(space, ack.ack, remaining, Some(ack.counts.ce.value))
                        }
                        wire::Frame::ConnectionClose(close) => {
                            self.error = close.error_code.value;
                            self.advance(Signal::PeerClose);
                            Ok(())
                        }
                        wire::Frame::ApplicationClose(close) if space == Space::Application => {
                            self.error = close.error_code.value;
                            self.advance(Signal::PeerClose);
                            Ok(())
                        }
                        wire::Frame::HandshakeDone(_)
                            if space == Space::Application
                                && self.settings.role == Role::Client
                                && self.state != State::Handshaking =>
                        {
                            self.advance(Signal::Confirm);
                            self.confirmed_pending = true;
                            self.discard(Space::Handshake)?;
                            Ok(())
                        }
                        wire::Frame::Stream(_)
                        | wire::Frame::StreamFin(_)
                        | wire::Frame::StreamLength(_)
                        | wire::Frame::StreamLengthFin(_)
                        | wire::Frame::StreamOffset(_)
                        | wire::Frame::StreamOffsetFin(_)
                        | wire::Frame::StreamOffsetLength(_)
                        | wire::Frame::StreamOffsetLengthFin(_)
                        | wire::Frame::ResetStream(_)
                        | wire::Frame::StopSending(_)
                        | wire::Frame::MaxData(_)
                        | wire::Frame::MaxStreamData(_)
                        | wire::Frame::MaxStreamsBidi(_)
                        | wire::Frame::MaxStreamsUni(_)
                        | wire::Frame::DataBlocked(_)
                        | wire::Frame::StreamDataBlocked(_)
                        | wire::Frame::StreamsBlockedBidi(_)
                        | wire::Frame::StreamsBlockedUni(_)
                            if space == Space::Application =>
                        {
                            self.stream_cursor = 1;
                            Ok(())
                        }
                        _ => Err(Error::Protocol),
                    };
                    at = at.checked_add(used).ok_or(Error::Encoding)?;
                }
                _ => result = Err(Error::Encoding),
            }
        }
        result?;
        Ok(eliciting)
    }

    fn discard(&mut self, space: Space) -> Result<(), Error> {
        let slot = self.space_mut(space)?;
        slot.read = None;
        slot.write = None;
        slot.transmit.clear();
        slot.grant = 0;
        slot.credit = 0;
        slot.discard = true;
        slot.discard_pending = true;
        let mut at = 0;
        while at < self.sent.len() {
            let sent = self.sent.get(at).ok_or(Error::Capacity)?;
            if sent.space == space {
                self.sent.remove(at);
            } else {
                at = at.saturating_add(1);
            }
        }
        Ok(())
    }

    fn handshake(&mut self, input: Handshake<B, H>) -> Result<(), Error> {
        if !state::receiving(self.state) {
            return Ok(());
        }
        match input {
            Handshake::Secrets { space, read, write } => {
                if space == Space::Initial {
                    return Err(Error::Keys);
                }
                let read = read.ok_or(Error::Keys)?;
                let write = write.ok_or(Error::Keys)?;
                self.install(space, &read, &write)?;
                if space == Space::Handshake {
                    self.handshake_keys_pending = true;
                }
            }
            Handshake::Write {
                space,
                bytes,
                length,
            } => self.write_crypto(space, bytes, length)?,
            Handshake::Read {
                space,
                more,
                boundary: _,
            } => {
                let receive = &mut self.space_mut(space)?.receive;
                receive.credit = receive.credit.saturating_add(more);
            }
            Handshake::Buffer(buffer) => {
                if self.handshake_buffer.is_none() {
                    self.handshake_buffer = Some(buffer);
                }
            }
            Handshake::Parameters { bytes, length } => {
                let parameters = bytes
                    .as_ref()
                    .get(..length)
                    .ok_or(Error::TransportParameter)?;
                self.ack_delay_exponent = self.check_parameters(parameters)?;
                if self.peer_parameters.is_some() {
                    return Err(Error::TransportParameter);
                }
                self.peer_parameters = Some((bytes, length));
            }
            Handshake::Complete => {
                if self.peer_parameters.is_none() {
                    return Err(Error::TransportParameter);
                }
                if self.state != State::Handshaking
                    || self.space_ref(Space::Application)?.write.is_none()
                    || self.space_ref(Space::Handshake)?.write.is_none()
                {
                    return Err(Error::Keys);
                }
                self.advance(Signal::Complete);
                self.established_pending = true;
                if self.settings.role == Role::Server {
                    self.validated = true;
                    self.done_pending = true;
                    self.confirmed_pending = true;
                    self.discard(Space::Handshake)?;
                }
            }
            Handshake::Alert(error) => {
                self.close(0x100u64.saturating_add(u64::from(error.alert())))
            }
        }
        Ok(())
    }

    fn recovery(&mut self, output: recovery::Output) -> Result<(), Error> {
        self.recovery_deadline = output.deadline;
        self.window = output.window;
        self.in_flight = output.in_flight;
        match output.gave {
            recovery::Gave::Nothing => {}
            recovery::Gave::Probe(space) => {
                self.probe = Some(space);
                let slot = self.space_mut(space)?;
                for transmit in &mut slot.transmit {
                    for (sent, acked) in transmit.sent.iter_mut().zip(&transmit.acked) {
                        if !*acked {
                            *sent = false;
                        }
                    }
                }
            }
            recovery::Gave::Acked { space, number } | recovery::Gave::Lost { space, number } => {
                let acknowledged = matches!(output.gave, recovery::Gave::Acked { .. });
                let mut found = None;
                let mut at = 0;
                while at < self.sent.len() && found.is_none() {
                    if let Some(sent) = self.sent.get(at)
                        && sent.space == space
                        && sent.number == number
                    {
                        found = Some(at);
                    }
                    at = at.saturating_add(1);
                }
                if let Some(at) = found {
                    let sent = self.sent.get_mut(at).ok_or(Error::Capacity)?;
                    sent.feedback = Some(acknowledged);
                    let (offset, length, done) = (sent.offset, sent.length, sent.done);
                    if !acknowledged && done {
                        self.done_pending = true;
                    }
                    let slot = self.space_mut(space)?;
                    let end = offset
                        .checked_add(u64::try_from(length).or(Err(Error::Capacity))?)
                        .ok_or(Error::Capacity)?;
                    let self_offset = offset;
                    for transmit in &mut slot.transmit {
                        let mut offset = transmit.offset;
                        for (sent_byte, acked) in transmit.sent.iter_mut().zip(&mut transmit.acked)
                        {
                            if offset >= self_offset && offset < end {
                                if acknowledged {
                                    *acked = true;
                                } else if !*acked {
                                    *sent_byte = false;
                                }
                            }
                            offset = offset.saturating_add(1);
                        }
                    }
                    let mut at = 0usize;
                    let mut result = Ok(());
                    while at < slot.transmit.len() && result.is_ok() {
                        let complete = match slot.transmit.get(at) {
                            Some(transmit) => transmit.complete(),
                            None => false,
                        };
                        if complete {
                            let transmit = slot.transmit.remove(at);
                            match slot.grant.checked_add(transmit.length) {
                                Some(grant) => slot.grant = grant,
                                None => result = Err(Error::Capacity),
                            }
                        } else {
                            at = at.saturating_add(1);
                        }
                    }
                    result?;
                }
            }
        }
        self.sent
            .retain(|sent| sent.frame.is_some() || sent.feedback.is_none());
        Ok(())
    }
}

impl<B: AsRef<[u8]> + AsMut<[u8]> + Clone, A: Aead, H: Hash> SM<Network<B>>
    for Connection<B, A, H>
{
    fn step<I: Source<Network<B>>>(&mut self, now: Time, inputs: &mut I) -> Option<Time> {
        self.clock(now);
        let mut did = false;
        let mut running = self.stream_receive.is_none();
        while running {
            match inputs.next() {
                None => running = false,
                Some(input) => {
                    did = true;
                    match input {
                        Network::Buffer(buffer) => {
                            if self.network_buffer.is_none() {
                                self.network_buffer = Some(buffer);
                            }
                        }
                        Network::Restart {
                            version,
                            peer_id,
                            token,
                        } => {
                            if let Err(error) = self.restart(version, peer_id, token) {
                                self.fail(error);
                            }
                        }
                        Network::Datagram(mut bytes) => {
                            self.stream_cursor = 0;
                            if let Err(error) = self.receive_datagram(bytes.as_mut()) {
                                if matches!(
                                    error,
                                    Error::Encoding | Error::Protection | Error::Keys
                                ) {
                                    self.drops = self.drops.saturating_add(1);
                                } else {
                                    self.fail(error);
                                }
                            } else if self.stream_cursor > 0 {
                                self.stream_cursor = 0;
                                self.stream_receive = Some(bytes);
                                running = false;
                            }
                        }
                    }
                }
            }
        }
        self.wake(did)
    }
}

impl<B: AsRef<[u8]> + AsMut<[u8]> + Clone, A: Aead, H: Hash> SM<Handshake<B, H>>
    for Connection<B, A, H>
{
    fn step<I: Source<Handshake<B, H>>>(&mut self, now: Time, inputs: &mut I) -> Option<Time> {
        self.clock(now);
        let mut did = false;
        let mut running = true;
        while running {
            match inputs.next() {
                None => running = false,
                Some(input) => {
                    did = true;
                    if let Err(error) = self.handshake(input) {
                        self.fail(error);
                    }
                }
            }
        }
        self.wake(did)
    }
}

impl<B: AsRef<[u8]> + AsMut<[u8]> + Clone, A: Aead, H: Hash> SM<Command> for Connection<B, A, H> {
    fn step<I: Source<Command>>(&mut self, now: Time, inputs: &mut I) -> Option<Time> {
        self.clock(now);
        let mut did = false;
        let mut running = true;
        while running {
            match inputs.next() {
                None => running = false,
                Some(Command::Close { application, error }) => {
                    did = true;
                    self.application_close = application;
                    self.close(error);
                }
            }
        }
        self.wake(did)
    }
}

impl<B: AsRef<[u8]> + AsMut<[u8]> + Clone, A: Aead, H: Hash> SM<recovery::Output>
    for Connection<B, A, H>
{
    fn step<I: Source<recovery::Output>>(&mut self, now: Time, inputs: &mut I) -> Option<Time> {
        self.clock(now);
        let mut did = false;
        let mut running = true;
        while running {
            match inputs.next() {
                None => running = false,
                Some(output) => {
                    did = true;
                    if let Err(error) = self.recovery(output) {
                        self.fail(error);
                    }
                }
            }
        }
        self.wake(did)
    }
}

impl<B: AsRef<[u8]> + AsMut<[u8]> + Clone, A: Aead, H: Hash> Source<Event> for Connection<B, A, H> {
    fn next(&mut self) -> Option<Event> {
        if self.authenticated_pending {
            self.authenticated_pending = false;
            return Some(Event::Authenticated);
        }
        if self.established_pending && state::receiving(self.state) {
            self.established_pending = false;
            Some(Event::Established)
        } else if matches!(self.state, State::Closing | State::Draining | State::Closed)
            && !self.terminal_reported
        {
            self.terminal_reported = true;
            Some(Event::Closed { error: self.error })
        } else {
            None
        }
    }
}

impl<B: AsRef<[u8]> + AsMut<[u8]> + Clone, A: Aead, H: Hash> Connection<B, A, H> {
    fn handshake_event(&mut self, space: Space) -> Option<HandshakeEvent<B>> {
        if !state::receiving(self.state) {
            return None;
        }
        let mut output = None;
        let slot = self.spaces.get_mut(index(space))?;
        if slot.grant > 0 {
            let more = slot.grant;
            slot.credit = slot.credit.checked_add(more)?;
            slot.grant = 0;
            output = Some(HandshakeEvent::Writable { space, more });
        } else if let Some(buffer) = self.handshake_buffer.as_mut() {
            let receive = &mut slot.receive;
            let start = receive.delivered;
            let mut length = 0;
            let mut running = true;
            while running && length < buffer.as_ref().len() && length < receive.credit {
                let present = match receive.present.get(receive.delivered) {
                    Some(present) => *present,
                    None => false,
                };
                match state::deliver(receive.delivered, receive.present.len(), present) {
                    Some(next) => {
                        match (
                            receive.bytes.as_ref().get(receive.delivered),
                            buffer.as_mut().get_mut(length),
                        ) {
                            (Some(byte), Some(target)) => {
                                *target = *byte;
                                receive.delivered = next;
                                length = length.saturating_add(1);
                            }
                            _ => running = false,
                        }
                    }
                    None => running = false,
                }
            }
            if length > 0 {
                receive.credit = receive.credit.checked_sub(length)?;
                output = Some(HandshakeEvent::Crypto {
                    space,
                    offset: u64::try_from(start).ok()?,
                    bytes: self.handshake_buffer.take()?,
                    start: 0,
                    length,
                    boundary: true,
                });
            }
        }
        output
    }
}

impl<B: AsRef<[u8]> + AsMut<[u8]> + Clone, A: Aead, H: Hash> Source<HandshakeEvent<B>>
    for Connection<B, A, H>
{
    fn next(&mut self) -> Option<HandshakeEvent<B>> {
        let mut output = None;
        for space in Space::ALL {
            if output.is_none() {
                output = self.handshake_event(space);
            }
        }
        output
    }
}

impl<B: AsRef<[u8]> + AsMut<[u8]> + Clone, A: Aead, H: Hash> Source<recovery::Input>
    for Connection<B, A, H>
{
    fn next(&mut self) -> Option<recovery::Input> {
        let mut output = None;
        for sent in &mut self.sent {
            if output.is_none() && !sent.reported {
                sent.reported = true;
                output = Some(recovery::Input::Sent(recovery::Packet {
                    space: sent.space,
                    number: sent.number,
                    bytes: sent.bytes,
                    ack_eliciting: sent.eliciting,
                    in_flight: true,
                }));
            }
        }
        for space in Space::ALL {
            if output.is_none()
                && let Some(slot) = self.spaces.get_mut(index(space))
            {
                if slot.discard_pending {
                    slot.discard_pending = false;
                    output = Some(recovery::Input::Discard(space));
                } else if let Some(largest) = slot.ack_largest {
                    if !slot.ack_started {
                        slot.ack_started = true;
                        output = Some(recovery::Input::AckRange {
                            space,
                            first: largest,
                            last: largest,
                        });
                    } else {
                        for sent in &mut self.sent {
                            if output.is_none()
                                && sent.space == space
                                && sent.acknowledged
                                && !sent.ack_reported
                            {
                                sent.ack_reported = true;
                                output = Some(recovery::Input::AckRange {
                                    space,
                                    first: sent.number,
                                    last: sent.number,
                                });
                            }
                        }
                        if output.is_none() {
                            slot.ack_largest = None;
                            slot.ack_started = false;
                            output = Some(recovery::Input::Ack {
                                space,
                                delay: slot.ack_delay,
                                ce: slot.ack_ce,
                            });
                        }
                    }
                }
            }
        }
        if output.is_none() && self.handshake_keys_pending {
            self.handshake_keys_pending = false;
            output = Some(recovery::Input::HandshakeKeys);
        } else if output.is_none() && self.confirmed_pending {
            self.confirmed_pending = false;
            output = Some(recovery::Input::Confirmed);
        } else if output.is_none() && self.time_pending {
            self.time_pending = false;
            output = Some(recovery::Input::Time);
        }
        output
    }
}

impl<B: AsRef<[u8]> + AsMut<[u8]> + Clone, A: Aead, H: Hash> Connection<B, A, H> {
    fn encode_stream(frame: &Frame<B>, output: &mut [u8]) -> Result<usize, Error> {
        let (wire, bytes) = match frame {
            Frame::Stream {
                stream,
                offset,
                bytes,
                length,
                fin,
            } => {
                let data = wire::Octets {
                    width: integer(u64::try_from(*length).or(Err(Error::Encoding))?)?.width,
                    data: span(0, *length)?,
                };
                let stream = wire::StreamOffsetLength {
                    id: integer(*stream)?,
                    offset: integer(*offset)?,
                    data,
                };
                (
                    if *fin {
                        wire::Frame::StreamOffsetLengthFin(stream)
                    } else {
                        wire::Frame::StreamOffsetLength(stream)
                    },
                    bytes.as_ref(),
                )
            }
            Frame::ResetStream {
                stream,
                error,
                final_size,
            } => (
                wire::Frame::ResetStream(wire::ResetStream {
                    stream: integer(*stream)?,
                    error_code: integer(*error)?,
                    final_size: integer(*final_size)?,
                }),
                &[][..],
            ),
            Frame::StopSending { stream, error } => (
                wire::Frame::StopSending(wire::StopSending {
                    stream: integer(*stream)?,
                    error_code: integer(*error)?,
                }),
                &[][..],
            ),
            Frame::MaxData { maximum } => (
                wire::Frame::MaxData(wire::Limit {
                    value: integer(*maximum)?,
                }),
                &[][..],
            ),
            Frame::MaxStreamData { stream, maximum } => (
                wire::Frame::MaxStreamData(wire::StreamLimit {
                    stream: integer(*stream)?,
                    value: integer(*maximum)?,
                }),
                &[][..],
            ),
            Frame::MaxStreams {
                unidirectional,
                maximum,
            } => {
                let count = wire::StreamCount {
                    value: integer(*maximum)?,
                };
                (
                    if *unidirectional {
                        wire::Frame::MaxStreamsUni(count)
                    } else {
                        wire::Frame::MaxStreamsBidi(count)
                    },
                    &[][..],
                )
            }
            Frame::DataBlocked { maximum } => (
                wire::Frame::DataBlocked(wire::Limit {
                    value: integer(*maximum)?,
                }),
                &[][..],
            ),
            Frame::StreamDataBlocked { stream, maximum } => (
                wire::Frame::StreamDataBlocked(wire::StreamLimit {
                    stream: integer(*stream)?,
                    value: integer(*maximum)?,
                }),
                &[][..],
            ),
            Frame::StreamsBlocked {
                unidirectional,
                maximum,
            } => {
                let count = wire::StreamCount {
                    value: integer(*maximum)?,
                };
                (
                    if *unidirectional {
                        wire::Frame::StreamsBlockedUni(count)
                    } else {
                        wire::Frame::StreamsBlockedBidi(count)
                    },
                    &[][..],
                )
            }
            Frame::Close { .. } => return Err(Error::Protocol),
        };
        Self::emit_frame(wire, bytes, output)
    }

    fn stream_frame(
        frame: wire::Frame,
        bytes: &Piece<B>,
        start: usize,
    ) -> Result<Option<Frame<B>>, Error> {
        let stream = match frame {
            wire::Frame::Stream(f) | wire::Frame::StreamFin(f) => Some((
                f.id.value,
                0,
                f.data,
                matches!(frame, wire::Frame::StreamFin(_)),
            )),
            wire::Frame::StreamLength(f) | wire::Frame::StreamLengthFin(f) => Some((
                f.id.value,
                0,
                f.data.data,
                matches!(frame, wire::Frame::StreamLengthFin(_)),
            )),
            wire::Frame::StreamOffset(f) | wire::Frame::StreamOffsetFin(f) => Some((
                f.id.value,
                f.offset.value,
                f.data,
                matches!(frame, wire::Frame::StreamOffsetFin(_)),
            )),
            wire::Frame::StreamOffsetLength(f) | wire::Frame::StreamOffsetLengthFin(f) => Some((
                f.id.value,
                f.offset.value,
                f.data.data,
                matches!(frame, wire::Frame::StreamOffsetLengthFin(_)),
            )),
            _ => None,
        };
        if let Some((stream, offset, data, fin)) = stream {
            let skip = bytes
                .start()
                .checked_add(start)
                .and_then(|n| n.checked_add(data.start))
                .ok_or(Error::Encoding)?;
            let mut payload = Piece::new(bytes.buffer().clone());
            for _ in 0..skip {
                let _ = Source::<u8>::next(&mut payload);
            }
            payload.truncate(data.len());
            return Ok(Some(Frame::Stream {
                stream,
                offset,
                length: data.len(),
                bytes: payload,
                fin,
            }));
        }
        Ok(match frame {
            wire::Frame::ResetStream(f) => Some(Frame::ResetStream {
                stream: f.stream.value,
                error: f.error_code.value,
                final_size: f.final_size.value,
            }),
            wire::Frame::StopSending(f) => Some(Frame::StopSending {
                stream: f.stream.value,
                error: f.error_code.value,
            }),
            wire::Frame::MaxData(f) => Some(Frame::MaxData {
                maximum: f.value.value,
            }),
            wire::Frame::MaxStreamData(f) => Some(Frame::MaxStreamData {
                stream: f.stream.value,
                maximum: f.value.value,
            }),
            wire::Frame::MaxStreamsBidi(f) | wire::Frame::MaxStreamsUni(f) => {
                Some(Frame::MaxStreams {
                    unidirectional: matches!(frame, wire::Frame::MaxStreamsUni(_)),
                    maximum: f.value.value,
                })
            }
            wire::Frame::DataBlocked(f) => Some(Frame::DataBlocked {
                maximum: f.value.value,
            }),
            wire::Frame::StreamDataBlocked(f) => Some(Frame::StreamDataBlocked {
                stream: f.stream.value,
                maximum: f.value.value,
            }),
            wire::Frame::StreamsBlockedBidi(f) | wire::Frame::StreamsBlockedUni(f) => {
                Some(Frame::StreamsBlocked {
                    unidirectional: matches!(frame, wire::Frame::StreamsBlockedUni(_)),
                    maximum: f.value.value,
                })
            }
            _ => None,
        })
    }

    fn pull_stream(&mut self, bytes: &Piece<B>) -> Result<Option<Frame<B>>, Error> {
        let mut packet_at = 0;
        let mut searching = true;
        let mut result = Ok(None);
        while packet_at < bytes.len() && searching {
            match self.pull_packet(bytes, packet_at) {
                Ok((frame, next)) => {
                    searching = frame.is_none();
                    result = Ok(frame);
                    packet_at = next;
                }
                Err(error) => {
                    result = Err(error);
                    searching = false;
                }
            }
        }
        result
    }

    fn pull_packet(
        &mut self,
        bytes: &Piece<B>,
        packet_at: usize,
    ) -> Result<(Option<Frame<B>>, usize), Error> {
        let remaining = bytes.as_ref().get(packet_at..).ok_or(Error::Encoding)?;
        let (space, pn, end) = self.invariant(remaining)?;
        let first = *remaining.first().ok_or(Error::Encoding)?;
        let body = pn
            .checked_add(usize::from(first & 3))
            .and_then(|n| n.checked_add(1))
            .ok_or(Error::Encoding)?;
        let tag = packet_at
            .checked_add(end)
            .and_then(|n| n.checked_sub(16))
            .ok_or(Error::Encoding)?;
        let mut at = self
            .stream_cursor
            .max(packet_at.checked_add(body).ok_or(Error::Encoding)?);
        let mut searching = space == Space::Application;
        let mut result = Ok(None);
        while at < tag && searching {
            result = match bytes.as_ref().get(at..tag) {
                Some(data) => match parse(wire::Frame::parser(), data) {
                    Ok((frame, used)) if used != 0 => match at.checked_add(used) {
                        Some(next) => {
                            self.stream_cursor = next;
                            let result = Self::stream_frame(frame, bytes, at);
                            at = next;
                            result
                        }
                        None => Err(Error::Encoding),
                    },
                    _ => Err(Error::Encoding),
                },
                None => Err(Error::Encoding),
            };
            searching = matches!(result, Ok(None));
        }
        Ok((result?, packet_at.checked_add(end).ok_or(Error::Encoding)?))
    }
}

impl<B: AsRef<[u8]> + AsMut<[u8]> + Clone, A: Aead, H: Hash> SM<Frame<B>> for Connection<B, A, H> {
    fn step<I: Source<Frame<B>>>(&mut self, now: Time, inputs: &mut I) -> Option<Time> {
        self.clock(now);
        let mut did = false;
        if self.stream_send.is_none()
            && state::receiving(self.state)
            && let Some(frame) = inputs.next()
        {
            did = true;
            match frame {
                Frame::Close { application, error } => {
                    self.application_close = application;
                    self.close(error);
                }
                frame => self.stream_send = Some(frame),
            }
        }
        self.wake(did)
    }
}

impl<B: AsRef<[u8]> + AsMut<[u8]> + Clone, A: Aead, H: Hash> Source<StreamInput<B>>
    for Connection<B, A, H>
{
    fn next(&mut self) -> Option<StreamInput<B>> {
        let mut at = 0usize;
        while at < self.sent.len() {
            let sent = self.sent.get_mut(at)?;
            if let Some(acknowledged) = sent.feedback {
                if sent.reported {
                    let mut sent = self.sent.remove(at);
                    if let Some(frame) = sent.frame.take() {
                        return Some(if acknowledged {
                            StreamInput::Acknowledged(frame)
                        } else {
                            StreamInput::Lost(frame)
                        });
                    }
                } else {
                    at = at.saturating_add(1);
                }
            } else {
                at = at.saturating_add(1);
            }
        }
        if !state::receiving(self.state) {
            self.stream_receive = None;
            if !self.stream_closed {
                self.stream_closed = true;
                return Some(StreamInput::Closed);
            }
            return None;
        }
        if let Some(bytes) = self.stream_receive.take() {
            match self.pull_stream(&bytes) {
                Ok(Some(frame)) => {
                    self.stream_receive = Some(bytes);
                    return Some(StreamInput::Frame(frame));
                }
                Err(error) => self.fail(error),
                Ok(None) => {}
            }
        }
        None
    }
}

#[cfg(test)]
#[path = "quic-conn/tests.rs"]
mod tests;
