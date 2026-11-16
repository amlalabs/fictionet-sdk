//! TLS 1.3 handshake and record machines, connected by their caller.
//! Cryptography, entropy, credentials and byte storage come from the caller.

pub mod handshake;
mod state;
pub use state::State;

use crate::shape::{Takes, Timed, drive};
use fictionet_codec::layout::Layout;
use fictionet_codec::parse::{Fed, Parse};
use fictionet_core::{Piece, SM, Source, Time};
use fictionet_crypto::{Aead, Hash, tls13};
use fictionet_protocols::tls as wire;
use handshake::{Input as HandshakeInput, Output as HandshakeOutput, Space};
use state::{application_allowed, delivery_allowed};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Error {
    Capacity,
    UnexpectedMessage,
    BadRecordMac,
    RecordOverflow,
    HandshakeFailure,
    IllegalParameter,
    DecodeError,
    DecryptError,
    ProtocolVersion,
    InternalError,
    MissingExtension,
    KeyExhausted,
}

impl Error {
    pub(crate) fn alert(self) -> u8 {
        match self {
            Self::UnexpectedMessage => 10,
            Self::BadRecordMac => 20,
            Self::RecordOverflow => 22,
            Self::HandshakeFailure => 40,
            Self::IllegalParameter => 47,
            Self::DecodeError => 50,
            Self::DecryptError => 51,
            Self::ProtocolVersion => 70,
            Self::MissingExtension => 109,
            Self::Capacity | Self::InternalError | Self::KeyExhausted => 80,
        }
    }
}

pub enum Input<B> {
    Bytes(Piece<B>),
    Buffer(B),
}

pub enum Command<B> {
    Application(Piece<B>),
    KeyUpdate,
    Close,
    Buffer(B),
}

pub enum Network<B> {
    Bytes { bytes: B, length: usize },
}

pub enum Output<B> {
    Application {
        bytes: B,
        start: usize,
        length: usize,
    },
    Closed,
    Failed(Error),
}

/// Record protection only. A separate `Handshake` supplies its keys and messages.
pub struct Tls<B, A: Aead, H: Hash> {
    record: Option<B>,
    transmit: Option<B>,
    incoming: Option<Input<B>>,
    command: Option<Command<B>>,
    crypto: Option<(B, usize)>,
    application_length: Option<usize>,
    failure: Option<Error>,
    alert_pending: bool,
    terminal_reported: bool,
    record_used: usize,
    record_length: usize,
    read_key: Option<A>,
    write_key: Option<A>,
    read_iv: [u8; 12],
    write_iv: [u8; 12],
    read_sequence: u64,
    write_sequence: u64,
    pending_read: Option<H::Out>,
    read_space: Space,
    read_credit: usize,
    read_boundary: bool,
    write_grant: bool,
    handshake_command: Option<HandshakeInput<B>>,
    connected: bool,
    closed: bool,
    closing: bool,
    ready_length: Option<usize>,
    handshake_writing: bool,
}

fn read<L: Layout>(bytes: &[u8]) -> Result<L::Value, Error> {
    let mut parser = L::parser();
    let mut piece = Piece::new(bytes);
    parser.step(Time(0), &mut piece);
    let mut value = match parser.next() {
        Some(Ok(Fed::Last(value))) => Some(value),
        Some(Err(_)) | Some(Ok(Fed::More(_))) => return Err(Error::DecodeError),
        None => None,
    };
    parser.end().or(Err(Error::DecodeError))?;
    if value.is_none() {
        value = match parser.next() {
            Some(Ok(Fed::Last(value))) => Some(value),
            _ => None,
        };
    }
    if !piece.is_empty() {
        return Err(Error::DecodeError);
    }
    value.ok_or(Error::DecodeError)
}

fn put(bytes: &mut [u8], at: &mut usize, value: &[u8]) -> Result<(), Error> {
    let end = at.checked_add(value.len()).ok_or(Error::Capacity)?;
    bytes
        .get_mut(*at..end)
        .ok_or(Error::Capacity)?
        .copy_from_slice(value);
    *at = end;
    Ok(())
}

fn length24(length: usize) -> Result<[u8; 3], Error> {
    let value = u32::try_from(length).or(Err(Error::Capacity))?;
    if value > 0xff_ffff {
        return Err(Error::Capacity);
    }
    let [_, a, b, c] = value.to_be_bytes();
    Ok([a, b, c])
}

fn equal(left: &[u8], right: &[u8]) -> bool {
    let mut difference = 0u8;
    for (a, b) in left.iter().zip(right) {
        difference |= a ^ b;
    }
    left.len() == right.len() && difference == 0
}

impl<B: AsRef<[u8]> + AsMut<[u8]>, A: Aead, H: Hash> Tls<B, A, H> {
    pub fn new(record: B) -> Result<Self, Error> {
        if A::KEY != 16 || H::LEN != 32 || record.as_ref().len() < 5 {
            return Err(Error::Capacity);
        }
        Ok(Self {
            record: Some(record),
            transmit: None,
            incoming: None,
            command: None,
            crypto: None,
            application_length: None,
            failure: None,
            alert_pending: false,
            terminal_reported: false,
            record_used: 0,
            record_length: 5,
            read_key: None,
            write_key: None,
            read_iv: [0; 12],
            write_iv: [0; 12],
            read_sequence: 0,
            write_sequence: 0,
            pending_read: None,
            read_space: Space::Initial,
            read_credit: 0,
            read_boundary: true,
            write_grant: true,
            handshake_command: None,
            connected: false,
            closed: false,
            closing: false,
            ready_length: None,
            handshake_writing: true,
        })
    }

    fn install_read(&mut self, secret: H::Out) -> Result<(), Error> {
        let (key, iv) = tls13::traffic_keys::<H, 16>(&secret).or(Err(Error::InternalError))?;
        self.read_key = Some(A::new(&key).or(Err(Error::InternalError))?);
        self.read_iv = iv;
        self.read_sequence = 0;
        Ok(())
    }

    fn install_write(&mut self, secret: H::Out) -> Result<(), Error> {
        let (key, iv) = tls13::traffic_keys::<H, 16>(&secret).or(Err(Error::InternalError))?;
        self.write_key = Some(A::new(&key).or(Err(Error::InternalError))?);
        self.write_iv = iv;
        self.write_sequence = 0;
        Ok(())
    }

    fn fail(&mut self, error: Error) {
        self.failure = Some(error);
        self.alert_pending = true;
        self.application_length = None;
        self.command = None;
        self.incoming = None;
    }

    fn open_record(&mut self, bytes: &mut [u8]) -> Result<(u8, usize), Error> {
        let header: [u8; 5] = bytes
            .get(..5)
            .ok_or(Error::DecodeError)?
            .try_into()
            .or(Err(Error::DecodeError))?;
        let record = read::<wire::RecordHeader>(&header)?;
        let length = usize::from(record.length);
        if record.content_type == 20 {
            if !self.read_boundary || length != 1 || bytes.get(5) != Some(&1) {
                return Err(Error::UnexpectedMessage);
            }
            return Ok((20, 1));
        }
        match self.read_key.as_ref() {
            None => {
                if length > 16384 {
                    return Err(Error::RecordOverflow);
                }
                if record.content_type != 22 && record.content_type != 21 {
                    return Err(Error::UnexpectedMessage);
                }
                Ok((record.content_type, length))
            }
            Some(key) => {
                if record.content_type != 23 || record.legacy_version != 0x0303 {
                    return Err(Error::UnexpectedMessage);
                }
                if length > 16640 {
                    return Err(Error::RecordOverflow);
                }
                if self.read_sequence >= 1 << 24 {
                    return Err(Error::KeyExhausted);
                }
                let tag_at = bytes.len().checked_sub(16).ok_or(Error::DecodeError)?;
                let tag: [u8; 16] = bytes
                    .get(tag_at..)
                    .ok_or(Error::DecodeError)?
                    .try_into()
                    .or(Err(Error::DecodeError))?;
                let data = bytes.get_mut(5..tag_at).ok_or(Error::DecodeError)?;
                key.open(
                    &tls13::nonce(&self.read_iv, self.read_sequence),
                    &header,
                    data,
                    &tag,
                )
                .or(Err(Error::BadRecordMac))?;
                self.read_sequence = self
                    .read_sequence
                    .checked_add(1)
                    .ok_or(Error::KeyExhausted)?;
                let mut end = data.len();
                let mut kind = 0;
                let mut searching = true;
                while searching {
                    searching = false;
                    if let Some(previous) = end.checked_sub(1) {
                        end = previous;
                        match data.get(end) {
                            Some(0) => searching = true,
                            Some(byte) => kind = *byte,
                            None => {}
                        }
                    }
                }
                if !matches!(kind, 21..=23) || kind != 23 && end == 0 {
                    return Err(Error::UnexpectedMessage);
                }
                if end > 16384 {
                    return Err(Error::RecordOverflow);
                }
                Ok((kind, end))
            }
        }
    }

    fn receive_record(&mut self, mut buffer: B) -> Result<(), Error> {
        let bytes = buffer
            .as_mut()
            .get_mut(..self.record_length)
            .ok_or(Error::Capacity)?;
        let (kind, length) = self.open_record(bytes)?;
        let end = length.checked_add(5).ok_or(Error::Capacity)?;
        let fragment = bytes.get(5..end).ok_or(Error::DecodeError)?;
        if kind != 22 && kind != 20 && !self.read_boundary {
            return Err(Error::UnexpectedMessage);
        }
        match kind {
            20 => {
                self.handshake_command = Some(HandshakeInput::ChangeCipherSpec);
                self.record = Some(buffer);
            }
            21 => {
                let alert = read::<wire::Alert>(fragment)?;
                self.record = Some(buffer);
                if alert.description == 0 {
                    self.closed = true;
                    self.closing = true;
                } else {
                    self.fail(Error::HandshakeFailure);
                }
            }
            22 => {
                self.crypto = Some((buffer, length));
                self.handshake_writing = true;
            }
            23 => {
                let phase = if self.connected {
                    State::Connected
                } else {
                    State::Start
                };
                if !application_allowed(phase) {
                    return Err(Error::UnexpectedMessage);
                }
                self.application_length = Some(length);
                self.record = Some(buffer);
            }
            _ => return Err(Error::UnexpectedMessage),
        }
        self.record_used = 0;
        self.record_length = 5;
        Ok(())
    }

    fn receive(&mut self) -> Result<bool, Error> {
        let mut piece = match self.incoming.take() {
            Some(Input::Bytes(piece)) => piece,
            other => {
                self.incoming = other;
                return Ok(false);
            }
        };
        let Some(mut buffer) = self.record.take() else {
            self.incoming = Some(Input::Bytes(piece));
            return Ok(false);
        };
        let mut did = false;
        let mut running = true;
        let mut result = Ok(());
        while running {
            running = false;
            if self.record_used < self.record_length
                && result.is_ok()
                && let Some(byte) = piece.next()
            {
                did = true;
                result = put(buffer.as_mut(), &mut self.record_used, &[byte]);
                if result.is_ok() && self.record_used == 5 {
                    result = match buffer
                        .as_ref()
                        .get(..5)
                        .ok_or(Error::Capacity)
                        .and_then(read::<wire::RecordHeader>)
                    {
                        Ok(header) => {
                            self.record_length = usize::from(header.length).saturating_add(5);
                            if self.record_length > buffer.as_ref().len() {
                                Err(Error::Capacity)
                            } else if header.length > 16640 {
                                Err(Error::RecordOverflow)
                            } else {
                                Ok(())
                            }
                        }
                        Err(error) => Err(error),
                    };
                }
                running = result.is_ok() && self.record_used < self.record_length;
            }
        }
        if !piece.is_empty() {
            self.incoming = Some(Input::Bytes(piece));
        }
        result?;
        if self.record_used == self.record_length {
            self.receive_record(buffer)?;
        } else {
            self.record = Some(buffer);
        }
        Ok(did)
    }

    fn seal(&mut self, buffer: &mut B, kind: u8, content_end: usize) -> Result<usize, Error> {
        let content_length = content_end.checked_sub(5).ok_or(Error::Capacity)?;
        if content_length > 16384 {
            return Err(Error::RecordOverflow);
        }
        let mut end = content_end;
        let protected = self.write_key.is_some();
        if protected {
            put(buffer.as_mut(), &mut end, &[kind])?;
        }
        let data_end = end;
        let length = end
            .checked_sub(5)
            .ok_or(Error::Capacity)?
            .checked_add(if protected { 16 } else { 0 })
            .ok_or(Error::Capacity)?;
        let [a, b] = u16::try_from(length)
            .or(Err(Error::Capacity))?
            .to_be_bytes();
        let header = [if protected { 23 } else { kind }, 3, 3, a, b];
        put(buffer.as_mut(), &mut 0, &header)?;
        if let Some(key) = self.write_key.as_ref() {
            if self.write_sequence >= 1 << 24 {
                return Err(Error::KeyExhausted);
            }
            let data = buffer
                .as_mut()
                .get_mut(5..data_end)
                .ok_or(Error::Capacity)?;
            let mut tag = [0; 16];
            key.seal(
                &tls13::nonce(&self.write_iv, self.write_sequence),
                &header,
                data,
                &mut tag,
            )
            .or(Err(Error::InternalError))?;
            put(buffer.as_mut(), &mut end, &tag)?;
            self.write_sequence = self
                .write_sequence
                .checked_add(1)
                .ok_or(Error::KeyExhausted)?;
        }
        Ok(end)
    }

    fn work(&mut self) -> Result<bool, Error> {
        let mut did = false;
        if matches!(self.incoming, Some(Input::Buffer(_)))
            && self.transmit.is_none()
            && let Some(Input::Buffer(buffer)) = self.incoming.take()
        {
            self.transmit = Some(buffer);
            did = true;
        }
        if matches!(self.command, Some(Command::Buffer(_)))
            && self.record.is_none()
            && let Some(Command::Buffer(buffer)) = self.command.take()
        {
            self.record = Some(buffer);
            did = true;
        }
        if self.closed || self.failure.is_some() {
            self.incoming = None;
            return Ok(did);
        }
        if self.handshake_command.is_none() {
            match self.command {
                Some(Command::Close) if self.application_length.is_none() => {
                    self.command = None;
                    self.closed = true;
                    self.closing = true;
                    self.handshake_command = Some(HandshakeInput::Close);
                    return Ok(true);
                }
                Some(Command::Application(_) | Command::KeyUpdate) if !self.connected => {
                    return Err(Error::UnexpectedMessage);
                }
                Some(Command::KeyUpdate) => {
                    self.command = None;
                    self.handshake_writing = true;
                    self.handshake_command = Some(HandshakeInput::KeyUpdate);
                    return Ok(true);
                }
                _ => {}
            }
        }
        if self.read_credit > 0
            && self.application_length.is_none()
            && self.crypto.is_none()
            && self.handshake_command.is_none()
            && !matches!(self.command, Some(Command::Application(_)))
        {
            did |= self.receive()?;
        }
        Ok(did)
    }

    fn progress(&mut self) -> bool {
        match self.work() {
            Ok(more) => more,
            Err(error) => {
                self.fail(error);
                true
            }
        }
    }

    fn handshake(&mut self, output: HandshakeOutput<B, H>) -> Result<(), Error> {
        match output {
            HandshakeOutput::Secrets { space, read, write } => {
                if let Some(secret) = read {
                    if space == Space::Application && !self.connected {
                        self.pending_read = Some(secret);
                    } else {
                        self.install_read(secret)?;
                        self.read_space = space;
                    }
                }
                if let Some(secret) = write {
                    self.install_write(secret)?;
                }
            }
            HandshakeOutput::Write {
                space: _,
                bytes: mut buffer,
                length,
            } => {
                let mut position = length;
                while let Some(previous) = position.checked_sub(1) {
                    let byte = *buffer.as_ref().get(previous).ok_or(Error::Capacity)?;
                    let at = previous.checked_add(5).ok_or(Error::Capacity)?;
                    *buffer.as_mut().get_mut(at).ok_or(Error::Capacity)? = byte;
                    position = previous;
                }
                let end = length.checked_add(5).ok_or(Error::Capacity)?;
                self.ready_length = Some(self.seal(&mut buffer, 22, end)?);
                self.transmit = Some(buffer);
                self.write_grant = true;
            }
            HandshakeOutput::Buffer(buffer) => self.record = Some(buffer),
            HandshakeOutput::Read {
                space: _,
                more,
                boundary,
            } => {
                self.read_credit = more;
                self.read_boundary = boundary;
                if self.connected {
                    self.handshake_writing = false;
                }
            }
            HandshakeOutput::Complete => {
                self.connected = true;
                if let Some(secret) = self.pending_read.take() {
                    self.install_read(secret)?;
                }
                self.read_space = Space::Application;
            }
            HandshakeOutput::Alert(error) => self.fail(error),
            HandshakeOutput::Parameters { .. } => return Err(Error::UnexpectedMessage),
        }
        Ok(())
    }

    fn network(&mut self) -> Result<Option<Network<B>>, Error> {
        if let Some(length) = self.ready_length.take() {
            return Ok(Some(Network::Bytes {
                bytes: self.transmit.take().ok_or(Error::Capacity)?,
                length,
            }));
        }
        if self.transmit.is_none() {
            return Ok(None);
        }
        let alert = if self.alert_pending {
            self.alert_pending = false;
            Some(self.failure.ok_or(Error::InternalError)?.alert())
        } else if self.closing {
            self.closing = false;
            Some(0)
        } else {
            None
        };
        if let Some(description) = alert {
            let mut buffer = self.transmit.take().ok_or(Error::Capacity)?;
            let mut at = 5;
            put(
                buffer.as_mut(),
                &mut at,
                &[if description == 0 { 1 } else { 2 }, description],
            )?;
            let length = self.seal(&mut buffer, 21, at)?;
            return Ok(Some(Network::Bytes {
                bytes: buffer,
                length,
            }));
        }
        if self.connected
            && self.handshake_command.is_none()
            && let Some(Command::Application(_)) = self.command
        {
            let Some(Command::Application(bytes)) = self.command.take() else {
                return Err(Error::InternalError);
            };
            let mut buffer = self.transmit.take().ok_or(Error::Capacity)?;
            let mut at = 5;
            put(buffer.as_mut(), &mut at, bytes.as_ref())?;
            let length = self.seal(&mut buffer, 23, at)?;
            return Ok(Some(Network::Bytes {
                bytes: buffer,
                length,
            }));
        }
        Ok(None)
    }
}

impl<B: AsRef<[u8]> + AsMut<[u8]>, A: Aead, H: Hash> Timed for Tls<B, A, H> {
    fn tick(&mut self, _now: Time) -> bool {
        self.progress()
    }
    fn wake(&self) -> Option<Time> {
        None
    }
}
impl<B: AsRef<[u8]> + AsMut<[u8]>, A: Aead, H: Hash> Takes<Input<B>> for Tls<B, A, H> {
    fn room(&self) -> bool {
        self.incoming.is_none()
            && ((!self.closed && self.failure.is_none())
                || self.transmit.is_none() && (self.closing || self.alert_pending))
    }
    fn take(&mut self, _now: Time, input: Input<B>) {
        self.incoming = Some(input);
        self.progress();
    }
}
impl<B: AsRef<[u8]> + AsMut<[u8]>, A: Aead, H: Hash> Takes<Command<B>> for Tls<B, A, H> {
    fn room(&self) -> bool {
        self.command.is_none() && !self.closed && self.failure.is_none()
    }
    fn take(&mut self, _now: Time, command: Command<B>) {
        self.command = Some(command);
        self.progress();
    }
}
impl<B: AsRef<[u8]> + AsMut<[u8]>, A: Aead, H: Hash> Takes<HandshakeOutput<B, H>> for Tls<B, A, H> {
    fn room(&self) -> bool {
        self.ready_length.is_none() && self.failure.is_none()
    }
    fn take(&mut self, _now: Time, output: HandshakeOutput<B, H>) {
        if let Err(error) = self.handshake(output) {
            self.fail(error);
        }
        self.progress();
    }
}
impl<B: AsRef<[u8]> + AsMut<[u8]>, A: Aead, H: Hash> SM<Input<B>> for Tls<B, A, H> {
    fn step<I: Source<Input<B>>>(&mut self, now: Time, inputs: &mut I) -> Option<Time> {
        drive(self, now, inputs)
    }
}
impl<B: AsRef<[u8]> + AsMut<[u8]>, A: Aead, H: Hash> SM<Command<B>> for Tls<B, A, H> {
    fn step<I: Source<Command<B>>>(&mut self, now: Time, inputs: &mut I) -> Option<Time> {
        drive(self, now, inputs)
    }
}
impl<B: AsRef<[u8]> + AsMut<[u8]>, A: Aead, H: Hash> SM<HandshakeOutput<B, H>> for Tls<B, A, H> {
    fn step<I: Source<HandshakeOutput<B, H>>>(
        &mut self,
        now: Time,
        inputs: &mut I,
    ) -> Option<Time> {
        drive(self, now, inputs)
    }
}
impl<B: AsRef<[u8]> + AsMut<[u8]>, A: Aead, H: Hash> Source<HandshakeInput<B>> for Tls<B, A, H> {
    fn next(&mut self) -> Option<HandshakeInput<B>> {
        if let Some(command) = self.handshake_command.take() {
            return Some(command);
        }
        if self.closed || self.failure.is_some() {
            return None;
        }
        if let Some((bytes, length)) = self.crypto.take() {
            self.read_credit = 0;
            return Some(HandshakeInput::Crypto {
                space: self.read_space,
                offset: 0,
                bytes,
                start: 5,
                length,
                boundary: true,
            });
        }
        if self.write_grant {
            self.write_grant = false;
            return Some(HandshakeInput::Writable {
                space: Space::Initial,
                more: usize::MAX,
            });
        }
        if self.handshake_writing
            && self.read_credit == 0
            && self.ready_length.is_none()
            && !matches!(self.command, Some(Command::Application(_)))
            && let Some(buffer) = self.transmit.take()
        {
            return Some(HandshakeInput::Buffer(buffer));
        }
        None
    }
}
impl<B: AsRef<[u8]> + AsMut<[u8]>, A: Aead, H: Hash> Source<Network<B>> for Tls<B, A, H> {
    fn next(&mut self) -> Option<Network<B>> {
        match self.network() {
            Ok(output) => output,
            Err(error) => {
                self.fail(error);
                None
            }
        }
    }
}
impl<B, A: Aead, H: Hash> Source<Output<B>> for Tls<B, A, H> {
    fn next(&mut self) -> Option<Output<B>> {
        let phase = if self.connected {
            State::Connected
        } else {
            State::Start
        };
        if delivery_allowed(phase, self.application_length.is_some())
            && self.failure.is_none()
            && !self.closed
        {
            return Some(Output::Application {
                bytes: self.record.take()?,
                start: 5,
                length: self.application_length.take()?,
            });
        }
        if self.terminal_reported {
            return None;
        }
        let output = if let Some(error) = self.failure {
            Output::Failed(error)
        } else if self.closed && !self.closing {
            Output::Closed
        } else {
            return None;
        };
        self.terminal_reported = true;
        Some(output)
    }
}
