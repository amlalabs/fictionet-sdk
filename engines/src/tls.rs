//! TLS 1.3 handshake and record machines, connected by their caller.
//! Cryptography, entropy, credentials and byte storage come from the caller.

pub mod handshake;
mod state;
pub use state::State;

use crate::shape::{Takes, Timed, drive};
use fictionet_core::{Piece, SM, Source, Time};
use fictionet_crypto::{Aead, Hash, tls13};
use handshake::{Input as HandshakeInput, Output as HandshakeOutput, Space};
use state::{application_allowed, delivery_allowed};

mod front;
#[cfg(test)]
use front::put;

enum Record {
    ChangeCipherSpec,
    Alert { close: bool },
    Handshake { length: usize },
    Application { length: usize },
}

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

    fn received_record(&mut self, buffer: B, record: Record) -> Result<(), Error> {
        if !matches!(record, Record::Handshake { .. } | Record::ChangeCipherSpec)
            && !self.read_boundary
        {
            return Err(Error::UnexpectedMessage);
        }
        match record {
            Record::ChangeCipherSpec => {
                self.handshake_command = Some(HandshakeInput::ChangeCipherSpec);
                self.record = Some(buffer);
            }
            Record::Alert { close } => {
                self.record = Some(buffer);
                if close {
                    self.closed = true;
                    self.closing = true;
                } else {
                    self.fail(Error::HandshakeFailure);
                }
            }
            Record::Handshake { length } => {
                self.crypto = Some((buffer, length));
                self.handshake_writing = true;
            }
            Record::Application { length } => {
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
        }
        self.record_used = 0;
        self.record_length = 5;
        Ok(())
    }

    fn work(&mut self, now: Time) -> Result<bool, Error> {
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
            did |= self.receive(now)?;
        }
        Ok(did)
    }

    fn progress(&mut self, now: Time) -> bool {
        match self.work(now) {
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
                bytes: buffer,
                length,
            } => {
                self.write_handshake(buffer, length)?;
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
}

impl<B: AsRef<[u8]> + AsMut<[u8]>, A: Aead, H: Hash> Timed for Tls<B, A, H> {
    fn tick(&mut self, now: Time) -> bool {
        self.progress(now)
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
    fn take(&mut self, now: Time, input: Input<B>) {
        self.incoming = Some(input);
        self.progress(now);
    }
}
impl<B: AsRef<[u8]> + AsMut<[u8]>, A: Aead, H: Hash> Takes<Command<B>> for Tls<B, A, H> {
    fn room(&self) -> bool {
        self.command.is_none()
            && self.handshake_command.is_none()
            && !self.closed
            && self.failure.is_none()
    }
    fn take(&mut self, now: Time, command: Command<B>) {
        if matches!(command, Command::Close) {
            self.closed = true;
            self.closing = true;
            self.handshake_command = Some(HandshakeInput::Close);
        } else {
            self.command = Some(command);
        }
        self.progress(now);
    }
}
impl<B: AsRef<[u8]> + AsMut<[u8]>, A: Aead, H: Hash> Takes<HandshakeOutput<B, H>> for Tls<B, A, H> {
    fn room(&self) -> bool {
        self.ready_length.is_none() && self.failure.is_none()
    }
    fn take(&mut self, now: Time, output: HandshakeOutput<B, H>) {
        if let Err(error) = self.handshake(output) {
            self.fail(error);
        }
        self.progress(now);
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
        if delivery_allowed(phase, self.application_length.is_some()) && self.failure.is_none() {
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

#[cfg(test)]
mod tests {
    use super::*;
    use fictionet_core::FromIter;
    use fictionet_crypto::{Aes128Gcm, Sha256};

    #[test]
    fn close_is_applied_before_delivery_and_reported_after_network_output() -> Result<(), Error> {
        let mut tls = Tls::<_, Aes128Gcm, Sha256>::new([0u8; 128])?;
        tls.connected = true;
        tls.application_length = Some(7);
        assert!(Takes::<Command<_>>::room(&tls));
        tls.step(Time(1), &mut FromIter([Command::Close].into_iter()));
        assert!(tls.closed && tls.closing && tls.command.is_none());
        assert!(!Takes::<Command<_>>::room(&tls));
        assert!(matches!(
            Source::<Output<_>>::next(&mut tls),
            Some(Output::Application { .. })
        ));
        assert!(Source::<Output<_>>::next(&mut tls).is_none());
        assert!(Source::<Network<_>>::next(&mut tls).is_none());
        tls.step(
            Time(1),
            &mut FromIter([Input::Buffer([0u8; 128])].into_iter()),
        );
        assert!(matches!(
            Source::<Network<_>>::next(&mut tls),
            Some(Network::Bytes { .. })
        ));
        assert!(matches!(
            Source::<Output<_>>::next(&mut tls),
            Some(Output::Closed)
        ));
        assert!(Source::<Output<_>>::next(&mut tls).is_none());
        assert!(Source::<Network<_>>::next(&mut tls).is_none());
        Ok(())
    }
}
