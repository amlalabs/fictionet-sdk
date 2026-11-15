//! A bounded, allocation-free TLS 1.3 server. The world supplies writable
//! buffers and returns them after consuming outputs. No child machine is owned.
//!
//! The cryptographic parameters implement TLS_AES_128_GCM_SHA256, X25519,
//! and ecdsa_secp256r1_sha256 respectively. Their implementations, randomness,
//! and every byte buffer are supplied by the world. Only the direct,
//! certificate-authenticated handshake is negotiated; PSK and early data are
//! declined. Client authentication and session tickets are not negotiated.

mod state;
pub use state::State;

use core::marker::PhantomData;
use fictionet_codec::layout::Layout;
use fictionet_codec::parse::{Fed, Parse};
use fictionet_core::{Piece, SM, Source, Time};
use fictionet_crypto::{Aead, Hash, KeyExchange, Random, Sign, tls13};
use fictionet_protocols::tls as wire;
use state::{
    Event, application_allowed, delivery_allowed, flight_pending, receiving_allowed, transition,
};

/// A local capacity error or a TLS alert description.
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
    fn alert(self) -> u8 {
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

/// Network input and returned network transmit storage.
pub enum Input<B> {
    Bytes(Piece<B>),
    Buffer(B),
}

/// Ordered application commands and returned application receive storage.
pub enum Command<B> {
    Application(Piece<B>),
    KeyUpdate,
    Close,
    Buffer(B),
}

/// A network record, made only when the network pulls.
pub enum Network<B> {
    Bytes { bytes: B, length: usize },
}

/// Application data and the terminal session event.
pub enum Output<B> {
    Application {
        bytes: B,
        start: usize,
        length: usize,
    },
    Closed,
    Failed(Error),
}

/// The world chooses buffer capacities. Incoming records and reassembled
/// handshakes are bounded independently, and backpressure retains one piece.
pub struct Tls<B, A: Aead, H: Hash, K: KeyExchange, S: Sign, R: Random> {
    state: State,
    random: R,
    private: S::Private,
    certificate: B,
    record: Option<B>,
    handshake: Option<B>,
    transmit: Option<B>,
    incoming: Option<Input<B>>,
    command: Option<Command<B>>,
    application_length: Option<usize>,
    failure: Option<Error>,
    alert_pending: bool,
    terminal_reported: bool,
    record_used: usize,
    record_length: usize,
    handshake_used: usize,
    handshake_length: usize,
    session_id: [u8; 32],
    session_length: usize,
    server_random: [u8; 32],
    server_share: [u8; 32],
    transcript: H,
    secret: Option<tls13::Handshake<H>>,
    client_handshake: H::Out,
    server_handshake: H::Out,
    client_application: H::Out,
    server_application: H::Out,
    read_key: Option<A>,
    write_key: Option<A>,
    read_iv: [u8; 12],
    write_iv: [u8; 12],
    read_sequence: u64,
    write_sequence: u64,
    update_response: bool,
    closing: bool,
    marker: PhantomData<K>,
}

fn read<'wire, L: Layout<'wire>>(bytes: &[u8]) -> Result<L::Value, Error> {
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

impl<B: AsRef<[u8]> + AsMut<[u8]>, A: Aead, H: Hash, K: KeyExchange, S: Sign, R: Random>
    Tls<B, A, H, K, S, R>
{
    /// `record` must hold the five-byte header plus the largest accepted
    /// ciphertext; `handshake` bounds reassembly. Supply transmit storage with
    /// `Input::Buffer`. Return receive storage with `Command::Buffer`.
    pub fn server(
        random: R,
        private: S::Private,
        certificate: B,
        record: B,
        handshake: B,
    ) -> Result<Self, Error> {
        if A::KEY != 16 || H::LEN != 32 || H::ZERO.as_ref().len() != 32 {
            return Err(Error::IllegalParameter);
        }
        if certificate.as_ref().is_empty()
            || certificate.as_ref().len() > 16300
            || record.as_ref().len() < 5
            || handshake.as_ref().len() < 4
        {
            return Err(Error::Capacity);
        }
        Ok(Self {
            state: State::Start,
            random,
            private,
            certificate,
            record: Some(record),
            handshake: Some(handshake),
            transmit: None,
            incoming: None,
            command: None,
            application_length: None,
            failure: None,
            alert_pending: false,
            terminal_reported: false,
            record_used: 0,
            record_length: 5,
            handshake_used: 0,
            handshake_length: 4,
            session_id: [0; 32],
            session_length: 0,
            server_random: [0; 32],
            server_share: [0; 32],
            transcript: H::new(),
            secret: None,
            client_handshake: H::ZERO,
            server_handshake: H::ZERO,
            client_application: H::ZERO,
            server_application: H::ZERO,
            read_key: None,
            write_key: None,
            read_iv: [0; 12],
            write_iv: [0; 12],
            read_sequence: 0,
            write_sequence: 0,
            update_response: false,
            closing: false,
            marker: PhantomData,
        })
    }

    pub fn state(&self) -> State {
        self.state
    }

    fn advance(&mut self, event: Event, verified: bool, boundary: bool) -> Result<(), Error> {
        let next = transition(self.state, event, verified, boundary);
        if next == State::Failed {
            Err(Error::UnexpectedMessage)
        } else {
            self.state = next;
            Ok(())
        }
    }

    fn client_hello(&mut self, message: &[u8], boundary: bool) -> Result<(), Error> {
        if self.state != State::Start || !boundary {
            return Err(Error::UnexpectedMessage);
        }
        let body = message.get(4..).ok_or(Error::DecodeError)?;
        let hello = read::<wire::ClientHello13>(body)?;
        let mut cipher = false;
        for suite in hello.cipher_suites.items(body) {
            cipher |= suite == 0x1301;
        }
        if !cipher {
            return Err(Error::HandshakeFailure);
        }
        let mut version = false;
        let mut group = false;
        let mut signature = false;
        let mut psk = false;
        let mut psk_modes = false;
        let mut offer = &[][..];
        let mut result = Ok(());
        for extension in hello.extensions.entries.items(body) {
            if result.is_ok() {
                match extension.data.of(body) {
                    None => result = Err(Error::DecodeError),
                    Some(data) => match extension.kind {
                        43 => match read::<wire::SupportedVersions>(data) {
                            Ok(versions) => {
                                version = false;
                                for offered in versions.versions.items(data) {
                                    version |= offered == 0x0304;
                                }
                            }
                            Err(error) => result = Err(error),
                        },
                        10 | 13 => match read::<wire::Algorithms>(data) {
                            Ok(algorithms) => {
                                if extension.kind == 10 {
                                    group = false;
                                    for offered in algorithms.algorithms.items(data) {
                                        group |= offered == 29;
                                    }
                                } else {
                                    signature = false;
                                    for offered in algorithms.algorithms.items(data) {
                                        signature |= offered == 0x0403;
                                    }
                                }
                            }
                            Err(error) => result = Err(error),
                        },
                        51 => match read::<wire::KeyShares>(data) {
                            Ok(shares) => {
                                for share in shares.shares.items(data) {
                                    if share.group == 29 {
                                        if !offer.is_empty() {
                                            result = Err(Error::IllegalParameter);
                                        }
                                        match share.key_exchange.of(data) {
                                            Some(bytes) => offer = bytes,
                                            None => result = Err(Error::DecodeError),
                                        }
                                    }
                                }
                            }
                            Err(error) => result = Err(error),
                        },
                        41 => {
                            psk = true;
                            result = if extension.data.end != hello.extensions.entries.span.end {
                                Err(Error::IllegalParameter)
                            } else {
                                match read::<wire::OfferedPsks>(data) {
                                    Ok(_) => Ok(()),
                                    Err(error) => Err(error),
                                }
                            };
                        }
                        45 => {
                            result = match read::<wire::PskModes>(data) {
                                Ok(_) => Ok(()),
                                Err(error) => Err(error),
                            };
                            psk_modes = result.is_ok();
                        }
                        // Early data requires PSK selection, which this path declines.
                        42 => result = Err(Error::HandshakeFailure),
                        _ => {}
                    },
                }
            }
        }
        result?;
        if psk && !psk_modes {
            return Err(Error::MissingExtension);
        }
        if !version {
            return Err(Error::ProtocolVersion);
        }
        if !group || !signature || offer.is_empty() {
            return Err(Error::MissingExtension);
        }
        let (answer, shared) =
            K::answer(&mut self.random, offer).or(Err(Error::IllegalParameter))?;
        let answer: &[u8; 32] = answer
            .as_ref()
            .try_into()
            .or(Err(Error::IllegalParameter))?;
        self.server_share = *answer;
        self.random.fill(&mut self.server_random);
        let session = hello.legacy_session_id.of(body).ok_or(Error::DecodeError)?;
        self.session_id
            .get_mut(..session.len())
            .ok_or(Error::Capacity)?
            .copy_from_slice(session);
        self.session_length = session.len();
        self.transcript.update(message);
        self.secret = Some(
            tls13::Early::<H>::new(None)
                .handshake(shared.as_ref())
                .or(Err(Error::InternalError))?,
        );
        self.advance(Event::ClientHello, true, boundary)
    }

    fn install_handshake_keys(&mut self) -> Result<(), Error> {
        let secret = self.secret.as_ref().ok_or(Error::InternalError)?;
        let digest = self.transcript.clone().finish();
        self.client_handshake = secret
            .client_traffic(&digest)
            .or(Err(Error::InternalError))?;
        self.server_handshake = secret
            .server_traffic(&digest)
            .or(Err(Error::InternalError))?;
        self.install_read(self.client_handshake)?;
        self.install_write(self.server_handshake)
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

    fn application_keys(&mut self) -> Result<(), Error> {
        let master = self
            .secret
            .as_ref()
            .ok_or(Error::InternalError)?
            .clone()
            .master()
            .or(Err(Error::InternalError))?;
        let digest = self.transcript.clone().finish();
        self.client_application = master
            .client_traffic(&digest)
            .or(Err(Error::InternalError))?;
        self.server_application = master
            .server_traffic(&digest)
            .or(Err(Error::InternalError))?;
        self.secret = None;
        self.install_write(self.server_application)
    }

    fn handshake_message(&mut self, message: &[u8], boundary: bool) -> Result<(), Error> {
        let kind = *message.first().ok_or(Error::DecodeError)?;
        match kind {
            1 => self.client_hello(message, boundary),
            20 => {
                if self.state != State::WaitFinished || !boundary {
                    return Err(Error::UnexpectedMessage);
                }
                let expected = tls13::verify_data::<H>(
                    &self.client_handshake,
                    &self.transcript.clone().finish(),
                )
                .or(Err(Error::InternalError))?;
                let received = message.get(4..).ok_or(Error::DecodeError)?;
                if !equal(received, expected.as_ref()) {
                    return Err(Error::DecryptError);
                }
                self.advance(Event::Finished, true, boundary)?;
                self.install_read(self.client_application)?;
                self.transcript.update(message);
                Ok(())
            }
            24 => {
                if !boundary || self.state != State::Connected {
                    return Err(Error::UnexpectedMessage);
                }
                let update = read::<wire::KeyUpdate>(message.get(4..).ok_or(Error::DecodeError)?)?;
                self.advance(Event::KeyUpdate, true, boundary)?;
                self.client_application = tls13::next_traffic_secret::<H>(&self.client_application)
                    .or(Err(Error::InternalError))?;
                self.install_read(self.client_application)?;
                self.update_response |= update.request_update == 1;
                Ok(())
            }
            _ => self.advance(Event::Invalid, false, boundary),
        }
    }

    fn handshake_fragment(&mut self, fragment: &[u8]) -> Result<(), Error> {
        let mut buffer = self.handshake.take().ok_or(Error::Capacity)?;
        let mut result = Ok(());
        let mut position = 0usize;
        let mut running = true;
        while running {
            running = false;
            if position < fragment.len() && result.is_ok() {
                result = match fragment.get(position) {
                    Some(byte) => put(buffer.as_mut(), &mut self.handshake_used, &[*byte]),
                    None => Err(Error::DecodeError),
                };
                position = position.saturating_add(1);
                if result.is_ok() && self.handshake_used == 4 {
                    let header = match buffer.as_ref().get(..4) {
                        Some(bytes) => read::<wire::HandshakeHeader>(bytes),
                        None => Err(Error::DecodeError),
                    };
                    result = match header {
                        Ok(header) => match usize::try_from(header.length) {
                            Ok(size) => match size.checked_add(4) {
                                Some(length) if length <= buffer.as_ref().len() => {
                                    self.handshake_length = length;
                                    Ok(())
                                }
                                _ => Err(Error::Capacity),
                            },
                            Err(_) => Err(Error::Capacity),
                        },
                        Err(error) => Err(error),
                    };
                }
                if result.is_ok() && self.handshake_used == self.handshake_length {
                    result = match buffer.as_ref().get(..self.handshake_length) {
                        Some(message) => {
                            self.handshake_message(message, position == fragment.len())
                        }
                        None => Err(Error::Capacity),
                    };
                    self.handshake_used = 0;
                    self.handshake_length = 4;
                }
                running = result.is_ok() && position < fragment.len();
            }
        }
        self.handshake = Some(buffer);
        result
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
            if self.handshake_used != 0 || length != 1 || bytes.get(5) != Some(&1) {
                return Err(Error::UnexpectedMessage);
            }
            self.advance(Event::ChangeCipherSpec, true, true)?;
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
                // A conservative bound below the AES-GCM usage limit in section 5.5.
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
        if kind != 22 && kind != 20 && self.handshake_used != 0 {
            return Err(Error::UnexpectedMessage);
        }
        match kind {
            20 => self.record = Some(buffer),
            21 => {
                let alert = read::<wire::Alert>(fragment)?;
                self.record = Some(buffer);
                if alert.description == 0 {
                    self.advance(Event::Close, true, true)?;
                    self.closing = true;
                } else {
                    self.state = State::Failed;
                    self.failure = Some(Error::HandshakeFailure);
                }
            }
            22 => {
                self.handshake_fragment(fragment)?;
                self.record = Some(buffer);
            }
            23 => {
                if !application_allowed(self.state) {
                    return Err(Error::UnexpectedMessage);
                }
                self.advance(Event::Application, true, true)?;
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
                    let header = match buffer.as_ref().get(..5) {
                        Some(bytes) => read::<wire::RecordHeader>(bytes),
                        None => Err(Error::DecodeError),
                    };
                    result = match header {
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
        let length = u16::try_from(length).or(Err(Error::Capacity))?;
        let [a, b] = length.to_be_bytes();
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

    fn build_handshake(&mut self, buffer: &mut B) -> Result<(usize, Event), Error> {
        let mut at = 9;
        let (kind, event) = match self.state {
            State::Negotiated => {
                put(buffer.as_mut(), &mut at, &[3, 3])?;
                put(buffer.as_mut(), &mut at, &self.server_random)?;
                let length = u8::try_from(self.session_length).or(Err(Error::Capacity))?;
                put(buffer.as_mut(), &mut at, &[length])?;
                put(
                    buffer.as_mut(),
                    &mut at,
                    self.session_id
                        .get(..self.session_length)
                        .ok_or(Error::Capacity)?,
                )?;
                // Cipher suite, null compression, supported version, key share.
                put(
                    buffer.as_mut(),
                    &mut at,
                    &[
                        0x13, 1, 0, 0, 46, 0, 43, 0, 2, 3, 4, 0, 51, 0, 36, 0, 29, 0, 32,
                    ],
                )?;
                put(buffer.as_mut(), &mut at, &self.server_share)?;
                (2, Event::ServerHello)
            }
            State::ServerHello => {
                put(buffer.as_mut(), &mut at, &[0, 0])?;
                (8, Event::EncryptedExtensions)
            }
            State::EncryptedExtensions => {
                let certificate = self.certificate.as_ref();
                let entries = certificate.len().checked_add(5).ok_or(Error::Capacity)?;
                put(buffer.as_mut(), &mut at, &[0])?;
                put(buffer.as_mut(), &mut at, &length24(entries)?)?;
                put(buffer.as_mut(), &mut at, &length24(certificate.len())?)?;
                put(buffer.as_mut(), &mut at, certificate)?;
                put(buffer.as_mut(), &mut at, &[0, 0])?;
                (11, Event::Certificate)
            }
            State::Certificate => {
                let mut signed = [0; 130];
                let mut used = 0;
                put(&mut signed, &mut used, &[0x20; 64])?;
                put(
                    &mut signed,
                    &mut used,
                    b"TLS 1.3, server CertificateVerify\0",
                )?;
                put(
                    &mut signed,
                    &mut used,
                    self.transcript.clone().finish().as_ref(),
                )?;
                let mut signature = [0; 80];
                let count = S::sign(
                    &self.private,
                    &mut self.random,
                    signed.get(..used).ok_or(Error::Capacity)?,
                    &mut signature,
                )
                .or(Err(Error::InternalError))?;
                put(buffer.as_mut(), &mut at, &[4, 3])?;
                put(
                    buffer.as_mut(),
                    &mut at,
                    &u16::try_from(count).or(Err(Error::Capacity))?.to_be_bytes(),
                )?;
                put(
                    buffer.as_mut(),
                    &mut at,
                    signature.get(..count).ok_or(Error::Capacity)?,
                )?;
                (15, Event::CertificateVerify)
            }
            State::CertificateVerify => {
                let verify = tls13::verify_data::<H>(
                    &self.server_handshake,
                    &self.transcript.clone().finish(),
                )
                .or(Err(Error::InternalError))?;
                put(buffer.as_mut(), &mut at, verify.as_ref())?;
                (20, Event::Finished)
            }
            _ => return Err(Error::UnexpectedMessage),
        };
        let length = length24(at.checked_sub(9).ok_or(Error::Capacity)?)?;
        put(buffer.as_mut(), &mut 5, &[kind])?;
        put(buffer.as_mut(), &mut 6, &length)?;
        self.transcript
            .update(buffer.as_ref().get(5..at).ok_or(Error::Capacity)?);
        Ok((at, event))
    }

    fn send_flight(&mut self) -> Result<Option<Network<B>>, Error> {
        let Some(mut buffer) = self.transmit.take() else {
            return Ok(None);
        };
        let previous = self.state;
        let (at, event) = self.build_handshake(&mut buffer)?;
        let end = self.seal(&mut buffer, 22, at)?;
        self.advance(event, true, true)?;
        if previous == State::Negotiated {
            self.install_handshake_keys()?;
        } else if previous == State::CertificateVerify {
            self.application_keys()?;
        }
        Ok(Some(Network::Bytes {
            bytes: buffer,
            length: end,
        }))
    }

    fn send_update(&mut self, request: bool) -> Result<Option<Network<B>>, Error> {
        if self.state != State::Connected {
            return Err(Error::UnexpectedMessage);
        }
        let Some(mut buffer) = self.transmit.take() else {
            return Ok(None);
        };
        let mut at = 5;
        put(buffer.as_mut(), &mut at, &[24, 0, 0, 1, u8::from(request)])?;
        let end = self.seal(&mut buffer, 22, at)?;
        self.advance(Event::KeyUpdate, true, true)?;
        self.server_application = tls13::next_traffic_secret::<H>(&self.server_application)
            .or(Err(Error::InternalError))?;
        self.install_write(self.server_application)?;
        self.update_response = false;
        Ok(Some(Network::Bytes {
            bytes: buffer,
            length: end,
        }))
    }

    fn send_application(&mut self, bytes: Piece<B>) -> Result<Network<B>, Error> {
        if !application_allowed(self.state) || self.update_response {
            return Err(Error::UnexpectedMessage);
        }
        let mut buffer = self.transmit.take().ok_or(Error::Capacity)?;
        let mut at = 5;
        put(buffer.as_mut(), &mut at, bytes.as_ref())?;
        let end = self.seal(&mut buffer, 23, at)?;
        Ok(Network::Bytes {
            bytes: buffer,
            length: end,
        })
    }

    fn send_alert(&mut self, description: u8) -> Result<Option<Network<B>>, Error> {
        let Some(mut buffer) = self.transmit.take() else {
            return Ok(None);
        };
        let mut at = 5;
        put(
            buffer.as_mut(),
            &mut at,
            &[if description == 0 { 1 } else { 2 }, description],
        )?;
        let end = self.seal(&mut buffer, 21, at)?;
        Ok(Some(Network::Bytes {
            bytes: buffer,
            length: end,
        }))
    }

    fn fail(&mut self, error: Error) {
        self.state = State::Failed;
        self.failure = Some(error);
        self.alert_pending = true;
        self.application_length = None;
        self.command = None;
        self.incoming = None;
    }

    fn work(&mut self) -> Result<bool, Error> {
        let mut did = false;
        if let Some(Input::Buffer(_)) = self.incoming
            && self.transmit.is_none()
            && let Some(Input::Buffer(buffer)) = self.incoming.take()
        {
            self.transmit = Some(buffer);
            did = true;
        }
        if let Some(Command::Buffer(_)) = self.command
            && self.record.is_none()
            && let Some(Command::Buffer(buffer)) = self.command.take()
        {
            self.record = Some(buffer);
            did = true;
        }
        if matches!(self.state, State::Closed | State::Failed) {
            self.incoming = None;
            return Ok(did);
        }
        match self.command {
            Some(Command::Close) if self.application_length.is_none() => {
                self.command = None;
                self.advance(Event::Close, true, true)?;
                self.closing = true;
                return Ok(true);
            }
            Some(Command::Application(_) | Command::KeyUpdate)
                if !application_allowed(self.state) =>
            {
                return Err(Error::UnexpectedMessage);
            }
            _ => {}
        }
        if receiving_allowed(self.state)
            && self.application_length.is_none()
            && !self.update_response
            && !matches!(
                self.command,
                Some(Command::Application(_) | Command::KeyUpdate)
            )
        {
            did |= self.receive()?;
        }
        Ok(did)
    }

    fn drive(&mut self, now: Time, did: bool) -> Option<Time> {
        match self.work() {
            Ok(more) if did || more => Some(now),
            Ok(_) => None,
            Err(error) => {
                self.fail(error);
                Some(now)
            }
        }
    }

    fn network(&mut self) -> Result<Option<Network<B>>, Error> {
        if self.transmit.is_none() {
            return Ok(None);
        }
        if self.alert_pending {
            self.alert_pending = false;
            return self.send_alert(self.failure.ok_or(Error::InternalError)?.alert());
        }
        if self.closing {
            let output = self.send_alert(0)?;
            self.closing = false;
            return Ok(output);
        }
        if flight_pending(self.state) {
            return self.send_flight();
        }
        if self.state != State::Connected {
            return Ok(None);
        }
        if self.update_response {
            return self.send_update(false);
        }
        match self.command.take() {
            Some(Command::Application(bytes)) => Ok(Some(self.send_application(bytes)?)),
            Some(Command::KeyUpdate) => self.send_update(true),
            other => {
                self.command = other;
                Ok(None)
            }
        }
    }
}

impl<B: AsRef<[u8]> + AsMut<[u8]>, A: Aead, H: Hash, K: KeyExchange, S: Sign, R: Random>
    SM<Input<B>> for Tls<B, A, H, K, S, R>
{
    fn step<I: Source<Input<B>>>(&mut self, now: Time, inputs: &mut I) -> Option<Time> {
        let mut did = false;
        if self.incoming.is_none()
            && (!matches!(self.state, State::Closed | State::Failed)
                || self.transmit.is_none() && (self.closing || self.alert_pending))
            && let Some(input) = inputs.next()
        {
            self.incoming = Some(input);
            did = true;
        }
        self.drive(now, did)
    }
}

impl<B: AsRef<[u8]> + AsMut<[u8]>, A: Aead, H: Hash, K: KeyExchange, S: Sign, R: Random>
    SM<Command<B>> for Tls<B, A, H, K, S, R>
{
    fn step<I: Source<Command<B>>>(&mut self, now: Time, inputs: &mut I) -> Option<Time> {
        let mut did = false;
        if self.command.is_none()
            && !matches!(self.state, State::Closed | State::Failed)
            && let Some(command) = inputs.next()
        {
            self.command = Some(command);
            did = true;
        }
        self.drive(now, did)
    }
}

impl<B: AsRef<[u8]> + AsMut<[u8]>, A: Aead, H: Hash, K: KeyExchange, S: Sign, R: Random>
    Source<Network<B>> for Tls<B, A, H, K, S, R>
{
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

impl<B, A: Aead, H: Hash, K: KeyExchange, S: Sign, R: Random> Source<Output<B>>
    for Tls<B, A, H, K, S, R>
{
    fn next(&mut self) -> Option<Output<B>> {
        if delivery_allowed(self.state, self.application_length.is_some()) {
            let bytes = self.record.take()?;
            let length = self.application_length.take()?;
            return Some(Output::Application {
                bytes,
                start: 5,
                length,
            });
        }
        if self.terminal_reported {
            return None;
        }
        let output = match self.state {
            State::Failed => Output::Failed(self.failure?),
            State::Closed if !self.closing => Output::Closed,
            _ => return None,
        };
        self.terminal_reported = true;
        Some(output)
    }
}

#[cfg(test)]
mod tests;
