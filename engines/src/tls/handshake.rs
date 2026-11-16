//! The shared certificate-authenticated TLS 1.3 server handshake.
//! No records, packet protection, allocations or application callbacks.

use super::state::{Event, flight_pending, receiving_allowed, transition};
use super::{Error, State, equal, length24, put, read};
use crate::shape::{Takes, Timed, drive};
use fictionet_core::{SM, Source, Time};
use fictionet_crypto::{Hash, KeyExchange, Random, Sign, tls13};
use fictionet_protocols::tls as wire;
pub use fictionet_quic::recovery::Space;

/// One ordered input stream from the record or QUIC neighbor.
pub enum Input<B> {
    Crypto {
        space: Space,
        offset: u64,
        bytes: B,
        start: usize,
        length: usize,
        boundary: bool,
    },
    Writable {
        space: Space,
        more: usize,
    },
    Buffer(B),
    KeyUpdate,
    ChangeCipherSpec,
    Close,
}

/// Traffic secrets are directional, and precede use at the new level.
pub enum Output<B, H: Hash> {
    Secrets {
        space: Space,
        read: Option<H::Out>,
        write: Option<H::Out>,
    },
    Write {
        space: Space,
        bytes: B,
        length: usize,
    },
    Read {
        space: Space,
        more: usize,
        boundary: bool,
    },
    Buffer(B),
    Parameters {
        bytes: B,
        length: usize,
    },
    Complete,
    Alert(Error),
}

/// `parameters` is absent for records, or contains local bytes and peer storage
/// for QUIC. The latter requires the peer's transport parameters extension.
pub struct Handshake<B, H: Hash, K: KeyExchange, S: Sign, R: Random> {
    state: State,
    random: R,
    private: S::Private,
    certificate: B,
    handshake: Option<B>,
    transmit: Option<B>,
    returned: Option<B>,
    pending: Option<Input<B>>,
    local_parameters: Option<B>,
    peer_parameters: Option<B>,
    parameters_length: Option<usize>,
    quic: bool,
    used: usize,
    length: usize,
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
    handshake_secrets: bool,
    application_secrets: bool,
    read_update: bool,
    write_update: bool,
    update_response: bool,
    update_request: bool,
    complete_pending: bool,
    read_pending: bool,
    failure: Option<Error>,
    alert_pending: bool,
    credit: [usize; 3],
    offsets: [u64; 3],
    marker: core::marker::PhantomData<K>,
}

fn index(space: Space) -> usize {
    match space {
        Space::Initial => 0,
        Space::Handshake => 1,
        Space::Application => 2,
    }
}

impl<B: AsRef<[u8]> + AsMut<[u8]>, H: Hash, K: KeyExchange, S: Sign, R: Random>
    Handshake<B, H, K, S, R>
{
    pub fn server(
        random: R,
        private: S::Private,
        certificate: B,
        handshake: B,
        parameters: Option<(B, B)>,
    ) -> Result<Self, Error> {
        if H::LEN != 32 || H::ZERO.as_ref().len() != 32 {
            return Err(Error::IllegalParameter);
        }
        if certificate.as_ref().is_empty()
            || certificate.as_ref().len() > 16300
            || handshake.as_ref().len() < 4
        {
            return Err(Error::Capacity);
        }
        let quic = parameters.is_some();
        let (local_parameters, peer_parameters) = match parameters {
            Some((local, peer)) => {
                if local.as_ref().len() > 65531 {
                    return Err(Error::Capacity);
                }
                (Some(local), Some(peer))
            }
            None => (None, None),
        };
        Ok(Self {
            state: State::Start,
            random,
            private,
            certificate,
            handshake: Some(handshake),
            transmit: None,
            returned: None,
            pending: None,
            local_parameters,
            peer_parameters,
            parameters_length: None,
            quic,
            used: 0,
            length: 4,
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
            handshake_secrets: false,
            application_secrets: false,
            read_update: false,
            write_update: false,
            update_response: false,
            update_request: false,
            complete_pending: false,
            read_pending: true,
            failure: None,
            alert_pending: false,
            credit: [0; 3],
            offsets: [0; 3],
            marker: core::marker::PhantomData,
        })
    }

    pub fn state(&self) -> State {
        self.state
    }

    fn advance(&mut self, event: Event, verified: bool, boundary: bool) -> Result<(), Error> {
        let next = transition(self.state, event, verified, boundary);
        self.state = next;
        if next == State::Failed {
            Err(Error::UnexpectedMessage)
        } else {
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
        let mut modes = false;
        let mut parameters = false;
        let mut offer = &[][..];
        let mut result = Ok(());
        for extension in hello.extensions.entries.items(body) {
            if result.is_ok() {
                result = match extension.data.of(body) {
                    None => Err(Error::DecodeError),
                    Some(data) => match extension.kind {
                        43 => match read::<wire::SupportedVersions>(data) {
                            Ok(versions) => {
                                for offered in versions.versions.items(data) {
                                    version |= offered == 0x0304;
                                }
                                Ok(())
                            }
                            Err(error) => Err(error),
                        },
                        10 | 13 => match read::<wire::Algorithms>(data) {
                            Ok(algorithms) => {
                                for offered in algorithms.algorithms.items(data) {
                                    if extension.kind == 10 {
                                        group |= offered == 29;
                                    } else {
                                        signature |= offered == 0x0403;
                                    }
                                }
                                Ok(())
                            }
                            Err(error) => Err(error),
                        },
                        51 => match read::<wire::KeyShares>(data) {
                            Ok(shares) => {
                                let mut valid = Ok(());
                                for share in shares.shares.items(data) {
                                    if share.group == 29 {
                                        if !offer.is_empty() {
                                            valid = Err(Error::IllegalParameter);
                                        }
                                        match share.key_exchange.of(data) {
                                            Some(bytes) => offer = bytes,
                                            None => valid = Err(Error::DecodeError),
                                        }
                                    }
                                }
                                valid
                            }
                            Err(error) => Err(error),
                        },
                        41 => {
                            psk = true;
                            if extension.data.end != hello.extensions.entries.span.end {
                                Err(Error::IllegalParameter)
                            } else {
                                read::<wire::OfferedPsks>(data).map(|_| ())
                            }
                        }
                        45 => {
                            let parsed = read::<wire::PskModes>(data).map(|_| ());
                            modes = parsed.is_ok();
                            parsed
                        }
                        42 => Err(Error::HandshakeFailure),
                        57 => {
                            parameters = true;
                            if !self.quic {
                                Err(Error::IllegalParameter)
                            } else {
                                match self.peer_parameters.as_mut() {
                                    Some(buffer) => {
                                        let mut at = 0;
                                        let copied = put(buffer.as_mut(), &mut at, data);
                                        if copied.is_ok() {
                                            self.parameters_length = Some(at);
                                        }
                                        copied
                                    }
                                    None => Err(Error::Capacity),
                                }
                            }
                        }
                        _ => Ok(()),
                    },
                };
            }
        }
        result?;
        if psk && !modes || self.quic && !parameters {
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
        let share: &[u8; 32] = answer
            .as_ref()
            .try_into()
            .or(Err(Error::IllegalParameter))?;
        self.server_share = *share;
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

    fn derive_handshake(&mut self) -> Result<(), Error> {
        let secret = self.secret.as_ref().ok_or(Error::InternalError)?;
        let digest = self.transcript.clone().finish();
        self.client_handshake = secret
            .client_traffic(&digest)
            .or(Err(Error::InternalError))?;
        self.server_handshake = secret
            .server_traffic(&digest)
            .or(Err(Error::InternalError))?;
        self.handshake_secrets = true;
        Ok(())
    }

    fn derive_application(&mut self) -> Result<(), Error> {
        let master = self
            .secret
            .take()
            .ok_or(Error::InternalError)?
            .master()
            .or(Err(Error::InternalError))?;
        let digest = self.transcript.clone().finish();
        self.client_application = master
            .client_traffic(&digest)
            .or(Err(Error::InternalError))?;
        self.server_application = master
            .server_traffic(&digest)
            .or(Err(Error::InternalError))?;
        self.application_secrets = true;
        Ok(())
    }

    fn message(&mut self, message: &[u8], space: Space, boundary: bool) -> Result<(), Error> {
        let kind = *message.first().ok_or(Error::DecodeError)?;
        match kind {
            1 if space == Space::Initial => self.client_hello(message, boundary),
            20 if space == Space::Handshake => {
                if self.state != State::WaitFinished || !boundary {
                    return Err(Error::UnexpectedMessage);
                }
                let expected = tls13::verify_data::<H>(
                    &self.client_handshake,
                    &self.transcript.clone().finish(),
                )
                .or(Err(Error::InternalError))?;
                if !equal(
                    message.get(4..).ok_or(Error::DecodeError)?,
                    expected.as_ref(),
                ) {
                    return Err(Error::DecryptError);
                }
                self.advance(Event::Finished, true, boundary)?;
                self.transcript.update(message);
                self.complete_pending = true;
                Ok(())
            }
            24 if space == Space::Application && !self.quic => {
                if !boundary || self.state != State::Connected {
                    return Err(Error::UnexpectedMessage);
                }
                let update = read::<wire::KeyUpdate>(message.get(4..).ok_or(Error::DecodeError)?)?;
                self.advance(Event::KeyUpdate, true, boundary)?;
                self.client_application = tls13::next_traffic_secret::<H>(&self.client_application)
                    .or(Err(Error::InternalError))?;
                self.read_update = true;
                self.update_response |= update.request_update == 1;
                Ok(())
            }
            _ => self.advance(Event::Invalid, false, boundary),
        }
    }

    fn fragment(&mut self, fragment: &[u8], space: Space, boundary: bool) -> Result<(), Error> {
        let expected = match self.state {
            State::Start => Space::Initial,
            State::WaitFinished => Space::Handshake,
            State::Connected => Space::Application,
            _ => return Err(Error::UnexpectedMessage),
        };
        if expected != space {
            return Err(Error::UnexpectedMessage);
        }
        let mut buffer = self.handshake.take().ok_or(Error::Capacity)?;
        let mut result = Ok(());
        let mut position = 0usize;
        let mut running = true;
        while running {
            running = false;
            if position < fragment.len() && result.is_ok() {
                result = match fragment.get(position) {
                    Some(byte) => put(buffer.as_mut(), &mut self.used, &[*byte]),
                    None => Err(Error::DecodeError),
                };
                position = position.saturating_add(1);
                if result.is_ok() && self.used == 4 {
                    result = match buffer
                        .as_ref()
                        .get(..4)
                        .ok_or(Error::Capacity)
                        .and_then(read::<wire::HandshakeHeader>)
                    {
                        Ok(header) => match usize::try_from(header.length) {
                            Ok(length) => match length.checked_add(4) {
                                Some(total) if total <= buffer.as_ref().len() => {
                                    self.length = total;
                                    Ok(())
                                }
                                _ => Err(Error::Capacity),
                            },
                            Err(_) => Err(Error::Capacity),
                        },
                        Err(error) => Err(error),
                    };
                }
                if result.is_ok() && self.used == self.length {
                    result = match buffer.as_ref().get(..self.length) {
                        Some(message) => self.message(
                            message,
                            space,
                            (!self.quic && boundary && position == fragment.len()) || self.quic,
                        ),
                        None => Err(Error::Capacity),
                    };
                    self.used = 0;
                    self.length = 4;
                }
                running = result.is_ok() && position < fragment.len();
            }
        }
        self.handshake = Some(buffer);
        self.read_pending = true;
        result
    }

    fn build(&mut self, buffer: &mut B) -> Result<(usize, Event), Error> {
        let mut at = 4;
        let (kind, event) = match self.state {
            State::Negotiated => {
                put(buffer.as_mut(), &mut at, &[3, 3])?;
                put(buffer.as_mut(), &mut at, &self.server_random)?;
                put(
                    buffer.as_mut(),
                    &mut at,
                    &[u8::try_from(self.session_length).or(Err(Error::Capacity))?],
                )?;
                put(
                    buffer.as_mut(),
                    &mut at,
                    self.session_id
                        .get(..self.session_length)
                        .ok_or(Error::Capacity)?,
                )?;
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
                match self.local_parameters.as_ref() {
                    None => put(buffer.as_mut(), &mut at, &[0, 0])?,
                    Some(parameters) => {
                        let length =
                            u16::try_from(parameters.as_ref().len()).or(Err(Error::Capacity))?;
                        let extensions = length.checked_add(4).ok_or(Error::Capacity)?;
                        put(buffer.as_mut(), &mut at, &extensions.to_be_bytes())?;
                        put(buffer.as_mut(), &mut at, &[0, 57])?;
                        put(buffer.as_mut(), &mut at, &length.to_be_bytes())?;
                        put(buffer.as_mut(), &mut at, parameters.as_ref())?;
                    }
                }
                (8, Event::EncryptedExtensions)
            }
            State::EncryptedExtensions => {
                let certificate = self.certificate.as_ref();
                put(buffer.as_mut(), &mut at, &[0])?;
                put(
                    buffer.as_mut(),
                    &mut at,
                    &length24(certificate.len().checked_add(5).ok_or(Error::Capacity)?)?,
                )?;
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
        let length = length24(at.checked_sub(4).ok_or(Error::Capacity)?)?;
        put(buffer.as_mut(), &mut 0, &[kind])?;
        put(buffer.as_mut(), &mut 1, &length)?;
        self.transcript
            .update(buffer.as_ref().get(..at).ok_or(Error::Capacity)?);
        Ok((at, event))
    }

    fn fail(&mut self, error: Error) {
        let _ = self.advance(Event::Invalid, false, false);
        self.failure = Some(error);
        self.alert_pending = true;
    }

    fn input(&mut self, input: Input<B>) -> Result<(), Error> {
        match input {
            Input::Buffer(buffer) => self.transmit = Some(buffer),
            Input::Writable { space, more } => {
                if self.quic {
                    let credit = self
                        .credit
                        .get_mut(index(space))
                        .ok_or(Error::InternalError)?;
                    *credit = credit.checked_add(more).ok_or(Error::Capacity)?;
                } else {
                    self.credit = [usize::MAX; 3];
                }
            }
            Input::Crypto {
                space,
                offset,
                bytes,
                start,
                length,
                boundary,
            } => {
                if self.quic {
                    let next = self
                        .offsets
                        .get_mut(index(space))
                        .ok_or(Error::InternalError)?;
                    if offset != *next {
                        return Err(Error::UnexpectedMessage);
                    }
                    *next = next
                        .checked_add(u64::try_from(length).or(Err(Error::Capacity))?)
                        .ok_or(Error::Capacity)?;
                }
                let end = start.checked_add(length).ok_or(Error::Capacity)?;
                let result = match bytes.as_ref().get(start..end) {
                    Some(fragment) => self.fragment(fragment, space, boundary),
                    None => Err(Error::DecodeError),
                };
                self.returned = Some(bytes);
                result?;
            }
            Input::ChangeCipherSpec if !self.quic && self.used == 0 => {
                self.advance(Event::ChangeCipherSpec, true, true)?
            }
            Input::KeyUpdate if !self.quic && self.state == State::Connected => {
                self.update_request = true
            }
            Input::Close => self.advance(Event::Close, true, true)?,
            _ => return Err(Error::UnexpectedMessage),
        }
        Ok(())
    }

    fn output(&mut self) -> Result<Option<Output<B, H>>, Error> {
        if self.alert_pending {
            self.alert_pending = false;
            return Ok(Some(Output::Alert(
                self.failure.ok_or(Error::InternalError)?,
            )));
        }
        if self.failure.is_some() {
            return Ok(None);
        }
        if let Some(buffer) = self.returned.take() {
            return Ok(Some(Output::Buffer(buffer)));
        }
        if let Some(length) = self.parameters_length.take() {
            return Ok(Some(Output::Parameters {
                bytes: self.peer_parameters.take().ok_or(Error::Capacity)?,
                length,
            }));
        }
        if self.handshake_secrets {
            self.handshake_secrets = false;
            return Ok(Some(Output::Secrets {
                space: Space::Handshake,
                read: Some(self.client_handshake),
                write: Some(self.server_handshake),
            }));
        }
        if self.application_secrets {
            self.application_secrets = false;
            return Ok(Some(Output::Secrets {
                space: Space::Application,
                read: Some(self.client_application),
                write: Some(self.server_application),
            }));
        }
        if self.read_update {
            self.read_update = false;
            return Ok(Some(Output::Secrets {
                space: Space::Application,
                read: Some(self.client_application),
                write: None,
            }));
        }
        if self.write_update {
            self.write_update = false;
            return Ok(Some(Output::Secrets {
                space: Space::Application,
                read: None,
                write: Some(self.server_application),
            }));
        }
        if self.complete_pending {
            self.complete_pending = false;
            return Ok(Some(Output::Complete));
        }
        if self.read_pending
            && receiving_allowed(self.state)
            && !self.update_request
            && !self.update_response
        {
            self.read_pending = false;
            let space = match self.state {
                State::Start => Space::Initial,
                State::WaitFinished => Space::Handshake,
                _ => Space::Application,
            };
            return Ok(Some(Output::Read {
                space,
                more: usize::MAX,
                boundary: self.used == 0,
            }));
        }
        if flight_pending(self.state) || self.update_request || self.update_response {
            let space = if self.state == State::Negotiated {
                Space::Initial
            } else if self.state == State::Connected {
                Space::Application
            } else {
                Space::Handshake
            };
            let credit = *self.credit.get(index(space)).ok_or(Error::InternalError)?;
            if credit == 0 || self.transmit.is_none() {
                return Ok(None);
            }
            let mut buffer = self.transmit.take().ok_or(Error::Capacity)?;
            let previous = self.state;
            let (length, event) = if self.update_request || self.update_response {
                let mut at = 0;
                put(
                    buffer.as_mut(),
                    &mut at,
                    &[24, 0, 0, 1, u8::from(self.update_request)],
                )?;
                (at, Event::KeyUpdate)
            } else {
                self.build(&mut buffer)?
            };
            if length > credit {
                return Err(Error::Capacity);
            }
            if self.quic {
                *self
                    .credit
                    .get_mut(index(space))
                    .ok_or(Error::InternalError)? =
                    credit.checked_sub(length).ok_or(Error::Capacity)?;
            }
            self.advance(event, true, true)?;
            if previous == State::Negotiated {
                self.derive_handshake()?;
            } else if previous == State::CertificateVerify {
                self.derive_application()?;
                self.read_pending = true;
            } else if previous == State::Connected {
                self.server_application = tls13::next_traffic_secret::<H>(&self.server_application)
                    .or(Err(Error::InternalError))?;
                self.write_update = true;
                self.update_request = false;
                self.update_response = false;
                self.read_pending = true;
            }
            return Ok(Some(Output::Write {
                space,
                bytes: buffer,
                length,
            }));
        }
        Ok(None)
    }
}

impl<B: AsRef<[u8]> + AsMut<[u8]>, H: Hash, K: KeyExchange, S: Sign, R: Random>
    Handshake<B, H, K, S, R>
{
    fn pending(&mut self) -> bool {
        if self.returned.is_some() || self.failure.is_some() {
            return false;
        }
        match self.pending.take() {
            Some(input @ Input::Buffer(_)) if self.transmit.is_some() => {
                self.pending = Some(input);
                false
            }
            Some(input @ Input::Crypto { .. }) if !receiving_allowed(self.state) => {
                self.pending = Some(input);
                false
            }
            Some(input) => {
                if let Err(error) = self.input(input) {
                    self.fail(error);
                }
                true
            }
            None => false,
        }
    }
}
impl<B: AsRef<[u8]> + AsMut<[u8]>, H: Hash, K: KeyExchange, S: Sign, R: Random> Timed
    for Handshake<B, H, K, S, R>
{
    fn tick(&mut self, _now: Time) -> bool {
        self.pending()
    }
    fn wake(&self) -> Option<Time> {
        None
    }
}
impl<B: AsRef<[u8]> + AsMut<[u8]>, H: Hash, K: KeyExchange, S: Sign, R: Random> Takes<Input<B>>
    for Handshake<B, H, K, S, R>
{
    fn room(&self) -> bool {
        self.returned.is_none() && self.failure.is_none() && self.pending.is_none()
    }
    fn take(&mut self, _now: Time, input: Input<B>) {
        self.pending = Some(input);
        self.pending();
    }
}
impl<B: AsRef<[u8]> + AsMut<[u8]>, H: Hash, K: KeyExchange, S: Sign, R: Random> SM<Input<B>>
    for Handshake<B, H, K, S, R>
{
    fn step<I: Source<Input<B>>>(&mut self, now: Time, inputs: &mut I) -> Option<Time> {
        drive(self, now, inputs)
    }
}
impl<B: AsRef<[u8]> + AsMut<[u8]>, H: Hash, K: KeyExchange, S: Sign, R: Random> Source<Output<B, H>>
    for Handshake<B, H, K, S, R>
{
    fn next(&mut self) -> Option<Output<B, H>> {
        match self.output() {
            Ok(output) => output,
            Err(error) => {
                self.fail(error);
                None
            }
        }
    }
}

#[cfg(test)]
#[path = "tests.rs"]
mod tests;
