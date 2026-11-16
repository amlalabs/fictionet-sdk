use super::super::front::{length24, read};
use super::*;
use fictionet_protocols::tls as wire;

impl<B: AsRef<[u8]> + AsMut<[u8]>, H: Hash, K: KeyExchange, S: Sign, R: Random>
    Handshake<B, H, K, S, R>
{
    pub(super) fn client_hello(
        &mut self,
        now: Time,
        message: &[u8],
        boundary: bool,
    ) -> Result<(), Error> {
        if self.state != State::Start || !boundary {
            return Err(Error::UnexpectedMessage);
        }
        let body = message.get(4..).ok_or(Error::DecodeError)?;
        let hello = read::<wire::ClientHello13>(now, body)?;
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
                        43 => match read::<wire::SupportedVersions>(now, data) {
                            Ok(versions) => {
                                for offered in versions.versions.items(data) {
                                    version |= offered == 0x0304;
                                }
                                Ok(())
                            }
                            Err(error) => Err(error),
                        },
                        10 | 13 => match read::<wire::Algorithms>(now, data) {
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
                        51 => match read::<wire::KeyShares>(now, data) {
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
                                read::<wire::OfferedPsks>(now, data).map(|_| ())
                            }
                        }
                        45 => {
                            let parsed = read::<wire::PskModes>(now, data).map(|_| ());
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

    pub(super) fn message(
        &mut self,
        now: Time,
        message: &[u8],
        space: Space,
        boundary: bool,
    ) -> Result<(), Error> {
        let kind = *message.first().ok_or(Error::DecodeError)?;
        match kind {
            1 if space == Space::Initial => self.client_hello(now, message, boundary),
            20 if space == Space::Handshake => self.finished(message, boundary),
            24 if space == Space::Application && !self.quic => {
                if !boundary || self.state != State::Connected {
                    return Err(Error::UnexpectedMessage);
                }
                let update =
                    read::<wire::KeyUpdate>(now, message.get(4..).ok_or(Error::DecodeError)?)?;
                self.updated(update.request_update == 1, boundary)
            }
            _ => self.advance(Event::Invalid, false, boundary),
        }
    }

    pub(super) fn fragment(
        &mut self,
        now: Time,
        fragment: &[u8],
        space: Space,
        boundary: bool,
    ) -> Result<(), Error> {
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
                        .and_then(|bytes| read::<wire::HandshakeHeader>(now, bytes))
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
                            now,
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

    pub(super) fn build(&mut self, buffer: &mut B) -> Result<(usize, Event), Error> {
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
}
