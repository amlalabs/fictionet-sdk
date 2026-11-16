use super::*;
use fictionet_codec::layout::List;
use fictionet_codec::{
    emit::Emit,
    layout::Layout,
    parse::{Fed, Parse},
};

pub(super) struct Keys<A: Aead> {
    cipher: A,
    iv: [u8; 12],
    header: [u8; 16],
    sealed: u64,
}

impl<A: Aead> Keys<A> {
    pub(super) fn new<H: Hash>(version: quic::Version, secret: &H::Out) -> Result<Self, Error> {
        let (key, iv, header) = quic::packet_keys::<H, 16>(version, secret).or(Err(Error::Keys))?;
        Ok(Self {
            cipher: A::new(&key).or(Err(Error::Keys))?,
            iv,
            header,
            sealed: 0,
        })
    }

    fn seal(&mut self, number: u64, bytes: &mut [u8], pn: usize, body: usize) -> Result<(), Error> {
        if self.sealed >= 1 << 23 {
            return Err(Error::Exhausted);
        }
        self.sealed = self.sealed.checked_add(1).ok_or(Error::Exhausted)?;
        let tag_at = bytes.len().checked_sub(16).ok_or(Error::Capacity)?;
        if body > tag_at {
            return Err(Error::Capacity);
        }
        let (header, rest) = bytes.split_at_mut_checked(body).ok_or(Error::Capacity)?;
        let data_length = rest.len().checked_sub(16).ok_or(Error::Capacity)?;
        let (data, tag) = rest
            .split_at_mut_checked(data_length)
            .ok_or(Error::Capacity)?;
        let tag: &mut [u8; 16] = tag.try_into().or(Err(Error::Capacity))?;
        self.cipher
            .seal(&quic::nonce(&self.iv, number), header, data, tag)
            .or(Err(Error::Protection))?;
        let start = pn.checked_add(4).ok_or(Error::Capacity)?;
        let end = start.checked_add(16).ok_or(Error::Capacity)?;
        let sample = bytes
            .get(start..end)
            .ok_or(Error::Capacity)?
            .try_into()
            .or(Err(Error::Capacity))?;
        let mask = A::header_mask(&self.header, sample).or(Err(Error::Protection))?;
        quic::protect_header(&mask, bytes, pn).or(Err(Error::Protection))
    }

    fn open(
        &self,
        now: Time,
        bytes: &mut [u8],
        pn: usize,
        largest: Option<u64>,
    ) -> Result<(u64, usize), Error> {
        let start = pn.checked_add(4).ok_or(Error::Encoding)?;
        let end = start.checked_add(16).ok_or(Error::Encoding)?;
        let sample = bytes
            .get(start..end)
            .ok_or(Error::Encoding)?
            .try_into()
            .or(Err(Error::Encoding))?;
        let mask = A::header_mask(&self.header, sample).or(Err(Error::Protection))?;
        let length = quic::unprotect_header(&mask, bytes, pn).or(Err(Error::Protection))?;
        let (number, _) = parse(
            now,
            wire::PacketNumber::parser(u8::try_from(length).or(Err(Error::Encoding))?)
                .or(Err(Error::Encoding))?,
            bytes.get(pn..).ok_or(Error::Encoding)?,
        )?;
        let number = reconstruct(number.value, length, largest)?;
        let body = pn.checked_add(length).ok_or(Error::Encoding)?;
        let (header, rest) = bytes.split_at_mut_checked(body).ok_or(Error::Encoding)?;
        let length = rest.len().checked_sub(16).ok_or(Error::Encoding)?;
        let (data, tag) = rest.split_at_mut_checked(length).ok_or(Error::Encoding)?;
        let tag: &[u8; 16] = tag.as_ref().try_into().or(Err(Error::Encoding))?;
        self.cipher
            .open(&quic::nonce(&self.iv, number), header, data, tag)
            .or(Err(Error::Protection))?;
        Ok((number, body))
    }
}

fn reconstruct(truncated: u32, length: usize, largest: Option<u64>) -> Result<u64, Error> {
    let expected = match largest {
        Some(n) => n.checked_add(1).ok_or(Error::Exhausted)?,
        None => 0,
    };
    let bits =
        u32::try_from(length.checked_mul(8).ok_or(Error::Encoding)?).or(Err(Error::Encoding))?;
    if !(8..=32).contains(&bits) {
        return Err(Error::Encoding);
    }
    let window = 1u64.checked_shl(bits).ok_or(Error::Encoding)?;
    let half = window / 2;
    let mask = window.checked_sub(1).ok_or(Error::Encoding)?;
    let mut number = (expected & !mask) | u64::from(truncated);
    if let Some(edge) = expected.checked_sub(half)
        && number <= edge
        && number < (1u64 << 62).saturating_sub(window)
    {
        number = number.checked_add(window).ok_or(Error::Encoding)?;
    }
    if number > expected.saturating_add(half) && number >= window {
        number = number.checked_sub(window).ok_or(Error::Encoding)?;
    }
    if number > wire::MAX_VARINT {
        return Err(Error::Encoding);
    }
    Ok(number)
}

impl<B: AsRef<[u8]> + AsMut<[u8]> + Clone, A: Aead, H: Hash> Connection<B, A, H> {
    /// Local transport parameters for the TLS extension.
    pub fn parameters(&self, bytes: &mut [u8]) -> Result<usize, Error> {
        let mut at = 0usize;
        for (id, value) in [
            (
                0u8,
                if self.settings.role == Role::Server {
                    Some(self.settings.original_id.bytes())
                } else {
                    None
                },
            ),
            (15u8, Some(self.settings.local_id.bytes())),
            (
                16u8,
                if self.settings.role == Role::Server {
                    match self.settings.retry_id.as_ref() {
                        Some(id) => Some(id.bytes()),
                        None => None,
                    }
                } else {
                    None
                },
            ),
        ] {
            if let Some(value) = value {
                let length = u8::try_from(value.len()).or(Err(Error::Capacity))?;
                let header_end = at.checked_add(2).ok_or(Error::Capacity)?;
                bytes
                    .get_mut(at..header_end)
                    .ok_or(Error::Capacity)?
                    .copy_from_slice(&[id, length]);
                let end = header_end.checked_add(value.len()).ok_or(Error::Capacity)?;
                bytes
                    .get_mut(header_end..end)
                    .ok_or(Error::Capacity)?
                    .copy_from_slice(value);
                at = end;
            }
        }
        let end = at.checked_add(2).ok_or(Error::Capacity)?;
        bytes
            .get_mut(at..end)
            .ok_or(Error::Capacity)?
            .copy_from_slice(&[12, 0]);
        Ok(end)
    }

    pub(super) fn invariant(&self, bytes: &[u8]) -> Result<(Space, usize, usize), Error> {
        let first = *bytes.first().ok_or(Error::Encoding)?;
        if first & 0x80 == 0 {
            let end = self
                .settings
                .local_id
                .bytes()
                .len()
                .checked_add(1)
                .ok_or(Error::Encoding)?;
            if bytes.get(1..end) != Some(self.settings.local_id.bytes()) {
                return Err(Error::Encoding);
            }
            return Ok((Space::Application, end, bytes.len()));
        }
        let (header, used) = parse(
            self.now,
            wire::LongFields::parser(),
            bytes.get(1..).ok_or(Error::Encoding)?,
        )?;
        if header.version != self.settings.version {
            return Err(Error::Encoding);
        }
        let fields = bytes.get(1..).ok_or(Error::Encoding)?;
        let destination = header.dcid.of(fields).ok_or(Error::Encoding)?;
        if destination != self.settings.local_id.bytes()
            && !(self.settings.role == Role::Server
                && destination == self.settings.initial_id.bytes())
        {
            return Err(Error::Encoding);
        }
        if header.scid.of(fields) != Some(self.settings.peer_id.bytes())
            && !(self.settings.role == Role::Client
                && self.space_ref(Space::Initial)?.largest.is_none())
        {
            return Err(Error::Encoding);
        }
        let mut at = used.checked_add(1).ok_or(Error::Encoding)?;
        let kind = (first >> 4) & 3;
        let space = match (self.settings.version, kind) {
            (wire::VERSION_1, 0) | (wire::VERSION_2, 1) => {
                let (_, used) = parse(
                    self.now,
                    wire::Octets::parser(),
                    bytes.get(at..).ok_or(Error::Encoding)?,
                )?;
                at = at.checked_add(used).ok_or(Error::Encoding)?;
                Space::Initial
            }
            (wire::VERSION_1, 2) | (wire::VERSION_2, 3) => Space::Handshake,
            _ => return Err(Error::Encoding),
        };
        let (length, used) = parse(
            self.now,
            wire::VarInt::parser(),
            bytes.get(at..).ok_or(Error::Encoding)?,
        )?;
        at = at.checked_add(used).ok_or(Error::Encoding)?;
        let end = at
            .checked_add(usize::try_from(length.value).or(Err(Error::Encoding))?)
            .ok_or(Error::Encoding)?;
        if end > bytes.len() {
            return Err(Error::Encoding);
        }
        Ok((space, at, end))
    }

    /// True when the datagram holds frames for the streams neighbor.
    pub(super) fn receive_datagram(&mut self, bytes: &mut [u8]) -> Result<bool, Error> {
        if !state::sending(self.state) {
            return Ok(false);
        }
        if bytes.len() > wire::MAX_DATAGRAM {
            return Err(Error::Encoding);
        }
        let mut at = 0;
        let mut count = 0usize;
        let mut result = Ok(());
        let mut attributed = false;
        let mut streams = false;
        let datagram_length = bytes.len();
        while at < bytes.len()
            && result.is_ok()
            && count < wire::MAX_COALESCED
            && state::sending(self.state)
        {
            match self.receive_packet(
                bytes.get_mut(at..).ok_or(Error::Encoding)?,
                datagram_length,
                &mut attributed,
                &mut streams,
            ) {
                Ok(used) => at = at.saturating_add(used),
                Err(error) => result = Err(error),
            }
            count = count.saturating_add(1);
        }
        if attributed {
            self.received_bytes = self
                .received_bytes
                .saturating_add(u64::try_from(bytes.len()).or(Err(Error::Capacity))?);
        }
        result.map(|()| streams)
    }

    fn receive_packet(
        &mut self,
        bytes: &mut [u8],
        datagram_length: usize,
        attributed: &mut bool,
        streams: &mut bool,
    ) -> Result<usize, Error> {
        let (space, pn, end) = self.invariant(bytes)?;
        if space == Space::Initial && self.settings.role == Role::Server && datagram_length < 1200 {
            return Err(Error::Encoding);
        }
        if space == Space::Application && self.state == State::Handshaking {
            return Err(Error::Keys);
        }
        if self.state == State::Closing {
            *attributed = true;
            self.close_pending = true;
            return Ok(end);
        }
        let slot = self.space_ref(space)?;
        let key = slot.read.as_ref().ok_or(Error::Keys)?;
        let packet = bytes.get_mut(..end).ok_or(Error::Encoding)?;
        let (number, body) = key.open(self.now, packet, pn, slot.largest)?;
        if !self.authenticated {
            self.authenticated = true;
            self.authenticated_pending = true;
        }
        let (decoded, used) = parse(
            self.now,
            wire::ReadPacket::new(self.settings.local_id.bytes().len()).or(Err(Error::Encoding))?,
            packet,
        )
        .or(Err(Error::Protocol))?;
        if used != end {
            return Err(Error::Protocol);
        }
        if let wire::Packet::Short {
            key_phase: true, ..
        } = decoded
        {
            return Err(Error::Protocol);
        }
        *attributed = true;
        if self.settings.role == Role::Client
            && space == Space::Initial
            && let wire::Packet::Initial { header, .. } = decoded
        {
            self.settings.peer_id =
                Id::new(header.scid.of(packet).ok_or(Error::Encoding)?).or(Err(Error::Encoding))?;
        }
        let slot = self.space_ref(space)?;
        if slot.received.contains(&number) {
            self.space_mut(space)?.ack_pending = true;
            return Ok(end);
        }
        let tag = end.checked_sub(16).ok_or(Error::Encoding)?;
        let eliciting = self.frames(
            space,
            packet.get(body..tag).ok_or(Error::Encoding)?,
            streams,
        )?;
        let capacity = self.settings.sent_capacity.max(1024);
        let slot = self.space_mut(space)?;
        slot.largest = Some(match slot.largest {
            Some(old) => old.max(number),
            None => number,
        });
        if slot.received.len() >= capacity {
            slot.received.remove(0);
        }
        slot.received.try_reserve(1).or(Err(Error::Capacity))?;
        slot.received.push(number);
        slot.received.sort_unstable();
        slot.ack_pending |= eliciting;
        if space == Space::Handshake {
            self.validated = true;
            if self.settings.role == Role::Server && self.space_ref(Space::Initial)?.read.is_some()
            {
                self.discard(Space::Initial)?;
            }
        }
        Ok(end)
    }

    pub(super) fn emit_frame(
        frame: wire::Frame,
        source: &[u8],
        output: &mut [u8],
    ) -> Result<usize, Error> {
        let mut emitter = wire::Frame::emitter(&frame, source).or(Err(Error::Encoding))?;
        let (length, finished) = emitter.emit(output);
        if finished {
            Ok(length)
        } else {
            Err(Error::Capacity)
        }
    }

    fn payload(
        &self,
        space: Space,
        close: bool,
        done: bool,
        probe: bool,
        body_bytes: &mut [u8; 1200],
    ) -> Result<(usize, u64, usize, Option<usize>, usize, bool), Error> {
        let mut body_length = 0usize;
        let mut crypto_offset = 0;
        let mut crypto_length = 0;
        let mut selected = None;
        let mut first_byte = 0;
        let ack_pending = self.space_ref(space)?.ack_pending;
        let mut eliciting = false;
        if close {
            let frame = if self.application_close && space == Space::Application {
                wire::Frame::ApplicationClose(wire::ApplicationClose {
                    error_code: integer(self.error)?,
                    reason: wire::Octets {
                        width: 1,
                        data: Span::EMPTY,
                    },
                })
            } else {
                wire::Frame::ConnectionClose(wire::ConnectionClose {
                    error_code: integer(if self.application_close {
                        12
                    } else {
                        self.error
                    })?,
                    frame_type: integer(0)?,
                    reason: wire::Octets {
                        width: 1,
                        data: Span::EMPTY,
                    },
                })
            };
            body_length = Self::emit_frame(frame, &[], body_bytes)?;
        } else if done {
            body_length = Self::emit_frame(wire::Frame::HandshakeDone([]), &[], body_bytes)?;
            eliciting = true;
        } else if space == Space::Application
            && self.stream_send.is_some()
            && matches!(self.state, State::Active | State::Confirmed)
        {
            body_length = Self::encode_stream(
                self.stream_send.as_ref().ok_or(Error::Protocol)?,
                body_bytes,
            )?;
            eliciting = true;
        } else if self.state != State::Closing {
            let slot = self.space_ref(space)?;
            let mut last_byte = 0;
            for (at, transmit) in slot.transmit.iter().enumerate() {
                if selected.is_none()
                    && let Some((start, end)) = transmit.pending()
                {
                    selected = Some(at);
                    first_byte = start;
                    last_byte = end;
                }
            }
            if let Some(at) = selected {
                let transmit = slot.transmit.get(at).ok_or(Error::Capacity)?;
                let end = last_byte;
                crypto_length = end.checked_sub(first_byte).ok_or(Error::Capacity)?;
                crypto_offset = transmit
                    .offset
                    .checked_add(u64::try_from(first_byte).or(Err(Error::Capacity))?)
                    .ok_or(Error::Capacity)?;
                let data = transmit
                    .bytes
                    .as_ref()
                    .get(first_byte..end)
                    .ok_or(Error::Capacity)?;
                body_length = Self::emit_frame(
                    wire::Frame::Crypto(wire::Crypto {
                        offset: integer(crypto_offset)?,
                        data: wire::Octets {
                            width: integer(u64::try_from(data.len()).or(Err(Error::Capacity))?)?
                                .width,
                            data: span(0, data.len())?,
                        },
                    }),
                    data,
                    body_bytes,
                )?;
                eliciting = true;
            } else if probe {
                body_length = Self::emit_frame(wire::Frame::Ping([]), &[], body_bytes)?;
                eliciting = true;
            }
        }
        if ack_pending && !close {
            let slot = self.space_ref(space)?;
            if let Some(largest) = slot.received.last().copied() {
                let mut low = largest;
                for number in slot.received.iter().rev().skip(1) {
                    if Some(*number) == low.checked_sub(1) {
                        low = *number;
                    }
                }
                let ack = wire::Frame::Ack(wire::Ack {
                    head: wire::AckHead {
                        largest: integer(largest)?,
                        delay: integer(0)?,
                        count: integer(0)?,
                        first_range: integer(largest.checked_sub(low).ok_or(Error::Encoding)?)?,
                    },
                    ranges: List::new(Span::EMPTY, 0),
                });
                body_length = body_length
                    .checked_add(Self::emit_frame(
                        ack,
                        &[],
                        body_bytes.get_mut(body_length..).ok_or(Error::Capacity)?,
                    )?)
                    .ok_or(Error::Capacity)?;
            }
        }

        Ok((
            body_length,
            crypto_offset,
            crypto_length,
            selected,
            first_byte,
            eliciting,
        ))
    }

    fn protect(
        &mut self,
        space: Space,
        buffer: &mut B,
        body_bytes: &[u8],
    ) -> Result<(u64, usize), Error> {
        let slot = self.space_mut(space)?;
        let (number, next) = state::reserve(slot.next).ok_or(Error::Exhausted)?;
        slot.next = next;
        let destination = self.settings.peer_id.bytes();
        let local = self.settings.local_id.bytes();
        let token = if space == Space::Initial {
            match self.initial_token.as_ref() {
                Some(token) => token.as_ref(),
                None => &[][..],
            }
        } else {
            &[][..]
        };
        let mut source = [0u8; 2400];
        let dcid = span(0, destination.len())?;
        let scid = span(dcid.end, local.len())?;
        let token_span = span(scid.end, token.len())?;
        source
            .get_mut(dcid.start..dcid.end)
            .ok_or(Error::Capacity)?
            .copy_from_slice(destination);
        source
            .get_mut(scid.start..scid.end)
            .ok_or(Error::Capacity)?
            .copy_from_slice(local);
        source
            .get_mut(token_span.start..token_span.end)
            .ok_or(Error::Capacity)?
            .copy_from_slice(token);
        let token_length = integer(u64::try_from(token.len()).or(Err(Error::Capacity))?)?;
        let pn_offset = if space == Space::Application {
            1usize.checked_add(destination.len())
        } else {
            9usize
                .checked_add(destination.len())
                .and_then(|n| n.checked_add(local.len()))
                .and_then(|n| {
                    if space == Space::Initial {
                        n.checked_add(usize::from(token_length.width))
                            .and_then(|n| n.checked_add(token.len()))
                    } else {
                        Some(n)
                    }
                })
        }
        .ok_or(Error::Capacity)?;
        let body_start = pn_offset.checked_add(4).ok_or(Error::Capacity)?;
        let payload_length = 1200usize.checked_sub(body_start).ok_or(Error::Capacity)?;
        let plaintext_length = payload_length.checked_sub(16).ok_or(Error::Capacity)?;
        if body_bytes.len() > plaintext_length {
            return Err(Error::Capacity);
        }
        let payload = span(token_span.end, payload_length)?;
        let frame_end = payload
            .start
            .checked_add(body_bytes.len())
            .ok_or(Error::Capacity)?;
        source
            .get_mut(payload.start..frame_end)
            .ok_or(Error::Capacity)?
            .copy_from_slice(body_bytes);
        let header = wire::LongFields {
            version: self.settings.version,
            dcid,
            scid,
        };
        let number_field = wire::PacketNumber {
            value: number as u32,
            len: 4,
        };
        let length = integer(
            u64::try_from(payload_length.checked_add(4).ok_or(Error::Capacity)?)
                .or(Err(Error::Capacity))?,
        )?;
        let packet = match space {
            Space::Initial => wire::Packet::Initial {
                header,
                token: wire::Octets {
                    width: token_length.width,
                    data: token_span,
                },
                length,
                number: number_field,
                payload,
            },
            Space::Handshake => wire::Packet::Handshake {
                header,
                length,
                number: number_field,
                payload,
            },
            Space::Application => wire::Packet::Short {
                spin: false,
                key_phase: false,
                dcid,
                number: number_field,
                payload,
            },
        };
        let mut emitter = packet.emitter(&source).or(Err(Error::Encoding))?;
        let (length, finished) =
            emitter.emit(buffer.as_mut().get_mut(..1200).ok_or(Error::Capacity)?);
        if !finished || length != 1200 {
            return Err(Error::Capacity);
        }
        self.space_mut(space)?
            .write
            .as_mut()
            .ok_or(Error::Keys)?
            .seal(
                number,
                buffer.as_mut().get_mut(..length).ok_or(Error::Capacity)?,
                pn_offset,
                body_start,
            )?;

        Ok((number, length))
    }

    fn build(&mut self, space: Space, buffer: &mut B) -> Result<Option<usize>, Error> {
        if !state::sending(self.state) || self.space_ref(space)?.write.is_none() {
            return Ok(None);
        }
        if buffer.as_ref().len() < 1200 {
            return Err(Error::Capacity);
        }
        if self.settings.role == Role::Server
            && !self.validated
            && self.sent_bytes.saturating_add(1200) > self.received_bytes.saturating_mul(3)
        {
            return Ok(None);
        }
        let probe = self.probe == Some(space);
        if self.state != State::Closing
            && (self.sent.len() >= self.settings.sent_capacity
                || !probe && self.in_flight.saturating_add(1200) > self.window)
        {
            return Ok(None);
        }
        let mut body_bytes = [0u8; 1200];
        let close = self.state == State::Closing && self.close_pending;
        let done = self.done_pending && space == Space::Application;
        let (body_length, crypto_offset, crypto_length, selected, first_byte, eliciting) =
            self.payload(space, close, done, probe, &mut body_bytes)?;
        if body_length == 0 {
            return Ok(None);
        }
        if !close {
            self.sent.try_reserve(1).or(Err(Error::Capacity))?;
        }
        let (number, length) = self.protect(
            space,
            buffer,
            body_bytes.get(..body_length).ok_or(Error::Capacity)?,
        )?;
        if let Some(at) = selected {
            let transmit = self
                .space_mut(space)?
                .transmit
                .get_mut(at)
                .ok_or(Error::Capacity)?;
            let end = first_byte
                .checked_add(crypto_length)
                .ok_or(Error::Capacity)?;
            for byte in transmit
                .sent
                .get_mut(first_byte..end)
                .ok_or(Error::Capacity)?
            {
                *byte = true;
            }
        }
        if !close {
            self.sent.push(Sent {
                space,
                number,
                bytes: 1200,
                offset: crypto_offset,
                length: crypto_length,
                eliciting,
                done,
                reported: false,
                acknowledged: false,
                ack_reported: false,
                frame: if space == Space::Application && crypto_length == 0 && !done {
                    self.stream_send.take()
                } else {
                    None
                },
                feedback: None,
            });
        }
        self.sent_bytes = self.sent_bytes.saturating_add(1200);
        if !close {
            self.in_flight = self.in_flight.saturating_add(1200);
        }
        self.space_mut(space)?.ack_pending = false;
        if close {
            self.close_pending = false;
        }
        if done {
            self.done_pending = false;
        }
        if probe {
            self.probe = None;
        }
        if space == Space::Handshake
            && self.settings.role == Role::Client
            && self.space_ref(Space::Initial)?.write.is_some()
        {
            self.discard(Space::Initial)?;
        }
        Ok(Some(length))
    }
}

impl<B: AsRef<[u8]> + AsMut<[u8]> + Clone, A: Aead, H: Hash> Gives<Result<Datagram<B>, Error>>
    for Connection<B, A, H>
{
    fn rows(&self) -> usize {
        self.spaces.len()
    }
    fn give(&mut self, at: usize) -> Option<Result<Datagram<B>, Error>> {
        let last = self.spaces.len().checked_sub(1)?;
        let space = space_at(last.checked_sub(at)?)?;
        let mut buffer = self.network_buffer.take()?;
        match self.build(space, &mut buffer) {
            Ok(Some(length)) => Some(Ok(Datagram {
                bytes: buffer,
                length,
            })),
            Ok(None) => {
                self.network_buffer = Some(buffer);
                None
            }
            Err(error) => {
                self.network_buffer = Some(buffer);
                Some(Err(error))
            }
        }
    }
}

impl<B: AsRef<[u8]> + AsMut<[u8]> + Clone, A: Aead, H: Hash> Source<Datagram<B>>
    for Connection<B, A, H>
{
    fn next(&mut self) -> Option<Datagram<B>> {
        if self.network_buffer.is_none() {
            return None;
        }
        let (_, result) = sweep::<Result<Datagram<B>, Error>, _>(self, 0)?;
        match result {
            Ok(datagram) => Some(datagram),
            Err(error) => {
                self.fail(error);
                None
            }
        }
    }
}

pub(super) fn parse<P: Parse>(
    now: Time,
    mut parser: P,
    bytes: &[u8],
) -> Result<(P::Out, usize), Error> {
    let mut piece = Piece::new(bytes);
    parser.step(now, &mut piece);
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

impl<B: AsRef<[u8]> + AsMut<[u8]>, A: Aead, H: Hash> Connection<B, A, H> {
    pub(super) fn check_parameters(&self, bytes: &[u8]) -> Result<u8, Error> {
        let mut at = 0usize;
        let mut exponent = 3u8;
        let mut source_id = false;
        let mut original_id = false;
        let mut retry_id = false;
        let mut identifiers = Vec::new();
        while at < bytes.len() {
            let rest = bytes.get(at..).ok_or(Error::TransportParameter)?;
            let (parameter, used) = parse(self.now, wire::TransportParameter::parser(), rest)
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
}

impl<B: AsRef<[u8]> + AsMut<[u8]> + Clone, A: Aead, H: Hash> Connection<B, A, H> {
    pub(super) fn frames(
        &mut self,
        space: Space,
        bytes: &[u8],
        streams: &mut bool,
    ) -> Result<bool, Error> {
        let mut at = 0;
        let mut eliciting = false;
        let mut result = Ok(());
        while at < bytes.len() && result.is_ok() && state::receiving(self.state) {
            let remaining = bytes.get(at..).ok_or(Error::Encoding)?;
            match parse(self.now, wire::Frame::parser(), remaining) {
                Ok((frame, used)) if used > 0 => {
                    eliciting |= !matches!(
                        frame,
                        wire::Frame::Padding(_)
                            | wire::Frame::Ack(_)
                            | wire::Frame::AckEcn(_)
                            | wire::Frame::ConnectionClose(_)
                            | wire::Frame::ApplicationClose(_)
                    );
                    result = self.frame(space, frame, remaining, streams);
                    at = at.checked_add(used).ok_or(Error::Encoding)?;
                }
                _ => result = Err(Error::Encoding),
            }
        }
        result?;
        Ok(eliciting)
    }
}

impl<B: AsRef<[u8]> + AsMut<[u8]> + Clone, A: Aead, H: Hash> Connection<B, A, H> {
    pub(super) fn encode_stream(frame: &Frame<B>, output: &mut [u8]) -> Result<usize, Error> {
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

    pub(super) fn stream_frame(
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
            payload.skip(skip);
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

    pub(super) fn pull_stream(&mut self, bytes: &Piece<B>) -> Result<Option<Frame<B>>, Error> {
        let mut packet_at = 0usize;
        while packet_at < bytes.len() {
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
            let at = self
                .stream_cursor
                .max(packet_at.checked_add(body).ok_or(Error::Encoding)?);
            if space == Space::Application {
                if let Some(frame) = self.pull_frames(bytes, at, tag)? {
                    return Ok(Some(frame));
                }
            }
            packet_at = packet_at.checked_add(end).ok_or(Error::Encoding)?;
        }
        Ok(None)
    }

    fn pull_frames(
        &mut self,
        bytes: &Piece<B>,
        mut at: usize,
        tag: usize,
    ) -> Result<Option<Frame<B>>, Error> {
        while at < tag {
            let (frame, used) = parse(
                self.now,
                wire::Frame::parser(),
                bytes.as_ref().get(at..tag).ok_or(Error::Encoding)?,
            )?;
            if used == 0 {
                return Err(Error::Encoding);
            }
            self.stream_cursor = at.checked_add(used).ok_or(Error::Encoding)?;
            if let Some(frame) = Self::stream_frame(frame, bytes, at)? {
                return Ok(Some(frame));
            }
            at = self.stream_cursor;
        }
        Ok(None)
    }
}
