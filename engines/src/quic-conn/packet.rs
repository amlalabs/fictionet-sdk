use super::*;
use fictionet_codec::layout::List;
use fictionet_core::FromIter;

pub(super) struct Keys<A: Aead> {
    sealed_out: Option<Result<(), Error>>,
    opened_out: Option<Result<(u64, usize), Error>>,
    cipher: A,
    iv: [u8; 12],
    header: [u8; 16],
    sealed: u64,
}

impl<A: Aead> Keys<A> {
    pub(super) fn new<H: Hash>(version: quic::Version, secret: &H::Out) -> Result<Self, Error> {
        let (key, iv, header) = quic::packet_keys::<H, 16>(version, secret).or(Err(Error::Keys))?;
        Ok(Self {
            sealed_out: None,
            opened_out: None,
            cipher: A::new(&key).or(Err(Error::Keys))?,
            iv,
            header,
            sealed: 0,
        })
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

    pub(super) fn receive_datagram(&mut self, bytes: &mut [u8]) -> Result<(), Error> {
        if !state::sending(self.state) {
            return Ok(());
        }
        if bytes.len() > wire::MAX_DATAGRAM {
            return Err(Error::Encoding);
        }
        let mut at = 0;
        let mut count = 0usize;
        let mut result = Ok(());
        let mut attributed = false;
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
        result
    }

    fn receive_packet(
        &mut self,
        bytes: &mut [u8],
        datagram_length: usize,
        attributed: &mut bool,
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
        let slot = self.space_mut(space)?;
        let largest = slot.largest;
        let key = slot.read.as_mut().ok_or(Error::Keys)?;
        let packet = bytes.get_mut(..end).ok_or(Error::Encoding)?;
        key.step(
            Time(0),
            &mut FromIter(core::iter::once((&mut *packet, pn, largest))),
        );
        let (number, body) =
            Source::<Result<(u64, usize), Error>>::next(key).ok_or(Error::Keys)??;
        if !self.authenticated {
            self.authenticated = true;
            self.authenticated_pending = true;
        }
        let (decoded, used) = parse(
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
        let eliciting = self.frames(space, packet.get(body..tag).ok_or(Error::Encoding)?)?;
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
        let mut body_length = 0usize;
        let mut crypto_offset = 0;
        let mut crypto_length = 0;
        let mut selected = None;
        let mut first_byte = 0;
        let close = self.state == State::Closing && self.close_pending;
        let done = self.done_pending && space == Space::Application;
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
            body_length = Self::emit_frame(frame, &[], &mut body_bytes)?;
        } else if done {
            body_length = Self::emit_frame(wire::Frame::HandshakeDone([]), &[], &mut body_bytes)?;
            eliciting = true;
        } else if space == Space::Application
            && self.stream_send.is_some()
            && matches!(self.state, State::Active | State::Confirmed)
        {
            body_length = Self::encode_stream(
                self.stream_send.as_ref().ok_or(Error::Protocol)?,
                &mut body_bytes,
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
                    &mut body_bytes,
                )?;
                eliciting = true;
            } else if probe {
                body_length = Self::emit_frame(wire::Frame::Ping([]), &[], &mut body_bytes)?;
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
        if body_length == 0 {
            return Ok(None);
        }
        if !close {
            self.sent.try_reserve(1).or(Err(Error::Capacity))?;
        }
        let slot = self.space_mut(space)?;
        let (number, next) = state::reserve(slot.next).ok_or(Error::Exhausted)?;
        slot.next = next;
        let destination = self.settings.peer_id.bytes();
        let local = self.settings.local_id.bytes();
        let token = if space == Space::Initial {
            match &self.initial_token {
                Some(token) => token.as_ref(),
                None => &[],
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
        if body_length > plaintext_length {
            return Err(Error::Capacity);
        }
        let payload = span(token_span.end, payload_length)?;
        let frame_end = payload
            .start
            .checked_add(body_length)
            .ok_or(Error::Capacity)?;
        source
            .get_mut(payload.start..frame_end)
            .ok_or(Error::Capacity)?
            .copy_from_slice(body_bytes.get(..body_length).ok_or(Error::Capacity)?);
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
        let key = self.space_mut(space)?.write.as_mut().ok_or(Error::Keys)?;
        key.step(
            Time(0),
            &mut FromIter(core::iter::once((
                number,
                buffer.as_mut().get_mut(..length).ok_or(Error::Capacity)?,
                pn_offset,
                body_start,
            ))),
        );
        Source::<Result<(), Error>>::next(key).ok_or(Error::Keys)??;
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

impl<B: AsRef<[u8]> + AsMut<[u8]> + Clone, A: Aead, H: Hash> Source<Datagram<B>>
    for Connection<B, A, H>
{
    fn next(&mut self) -> Option<Datagram<B>> {
        let mut buffer = self.network_buffer.take()?;
        let mut output = None;
        let mut result = Ok(());
        for space in [Space::Application, Space::Handshake, Space::Initial] {
            if output.is_none() && result.is_ok() {
                match self.build(space, &mut buffer) {
                    Ok(length) => output = length,
                    Err(error) => result = Err(error),
                }
            }
        }
        match (result, output) {
            (Ok(()), Some(length)) => Some(Datagram {
                bytes: buffer,
                length,
            }),
            (result, _) => {
                self.network_buffer = Some(buffer);
                if let Err(error) = result {
                    self.fail(error);
                }
                None
            }
        }
    }
}

impl<'a, A: Aead> SM<(u64, &'a mut [u8], usize, usize)> for Keys<A> {
    fn step<I: Source<(u64, &'a mut [u8], usize, usize)>>(
        &mut self,
        now: Time,
        inputs: &mut I,
    ) -> Option<Time> {
        if self.sealed_out.is_some() || self.opened_out.is_some() {
            return None;
        }
        let (number, bytes, pn, body) = inputs.next()?;
        self.sealed_out = Some((|| {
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
        })());
        Some(now)
    }
}
impl<'a, A: Aead> SM<(&'a mut [u8], usize, Option<u64>)> for Keys<A> {
    fn step<I: Source<(&'a mut [u8], usize, Option<u64>)>>(
        &mut self,
        now: Time,
        inputs: &mut I,
    ) -> Option<Time> {
        if self.sealed_out.is_some() || self.opened_out.is_some() {
            return None;
        }
        let (bytes, pn, largest) = inputs.next()?;
        self.opened_out = Some((|| {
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
        })());
        Some(now)
    }
}
impl<A: Aead> Source<Result<(), Error>> for Keys<A> {
    fn next(&mut self) -> Option<Result<(), Error>> {
        self.sealed_out.take()
    }
}
impl<A: Aead> Source<Result<(u64, usize), Error>> for Keys<A> {
    fn next(&mut self) -> Option<Result<(u64, usize), Error>> {
        self.opened_out.take()
    }
}
