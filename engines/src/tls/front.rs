use super::*;
use fictionet_codec::layout::Layout;
use fictionet_codec::parse::{Fed, Parse};
use fictionet_protocols::tls as wire;

pub(super) fn read<L: Layout<'static>>(now: Time, bytes: &[u8]) -> Result<L::Value, Error> {
    let mut parser = L::parser();
    let mut piece = Piece::new(bytes);
    parser.step(now, &mut piece);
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

pub(super) fn put(bytes: &mut [u8], at: &mut usize, value: &[u8]) -> Result<(), Error> {
    let end = at.checked_add(value.len()).ok_or(Error::Capacity)?;
    bytes
        .get_mut(*at..end)
        .ok_or(Error::Capacity)?
        .copy_from_slice(value);
    *at = end;
    Ok(())
}

pub(super) fn length24(length: usize) -> Result<[u8; 3], Error> {
    let value = u32::try_from(length).or(Err(Error::Capacity))?;
    if value > 0xff_ffff {
        return Err(Error::Capacity);
    }
    let [_, a, b, c] = value.to_be_bytes();
    Ok([a, b, c])
}

pub(super) fn equal(left: &[u8], right: &[u8]) -> bool {
    let mut difference = 0u8;
    for (a, b) in left.iter().zip(right) {
        difference |= a ^ b;
    }
    left.len() == right.len() && difference == 0
}

impl<B: AsRef<[u8]> + AsMut<[u8]>, A: Aead, H: Hash> Tls<B, A, H> {
    pub(super) fn open_record(
        &mut self,
        now: Time,
        bytes: &mut [u8],
    ) -> Result<(u8, usize), Error> {
        let header: [u8; 5] = bytes
            .get(..5)
            .ok_or(Error::DecodeError)?
            .try_into()
            .or(Err(Error::DecodeError))?;
        let record = read::<wire::RecordHeader>(now, &header)?;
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

    fn receive_record(&mut self, now: Time, mut buffer: B) -> Result<(), Error> {
        let bytes = buffer
            .as_mut()
            .get_mut(..self.record_length)
            .ok_or(Error::Capacity)?;
        let (kind, length) = self.open_record(now, bytes)?;
        let record = match kind {
            20 => Record::ChangeCipherSpec,
            21 => {
                let end = length.checked_add(5).ok_or(Error::Capacity)?;
                let alert = read::<wire::Alert>(now, bytes.get(5..end).ok_or(Error::DecodeError)?)?;
                Record::Alert {
                    close: alert.description == 0,
                }
            }
            22 => Record::Handshake { length },
            23 => Record::Application { length },
            _ => return Err(Error::UnexpectedMessage),
        };
        self.received_record(buffer, record)
    }

    pub(super) fn receive(&mut self, now: Time) -> Result<bool, Error> {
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
                        .and_then(|bytes| read::<wire::RecordHeader>(now, bytes))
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
            self.receive_record(now, buffer)?;
        } else {
            self.record = Some(buffer);
        }
        Ok(did)
    }

    pub(super) fn seal(
        &mut self,
        buffer: &mut B,
        kind: u8,
        content_end: usize,
    ) -> Result<usize, Error> {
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

    pub(super) fn network(&mut self) -> Result<Option<Network<B>>, Error> {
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

    pub(super) fn write_handshake(&mut self, mut buffer: B, length: usize) -> Result<(), Error> {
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
        Ok(())
    }
}
