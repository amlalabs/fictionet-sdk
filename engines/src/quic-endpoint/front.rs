use super::*;
use fictionet_codec::{Fed, Parse};
use fictionet_protocols::quic::{Packet, ReadPacket, route::ReadRoute};

pub(super) fn decode(bytes: &[u8]) -> Result<Route, Error> {
    let mut parser = ReadRoute::new(8).or(Err(Error::Encoding))?;
    parser.step(Time(0), &mut Piece::new(bytes));
    match parser.next() {
        Some(Ok(Fed::Last(route))) => Ok(route),
        _ => Err(Error::Encoding),
    }
}

pub(super) fn put(out: &mut [u8], at: &mut usize, bytes: &[u8]) -> Result<(), Error> {
    let end = at.checked_add(bytes.len()).ok_or(Error::Encoding)?;
    let Some(target) = out.get_mut(*at..end) else {
        return Err(Error::Encoding);
    };
    target.copy_from_slice(bytes);
    *at = end;
    Ok(())
}

impl<B: AsRef<[u8]>, A: Aead, H: Hash, R: Random, T: Timers<usize>> Endpoint<B, A, H, R, T> {
    pub(super) fn receive(&mut self, datagram: Datagram<B>) -> Result<(), Error> {
        if datagram.bytes.is_empty() || datagram.bytes.len() > 65_527 {
            return Err(Error::Encoding);
        }
        if let Some(at) = self.reset_match(&datagram) {
            self.drain(at);
            return Ok(());
        }
        let route = decode(datagram.bytes.as_ref())?;
        if let Some(at) = self.route(route, &datagram) {
            let slot = self.slots.get(at).ok_or(Error::Capacity)?;
            let restarted = if slot.client {
                if slot.identity.peer != datagram.peer || slot.restart {
                    return Err(Error::Encoding);
                }
                self.client_control(at, route, &datagram)?
            } else {
                false
            };
            self.receive_known(at, route, datagram, restarted)
        } else {
            self.received(route, datagram)
        }
    }

    fn client_control(
        &mut self,
        at: usize,
        route: Route,
        datagram: &Datagram<B>,
    ) -> Result<bool, Error> {
        let slot = self.slots.get(at).copied().ok_or(Error::Capacity)?;
        let identity = slot.identity;
        let kind = (route.first >> 4) & 3;
        let retry = route.first & 128 != 0
            && ((route.version == VERSION_1 && kind == 3)
                || (route.version == VERSION_2 && kind == 0));
        if route.version != 0 && !retry {
            return Ok(false);
        }
        if slot.authenticated || identity.retried || slot.restart {
            return Err(Error::Encoding);
        }
        let bytes = datagram.bytes.as_ref();
        let source = route.source.of(bytes).ok_or(Error::Encoding)?;
        let peer_id;
        let version;
        if retry {
            if route.version != identity.version || source == identity.initial_id.bytes() {
                return Err(Error::Encoding);
            }
            let end = bytes.len().checked_sub(16).ok_or(Error::Encoding)?;
            if end <= route.end {
                return Err(Error::Encoding);
            }
            let (key, nonce) = retry_parameters(identity.version)?;
            let mut pseudo = [0u8; 65_548];
            let mut length = 0;
            put(&mut pseudo, &mut length, &[identity.original_id.length])?;
            put(&mut pseudo, &mut length, identity.original_id.bytes())?;
            put(
                &mut pseudo,
                &mut length,
                bytes.get(..end).ok_or(Error::Encoding)?,
            )?;
            let mut empty = [];
            let tag = bytes
                .get(end..)
                .ok_or(Error::Encoding)?
                .try_into()
                .or(Err(Error::Encoding))?;
            A::new(&key)
                .or(Err(Error::Crypto))?
                .open(
                    &nonce,
                    pseudo.get(..length).ok_or(Error::Encoding)?,
                    &mut empty,
                    tag,
                )
                .or(Err(Error::Crypto))?;
            peer_id = Id::new(source)?;
            version = identity.version;
        } else {
            if slot.negotiated || source != identity.initial_id.bytes() {
                return Err(Error::Encoding);
            }
            let mut parser = ReadPacket::new(8).or(Err(Error::Encoding))?;
            parser.step(Time(0), &mut Piece::new(bytes));
            parser.end().or(Err(Error::Encoding))?;
            let Some(Ok(Fed::Last(Packet::VersionNegotiation { versions, .. }))) = parser.next()
            else {
                return Err(Error::Encoding);
            };
            let mut selected = None;
            let mut current = false;
            for offered in versions.items(bytes) {
                let offered = offered.value;
                current |= offered == identity.version;
                if matches!(offered, VERSION_1 | VERSION_2) && selected.is_none() {
                    selected = Some(offered);
                }
            }
            if current {
                return Err(Error::Encoding);
            }
            version = selected.ok_or(Error::Encoding)?;
            let mut fresh = [0; 8];
            self.random.fill(&mut fresh);
            peer_id = Id::new(&fresh)?;
        }
        let slot = self.slots.get_mut(at).ok_or(Error::Capacity)?;
        slot.identity.version = version;
        slot.identity.peer_id = peer_id;
        slot.identity.initial_id = peer_id;
        slot.identity.retried = retry;
        if !retry {
            slot.identity.original_id = peer_id;
            slot.negotiated = true;
        }
        slot.restart = true;
        if let Some(send) = self.send.get_mut(at) {
            *send = None;
        }
        Ok(true)
    }

    pub(super) fn control(&mut self, at: usize) -> Result<Option<NetworkOutput<B>>, Error> {
        let slot = self.slots.get(at).copied().ok_or(Error::Capacity)?;
        let state = slot.state;
        let identity = slot.identity;
        let mut bytes = [0; 544];
        let mut length = 0usize;
        let mut peer = identity.peer;
        match state {
            State::Retry => {
                let first = if identity.version == VERSION_1 {
                    0xf0
                } else {
                    0xc0
                };
                put(&mut bytes, &mut length, &[first])?;
                put(&mut bytes, &mut length, &identity.version.to_be_bytes())?;
                put(&mut bytes, &mut length, &[identity.peer_id.length])?;
                put(&mut bytes, &mut length, identity.peer_id.bytes())?;
                put(&mut bytes, &mut length, &[8])?;
                put(&mut bytes, &mut length, &identity.conn.0.to_be_bytes())?;
                put(&mut bytes, &mut length, &slot.token)?;
                let mut pseudo = [0; 128];
                let mut used = 0;
                put(&mut pseudo, &mut used, &[identity.original_id.length])?;
                put(&mut pseudo, &mut used, identity.original_id.bytes())?;
                put(
                    &mut pseudo,
                    &mut used,
                    bytes.get(..length).ok_or(Error::Encoding)?,
                )?;
                let (key, nonce) = retry_parameters(identity.version)?;
                let mut tag = [0; 16];
                let mut empty = [0u8; 0];
                A::new(&key)
                    .or(Err(Error::Crypto))?
                    .seal(
                        &nonce,
                        pseudo.get(..used).ok_or(Error::Encoding)?,
                        &mut empty,
                        &mut tag,
                    )
                    .or(Err(Error::Crypto))?;
                put(&mut bytes, &mut length, &tag)?;
            }
            State::Negotiation => {
                let datagram = self
                    .received
                    .get(at)
                    .ok_or(Error::Capacity)?
                    .as_ref()
                    .ok_or(Error::Encoding)?;
                peer = datagram.peer;
                let wire = datagram.bytes.as_ref();
                let route = decode(wire)?;
                let dcid = route.destination.of(wire).ok_or(Error::Encoding)?;
                let scid = route.source.of(wire).ok_or(Error::Encoding)?;
                let mut random = [0];
                self.random.fill(&mut random);
                put(
                    &mut bytes,
                    &mut length,
                    &[128 | random.first().copied().ok_or(Error::Encoding)?],
                )?;
                put(&mut bytes, &mut length, &0u32.to_be_bytes())?;
                put(
                    &mut bytes,
                    &mut length,
                    &[u8::try_from(scid.len()).or(Err(Error::Encoding))?],
                )?;
                put(&mut bytes, &mut length, scid)?;
                put(
                    &mut bytes,
                    &mut length,
                    &[u8::try_from(dcid.len()).or(Err(Error::Encoding))?],
                )?;
                put(&mut bytes, &mut length, dcid)?;
                put(&mut bytes, &mut length, &VERSION_1.to_be_bytes())?;
                put(&mut bytes, &mut length, &VERSION_2.to_be_bytes())?;
            }
            State::Reset => {
                length = slot.trigger_length.saturating_sub(1).min(43);
                let id = identity.original_id;
                let token = self.reset_token(id.bytes())?;
                let prefix = length.checked_sub(16).ok_or(Error::Encoding)?;
                let Some(prefix_bytes) = bytes.get_mut(..prefix) else {
                    return Err(Error::Encoding);
                };
                self.random.fill(prefix_bytes);
                let Some(first) = bytes.first_mut() else {
                    return Err(Error::Encoding);
                };
                *first = (*first & 63) | 64;
                let mut position = prefix;
                put(&mut bytes, &mut position, &token)?;
            }
            _ => return Ok(None),
        }
        self.advance(at, Signal::Sent);
        Ok(Some(NetworkOutput::Control {
            peer,
            bytes,
            length,
        }))
    }
}

impl<B: AsRef<[u8]>, A: Aead, H: Hash, R: Random, T: Timers<usize>> Gives<ConnectionOutput<B>>
    for Endpoint<B, A, H, R, T>
{
    fn rows(&self) -> usize {
        self.slots.len()
    }
    fn give(&mut self, at: usize) -> Option<ConnectionOutput<B>> {
        let mut output = None;
        if let Some(slot) = self.slots.get(at).copied() {
            let state = slot.state;
            let reset_reported = slot.reset_reported;
            if state == State::Active {
                if slot.restart {
                    let mut datagram = self.received.get_mut(at)?.take()?;
                    let route = decode(datagram.bytes.as_ref()).ok()?;
                    let (start, length) = if route.version == 0 {
                        (0, 0)
                    } else {
                        let tag = datagram.bytes.len().checked_sub(16)?;
                        (route.end, tag.checked_sub(route.end)?)
                    };
                    for _ in 0..start {
                        let _ = Source::<u8>::next(&mut datagram.bytes);
                    }
                    datagram.bytes.truncate(length);
                    self.slots.get_mut(at)?.restart = false;
                    output = Some(ConnectionOutput::Restart {
                        conn: slot.identity.conn,
                        version: slot.identity.version,
                        peer_id: slot.identity.peer_id,
                        token: datagram.bytes,
                    });
                } else if let Some(received) = self.received.get_mut(at)
                    && let Some(datagram) = received.take()
                {
                    output = Some(ConnectionOutput::Datagram {
                        conn: slot.identity.conn,
                        datagram,
                    });
                }
            } else if state == State::Draining && !reset_reported {
                if let Some(slot) = self.slots.get_mut(at) {
                    slot.reset_reported = true;
                }
                output = Some(ConnectionOutput::Reset {
                    conn: slot.identity.conn,
                });
            }
        }

        output
    }
}
