//! UDP headers after RFC 768. Payload and pseudo-header checksums belong to the caller.
use fictionet_codec::emit::PutArray;
use fictionet_codec::parse::Bytewise;
use fictionet_codec::view::{Name, Place, Value, View};
use fictionet_codec::{Fed, Parse};
use fictionet_core::{SM, Source, Time};

pub const HEADER_LEN: usize = 8;
pub const MAX_PAYLOAD: u16 = u16::MAX - 8;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Error {
    Cut,
    Length,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Header {
    pub source: u16,
    pub destination: u16,
    pub payload_length: u16,
    pub checksum: u16,
}
impl Header {
    pub const fn parser() -> ReadHeader {
        ReadHeader {
            value: Self {
                source: 0,
                destination: 0,
                payload_length: 0,
                checksum: 0,
            },
            at: 0,
            done: false,
            out: None,
        }
    }
    pub fn emitter(&self) -> Result<PutArray<HEADER_LEN>, Error> {
        let length = self.payload_length.checked_add(8).ok_or(Error::Length)?;
        let [s0, s1] = self.source.to_be_bytes();
        let [d0, d1] = self.destination.to_be_bytes();
        let [l0, l1] = length.to_be_bytes();
        let [c0, c1] = self.checksum.to_be_bytes();
        Ok(PutArray::new([s0, s1, d0, d1, l0, l1, c0, c1]))
    }
}
pub struct ReadHeader {
    value: Header,
    at: u8,
    done: bool,
    out: Option<Result<Fed<Header>, Error>>,
}
impl ReadHeader {
    fn advance_byte(&mut self, byte: u8) -> Result<(), Error> {
        match self.at {
            0..=1 => self.value.source = (self.value.source << 8) | u16::from(byte),
            2..=3 => self.value.destination = (self.value.destination << 8) | u16::from(byte),
            4..=5 => self.value.payload_length = (self.value.payload_length << 8) | u16::from(byte),
            6..=7 => self.value.checksum = (self.value.checksum << 8) | u16::from(byte),
            _ => return Err(Error::Length),
        }
        self.at = self.at.checked_add(1).ok_or(Error::Length)?;
        if usize::from(self.at) == HEADER_LEN {
            self.value.payload_length = self
                .value
                .payload_length
                .checked_sub(8)
                .ok_or(Error::Length)?;
            self.done = true;
            self.out = Some(Ok(Fed::Last(self.value)));
        }
        Ok(())
    }
}
impl Bytewise for ReadHeader {
    fn full(&self) -> bool {
        (self.done) || self.out.is_some()
    }

    fn byte(&mut self, byte: u8) {
        if self.full() {
            return;
        }
        if let Err(error) = self.advance_byte(byte) {
            self.done = true;
            self.out = Some(Err(error));
        }
    }
}
impl SM<u8> for ReadHeader {
    fn step<I: Source<u8>>(&mut self, now: Time, inputs: &mut I) -> Option<Time> {
        fictionet_codec::parse::pull(self, now, inputs)
    }
}
impl Source<Result<Fed<Header>, Error>> for ReadHeader {
    fn next(&mut self) -> Option<Result<Fed<Header>, Error>> {
        self.out.take()
    }
}
impl Parse for ReadHeader {
    type Out = Header;
    type Error = Error;
    fn end(&mut self) -> Result<(), Error> {
        if self.done || self.at == 0 {
            Ok(())
        } else {
            Err(Error::Cut)
        }
    }
    fn reset(&mut self) {
        *self = Header::parser();
    }
    fn show<V: View>(&self, found: &Header, place: Place<'_>, view: &mut V) {
        view.open(Name::Is("udp"), place.at);
        for (name, number) in [
            ("source", found.source),
            ("destination", found.destination),
            ("payload_length", found.payload_length),
            ("checksum", found.checksum),
        ] {
            view.field(Name::Is(name), place.at, Value::Number(u128::from(number)));
        }
        view.close();
    }
}
#[cfg(test)]
mod tests {
    use super::*;
    use crate::drive::{emit_in, same_however_cut};
    use fictionet_core::Piece;
    #[test]
    fn lengths_and_fields_round_trip_at_every_cut_leaving_payload() -> Result<(), Error> {
        for payload_length in [0, 1, 4096, MAX_PAYLOAD] {
            for checksum in [0, 17, u16::MAX] {
                let header = Header {
                    source: 53,
                    destination: u16::MAX,
                    payload_length,
                    checksum,
                };
                let bytes = emit_in(header.emitter()?, 1);
                let theirs =
                    etherparse::UdpHeaderSlice::from_slice(&bytes).map_err(|_| Error::Length)?;
                assert!(theirs.length() == payload_length.saturating_add(8));
                assert!(theirs.source_port() == header.source && theirs.checksum() == checksum);
                assert!(
                    same_however_cut(Header::parser, &bytes)?
                        .into_iter()
                        .all(|fed| fed.found() == header)
                );
                for cut in 1..bytes.len() {
                    let mut parser = Header::parser();
                    parser.step(
                        Time(0),
                        &mut Piece::new(bytes.get(..cut).ok_or(Error::Length)?),
                    );
                    assert!(parser.end().is_err());
                }
                let mut joined = bytes;
                joined.extend([42; 9]);
                let mut piece = Piece::new(joined);
                let mut parser = Header::parser();
                parser.step(Time(0), &mut piece);
                let left = piece.len();
                parser.step(Time(1), &mut piece);
                assert!(left == 9 && piece.len() == left);
            }
        }
        Ok(())
    }
    #[test]
    fn lengths_cannot_underflow_or_overflow() -> Result<(), Error> {
        for length in 0u16..8 {
            let [hi, lo] = length.to_be_bytes();
            assert!(same_however_cut(Header::parser, &[0, 0, 0, 0, hi, lo, 0, 0]).is_err());
        }
        let header = Header {
            source: 0,
            destination: 0,
            payload_length: u16::MAX,
            checksum: 0,
        };
        assert!(header.emitter().is_err());
        Ok(())
    }
}
