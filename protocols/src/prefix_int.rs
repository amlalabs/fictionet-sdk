//! HPACK and QPACK prefix integers, as specified by RFC 7541 section 5.1.

use fictionet_codec::Emit;
use fictionet_codec::parse::Bytewise;
use fictionet_codec::parse::{Fed, Parse};
use fictionet_codec::view::{Name, Place, Value, View};
use fictionet_core::{SM, Source, Time};

/// The prefix byte followed by at most ten base-128 digits.
pub const MAX_BYTES: usize = 11;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Error {
    Overflow,
    Cut,
    Flags,
}

const fn mask(prefix: u8) -> u8 {
    match prefix {
        0 | 1 => 1,
        2..=7 => (1u8 << prefix).wrapping_sub(1),
        _ => 255,
    }
}

/// Reads a number without retaining its wire bytes.
#[derive(Clone, Copy, Debug)]
pub struct Integer {
    prefix: u8,
    value: u64,
    shift: Option<u8>,
    given: bool,
    out: Option<Result<Fed<u64>, Error>>,
}

impl Integer {
    pub const fn new(prefix: u8) -> Self {
        Self {
            prefix,
            value: 0,
            shift: None,
            given: false,
            out: None,
        }
    }

    fn take(&mut self, byte: u8) -> Result<Option<u64>, Error> {
        let Some(shift) = self.shift else {
            let mask = mask(self.prefix);
            let low = byte & mask;
            self.value = u64::from(low);
            if low != mask {
                self.given = true;
                return Ok(Some(self.value));
            }
            self.shift = Some(0);
            return Ok(None);
        };
        if shift > 63 {
            return Err(Error::Overflow);
        }
        let low = u64::from(byte & 127);
        let placed = low << shift;
        if placed >> shift != low {
            return Err(Error::Overflow);
        }
        let Some(value) = self.value.checked_add(placed) else {
            return Err(Error::Overflow);
        };
        self.value = value;
        if byte & 128 == 0 {
            self.given = true;
            return Ok(Some(value));
        }
        self.shift = Some(shift.saturating_add(7));
        Ok(None)
    }
}

impl Bytewise for Integer {
    fn full(&self) -> bool {
        (self.given) || self.out.is_some()
    }

    fn byte(&mut self, byte: u8) {
        if self.full() {
            return;
        }

        match self.take(byte) {
            Ok(None) => {}
            Ok(Some(value)) => {
                self.out = Some(Ok(Fed::Last(value)));
                return;
            }
            Err(error) => {
                self.given = true;
                self.out = Some(Err(error));
                return;
            }
        }
    }
}
impl SM<u8> for Integer {
    fn step<I: Source<u8>>(&mut self, now: Time, inputs: &mut I) -> Option<Time> {
        fictionet_codec::parse::pull(self, now, inputs)
    }
}

impl Source<Result<Fed<u64>, Error>> for Integer {
    fn next(&mut self) -> Option<Result<Fed<u64>, Error>> {
        self.out.take()
    }
}

impl Parse for Integer {
    type Out = u64;
    type Error = Error;
    fn end(&mut self) -> Result<(), Error> {
        if self.given || self.shift.is_none() {
            Ok(())
        } else {
            Err(Error::Cut)
        }
    }
    fn reset(&mut self) {
        *self = Self::new(self.prefix);
    }
    fn show<V: View>(&self, found: &u64, place: Place<'_>, view: &mut V) {
        view.field(
            Name::Is("integer"),
            place.at,
            Value::Number(u128::from(*found)),
        );
    }
}

/// Writes the shortest representation under the caller's high bits.
#[derive(Clone, Copy, Debug)]
pub struct PutInteger {
    first: Option<u8>,
    rest: Option<u64>,
}

impl PutInteger {
    pub const fn new(prefix: u8, flags: u8, value: u64) -> Result<Self, Error> {
        let mask = mask(prefix);
        if flags & mask != 0 {
            return Err(Error::Flags);
        }
        Ok(if value < mask as u64 {
            Self {
                first: Some(flags | value as u8),
                rest: None,
            }
        } else {
            Self {
                first: Some(flags | mask),
                rest: Some(value.saturating_sub(mask as u64)),
            }
        })
    }
    pub const fn size(prefix: u8, value: u64) -> usize {
        let mask = mask(prefix) as u64;
        if value < mask {
            return 1;
        }
        let mut rest = value.saturating_sub(mask);
        let mut size = 2usize;
        while rest >= 128 {
            rest >>= 7;
            size = size.saturating_add(1);
        }
        size
    }
    fn next(&mut self) -> Option<u8> {
        if let Some(first) = self.first.take() {
            return Some(first);
        }
        match self.rest {
            Some(rest) if rest >= 128 => {
                self.rest = Some(rest >> 7);
                Some((rest & 127) as u8 | 128)
            }
            Some(rest) => {
                self.rest = None;
                Some(rest as u8)
            }
            None => None,
        }
    }
    fn write(&mut self, out: &mut [u8]) -> (usize, bool) {
        let mut written = 0usize;
        while written < out.len() {
            let Some(slot) = out.get_mut(written) else {
                break;
            };
            let Some(byte) = self.next() else {
                break;
            };
            *slot = byte;
            written = written.saturating_add(1);
        }
        (written, self.first.is_none() && self.rest.is_none())
    }
}

impl Emit for PutInteger {
    fn emit(&mut self, out: &mut [u8]) -> (usize, bool) {
        self.write(out)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use fictionet_core::Piece;

    #[test]
    fn every_prefix_round_trips_without_consuming_the_next_integer() -> Result<(), Error> {
        for prefix in 1..=8 {
            for value in [0, 1, 31, 127, 128, 255, 16384, u64::MAX] {
                let mut encoder = PutInteger::new(prefix, 0, value)?;
                let mut wire = [0; MAX_BYTES];
                let (size, done) = encoder.emit(&mut wire);
                assert!(done);
                assert!(size <= MAX_BYTES);
                assert!(size == PutInteger::size(prefix, value));
                for cut in 0..=size {
                    let (before, after) = wire.split_at(cut);
                    let mut parser = Integer::new(prefix);
                    parser.step(Time(0), &mut Piece::new(before));
                    let mut remaining = Piece::new(after);
                    parser.step(Time(0), &mut remaining);
                    assert!(matches!(parser.next(), Some(Ok(Fed::Last(found))) if found == value));
                    assert!(remaining.as_ref().len() == MAX_BYTES.saturating_sub(size));
                    assert!(parser.step(Time(0), &mut remaining).is_none());
                    assert!(parser.next().is_none());
                }
            }
        }
        Ok(())
    }

    #[test]
    fn unterminated_and_overflowing_numbers_are_refused() {
        for prefix in 1..=8 {
            let mut parser = Integer::new(prefix);
            parser.step(Time(0), &mut Piece::new([255]));
            assert!(parser.next().is_none());
            assert!(parser.end().is_err());
            parser.step(Time(0), &mut Piece::new([255; MAX_BYTES]));
            assert!(matches!(parser.next(), Some(Err(Error::Overflow))));
            let mut more = Piece::new([0]);
            assert!(parser.step(Time(0), &mut more).is_none());
            assert!(!more.as_ref().is_empty());
        }
    }
}
