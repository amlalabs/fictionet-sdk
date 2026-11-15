//! The prefix integers of HPACK and QPACK, with no I/O.
//!
//! Messages, after RFC 7541 section 5.1:
//!
//! - One integer: its low bits fill the last `prefix` bits of a byte whose
//!   higher bits belong to whoever wrote the byte. A number too large for
//!   them goes on in bytes of seven bits each, least significant first,
//!   the top bit set on every byte but the last.
//!
//! [`Integer`] reads one and [`PutInteger`] writes one. The bits above the
//! prefix are the caller's: it looks at the first byte before it feeds it.

use fictionet_codec::Emit;
use fictionet_codec::parse::{Fed, Parse};
use fictionet_codec::view::{Name, Place, Show, Value, View};

/// The most bytes an integer is read from: the prefix byte and ten more,
/// which hold any number of 64 bits.
pub const MAX_BYTES: usize = 11;

/// Why bytes are not a prefix integer, or why one cannot be written.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Error {
    /// The number does not fit 64 bits, or goes on past [`MAX_BYTES`].
    Overflow,
    /// The input ended inside the integer.
    Cut,
    /// For a writer: bits given for the byte's higher part lie inside the
    /// prefix.
    Flags,
}

/// The largest number the last `prefix` bits of a byte hold. A prefix is
/// one to eight bits.
const fn mask(prefix: u8) -> u8 {
    match prefix {
        0 | 1 => 1,
        2..=7 => (1u8 << prefix).wrapping_sub(1),
        _ => 0xff,
    }
}

/// Reads one integer with a prefix of one to eight bits.
#[derive(Clone, Copy, Debug)]
pub struct Integer {
    prefix: u8,
    value: u64,
    /// How far up the next seven bits go: seven places for each byte read
    /// after the prefix byte, or `None` before the prefix byte.
    shift: Option<u8>,
    given: bool,
}

impl Integer {
    /// A reader at the start of an integer whose prefix is `prefix` bits.
    pub const fn new(prefix: u8) -> Self {
        Integer {
            prefix,
            value: 0,
            shift: None,
            given: false,
        }
    }

    /// Takes the next byte of the integer. Gives the number if the byte
    /// ends it.
    #[inline]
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
        // Ten bytes after the prefix byte hold 64 bits: the tenth goes 63
        // places up.
        if shift > 63 {
            return Err(Error::Overflow);
        }
        // Seven more bits, above the ones read so far. Bits that would be
        // shifted out of 64 are an overflow.
        let low = u64::from(byte & 0x7f);
        let placed = low << shift;
        if placed >> shift != low {
            return Err(Error::Overflow);
        }
        let Some(value) = self.value.checked_add(placed) else {
            return Err(Error::Overflow);
        };
        self.value = value;
        if byte & 0x80 == 0 {
            self.given = true;
            return Ok(Some(value));
        }
        self.shift = Some(shift.saturating_add(7));
        Ok(None)
    }

    /// Reads from the start of `input`, up to the byte that ends the
    /// integer.
    #[inline]
    fn read(&mut self, input: &[u8]) -> Result<(usize, Fed<u64>), Error> {
        if self.given {
            return Ok((0, Fed::Nothing));
        }
        let mut used = 0usize;
        for &byte in input {
            used = used.saturating_add(1);
            if let Some(value) = self.take(byte)? {
                return Ok((used, Fed::Last(value)));
            }
        }
        Ok((used, Fed::Nothing))
    }
}

impl Parse for Integer {
    type Out<'a> = u64;
    type Error = Error;

    #[inline]
    fn feed(&mut self, input: &[u8]) -> Result<(usize, Fed<u64>), Error> {
        self.read(input)
    }

    fn end(&mut self) -> Result<Option<u64>, Error> {
        if self.given || self.shift.is_none() {
            Ok(None)
        } else {
            Err(Error::Cut)
        }
    }

    fn reset(&mut self) {
        *self = Integer::new(self.prefix);
    }
}

/// The number, on every byte it was read from. The bits above the prefix
/// in the first byte are in that span too: whoever owns them shows them.
impl Show for Integer {
    fn show<V: View>(&self, found: &u64, place: Place<'_>, view: &mut V) {
        view.field(
            Name::Is("integer"),
            place.at,
            Value::Number(u128::from(*found)),
        );
    }
}

/// Writes one integer in its shortest form.
#[derive(Clone, Copy, Debug)]
pub struct PutInteger {
    /// The first byte, if it is still to be written.
    first: Option<u8>,
    /// What is left of the number for the bytes after the first, if any
    /// are still to be written.
    rest: Option<u64>,
}

impl PutInteger {
    /// An emitter with all of `value` left to write, in a prefix of
    /// `prefix` bits, under the higher bits `flags`.
    pub const fn new(prefix: u8, flags: u8, value: u64) -> Result<Self, Error> {
        let mask = mask(prefix);
        if flags & mask != 0 {
            return Err(Error::Flags);
        }
        Ok(if value < mask as u64 {
            PutInteger {
                first: Some(flags | value as u8),
                rest: None,
            }
        } else {
            PutInteger {
                first: Some(flags | mask),
                rest: Some(value.saturating_sub(mask as u64)),
            }
        })
    }

    /// The count of bytes `value` is written in with a prefix of `prefix`
    /// bits.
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

    /// The next byte to write, if any is left.
    #[inline]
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

    /// Writes into `out` from its start. Gives the count of bytes written
    /// and whether the integer is all written.
    #[inline]
    fn write(&mut self, out: &mut [u8]) -> (usize, bool) {
        let mut written = 0usize;
        while written < out.len() {
            let Some(byte) = self.next() else {
                break;
            };
            out[written] = byte;
            written = written.saturating_add(1);
        }
        (written, self.first.is_none() && self.rest.is_none())
    }
}

impl Emit for PutInteger {
    #[inline]
    fn emit(&mut self, out: &mut [u8]) -> (usize, bool) {
        self.write(out)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::drive::{Token, Varied, emit_in, same_however_cut};
    use std::string::ToString;
    use std::vec::Vec;

    /// The bytes an integer is written in: the same into rooms of 1, 2, 7
    /// and 4096 bytes.
    fn written(prefix: u8, flags: u8, value: u64) -> Vec<u8> {
        let make = || PutInteger::new(prefix, flags, value).expect("flags above the prefix");
        let whole = emit_in(make(), 4096);
        for room in [1, 2, 7] {
            assert_eq!(emit_in(make(), room), whole, "rooms of {room}");
        }
        whole
    }

    /// The integers a stream holds, read however it is cut.
    fn read(prefix: u8, stream: &[u8]) -> Result<Vec<Token>, Error> {
        same_however_cut(
            || Integer::new(prefix),
            stream,
            |_, _, value, _, tokens| tokens.push(Token::Mark(value.to_string())),
        )
    }

    fn marks(values: &[u64]) -> Result<Vec<Token>, Error> {
        Ok(values
            .iter()
            .map(|value| Token::Mark(value.to_string()))
            .collect())
    }

    #[test]
    fn prefix_int_the_examples_of_rfc_7541_read_and_write() {
        // Appendix C.1: 10 and 1337 in a prefix of five bits, 42 in eight.
        for (prefix, value, bytes) in [
            (5u8, 10u64, &[0x0a][..]),
            (5, 1337, &[0x1f, 0x9a, 0x0a]),
            (8, 42, &[0x2a]),
        ] {
            assert_eq!(written(prefix, 0, value), bytes);
            assert_eq!(read(prefix, bytes), marks(&[value]));
        }
        // The bits above the prefix are not part of the number.
        assert_eq!(read(5, &[0xea]), marks(&[10]));
        assert_eq!(written(5, 0xe0, 10), [0xea]);
    }

    #[test]
    fn prefix_int_what_is_written_reads_back_however_cut() {
        let mut varied = Varied(71);
        for prefix in 1..=8u8 {
            let most = u64::from(mask(prefix));
            let mut values = vec![
                0,
                most - 1,
                most,
                most + 1,
                most + 127,
                most + 128,
                u64::MAX,
            ];
            values.extend((0..40).map(|shift| varied.next() >> (shift % 64)));
            let mut stream = Vec::new();
            for &value in &values {
                let flags = (varied.next() as u8) & !mask(prefix);
                let bytes = written(prefix, flags, value);
                // The size is the count of bytes, the flags sit above the
                // prefix, and every byte but the last says more follow.
                assert_eq!(bytes.len(), PutInteger::size(prefix, value));
                assert_eq!(bytes[0] & !mask(prefix), flags);
                assert!(bytes.len() <= MAX_BYTES);
                let (last, before) = bytes[1..].split_last().unwrap_or((&0, &[]));
                assert!(before.iter().all(|byte| byte & 0x80 != 0) && last & 0x80 == 0);
                stream.extend(bytes);
            }
            assert_eq!(read(prefix, &stream), marks(&values), "prefix {prefix}");
        }
    }

    #[test]
    fn prefix_int_flags_inside_the_prefix_are_not_written() {
        for prefix in 1..=8u8 {
            for flags in 0..=255u8 {
                let made = PutInteger::new(prefix, flags, 3);
                assert_eq!(made.is_ok(), flags & mask(prefix) == 0);
                assert_eq!(
                    made.err(),
                    (flags & mask(prefix) != 0).then_some(Error::Flags)
                );
            }
        }
    }

    #[test]
    fn prefix_int_a_number_past_64_bits_is_refused() {
        // One more than the largest number, and a number of eleven bytes
        // after the prefix.
        let mut over = written(5, 0, u64::MAX);
        *over.last_mut().expect("bytes") += 1;
        assert_eq!(read(5, &over), Err(Error::Overflow));
        let mut long = vec![0x1f];
        long.extend([0x80; 10]);
        long.push(0x00);
        assert_eq!(read(5, &long), Err(Error::Overflow));
        // A form longer than the shortest is read, within the limit.
        assert_eq!(read(5, &[0x1f, 0x80, 0x00]), marks(&[31]));
    }

    #[test]
    fn prefix_int_the_end_of_input_inside_an_integer_is_an_error() {
        let bytes = written(3, 0, 100_000);
        for cut in 0..bytes.len() {
            let mut reader = Integer::new(3);
            assert_eq!(reader.feed(&bytes[..cut]), Ok((cut, Fed::Nothing)));
            let ended = reader.end();
            assert_eq!(ended, if cut == 0 { Ok(None) } else { Err(Error::Cut) });
        }
    }
}
