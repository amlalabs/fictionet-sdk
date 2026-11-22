//! Unsigned LEB128 numbers and zigzag mappings.
use crate::parse::{Bytewise, pull};
use crate::view::{Name, Place, Value, View};
use crate::{Emit, Fed, Parse};
use crate::{SM, Source};
use fictionet_core::Time;

/// Why bytes are not an unsigned LEB128 number.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Leb128Error {
    /// The number has more bytes than the parser allows, does not fit a
    /// `u64`, or is larger than the limit.
    Large,
    /// The input ended before the last byte, the one with the top bit
    /// clear.
    Cut,
}

/// Reads one unsigned LEB128 number: seven bits per byte, least significant
/// first, with the top bit set on every byte but the last. Forms longer
/// than the shortest are taken.
#[derive(Clone, Copy, Debug)]
pub struct Leb128 {
    most_bytes: u8,
    most: u64,
    value: u64,
    have: u8,
    given: bool,
    out: Option<Result<Fed<u64>, Leb128Error>>,
}
impl Leb128 {
    /// A parser at the start of a number of at most `most_bytes` bytes,
    /// and never more than ten, whose value is at most `most`.
    #[must_use]
    pub const fn new(most_bytes: u8, most: u64) -> Self {
        Self {
            most_bytes,
            most,
            value: 0,
            have: 0,
            given: false,
            out: None,
        }
    }
    fn advance_byte(&mut self, byte: u8) -> Result<Option<u64>, Leb128Error> {
        if self.have >= self.most_bytes.min(10) || (self.have == 9 && byte > 1) {
            return Err(Leb128Error::Large);
        }
        // The check above keeps `have` below 10, so the shift is below 64.
        self.value |= u64::from(byte & 0x7f) << (u32::from(self.have) * 7);
        self.have = self.have.saturating_add(1);
        if byte & 0x80 != 0 {
            return Ok(None);
        }
        if self.value > self.most {
            return Err(Leb128Error::Large);
        }
        Ok(Some(self.value))
    }
}
impl Bytewise for Leb128 {
    fn full(&self) -> bool {
        self.given
    }

    fn byte(&mut self, byte: u8) {
        if self.full() {
            return;
        }
        self.out = match self.advance_byte(byte) {
            Ok(None) => return,
            Ok(Some(value)) => Some(Ok(Fed::Last(value))),
            Err(error) => Some(Err(error)),
        };
        self.given = true;
    }
}

impl SM<u8> for Leb128 {
    fn step<I: Source<u8>>(&mut self, now: Time, inputs: &mut I) -> Option<Time> {
        pull(self, now, inputs)
    }
}
impl Source<Result<Fed<u64>, Leb128Error>> for Leb128 {
    fn next(&mut self) -> Option<Result<Fed<u64>, Leb128Error>> {
        self.out.take()
    }
}
impl Parse for Leb128 {
    type Out = u64;
    type Error = Leb128Error;
    fn end(&mut self) -> Result<(), Leb128Error> {
        if self.given || self.have == 0 {
            Ok(())
        } else {
            Err(Leb128Error::Cut)
        }
    }
    fn reset(&mut self) {
        *self = Self::new(self.most_bytes, self.most);
    }
    fn show<V: View>(&self, found: &u64, place: Place<'_>, output: &mut V) {
        output.field(
            Name::Is("number"),
            place.at,
            Value::Number(u128::from(*found)),
        );
    }
}

/// Writes one unsigned LEB128 number in its shortest form.
#[derive(Clone, Copy, Debug)]
pub struct PutLeb128 {
    pub(crate) value: u64,
    pub(crate) done: bool,
}

impl PutLeb128 {
    /// An emitter with all of `value` left to write.
    #[must_use]
    pub const fn new(value: u64) -> Self {
        Self { value, done: false }
    }
}

impl Emit for PutLeb128 {
    #[inline]
    fn emit(&mut self, out: &mut [u8]) -> (usize, bool) {
        let mut written = 0usize;
        while written < out.len() && !self.done {
            if let Some(slot) = out.get_mut(written) {
                if self.value >= 0x80 {
                    *slot = self.value as u8 | 0x80;
                    self.value >>= 7;
                } else {
                    *slot = self.value as u8;
                    self.done = true;
                }
                written = written.saturating_add(1);
            }
        }
        (written, self.done)
    }
}

/// Maps a signed 64-bit number to an unsigned one, so that numbers near
/// zero of either sign are small.
#[must_use]
pub const fn zigzag_encode64(value: i64) -> u64 {
    ((value << 1) ^ (value >> 63)) as u64
}

/// The signed number that [`zigzag_encode64`] mapped to `value`.
#[must_use]
pub const fn zigzag_decode64(value: u64) -> i64 {
    ((value >> 1) as i64) ^ -((value & 1) as i64)
}

/// Maps a signed 32-bit number to an unsigned one, so that numbers near
/// zero of either sign are small.
#[must_use]
pub const fn zigzag_encode32(value: i32) -> u32 {
    ((value << 1) ^ (value >> 31)) as u32
}

/// The signed number that [`zigzag_encode32`] mapped to `value`.
#[must_use]
pub const fn zigzag_decode32(value: u32) -> i32 {
    ((value >> 1) as i32) ^ -((value & 1) as i32)
}
