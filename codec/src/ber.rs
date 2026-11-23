//! BER lengths and base-128 numbers.
use crate::parse::{Bytewise, pull};
use crate::view::{Name, Place, Value, View};
use crate::{Emit, Fed, Parse};
use crate::{SM, Source};
use fictionet_core::Time;

/// What a BER length says about the contents that follow it (X.690
/// section 8.1.3).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Extent {
    /// The contents are this many bytes long.
    Definite(usize),
    /// The length is the single byte 0x80: an end-of-contents marker ends
    /// the contents.
    Indefinite,
}
/// Why bytes are not a BER length.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum LengthError {
    /// The first byte is 0xff, which X.690 section 8.1.3.5 reserves.
    Reserved,
    /// The long form has more length bytes than the parser allows.
    Octets,
    /// The length does not fit a `usize`.
    Large,
    /// The parser wants the shortest form, and the long form starts with a
    /// zero byte or holds a length below 128.
    Padded,
    /// The input ended inside the length.
    Cut,
}

/// Reads one BER length in the short, long or indefinite form (X.690
/// section 8.1.3).
#[derive(Clone, Copy, Debug)]
pub struct Length {
    most_octets: u8,
    shortest: bool,
    left: u8,
    first: bool,
    value: usize,
    given: bool,
    out: Option<Result<Fed<Extent>, LengthError>>,
}
impl Length {
    /// A parser at the start of a length. The long form may have at most
    /// `most_octets` length bytes after the first byte. With `shortest`,
    /// only the shortest form of each length is taken, as DER requires
    /// (X.690 section 10.1).
    #[must_use]
    pub const fn new(most_octets: u8, shortest: bool) -> Self {
        Self {
            most_octets,
            shortest,
            left: 0,
            first: false,
            value: 0,
            given: false,
            out: None,
        }
    }
    fn advance_byte(&mut self, byte: u8) -> Result<Option<Extent>, LengthError> {
        if self.left == 0 {
            return match byte {
                0..=0x7f => Ok(Some(Extent::Definite(usize::from(byte)))),
                0x80 => Ok(Some(Extent::Indefinite)),
                0xff => Err(LengthError::Reserved),
                _ => {
                    let octets = byte & 0x7f;
                    if octets > self.most_octets {
                        return Err(LengthError::Octets);
                    }
                    self.left = octets;
                    self.first = true;
                    Ok(None)
                }
            };
        }
        if self.shortest && self.first && byte == 0 {
            return Err(LengthError::Padded);
        }
        self.first = false;
        let Some(shifted) = self.value.checked_mul(256) else {
            return Err(LengthError::Large);
        };
        let Some(value) = shifted.checked_add(usize::from(byte)) else {
            return Err(LengthError::Large);
        };
        self.value = value;
        self.left = self.left.saturating_sub(1);
        if self.left != 0 {
            return Ok(None);
        }
        if self.shortest && self.value < 0x80 {
            return Err(LengthError::Padded);
        }
        Ok(Some(Extent::Definite(self.value)))
    }
}
impl Bytewise for Length {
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

impl SM<u8> for Length {
    fn step<I: Source<u8>>(&mut self, now: Time, inputs: &mut I) -> Option<Time> {
        pull(self, now, inputs)
    }
}
impl Source<Result<Fed<Extent>, LengthError>> for Length {
    fn next(&mut self) -> Option<Result<Fed<Extent>, LengthError>> {
        self.out.take()
    }
}
impl Parse for Length {
    type Out = Extent;
    type Error = LengthError;
    fn end(&mut self) -> Result<(), LengthError> {
        if self.given || self.left == 0 {
            Ok(())
        } else {
            Err(LengthError::Cut)
        }
    }
    fn reset(&mut self) {
        *self = Self::new(self.most_octets, self.shortest);
    }
    fn show<V: View>(&self, found: &Extent, place: Place<'_>, output: &mut V) {
        let value = match *found {
            Extent::Definite(n) => Value::Number(n as u128),
            Extent::Indefinite => Value::Word("indefinite"),
        };
        output.field(Name::Is("length"), place.at, value);
    }
}

/// Why bytes are not a base-128 number.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Base128Error {
    /// The first byte is 0x80, a leading zero digit.
    Padded,
    /// The number is larger than the limit.
    Large,
    /// The input ended before the last digit, the one with the top bit
    /// clear.
    Cut,
}

/// Reads one base-128 number.
///
/// Each byte carries seven bits, most significant first, with the top bit
/// set on every byte but the last. BER writes tag numbers and object
/// identifier parts this way (X.690 sections 8.1.2.4 and 8.19.2).
#[derive(Clone, Copy, Debug)]
pub struct Base128 {
    most: u128,
    value: u128,
    inside: bool,
    given: bool,
    out: Option<Result<Fed<u128>, Base128Error>>,
}
impl Base128 {
    /// A parser at the start of a number that is at most `most`.
    #[must_use]
    pub const fn new(most: u128) -> Self {
        Self {
            most,
            value: 0,
            inside: false,
            given: false,
            out: None,
        }
    }
    fn advance_byte(&mut self, byte: u8) -> Result<Option<u128>, Base128Error> {
        if !self.inside && byte == 0x80 {
            return Err(Base128Error::Padded);
        }
        let Some(shifted) = self.value.checked_mul(128) else {
            return Err(Base128Error::Large);
        };
        let Some(value) = shifted.checked_add(u128::from(byte & 0x7f)) else {
            return Err(Base128Error::Large);
        };
        if value > self.most {
            return Err(Base128Error::Large);
        }
        self.value = value;
        self.inside = byte & 0x80 != 0;
        if self.inside {
            Ok(None)
        } else {
            Ok(Some(self.value))
        }
    }
}
impl Bytewise for Base128 {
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

impl SM<u8> for Base128 {
    fn step<I: Source<u8>>(&mut self, now: Time, inputs: &mut I) -> Option<Time> {
        pull(self, now, inputs)
    }
}
impl Source<Result<Fed<u128>, Base128Error>> for Base128 {
    fn next(&mut self) -> Option<Result<Fed<u128>, Base128Error>> {
        self.out.take()
    }
}
impl Parse for Base128 {
    type Out = u128;
    type Error = Base128Error;
    fn end(&mut self) -> Result<(), Base128Error> {
        if self.given || !self.inside {
            Ok(())
        } else {
            Err(Base128Error::Cut)
        }
    }
    fn reset(&mut self) {
        *self = Self::new(self.most);
    }
    fn show<V: View>(&self, found: &u128, place: Place<'_>, output: &mut V) {
        output.field(Name::Is("number"), place.at, Value::Number(*found));
    }
}

const MOST_DIGITS: usize = 19;

/// Writes one base-128 number in its shortest form.
#[derive(Clone, Copy, Debug)]
pub struct PutBase128 {
    pub(crate) value: u128,
    pub(crate) left: u8,
}

impl PutBase128 {
    /// An emitter with all of `value` left to write, if it is at most
    /// `most`.
    ///
    /// # Errors
    ///
    /// Returns [`Base128Error::Large`] when `value` is more than `most`.
    pub fn new(value: u128, most: u128) -> Result<Self, Base128Error> {
        if value > most {
            return Err(Base128Error::Large);
        }
        let bits = 128u32.saturating_sub(value.leading_zeros());
        let left = bits.div_ceil(7).max(1) as u8;
        Ok(Self { value, left })
    }
}

impl Emit for PutBase128 {
    fn emit(&mut self, out: &mut [u8]) -> (usize, bool) {
        let mut written = 0usize;
        while written < out.len() && self.left != 0 {
            self.left = self.left.min(MOST_DIGITS as u8).saturating_sub(1);
            let shift = u32::from(self.left) * 7;
            let digit = if shift < 128 {
                (self.value >> shift) as u8 & 0x7f
            } else {
                0
            };
            if let Some(slot) = out.get_mut(written) {
                *slot = if self.left == 0 { digit } else { digit | 0x80 };
                written = written.saturating_add(1);
            }
        }
        (written, self.left == 0)
    }
}
