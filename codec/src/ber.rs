//! BER pieces (X.690): the length octets of a value, and the base-128
//! numbers that object identifiers and high tag numbers are made of.
//!
//! The protocol keeps its own rules for tags, indefinite lengths, body
//! sizes and identifier arcs.

use crate::emit::Emit;
use crate::parse::{Fed, Parse};
use crate::view::{Name, Place, Value, View};

/// A BER length.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Extent {
    /// The value has this many content bytes.
    Definite(usize),
    /// The value runs to an end-of-contents marker.
    Indefinite,
}

/// Why bytes are not a BER length.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum LengthError {
    /// The first octet is 0xff, which is reserved.
    Reserved,
    /// The long form has more octets than the parser allows.
    Octets,
    /// The length is too large to count.
    Large,
    /// The length is not in its shortest form, where that is required.
    Padded,
    /// The input ended inside the length.
    Cut,
}

/// Reads the length octets of a BER value.
#[derive(Clone, Copy, Debug)]
pub struct Length {
    pub(crate) most_octets: u8,
    pub(crate) shortest: bool,
    pub(crate) left: u8,
    pub(crate) first: bool,
    pub(crate) value: usize,
    pub(crate) given: bool,
}

impl Length {
    /// A parser at the start of a length. A long form may have up to
    /// `most_octets` octets after its first. With `shortest`, a length not
    /// in its shortest form is refused, as DER requires.
    pub const fn new(most_octets: u8, shortest: bool) -> Self {
        Length {
            most_octets,
            shortest,
            left: 0,
            first: false,
            value: 0,
            given: false,
        }
    }
}

impl Parse for Length {
    type Out<'a> = Extent;
    type Error = LengthError;

    fn feed(&mut self, input: &[u8]) -> Result<(usize, Fed<Extent>), LengthError> {
        if self.given {
            return Ok((0, Fed::Nothing));
        }
        let mut used = 0usize;
        for &byte in input {
            used = used.saturating_add(1);
            if self.left == 0 {
                let extent = match byte {
                    0..=0x7f => Extent::Definite(usize::from(byte)),
                    0x80 => Extent::Indefinite,
                    0xff => return Err(LengthError::Reserved),
                    _ => {
                        let octets = byte & 0x7f;
                        if octets > self.most_octets {
                            return Err(LengthError::Octets);
                        }
                        self.left = octets;
                        self.first = true;
                        self.value = 0;
                        continue;
                    }
                };
                self.given = true;
                return Ok((used, Fed::Last(extent)));
            }
            if self.shortest && self.first && byte == 0 {
                return Err(LengthError::Padded);
            }
            self.first = false;
            self.value = self
                .value
                .checked_mul(256)
                .and_then(|value| value.checked_add(usize::from(byte)))
                .ok_or(LengthError::Large)?;
            self.left = self.left.saturating_sub(1);
            if self.left == 0 {
                if self.shortest && self.value < 0x80 {
                    return Err(LengthError::Padded);
                }
                self.given = true;
                return Ok((used, Fed::Last(Extent::Definite(self.value))));
            }
        }
        Ok((used, Fed::Nothing))
    }

    fn end(&mut self) -> Result<Option<Extent>, LengthError> {
        if self.left == 0 {
            Ok(None)
        } else {
            Err(LengthError::Cut)
        }
    }

    fn reset(&mut self) {
        *self = Length::new(self.most_octets, self.shortest);
    }

    fn show<V: View>(&self, found: &Extent, place: Place<'_>, view: &mut V) {
        let value = match *found {
            Extent::Definite(length) => Value::Number(length as u128),
            Extent::Indefinite => Value::Word("indefinite"),
        };
        view.field(Name::Is("length"), place.at, value);
    }
}

/// Why bytes are not a base-128 number, or why a number cannot be written
/// as one.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Base128Error {
    /// The number is not in its shortest form.
    Padded,
    /// The number is above its limit.
    Large,
    /// The input ended inside the number.
    Cut,
}

/// Reads one base-128 number: seven bits a byte, most significant first,
/// the top bit set on every byte but the last. A number not in its
/// shortest form, or above `most`, is refused.
#[derive(Clone, Copy, Debug)]
pub struct Base128 {
    pub(crate) most: u128,
    pub(crate) value: u128,
    pub(crate) inside: bool,
    pub(crate) given: bool,
}

impl Base128 {
    /// A parser at the start of a number that may be at most `most`.
    pub const fn new(most: u128) -> Self {
        Base128 {
            most,
            value: 0,
            inside: false,
            given: false,
        }
    }
}

impl Parse for Base128 {
    type Out<'a> = u128;
    type Error = Base128Error;

    fn feed(&mut self, input: &[u8]) -> Result<(usize, Fed<u128>), Base128Error> {
        if self.given {
            return Ok((0, Fed::Nothing));
        }
        let mut used = 0usize;
        for &byte in input {
            used = used.saturating_add(1);
            if !self.inside && byte == 0x80 {
                return Err(Base128Error::Padded);
            }
            let value = self
                .value
                .checked_mul(128)
                .and_then(|value| value.checked_add(u128::from(byte & 0x7f)))
                .filter(|&value| value <= self.most)
                .ok_or(Base128Error::Large)?;
            if byte & 0x80 == 0 {
                self.value = 0;
                self.inside = false;
                self.given = true;
                return Ok((used, Fed::Last(value)));
            }
            self.value = value;
            self.inside = true;
        }
        Ok((used, Fed::Nothing))
    }

    fn end(&mut self) -> Result<Option<u128>, Base128Error> {
        if self.inside {
            Err(Base128Error::Cut)
        } else {
            Ok(None)
        }
    }

    fn reset(&mut self) {
        *self = Base128::new(self.most);
    }

    fn show<V: View>(&self, found: &u128, place: Place<'_>, view: &mut V) {
        view.field(Name::Is("number"), place.at, Value::Number(*found));
    }
}

/// The most bytes a base-128 number of 128 bits is written in.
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
    pub fn new(value: u128, most: u128) -> Result<Self, Base128Error> {
        if value > most {
            return Err(Base128Error::Large);
        }
        let bits = 128 - value.leading_zeros();
        let left = bits.div_ceil(7).max(1) as u8;
        Ok(PutBase128 { value, left })
    }
}

impl Emit for PutBase128 {
    fn emit(&mut self, out: &mut [u8]) -> (usize, bool) {
        let mut written = 0usize;
        for slot in out {
            if self.left == 0 {
                break;
            }
            self.left = self.left.min(MOST_DIGITS as u8) - 1;
            let digit = match self.value.checked_shr(u32::from(self.left) * 7) {
                Some(shifted) => shifted as u8 & 0x7f,
                None => 0,
            };
            *slot = if self.left == 0 { digit } else { digit | 0x80 };
            written = written.saturating_add(1);
        }
        (written, self.left == 0)
    }
}
