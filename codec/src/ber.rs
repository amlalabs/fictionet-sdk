//! BER pieces (X.690): the length octets of a value, and the base-128
//! numbers that object identifiers and high tag numbers are made of.
//!
//! The protocol keeps its own rules for tags, indefinite lengths, body
//! sizes and identifier arcs.

use crate::emit::Emit;
use crate::error::Invalid;
use crate::parse::{Found, Parse};

/// A BER length.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Extent {
    /// The value has this many content bytes.
    Definite(usize),
    /// The value runs to an end-of-contents marker.
    Indefinite,
}

impl Found for Extent {
    fn last(&self) -> bool {
        true
    }
}

/// Reads the length octets of a BER value.
#[derive(Clone, Copy, Debug)]
pub struct Length {
    pub(crate) most_octets: u8,
    pub(crate) shortest: bool,
    pub(crate) left: u8,
    pub(crate) first: bool,
    pub(crate) value: usize,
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
        }
    }
}

impl Parse for Length {
    type Out<'a> = Extent;

    fn feed(&mut self, input: &[u8]) -> Result<(usize, Option<Extent>), Invalid> {
        const LONG: Invalid = Invalid("a BER length is too large");
        const PADDED: Invalid = Invalid("a BER length is not in its shortest form");
        let mut used = 0usize;
        for &byte in input {
            used = used.saturating_add(1);
            if self.left == 0 {
                match byte {
                    0..=0x7f => return Ok((used, Some(Extent::Definite(usize::from(byte))))),
                    0x80 => return Ok((used, Some(Extent::Indefinite))),
                    0xff => return Err(Invalid("a BER length octet is reserved")),
                    _ => {
                        let octets = byte & 0x7f;
                        if octets > self.most_octets {
                            return Err(Invalid("a BER length has too many octets"));
                        }
                        self.left = octets;
                        self.first = true;
                        self.value = 0;
                    }
                }
                continue;
            }
            if self.shortest && self.first && byte == 0 {
                return Err(PADDED);
            }
            self.first = false;
            self.value = self
                .value
                .checked_mul(256)
                .and_then(|value| value.checked_add(usize::from(byte)))
                .ok_or(LONG)?;
            self.left = self.left.saturating_sub(1);
            if self.left == 0 {
                if self.shortest && self.value < 0x80 {
                    return Err(PADDED);
                }
                return Ok((used, Some(Extent::Definite(self.value))));
            }
        }
        Ok((used, None))
    }

    fn end(&mut self) -> Result<(), Invalid> {
        if self.left == 0 {
            Ok(())
        } else {
            Err(Invalid("the input ended inside a BER length"))
        }
    }
}

/// Reads one base-128 number: seven bits a byte, most significant first,
/// the top bit set on every byte but the last. A number not in its
/// shortest form, or above `most`, is refused.
#[derive(Clone, Copy, Debug)]
pub struct Base128 {
    pub(crate) most: u128,
    pub(crate) value: u128,
    pub(crate) inside: bool,
}

impl Base128 {
    /// A parser at the start of a number that may be at most `most`.
    pub const fn new(most: u128) -> Self {
        Base128 {
            most,
            value: 0,
            inside: false,
        }
    }
}

impl Parse for Base128 {
    type Out<'a> = u128;

    fn feed(&mut self, input: &[u8]) -> Result<(usize, Option<u128>), Invalid> {
        let mut used = 0usize;
        for &byte in input {
            used = used.saturating_add(1);
            if !self.inside && byte == 0x80 {
                return Err(Invalid("a base-128 number is not in its shortest form"));
            }
            let value = self
                .value
                .checked_mul(128)
                .and_then(|value| value.checked_add(u128::from(byte & 0x7f)))
                .filter(|&value| value <= self.most)
                .ok_or(Invalid("a base-128 number is above its limit"))?;
            if byte & 0x80 == 0 {
                self.value = 0;
                self.inside = false;
                return Ok((used, Some(value)));
            }
            self.value = value;
            self.inside = true;
        }
        Ok((used, None))
    }

    fn end(&mut self) -> Result<(), Invalid> {
        if self.inside {
            Err(Invalid("the input ended inside a base-128 number"))
        } else {
            Ok(())
        }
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
    pub fn new(value: u128, most: u128) -> Result<Self, Invalid> {
        if value > most {
            return Err(Invalid("a base-128 number is above its limit"));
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
