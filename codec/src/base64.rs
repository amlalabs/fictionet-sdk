//! Standard base64 (RFC 4648): a check over a slice, and an encoder and a
//! decoder that are emitters over a slice.

use crate::emit::Emit;

/// Text is not base64 under the rules it was read with.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct NotBase64;

/// The value of a base64 digit.
#[inline]
pub fn digit(c: u8) -> Option<u8> {
    match c {
        b'A'..=b'Z' => Some(c - b'A'),
        b'a'..=b'z' => Some(c - b'a' + 26),
        b'0'..=b'9' => Some(c - b'0' + 52),
        b'+' => Some(62),
        b'/' => Some(63),
        _ => None,
    }
}

/// The base64 digit for the low six bits of `value`.
#[inline]
pub fn symbol(value: u8) -> u8 {
    match value & 63 {
        v @ 0..=25 => b'A' + v,
        v @ 26..=51 => b'a' + (v - 26),
        v @ 52..=61 => b'0' + (v - 52),
        62 => b'+',
        _ => b'/',
    }
}

/// The padding and unused-bit rules for a base64 text.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Padding {
    /// Padding may be left out. Unused bits are ignored.
    Optional,
    /// Padding is required. Unused bits are ignored.
    Required,
    /// Padding is required and unused bits must be zero.
    Canonical,
}

/// The digits of `text` without its padding.
fn body(text: &[u8]) -> &[u8] {
    if let Some(body) = text.strip_suffix(b"==") {
        body
    } else if let Some(body) = text.strip_suffix(b"=") {
        body
    } else {
        text
    }
}

/// Whether `text` is base64 under the given rules. White space and digits
/// of other alphabets are refused.
pub fn is_valid(text: &[u8], padding: Padding) -> bool {
    let body = body(text);
    let padded = body.len() != text.len();
    if body.len() % 4 == 1
        || ((padded || padding != Padding::Optional) && !text.len().is_multiple_of(4))
        || !body.iter().all(|&c| digit(c).is_some())
    {
        return false;
    }
    if padding == Padding::Canonical {
        let unused = match body.len() % 4 {
            2 => 15,
            3 => 3,
            _ => 0,
        };
        if let Some(last) = body.last().and_then(|&c| digit(c))
            && last & unused != 0
        {
            return false;
        }
    }
    true
}

/// Writes bytes as base64 with padding.
#[derive(Clone, Copy, Debug)]
pub struct Encode<'a> {
    pub(crate) rest: &'a [u8],
    pub(crate) group: [u8; 4],
    pub(crate) at: u8,
}

impl<'a> Encode<'a> {
    /// An emitter with all of `data` left to write as base64.
    pub const fn new(data: &'a [u8]) -> Self {
        Encode {
            rest: data,
            group: [0; 4],
            at: 4,
        }
    }

    /// The count of base64 bytes that `len` bytes are written as, if it
    /// can be counted.
    pub const fn encoded_len(len: usize) -> Option<usize> {
        len.div_ceil(3).checked_mul(4)
    }
}

impl Emit for Encode<'_> {
    fn emit(&mut self, out: &mut [u8]) -> (usize, bool) {
        let mut written = 0usize;
        for slot in out {
            if self.at >= 4 {
                let (group, rest) = match *self.rest {
                    [a, b, c, ref rest @ ..] => ([a, b, c], rest),
                    [a, b] => ([a, b, 0], &[][..]),
                    [a] => ([a, 0, 0], &[][..]),
                    [] => break,
                };
                let digits = self.rest.len().min(3) + 1;
                let [a, b, c] = group;
                let bits = u32::from(a) << 16 | u32::from(b) << 8 | u32::from(c);
                self.group = [
                    symbol((bits >> 18) as u8),
                    symbol((bits >> 12) as u8),
                    if digits > 2 {
                        symbol((bits >> 6) as u8)
                    } else {
                        b'='
                    },
                    if digits > 3 { symbol(bits as u8) } else { b'=' },
                ];
                self.rest = rest;
                self.at = 0;
            }
            if let Some(&digit) = self.group.get(usize::from(self.at)) {
                *slot = digit;
            }
            self.at += 1;
            written += 1;
        }
        (written, self.at >= 4 && self.rest.is_empty())
    }
}

/// Writes the bytes that a base64 text stands for.
#[derive(Clone, Copy, Debug)]
pub struct Decode<'a> {
    pub(crate) rest: &'a [u8],
    pub(crate) bits: u32,
    pub(crate) have: u32,
    pub(crate) left: usize,
}

impl<'a> Decode<'a> {
    /// An emitter with all the bytes of `text` left to write, if `text` is
    /// base64 under the given rules.
    pub fn new(text: &'a [u8], padding: Padding) -> Result<Self, NotBase64> {
        if !is_valid(text, padding) {
            return Err(NotBase64);
        }
        let digits = body(text).len();
        let left = digits / 4 * 3
            + match digits % 4 {
                2 => 1,
                3 => 2,
                _ => 0,
            };
        Ok(Decode {
            rest: text,
            bits: 0,
            have: 0,
            left,
        })
    }

    /// The count of bytes left to write.
    pub const fn len(&self) -> usize {
        self.left
    }

    /// Whether every byte has been written.
    pub const fn is_empty(&self) -> bool {
        self.left == 0
    }
}

impl Emit for Decode<'_> {
    fn emit(&mut self, out: &mut [u8]) -> (usize, bool) {
        let mut written = 0usize;
        for slot in out {
            if self.left == 0 {
                break;
            }
            while self.have < 8 {
                let Some((&c, rest)) = self.rest.split_first() else {
                    return (written, true);
                };
                self.rest = rest;
                if let Some(value) = digit(c) {
                    self.bits = (self.bits << 6 | u32::from(value)) & 0xfff;
                    self.have += 6;
                }
            }
            self.have -= 8;
            *slot = (self.bits >> (self.have & 7)) as u8;
            self.left -= 1;
            written += 1;
        }
        (written, self.left == 0)
    }
}
