//! Base64 validation and streaming encoders over borrowed slices.

use crate::emit::Emit;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct NotBase64;

/// The value of a base64 digit.
pub fn digit(c: u8) -> Option<u8> {
    match c {
        b'A'..=b'Z' => Some(c.wrapping_sub(b'A')),
        b'a'..=b'z' => Some(c.wrapping_sub(b'a').wrapping_add(26)),
        b'0'..=b'9' => Some(c.wrapping_sub(b'0').wrapping_add(52)),
        b'+' => Some(62),
        b'/' => Some(63),
        _ => None,
    }
}

/// The base64 symbol for the low six bits.
pub fn symbol(value: u8) -> u8 {
    match value & 63 {
        v @ 0..=25 => b'A'.wrapping_add(v),
        v @ 26..=51 => b'a'.wrapping_add(v.wrapping_sub(26)),
        v @ 52..=61 => b'0'.wrapping_add(v.wrapping_sub(52)),
        62 => b'+',
        _ => b'/',
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Padding {
    Optional,
    Required,
    Canonical,
}

fn body(text: &[u8]) -> &[u8] {
    if text.last() == Some(&b'=') {
        let padding = if text.len() >= 2 && text.get(text.len().saturating_sub(2)) == Some(&b'=') {
            2
        } else {
            1
        };
        match text.get(..text.len().saturating_sub(padding)) {
            Some(body) => body,
            None => &[],
        }
    } else {
        text
    }
}

/// Check the alphabet, padding, and unused bits under the chosen rules.
pub fn is_valid(text: &[u8], padding: Padding) -> bool {
    let body = body(text);
    let padded = body.len() != text.len();
    let mut valid = body.len() % 4 != 1
        && (!(padded || padding != Padding::Optional) || text.len().is_multiple_of(4));
    for &c in body {
        valid = valid && digit(c).is_some();
    }
    if padding == Padding::Canonical {
        let unused = match body.len() % 4 {
            2 => 15,
            3 => 3,
            _ => 0,
        };
        if let Some(&c) = body.last()
            && let Some(last) = digit(c)
        {
            valid = valid && last & unused == 0;
        }
    }
    valid
}

#[derive(Clone, Copy, Debug)]
pub struct Encode<'a> {
    pub(crate) rest: &'a [u8],
    pub(crate) group: [u8; 4],
    pub(crate) at: u8,
}

impl<'a> Encode<'a> {
    pub const fn new(data: &'a [u8]) -> Self {
        Self {
            rest: data,
            group: [0; 4],
            at: 4,
        }
    }

    pub const fn encoded_len(len: usize) -> Option<usize> {
        len.div_ceil(3).checked_mul(4)
    }
}

impl Emit for Encode<'_> {
    fn emit(&mut self, out: &mut [u8]) -> (usize, bool) {
        let mut written = 0usize;
        for slot in out {
            if self.at >= 4 {
                let Some(&a) = self.rest.first() else {
                    break;
                };
                let b = match self.rest.get(1) {
                    Some(&b) => b,
                    None => 0,
                };
                let c = match self.rest.get(2) {
                    Some(&c) => c,
                    None => 0,
                };
                let digits = self.rest.len().min(3).saturating_add(1);
                self.group = [
                    symbol(a >> 2),
                    symbol((a << 4) | (b >> 4)),
                    if digits > 2 {
                        symbol((b << 2) | (c >> 6))
                    } else {
                        b'='
                    },
                    if digits > 3 { symbol(c) } else { b'=' },
                ];
                self.rest = crate::parse::rest(self.rest, self.rest.len().min(3));
                self.at = 0;
            }
            if let Some(&digit) = self.group.get(usize::from(self.at)) {
                *slot = digit;
                self.at = self.at.saturating_add(1);
                written = written.saturating_add(1);
            }
        }
        (written, self.at >= 4 && self.rest.is_empty())
    }
}

#[derive(Clone, Copy, Debug)]
pub struct Decode<'a> {
    pub(crate) rest: &'a [u8],
    pub(crate) bits: u32,
    pub(crate) have: u32,
    pub(crate) left: usize,
}

impl<'a> Decode<'a> {
    pub fn new(text: &'a [u8], padding: Padding) -> Result<Self, NotBase64> {
        if !is_valid(text, padding) {
            return Err(NotBase64);
        }
        let digits = body(text).len();
        let left = (digits / 4)
            .saturating_mul(3)
            .saturating_add(match digits % 4 {
                2 => 1,
                3 => 2,
                _ => 0,
            });
        Ok(Self {
            rest: text,
            bits: 0,
            have: 0,
            left,
        })
    }

    pub const fn len(&self) -> usize {
        self.left
    }

    pub const fn is_empty(&self) -> bool {
        self.left == 0
    }
}

impl Emit for Decode<'_> {
    fn emit(&mut self, out: &mut [u8]) -> (usize, bool) {
        let mut written = 0usize;
        let mut exhausted = false;
        while written < out.len() && self.left != 0 && !exhausted {
            if self.have >= 8 {
                self.have = self.have.saturating_sub(8);
                if let Some(slot) = out.get_mut(written) {
                    *slot = (self.bits >> (self.have & 7)) as u8;
                    self.left = self.left.saturating_sub(1);
                    written = written.saturating_add(1);
                }
            } else {
                match self.rest.split_first() {
                    Some((&c, rest)) => {
                        self.rest = rest;
                        if let Some(value) = digit(c) {
                            self.bits = ((self.bits << 6) | u32::from(value)) & 0xfff;
                            self.have = self.have.saturating_add(6);
                        }
                    }
                    None => exhausted = true,
                }
            }
        }
        (written, exhausted || self.left == 0)
    }
}
