//! ASCII helpers that text codecs share: digits, token classes, white
//! space, decimal numbers and percent escapes. Each is a function of a
//! slice, and the percent decoder is an emitter over one.

use crate::emit::Emit;

/// A `%` is not followed by two hex digits.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct BadEscape;

/// The value of an ASCII hex digit in either case.
#[inline]
pub fn hex_value(c: u8) -> Option<u8> {
    match c {
        b'0'..=b'9' => Some(c - b'0'),
        b'a'..=b'f' => Some(c - b'a' + 10),
        b'A'..=b'F' => Some(c - b'A' + 10),
        _ => None,
    }
}

/// The lowercase hex digit for the low four bits of `value`.
#[inline]
pub fn hex_lower(value: u8) -> u8 {
    match value & 15 {
        v @ 0..=9 => b'0' + v,
        v => b'a' + (v - 10),
    }
}

/// The uppercase hex digit for the low four bits of `value`.
#[inline]
pub fn hex_upper(value: u8) -> u8 {
    match value & 15 {
        v @ 0..=9 => b'0' + v,
        v => b'A' + (v - 10),
    }
}

/// Whether a byte is an HTTP token character (RFC 9110 section 5.6.2).
#[inline]
pub fn is_tchar(c: u8) -> bool {
    c.is_ascii_alphanumeric()
        || matches!(
            c,
            b'!' | b'#'
                | b'$'
                | b'%'
                | b'&'
                | b'\''
                | b'*'
                | b'+'
                | b'-'
                | b'.'
                | b'^'
                | b'_'
                | b'`'
                | b'|'
                | b'~'
        )
}

/// Whether a byte is a SIP token character (RFC 3261 section 25.1). A
/// percent sign is a token byte like any other: escapes are not checked.
#[inline]
pub fn is_sip_token_byte(c: u8) -> bool {
    c.is_ascii_alphanumeric() || b"-.!%*_+`'~".contains(&c)
}

/// The slice without its leading and trailing spaces and tabs.
#[inline]
pub fn trim_ows(mut bytes: &[u8]) -> &[u8] {
    while let [b' ' | b'\t', rest @ ..] = bytes {
        bytes = rest;
    }
    while let [rest @ .., b' ' | b'\t'] = bytes {
        bytes = rest;
    }
    bytes
}

/// The text without its leading and trailing spaces and tabs.
#[inline]
pub fn trim_ows_str(text: &str) -> &str {
    text.trim_matches([' ', '\t'])
}

/// The slice without one trailing carriage return, for a line that was
/// split at its line feed.
#[inline]
pub fn trim_cr(line: &[u8]) -> &[u8] {
    match line {
        [rest @ .., b'\r'] => rest,
        _ => line,
    }
}

/// The number written as one or more ASCII digits. Leading zeros are
/// allowed. More than `most_digits` digits, or a number above `most`, is
/// refused.
#[inline]
pub fn decimal(digits: &[u8], most_digits: usize, most: u64) -> Option<u64> {
    if digits.is_empty() || digits.len() > most_digits {
        return None;
    }
    let mut number = 0u64;
    for &c in digits {
        let digit = c.checked_sub(b'0').filter(|&digit| digit < 10)?;
        number = number.checked_mul(10)?.checked_add(u64::from(digit))?;
        if number > most {
            return None;
        }
    }
    Some(number)
}

/// Whether every byte is allowed or belongs to a `%` escape with two hex
/// digits. `allowed` is asked only about bytes outside escapes. A percent
/// sign always starts an escape. Nothing is decoded.
pub fn is_percent_encoded(bytes: &[u8], allowed: impl Fn(u8) -> bool) -> bool {
    let mut bytes = bytes.iter();
    while let Some(&byte) = bytes.next() {
        if byte == b'%' {
            if !bytes.next().is_some_and(u8::is_ascii_hexdigit)
                || !bytes.next().is_some_and(u8::is_ascii_hexdigit)
            {
                return false;
            }
        } else if !allowed(byte) {
            return false;
        }
    }
    true
}

/// Whether a byte is an unreserved character or a sub-delimiter of
/// RFC 3986, the bytes a registered name is made of.
pub fn is_uri_reg_name_char(c: u8) -> bool {
    c.is_ascii_alphanumeric()
        || matches!(
            c,
            b'-' | b'.'
                | b'_'
                | b'~'
                | b'!'
                | b'$'
                | b'&'
                | b'\''
                | b'('
                | b')'
                | b'*'
                | b'+'
                | b','
                | b';'
                | b'='
        )
}

/// Whether the bytes are an RFC 3986 component: unreserved characters,
/// sub-delimiters, the bytes in `extra`, and well-formed percent escapes.
/// The caller checks where the component starts and ends.
pub fn is_uri_component(bytes: &[u8], extra: &[u8]) -> bool {
    is_percent_encoded(bytes, |c| is_uri_reg_name_char(c) || extra.contains(&c))
}

/// Whether the text is the inside of an RFC 3986 IP literal: an IPv6
/// address, or `v`, hex digits, a dot and more characters for a later
/// version.
pub fn is_uri_ip_literal(text: &str) -> bool {
    if let Some(rest) = text.strip_prefix(['v', 'V']) {
        let Some((version, body)) = rest.split_once('.') else {
            return false;
        };
        return !version.is_empty()
            && version.bytes().all(|c| c.is_ascii_hexdigit())
            && !body.is_empty()
            && body.bytes().all(|c| is_uri_reg_name_char(c) || c == b':');
    }
    text.parse::<core::net::Ipv6Addr>().is_ok()
}

/// Writes bytes with their percent escapes decoded.
#[derive(Clone, Copy, Debug)]
pub struct PercentDecode<'a> {
    pub(crate) rest: &'a [u8],
    pub(crate) plus_is_space: bool,
}

impl<'a> PercentDecode<'a> {
    /// An emitter with all of `bytes` left to decode. A `%` that two hex
    /// digits do not follow is written as it is. With `plus_is_space`, a
    /// `+` is written as a space, as HTML forms have it.
    pub const fn lenient(bytes: &'a [u8], plus_is_space: bool) -> Self {
        PercentDecode {
            rest: bytes,
            plus_is_space,
        }
    }

    /// An emitter with all of `bytes` left to decode, if every `%` starts
    /// an escape with two hex digits. A `+` stays a `+`.
    pub fn strict(bytes: &'a [u8]) -> Result<Self, BadEscape> {
        if !is_percent_encoded(bytes, |_| true) {
            return Err(BadEscape);
        }
        Ok(Self::lenient(bytes, false))
    }
}

impl Emit for PercentDecode<'_> {
    fn emit(&mut self, out: &mut [u8]) -> (usize, bool) {
        let mut written = 0usize;
        for slot in out {
            let (byte, rest) = match *self.rest {
                [b'%', high, low, ref rest @ ..] => match (hex_value(high), hex_value(low)) {
                    (Some(high), Some(low)) => (high << 4 | low, rest),
                    _ => (b'%', self.rest.get(1..).map_or(&[][..], |rest| rest)),
                },
                [b'+', ref rest @ ..] if self.plus_is_space => (b' ', rest),
                [byte, ref rest @ ..] => (byte, rest),
                [] => break,
            };
            *slot = byte;
            self.rest = rest;
            written = written.saturating_add(1);
        }
        (written, self.rest.is_empty())
    }
}

/// A set of byte values, such as the bytes a token may hold.
pub trait Class {
    /// Whether `byte` is in the set. A set that `leading` scans is written
    /// with `|` and `&`, never `||` and `&&`, so the scan compiles to vector
    /// code.
    fn has(byte: u8) -> bool;
}

/// Whether there is a byte and it is in `C`.
#[inline]
fn in_class<C: Class>(byte: Option<&u8>) -> bool {
    match byte {
        Some(byte) => C::has(*byte),
        None => false,
    }
}

/// How many bytes the wide step of `leading` looks at together.
const WIDE: usize = 64;

/// The count of leading bytes in `C` among the `WIDE` bytes from `from`, if
/// there are that many. The bytes are copied to a local array of a fixed
/// size first: that is what tells the compiler all of them may be read
/// before it knows where the run ends.
#[inline]
fn wide<C: Class>(bytes: &[u8], from: usize) -> Option<usize> {
    let part = match from.checked_add(WIDE) {
        Some(end) => bytes.get(from..end),
        None => None,
    };
    match part {
        Some(part) => {
            let mut window = [0u8; WIDE];
            window.copy_from_slice(part);
            let mut i = 0usize;
            while in_class::<C>(window.get(i)) {
                i = i.wrapping_add(1);
            }
            Some(i)
        }
        None => None,
    }
}

/// The count of leading bytes of `bytes` that are in `C`.
#[inline]
pub fn leading<C: Class>(bytes: &[u8]) -> usize {
    let mut n = 0usize;
    let mut whole = true;
    let mut found = false;
    while whole {
        whole = false;
        if let Some(count) = wide::<C>(bytes, n) {
            n = n.wrapping_add(count);
            if count == WIDE {
                whole = true;
            } else {
                found = true;
            }
        }
    }
    let mut going = !found;
    while going {
        going = in_class::<C>(bytes.get(n));
        if going {
            n = n.wrapping_add(1);
        }
    }
    n
}

/// The count of leading bytes of `bytes` that are in `C`, looked at one at
/// a time. For parts that are short, like a field name.
#[inline]
pub fn leading_short<C: Class>(bytes: &[u8]) -> usize {
    let mut n = 0usize;
    let mut going = true;
    while going {
        going = in_class::<C>(bytes.get(n));
        if going {
            n = n.wrapping_add(1);
        }
    }
    n
}

/// HTTP token characters (RFC 9110 section 5.6.2).
#[derive(Clone, Copy, Debug)]
pub struct Token;
impl Class for Token {
    #[inline]
    fn has(byte: u8) -> bool {
        is_tchar(byte)
    }
}

#[cfg(test)]
mod run_tests {
    use super::*;

    #[test]
    fn a_run_ends_at_the_first_byte_outside_the_class() {
        for len in 0..200usize {
            for stop in 0..=len {
                let mut all = [b'a'; 200];
                if let Some(byte) = all.get_mut(stop) {
                    *byte = b' ';
                }
                if let Some(byte) = all.get_mut(stop.saturating_add(3)) {
                    *byte = b':';
                }
                let bytes = &all[..len];
                let want = bytes.iter().take_while(|byte| is_tchar(**byte)).count();
                assert_eq!(leading_short::<Token>(bytes), want, "{len} {stop}");
                assert_eq!(leading::<Token>(bytes), want, "{len} {stop}");
            }
        }
    }
}
