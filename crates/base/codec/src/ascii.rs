//! ASCII wire syntax without string pattern machinery.

use crate::emit::Emit;
use crate::parse::{byte_at, last_byte, rest};

/// A `%` in percent-encoded text is not followed by two hex digits.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct BadEscape;

/// The value of the hex digit `c`, upper or lower case, or `None` if `c` is
/// not a hex digit.
#[must_use]
pub const fn hex_value(c: u8) -> Option<u8> {
    match c {
        b'0'..=b'9' => Some(c.wrapping_sub(b'0')),
        b'a'..=b'f' => Some(c.wrapping_sub(b'a').wrapping_add(10)),
        b'A'..=b'F' => Some(c.wrapping_sub(b'A').wrapping_add(10)),
        _ => None,
    }
}

/// The lowercase hex digit for the low four bits of `value`.
#[must_use]
pub const fn hex_lower(value: u8) -> u8 {
    match value & 15 {
        v @ 0..=9 => b'0'.wrapping_add(v),
        v => b'a'.wrapping_add(v.wrapping_sub(10)),
    }
}

/// The uppercase hex digit for the low four bits of `value`.
#[must_use]
pub const fn hex_upper(value: u8) -> u8 {
    match value & 15 {
        v @ 0..=9 => b'0'.wrapping_add(v),
        v => b'A'.wrapping_add(v.wrapping_sub(10)),
    }
}

/// Whether `c` is an ASCII digit.
#[inline]
#[expect(
    clippy::manual_is_ascii_check,
    reason = "u8::is_ascii_digit translates to an axiom."
)]
const fn is_digit(c: u8) -> bool {
    matches!(c, b'0'..=b'9')
}

/// Whether `c` is an ASCII letter or digit.
#[inline]
const fn is_alphanumeric(c: u8) -> bool {
    matches!(c, b'0'..=b'9' | b'A'..=b'Z' | b'a'..=b'z')
}

/// The HTTP token characters (RFC 9110 section 5.6.2), by octet value: the
/// digits, the letters, and ``!#$%&'*+-.^_`|~``. Each row holds eight
/// octets and starts at the value in its comment.
#[rustfmt::skip]
const TCHAR: [bool; 256] = [
    false, false, false, false, false, false, false, false, // 0x00
    false, false, false, false, false, false, false, false, // 0x08
    false, false, false, false, false, false, false, false, // 0x10
    false, false, false, false, false, false, false, false, // 0x18
    false, true,  false, true,  true,  true,  true,  true,  // 0x20
    false, false, true,  true,  false, true,  true,  false, // 0x28
    true,  true,  true,  true,  true,  true,  true,  true,  // 0x30
    true,  true,  false, false, false, false, false, false, // 0x38
    false, true,  true,  true,  true,  true,  true,  true,  // 0x40
    true,  true,  true,  true,  true,  true,  true,  true,  // 0x48
    true,  true,  true,  true,  true,  true,  true,  true,  // 0x50
    true,  true,  true,  false, false, false, true,  true,  // 0x58
    true,  true,  true,  true,  true,  true,  true,  true,  // 0x60
    true,  true,  true,  true,  true,  true,  true,  true,  // 0x68
    true,  true,  true,  true,  true,  true,  true,  true,  // 0x70
    true,  true,  true,  false, true,  false, true,  false, // 0x78
    false, false, false, false, false, false, false, false, // 0x80
    false, false, false, false, false, false, false, false, // 0x88
    false, false, false, false, false, false, false, false, // 0x90
    false, false, false, false, false, false, false, false, // 0x98
    false, false, false, false, false, false, false, false, // 0xA0
    false, false, false, false, false, false, false, false, // 0xA8
    false, false, false, false, false, false, false, false, // 0xB0
    false, false, false, false, false, false, false, false, // 0xB8
    false, false, false, false, false, false, false, false, // 0xC0
    false, false, false, false, false, false, false, false, // 0xC8
    false, false, false, false, false, false, false, false, // 0xD0
    false, false, false, false, false, false, false, false, // 0xD8
    false, false, false, false, false, false, false, false, // 0xE0
    false, false, false, false, false, false, false, false, // 0xE8
    false, false, false, false, false, false, false, false, // 0xF0
    false, false, false, false, false, false, false, false, // 0xF8
];

/// Whether `c` is an HTTP token character (RFC 9110 section 5.6.2). One
/// lookup: the list of ranges and characters compiles to a dozen compares
/// per octet.
#[inline]
#[must_use]
pub const fn is_tchar(c: u8) -> bool {
    TCHAR[c as usize]
}

/// `is_tchar` as RFC 9110 section 5.6.2 lists it.
#[cfg(test)]
const fn is_tchar_listed(c: u8) -> bool {
    is_alphanumeric(c)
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

/// Whether `c` is a SIP token character (RFC 3261 section 25.1).
#[must_use]
pub const fn is_sip_token_byte(c: u8) -> bool {
    is_alphanumeric(c)
        || matches!(
            c,
            b'-' | b'.' | b'!' | b'%' | b'*' | b'_' | b'+' | b'`' | b'\'' | b'~'
        )
}

/// Whether there is a byte and it is optional whitespace: a space or a tab.
#[inline]
const fn is_ows(byte: Option<u8>) -> bool {
    matches!(byte, Some(b' ' | b'\t'))
}

/// `bytes` without its leading and trailing optional whitespace: spaces and
/// tabs (RFC 9110 section 5.6.3).
#[must_use]
pub fn trim_ows(bytes: &[u8]) -> &[u8] {
    let mut start = 0usize;
    while is_ows(byte_at(bytes, start)) {
        start = start.saturating_add(1);
    }
    let mut end = bytes.len();
    while end > start && is_ows(byte_at(bytes, end.saturating_sub(1))) {
        end = end.saturating_sub(1);
    }
    match bytes.get(start..end) {
        Some(trimmed) => trimmed,
        None => &[],
    }
}

/// `text` without its leading and trailing spaces and tabs. Other
/// whitespace stays.
#[must_use]
pub fn trim_ows_str(text: &str) -> &str {
    let mut start = 0usize;
    let mut end = text.len();
    let mut bytes = text.as_bytes();
    while bytes.first().is_some_and(|b| *b == b' ' || *b == b'\t') {
        start = start.saturating_add(1);
        bytes = rest(bytes, 1);
    }
    while bytes.last().is_some_and(|b| *b == b' ' || *b == b'\t') {
        end = end.saturating_sub(1);
        bytes = match bytes.get(..bytes.len().saturating_sub(1)) {
            Some(rest) => rest,
            None => &[],
        };
    }
    match text.get(start..end) {
        Some(trimmed) => trimmed,
        None => "",
    }
}

/// `line` without its last byte if that byte is a carriage return.
#[must_use]
pub fn trim_cr(line: &[u8]) -> &[u8] {
    if matches!(last_byte(line), Some(b'\r')) {
        match line.get(..line.len().saturating_sub(1)) {
            Some(rest) => rest,
            None => &[],
        }
    } else {
        line
    }
}

/// The number written in the ASCII decimal `digits`. It is `None` unless
/// there are one to `most_digits` digits, nothing else, and the number is
/// at most `most`. Leading zeros are allowed.
#[must_use]
pub fn decimal(digits: &[u8], most_digits: usize, most: u64) -> Option<u64> {
    if digits.is_empty() | (digits.len() > most_digits) {
        return None;
    }
    let mut valid = true;
    let mut number = 0u64;
    for &c in digits {
        if valid {
            match c.checked_sub(b'0') {
                Some(digit) if digit < 10 => match number.checked_mul(10) {
                    Some(tens) => match tens.checked_add(u64::from(digit)) {
                        Some(n) => {
                            number = n;
                            valid = n <= most;
                        }
                        None => valid = false,
                    },
                    None => valid = false,
                },
                _ => valid = false,
            }
        }
    }
    if valid { Some(number) } else { None }
}

/// Whether every `%` in `bytes` starts an escape of two hex digits and
/// every byte outside an escape passes `allowed`.
pub fn is_percent_encoded(bytes: &[u8], allowed: impl Fn(u8) -> bool) -> bool {
    let mut valid = true;
    let mut at = 0usize;
    while valid && at < bytes.len() {
        match bytes.get(at) {
            Some(&b'%') => {
                let high = bytes.get(at.saturating_add(1));
                let low = bytes.get(at.saturating_add(2));
                valid = high.is_some_and(|b| hex_value(*b).is_some())
                    && low.is_some_and(|b| hex_value(*b).is_some());
                at = at.saturating_add(3);
            }
            Some(&byte) => {
                valid = allowed(byte);
                at = at.saturating_add(1);
            }
            None => valid = false,
        }
    }
    valid
}

/// Whether `c` may stand unescaped in a URI host name: an unreserved
/// character or a sub-delimiter (RFC 3986 section 3.2.2).
#[must_use]
pub const fn is_uri_reg_name_char(c: u8) -> bool {
    is_alphanumeric(c)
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

/// Whether `bytes` is percent-encoded text whose bytes outside escapes are
/// host name characters or in `extra`.
#[must_use]
pub fn is_uri_component(bytes: &[u8], extra: &[u8]) -> bool {
    is_percent_encoded(bytes, |c| is_uri_reg_name_char(c) || extra.contains(&c))
}

fn ipv4(bytes: &[u8]) -> bool {
    let mut groups = 0usize;
    let mut digits = 0usize;
    let mut value = 0u16;
    let mut zero = false;
    let mut valid = true;
    for &byte in bytes {
        if byte == b'.' {
            valid = valid && digits != 0;
            groups = groups.saturating_add(1);
            digits = 0;
            value = 0;
        } else if is_digit(byte) {
            valid = valid && !(zero && digits != 0);
            zero = digits == 0 && byte == b'0';
            digits = digits.saturating_add(1);
            // Past 255 the address is refused for good, so the group's
            // value stops growing there and never overflows.
            if value <= 255 {
                value = value * 10 + u16::from(byte.wrapping_sub(b'0'));
            }
            valid = valid && digits <= 3 && value <= 255;
        } else {
            valid = false;
        }
    }
    valid && groups == 3 && digits != 0
}

fn ipv6(bytes: &[u8]) -> bool {
    let mut compressed =
        matches!(byte_at(bytes, 0), Some(b':')) && matches!(byte_at(bytes, 1), Some(b':'));
    let mut groups = 0usize;
    let mut valid = !bytes.is_empty();
    let mut at = if compressed { 2 } else { 0 };
    while valid && at < bytes.len() {
        let mut end = at;
        let mut hex = true;
        while let Some(byte) = byte_at(bytes, end) {
            if byte == b':' {
                break;
            }
            hex = hex && hex_value(byte).is_some();
            end = end.saturating_add(1);
        }
        if hex {
            let size = end.saturating_sub(at);
            valid = size != 0 && size <= 4;
            groups = groups.saturating_add(1);
            if end == bytes.len() {
                at = end;
            } else {
                at = end.saturating_add(1);
                if matches!(byte_at(bytes, at), Some(b':')) {
                    valid = valid && !compressed;
                    compressed = true;
                    at = at.saturating_add(1);
                } else {
                    valid = valid && at < bytes.len();
                }
            }
        } else {
            valid = ipv4(rest(bytes, at));
            groups = groups.saturating_add(2);
            at = bytes.len();
        }
    }
    valid && if compressed { groups < 8 } else { groups == 8 }
}

fn ipvfuture(bytes: &[u8]) -> bool {
    let mut valid = true;
    let mut at = 0usize;
    let mut dotted = false;
    while valid && !dotted && at < bytes.len() {
        match byte_at(bytes, at) {
            Some(b'.') => dotted = true,
            Some(byte) => valid = hex_value(byte).is_some(),
            None => valid = false,
        }
        at = at.saturating_add(1);
    }
    if !valid || !dotted || at <= 1 || at >= bytes.len() {
        return false;
    }
    while valid && at < bytes.len() {
        match byte_at(bytes, at) {
            Some(byte) => valid = is_uri_reg_name_char(byte) || byte == b':',
            None => valid = false,
        }
        at = at.saturating_add(1);
    }
    valid
}

/// Whether `bytes` is what goes between the brackets of a URI IP literal:
/// an IPv6 address or an `IPvFuture` address (RFC 3986 section 3.2.2).
#[must_use]
pub fn is_uri_ip_literal(bytes: &[u8]) -> bool {
    if matches!(byte_at(bytes, 0), Some(b'v' | b'V')) {
        ipvfuture(rest(bytes, 1))
    } else {
        ipv6(bytes)
    }
}

/// Writes the bytes that percent-encoded text stands for: each `%` and two
/// hex digits becomes the byte they spell.
#[derive(Clone, Copy, Debug)]
pub struct PercentDecode<'a> {
    pub(crate) rest: &'a [u8],
    pub(crate) plus_is_space: bool,
}

impl<'a> PercentDecode<'a> {
    /// A decoder over `bytes` that takes any input. A `%` not followed by
    /// two hex digits is written as it is. With `plus_is_space`, each `+`
    /// is written as a space, as form data uses it.
    #[must_use]
    pub const fn lenient(bytes: &'a [u8], plus_is_space: bool) -> Self {
        Self {
            rest: bytes,
            plus_is_space,
        }
    }
    /// A decoder over `bytes` after a check that every `%` starts an
    /// escape. A `+` is written as it is.
    ///
    /// # Errors
    ///
    /// Returns [`BadEscape`] when a `%` in `bytes` is not followed by two
    /// hex digits.
    pub fn strict(bytes: &'a [u8]) -> Result<Self, BadEscape> {
        if is_percent_encoded(bytes, |_| true) {
            Ok(Self::lenient(bytes, false))
        } else {
            Err(BadEscape)
        }
    }
}

/// The value of the hex digit at `at`, if there is one.
#[inline]
fn hex_at(bytes: &[u8], at: usize) -> Option<u8> {
    match byte_at(bytes, at) {
        Some(byte) => hex_value(byte),
        None => None,
    }
}

impl Emit for PercentDecode<'_> {
    fn emit(&mut self, out: &mut [u8]) -> (usize, bool) {
        let mut written = 0usize;
        while written < out.len() && !self.rest.is_empty() {
            let Some(first) = byte_at(self.rest, 0) else {
                break;
            };
            let (byte, used) = if first == b'%' {
                match (hex_at(self.rest, 1), hex_at(self.rest, 2)) {
                    (Some(high), Some(low)) => ((high << 4) | low, 3),
                    _ => (b'%', 1),
                }
            } else {
                (
                    if first == b'+' && self.plus_is_space {
                        b' '
                    } else {
                        first
                    },
                    1,
                )
            };
            if let Some(slot) = out.get_mut(written) {
                *slot = byte;
            }
            self.rest = rest(self.rest, used);
            written = written.saturating_add(1);
        }
        (written, self.rest.is_empty())
    }
}

#[cfg(test)]
mod tests {
    extern crate std;

    #[test]
    fn address_syntax_agrees_with_the_standard_parser() {
        for left in 0..=9 {
            for right in 0..=9 {
                for group in ["0", "aBcD", "00000", "", "g"] {
                    let first = std::vec![group; left].join(":");
                    let last = std::vec![group; right].join(":");
                    for text in [
                        std::format!("{first}::{last}"),
                        std::format!("{first}:{last}"),
                        std::format!("{first}::{last}::"),
                    ] {
                        assert_eq!(
                            super::is_uri_ip_literal(text.as_bytes()),
                            text.parse::<core::net::Ipv6Addr>().is_ok()
                        );
                    }
                }
            }
        }
        for prefix in ["", "::", "::ffff:", "1:2:3:4:5:6:", "1:2:3:4:5::"] {
            for tail in [
                "0.0.0.0",
                "192.168.1.1",
                "256.0.0.1",
                "01.2.3.4",
                "1.2.3",
                "1.2.3.4:",
            ] {
                let text = std::format!("{prefix}{tail}");
                assert_eq!(
                    super::is_uri_ip_literal(text.as_bytes()),
                    text.parse::<core::net::Ipv6Addr>().is_ok()
                );
            }
        }
    }

    #[test]
    fn trimming_preserves_unicode_and_agrees_with_string_trimming() {
        for text in ["", " \t", "\tαβ \t", "\t😀\n ", "\u{a0}x\u{a0}", "abc"] {
            assert_eq!(super::trim_ows_str(text), text.trim_matches([' ', '\t']));
        }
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
#[must_use]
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
#[must_use]
pub fn leading_short<C: Class>(bytes: &[u8]) -> usize {
    // The count goes up on every pass and the loop ends on a branch, so
    // the next byte's address never waits for this byte's class: one less
    // than the passes is the count.
    let mut passed = 0usize;
    let mut going = true;
    while going {
        going = in_class::<C>(bytes.get(passed));
        passed = passed.wrapping_add(1);
    }
    passed.wrapping_sub(1)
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
    fn the_token_table_holds_the_listed_characters() {
        for c in 0..=255u8 {
            assert_eq!(is_tchar(c), is_tchar_listed(c), "{c}");
        }
    }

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
