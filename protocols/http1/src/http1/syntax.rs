//! Encoder validation uses the same target grammar as the byte reader.

use super::Target;
use fictionet_codec::ascii::{Token, leading};

pub(super) fn token(bytes: &[u8]) -> bool {
    !bytes.is_empty() && leading::<Token>(bytes) == bytes.len()
}

pub(super) fn field_byte(byte: u8) -> bool {
    (byte == b'\t') | ((byte >= b' ') & (byte != 127))
}

fn same(bytes: &[u8], word: &[u8]) -> bool {
    if bytes.len() != word.len() {
        return false;
    }
    let mut at = 0usize;
    while at < bytes.len() {
        if !super::same_byte(word.get(at), bytes.get(at), false) {
            return false;
        }
        at = at.saturating_add(1);
    }
    true
}

pub(super) fn valid_target(method: &[u8], bytes: &[u8]) -> bool {
    let mut target = Target::new(same(method, b"CONNECT"), same(method, b"OPTIONS"));
    let mut at = 0usize;
    while at < bytes.len() {
        let byte = match bytes.get(at) {
            Some(byte) => *byte,
            None => return false,
        };
        target.take(byte);
        at = at.saturating_add(1);
    }
    target.result.is_ok() && target.end()
}

/// The bytes of field content.
pub(super) struct FieldByte;
impl fictionet_codec::ascii::Class for FieldByte {
    #[inline]
    fn has(byte: u8) -> bool {
        field_byte(byte)
    }
}

/// The count of leading bytes that are field bytes.
pub(super) fn field_bytes(bytes: &[u8]) -> usize {
    fictionet_codec::ascii::leading::<FieldByte>(bytes)
}

/// Whether a byte can continue an origin-form target.
pub(super) fn target_byte(byte: u8) -> bool {
    (byte > b' ') & (byte < 127) & (byte != b'#')
}

/// The bytes that can continue an origin-form target.
pub(super) struct TargetByte;
impl fictionet_codec::ascii::Class for TargetByte {
    #[inline]
    fn has(byte: u8) -> bool {
        target_byte(byte)
    }
}

/// The count of leading bytes that can continue an origin-form target.
pub(super) fn target_bytes(bytes: &[u8]) -> usize {
    fictionet_codec::ascii::leading::<TargetByte>(bytes)
}

/// Whether there is a byte and it is a space or a tab.
fn is_space(byte: Option<&u8>) -> bool {
    match byte {
        Some(byte) => matches!(*byte, b' ' | b'\t'),
        None => false,
    }
}

/// The count of leading spaces and tabs.
pub(super) fn spaces(bytes: &[u8]) -> usize {
    let mut n = 0usize;
    let mut going = true;
    while going {
        going = is_space(bytes.get(n));
        if going {
            n = n.wrapping_add(1);
        }
    }
    n
}

/// The length of `bytes` without its trailing spaces and tabs.
pub(super) fn trimmed(bytes: &[u8]) -> usize {
    let mut n = bytes.len();
    let mut going = true;
    while going {
        going = match n.checked_sub(1) {
            Some(last) => is_space(bytes.get(last)),
            None => false,
        };
        if going {
            n = n.wrapping_sub(1);
        }
    }
    n
}
