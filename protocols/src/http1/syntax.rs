//! Encoder validation uses the same target grammar as the byte reader.

use super::Target;
use fictionet_codec::ascii::is_tchar;

pub(super) fn token(bytes: &[u8]) -> bool {
    !bytes.is_empty() && bytes.iter().all(|&byte| is_tchar(byte))
}

pub(super) fn field_byte(byte: u8) -> bool {
    byte == b'\t' || (byte >= b' ' && byte != 127)
}

pub(super) fn valid_target(method: &[u8], bytes: &[u8]) -> bool {
    let mut target = Target::new(method == b"CONNECT", method == b"OPTIONS");
    bytes.iter().all(|&byte| target.byte(byte).is_ok()) && target.end()
}
