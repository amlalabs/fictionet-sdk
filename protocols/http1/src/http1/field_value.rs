//! Runs within a field value, before whitespace trimming (RFC 9110 5.5).
//! CR, LF and NUL take the rejecting path; HTAB and obs-text are allowed.

use fictionet_codec::ascii::{Class, leading};

/// The octets of a strict recipient's raw field value. Leading and trailing
/// whitespace is accepted here and excluded from the delivered value later.
struct FieldValue;

impl Class for FieldValue {
    #[inline]
    fn has(byte: u8) -> bool {
        (byte == b'\t') | ((byte >= b' ') & (byte != 0x7f))
    }
}

/// The longest prefix made of field-vchar, SP and HTAB. The first other
/// octet is outside that prefix, whether a line ending or an invalid control.
/// The shared scanner examines local blocks of sixty-four octets.
#[inline]
pub fn field_value_run(bytes: &[u8]) -> usize {
    leading::<FieldValue>(bytes)
}

#[cfg(test)]
mod tests {
    use super::field_value_run;

    #[test]
    fn the_first_control_stops_the_run_at_every_block_position() {
        for len in [0, 1, 63, 64, 65, 127, 128, 129] {
            for at in 0..len {
                for byte in 0..=u8::MAX {
                    let mut bytes = [b'x'; 129];
                    bytes[at] = byte;
                    let allowed = byte == b'\t' || (byte >= b' ' && byte != 0x7f);
                    let want = if allowed { len } else { at };
                    assert_eq!(field_value_run(&bytes[..len]), want);
                }
            }
        }
    }

    #[test]
    fn whitespace_and_obs_text_remain_in_the_raw_value() {
        assert_eq!(field_value_run(b" \tvalue\t \r\nnext"), 9);
        assert_eq!(field_value_run(b"\x80\xff\t \0next"), 4);
        assert_eq!(field_value_run(b"a\nb"), 1);
        assert_eq!(field_value_run(b""), 0);
    }
}
