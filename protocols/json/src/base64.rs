//! Canonical unpadded base64url (RFC 4648 §5 and RFC 7515 §2).

const ALPHABET: [u8; 64] = *b"ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789-_";
const INVALID_SEXTET: u8 = 255;
const DECODE_ALPHABET: [u8; 256] = decode_alphabet();

const fn decode_alphabet() -> [u8; 256] {
    let mut table = [INVALID_SEXTET; 256];
    let mut digit = 0;
    while digit < ALPHABET.len() {
        table[ALPHABET[digit] as usize] = digit as u8;
        digit += 1;
    }
    table
}

/// A base64url operation failed.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Error {
    /// The caller's buffer cannot hold the result.
    OutputTooSmall,
    /// A final group of one symbol cannot encode a byte.
    InvalidLength,
    /// The input contains a byte outside the base64url alphabet.
    InvalidCharacter,
    /// The final symbol has nonzero unused bits.
    NonCanonicalTail,
}

/// Encodes bytes as unpadded base64url and returns the number of bytes written.
///
/// # Errors
///
/// Returns [`Error::OutputTooSmall`] before writing if the output does not fit.
pub const fn encode(input: &[u8], output: &mut [u8]) -> Result<usize, Error> {
    let groups = input.len() / 3;
    let remainder = input.len() % 3;
    let tail_bytes = if remainder == 0 { 0 } else { remainder + 1 };
    if groups > output.len() / 4 {
        return Err(Error::OutputTooSmall);
    }
    let full_bytes = groups * 4;
    if tail_bytes > output.len() - full_bytes {
        return Err(Error::OutputTooSmall);
    }

    let mut group = 0;
    while group < groups {
        let read = group * 3;
        let write = group * 4;
        let first = input[read];
        let second = input[read + 1];
        let third = input[read + 2];
        output[write] = ALPHABET[(first / 4) as usize];
        output[write + 1] = ALPHABET[(first % 4 * 16 + second / 16) as usize];
        output[write + 2] = ALPHABET[(second % 16 * 4 + third / 64) as usize];
        output[write + 3] = ALPHABET[(third % 64) as usize];
        group += 1;
    }

    let read = groups * 3;
    if remainder == 1 {
        let first = input[read];
        output[full_bytes] = ALPHABET[(first / 4) as usize];
        output[full_bytes + 1] = ALPHABET[(first % 4 * 16) as usize];
    }
    if remainder == 2 {
        let first = input[read];
        let second = input[read + 1];
        output[full_bytes] = ALPHABET[(first / 4) as usize];
        output[full_bytes + 1] = ALPHABET[(first % 4 * 16 + second / 16) as usize];
        output[full_bytes + 2] = ALPHABET[(second % 16 * 4) as usize];
    }
    Ok(full_bytes + tail_bytes)
}

const fn sextet(byte: u8) -> Result<u8, Error> {
    match byte {
        b'A'..=b'Z' => Ok(byte - b'A'),
        b'a'..=b'z' => Ok(byte - b'a' + 26),
        b'0'..=b'9' => Ok(byte - b'0' + 52),
        b'-' => Ok(62),
        b'_' => Ok(63),
        _ => Err(Error::InvalidCharacter),
    }
}

const fn decode_group(
    input: &[u8],
    output: &mut [u8],
    read: usize,
    write: usize,
) -> Result<(), Error> {
    let first = DECODE_ALPHABET[input[read] as usize];
    let second = DECODE_ALPHABET[input[read + 1] as usize];
    let third = DECODE_ALPHABET[input[read + 2] as usize];
    let fourth = DECODE_ALPHABET[input[read + 3] as usize];
    if (first | second | third | fourth) >= 64 {
        return Err(Error::InvalidCharacter);
    }
    output[write] = first * 4 + second / 16;
    output[write + 1] = second % 16 * 16 + third / 4;
    output[write + 2] = third % 4 * 64 + fourth;
    Ok(())
}

fn decode_groups(input: &[u8], output: &mut [u8], groups: usize) -> Result<(), Error> {
    let mut group = 0;
    while group < groups {
        decode_group(input, output, group * 4, group * 3)?;
        group += 1;
    }
    Ok(())
}

fn decode_tail(input: &[u8], output: &mut [u8], read: usize, write: usize) -> Result<(), Error> {
    let first = sextet(input[read])?;
    let second = sextet(input[read + 1])?;
    if input.len() - read == 2 {
        if second % 16 != 0 {
            return Err(Error::NonCanonicalTail);
        }
        output[write] = first * 4 + second / 16;
        return Ok(());
    }
    let third = sextet(input[read + 2])?;
    if third % 4 != 0 {
        return Err(Error::NonCanonicalTail);
    }
    output[write] = first * 4 + second / 16;
    output[write + 1] = second % 16 * 16 + third / 4;
    Ok(())
}

/// Decodes canonical unpadded base64url and returns the number of bytes written.
///
/// # Errors
///
/// Invalid length and insufficient output capacity are reported before any
/// writes. If a group contains an invalid character or noncanonical tail bits,
/// bytes decoded from previous groups may already have been written.
pub fn decode(input: &[u8], output: &mut [u8]) -> Result<usize, Error> {
    let groups = input.len() / 4;
    let remainder = input.len() % 4;
    if remainder == 1 {
        return Err(Error::InvalidLength);
    }
    let full_bytes = groups * 3;
    let tail_bytes = if remainder == 0 { 0 } else { remainder - 1 };
    let written = full_bytes + tail_bytes;
    if written > output.len() {
        return Err(Error::OutputTooSmall);
    }

    decode_groups(input, output, groups)?;
    if remainder != 0 {
        decode_tail(input, output, groups * 4, full_bytes)?;
    }
    Ok(written)
}

#[cfg(test)]
mod tests {
    use super::{Error, decode, encode};

    #[test]
    fn unpadded_vectors() {
        let vectors: &[(&[u8], &[u8])] = &[
            (b"", b""),
            (b"f", b"Zg"),
            (b"fo", b"Zm8"),
            (b"foo", b"Zm9v"),
            (b"foob", b"Zm9vYg"),
            (b"fooba", b"Zm9vYmE"),
            (b"foobar", b"Zm9vYmFy"),
            (&[251, 255, 255], b"-___"),
        ];
        for &(raw, encoded) in vectors {
            let mut text = [0xff; 9];
            let mut bytes = [0xff; 7];
            assert_eq!(encode(raw, &mut text), Ok(encoded.len()));
            assert_eq!(&text[..encoded.len()], encoded);
            assert_eq!(text[encoded.len()], 0xff);
            assert_eq!(decode(encoded, &mut bytes), Ok(raw.len()));
            assert_eq!(&bytes[..raw.len()], raw);
            assert_eq!(bytes[raw.len()], 0xff);
        }
    }

    #[test]
    fn rejects_malformed_input() {
        let mut output = [0; 8];
        assert_eq!(decode(b"A", &mut output), Err(Error::InvalidLength));
        assert_eq!(decode(b"Zm9vA", &mut output), Err(Error::InvalidLength));
        for invalid in [b"Zg==", b"Zg+_", b"Zg/-", b"Zg\r\n", b"Zg  ", b"Zg\xff_"] {
            assert_eq!(decode(invalid, &mut output), Err(Error::InvalidCharacter));
        }
        for invalid in [b"Zh".as_slice(), b"Zm9", b"Zm9vZh", b"Zm9vZm9"] {
            assert_eq!(decode(invalid, &mut output), Err(Error::NonCanonicalTail));
        }
    }

    #[test]
    fn insufficient_capacity_does_not_write() {
        let mut output = [0xab; 5];
        assert_eq!(encode(b"foob", &mut output), Err(Error::OutputTooSmall));
        assert_eq!(output, [0xab; 5]);
        assert_eq!(decode(b"Zm9vYmFy", &mut output), Err(Error::OutputTooSmall));
        assert_eq!(output, [0xab; 5]);
    }
}
