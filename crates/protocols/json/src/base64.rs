//! Canonical unpadded base64url (RFC 4648 §5 and RFC 7515 §2).

use fictionet_simd::{self as simd, plain, plain::Bytes};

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

// The high byte of each word is not part of the group and is masked away.
const ENCODE_GATHER: Bytes<16> = Bytes([2, 1, 0, 15, 5, 4, 3, 15, 8, 7, 6, 15, 11, 10, 9, 15]);
const ENCODE_OFFSETS: Bytes<16> = Bytes([
    65, 71, 252, 252, 252, 252, 252, 252, 252, 252, 252, 252, 239, 32, 0, 0,
]);

const LOW_CLASS: Bytes<16> = Bytes([
    0x31, 0x30, 0x30, 0x30, 0x30, 0x30, 0x30, 0x30, 0x30, 0x30, 0x38, 0x3a, 0x3a, 0x2a, 0x3a, 0x3c,
]);
const HIGH_CLASS: Bytes<16> = Bytes([
    0x20, 0x20, 0x10, 0x08, 0x01, 0x02, 0x01, 0x06, 0x20, 0x20, 0x20, 0x20, 0x20, 0x20, 0x20, 0x20,
]);
const DECODE_OFFSETS: Bytes<16> = Bytes([0, 0, 17, 4, 191, 191, 185, 185, 0, 0, 0, 0, 0, 0, 0, 0]);
const DECODE_GATHER: Bytes<16> = Bytes([2, 1, 0, 6, 5, 4, 10, 9, 8, 14, 13, 12, 15, 15, 15, 15]);

#[inline]
const fn repeated_word(word: u32) -> Bytes<16> {
    let [a, b, c, d] = word.to_le_bytes();
    Bytes([a, b, c, d, a, b, c, d, a, b, c, d, a, b, c, d])
}

#[inline]
fn encode_block(block: Bytes<16>) -> Bytes<16> {
    let groups = simd::shuffle(block, ENCODE_GATHER);
    let first = simd::and_16(simd::shr32_16::<18>(groups), repeated_word(0x3f));
    let second = simd::and_16(simd::shr32_16::<4>(groups), repeated_word(0x3f00));
    let third = simd::and_16(simd::shl32_16::<10>(groups), repeated_word(0x003f_0000));
    let fourth = simd::and_16(simd::shl32_16::<24>(groups), repeated_word(0x3f00_0000));
    let sextets = simd::or_16(simd::or_16(first, second), simd::or_16(third, fourth));
    let reduced = simd::sub_16(
        simd::subs_16(sextets, plain::splat(51)),
        simd::lt_16(plain::splat(25), sextets),
    );
    simd::add_16(sextets, simd::shuffle(ENCODE_OFFSETS, reduced))
}

#[inline]
fn encode_blocks(input: &[u8], output: &mut [u8], groups: usize) -> usize {
    let mut group = 0;
    while group < groups {
        // Consume twelve bytes. The overlapping read provides sixteen lanes.
        let Some(block) = plain::load::<16>(input, group * 3) else {
            return group;
        };
        let symbols = encode_block(block);
        let Some(()) = plain::store(output, group * 4, symbols) else {
            return group;
        };
        group += 4;
    }
    group
}

#[inline]
fn encode_start(input: &[u8], output: &mut [u8], groups: usize) -> usize {
    if simd::FAST {
        encode_blocks(input, output, groups)
    } else {
        0
    }
}

#[inline]
fn decode_block(block: Bytes<16>) -> Option<Bytes<12>> {
    let high = simd::and_16(plain::shr32::<4, 16>(block), plain::splat(15));
    let class = simd::and_16(
        simd::shuffle(LOW_CLASS, block),
        simd::shuffle(HIGH_CLASS, high),
    );
    // Class bytes are below 0x80. Adding 0x7f marks each nonzero lane.
    if simd::mask(simd::add_16(class, plain::splat(0x7f))) != 0 {
        return None;
    }

    let offsets = simd::shuffle(DECODE_OFFSETS, high);
    let underscore = simd::and_16(simd::eq_16(block, plain::splat(b'_')), plain::splat(33));
    let sextets = simd::add_16(simd::add_16(block, offsets), underscore);
    // Pack the sextet pairs into the two halfwords, then close the gap.
    let lead = simd::and_16(simd::shl32_16::<6>(sextets), repeated_word(0x0fc0_0fc0));
    // The class check ensures that both trailing sextets fit in six bits.
    let trail = simd::and_16(simd::shr32_16::<8>(sextets), repeated_word(0x003f_003f));
    let pairs = simd::or_16(lead, trail);
    let upper = simd::and_16(simd::shl32_16::<12>(pairs), repeated_word(0x00ff_f000));
    let groups = simd::or_16(upper, simd::shr32_16::<16>(pairs));
    let bytes = simd::shuffle(groups, DECODE_GATHER).0;
    Some(Bytes([
        bytes[0], bytes[1], bytes[2], bytes[3], bytes[4], bytes[5], bytes[6], bytes[7], bytes[8],
        bytes[9], bytes[10], bytes[11],
    ]))
}

#[inline]
fn decode_blocks(input: &[u8], output: &mut [u8], groups: usize) -> usize {
    let mut group = 0;
    while group < groups {
        let Some(block) = plain::load::<16>(input, group * 4) else {
            return group;
        };
        // Leave the entire invalid block to the scalar loop. It writes
        // valid groups within this block before reporting the first error.
        let Some(bytes) = decode_block(block) else {
            return group;
        };
        let Some(()) = plain::store(output, group * 3, bytes) else {
            return group;
        };
        group += 4;
    }
    group
}

#[inline]
fn decode_start(input: &[u8], output: &mut [u8], groups: usize) -> usize {
    if simd::FAST {
        decode_blocks(input, output, groups)
    } else {
        0
    }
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
pub fn encode(input: &[u8], output: &mut [u8]) -> Result<usize, Error> {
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

    let mut group = encode_start(input, output, groups);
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

fn decode_groups(
    input: &[u8],
    output: &mut [u8],
    groups: usize,
    start: usize,
) -> Result<(), Error> {
    let mut group = start;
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

    let group = decode_start(input, output, groups);
    decode_groups(input, output, groups, group)?;
    if remainder != 0 {
        decode_tail(input, output, groups * 4, full_bytes)?;
    }
    Ok(written)
}

#[cfg(test)]
mod tests {
    use super::{Error, decode, decode_blocks, decode_groups, decode_tail, encode, encode_blocks};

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

    #[test]
    fn blocks_match_the_reference_through_the_scalar_tail() {
        use ::base64::{Engine, engine::general_purpose::URL_SAFE_NO_PAD};

        let mut sample = 0x21a3_15c7_f519_39bdu64;
        for size in 0..=256 {
            let input: [u8; 256] = core::array::from_fn(|_| {
                sample ^= sample << 13;
                sample ^= sample >> 7;
                sample ^= sample << 17;
                sample.to_le_bytes()[0]
            });
            let input = &input[..size];
            let mut reference = [0xa5; 344];
            let length = URL_SAFE_NO_PAD.encode_slice(input, &mut reference).unwrap();

            // Call the block loop even when the public entry selects scalar.
            let mut prefix = [0xa5; 344];
            let groups = encode_blocks(input, &mut prefix, size / 3);
            assert_eq!(groups, size.saturating_sub(4) / 12 * 4);
            let end = groups * 4;
            assert_eq!(&prefix[..end], &reference[..end]);
            assert!(prefix[end..].iter().all(|&byte| byte == 0xa5));

            let mut encoded = [0xa5; 344];
            assert_eq!(encode(input, &mut encoded), Ok(length));
            assert_eq!(encoded, reference);

            let mut scalar = [0xa5; 257];
            let symbol_groups = length / 4;
            decode_groups(&reference[..length], &mut scalar, symbol_groups, 0).unwrap();
            if !length.is_multiple_of(4) {
                decode_tail(
                    &reference[..length],
                    &mut scalar,
                    symbol_groups * 4,
                    symbol_groups * 3,
                )
                .unwrap();
            }
            assert_eq!(&scalar[..size], input);

            let mut decoded = [0xa5; 257];
            let groups = decode_blocks(&reference[..length], &mut decoded, symbol_groups);
            assert_eq!(groups, symbol_groups / 4 * 4);
            assert_eq!(&decoded[..groups * 3], &scalar[..groups * 3]);
            assert!(decoded[groups * 3..].iter().all(|&byte| byte == 0xa5));
            decoded.fill(0xa5);
            assert_eq!(decode(&reference[..length], &mut decoded), Ok(size));
            assert_eq!(decoded, scalar);
        }
    }

    #[test]
    fn every_decode_byte_preserves_reference_result_and_buffer() {
        let mut text = *b"ABCDEFGHIJKLMNOPabcdefghijklmnop0123456789-_ABCD";
        for lane in 0..16 {
            let original = text[16 + lane];
            for byte in u8::MIN..=u8::MAX {
                text[16 + lane] = byte;
                let mut scalar = [0xa5; 37];
                let status = decode_groups(&text, &mut scalar, 12, 0);
                let mut blocked = [0xa5; 37];
                let start = decode_blocks(&text, &mut blocked, 12);
                if status.is_ok() {
                    assert_eq!(start, 12);
                } else {
                    assert_eq!(start, 4);
                }
                assert!(blocked[start * 3..].iter().all(|&byte| byte == 0xa5));
                assert_eq!(decode_groups(&text, &mut blocked, 12, start), status);
                assert_eq!(blocked, scalar);

                let mut output = [0xa5; 37];
                assert_eq!(decode(&text, &mut output), status.map(|()| 36));
                assert_eq!(output, scalar);
            }
            text[16 + lane] = original;
        }
    }

    #[test]
    fn block_entries_preserve_refusals_and_tail_error_order() {
        let raw = [0; 24];
        let mut encoded = [0xa5; 31];
        assert_eq!(encode(&raw, &mut encoded), Err(Error::OutputTooSmall));
        assert_eq!(encoded, [0xa5; 31]);

        let mut decoded = [0xa5; 24];
        assert_eq!(decode(&[b'!'; 33], &mut decoded), Err(Error::InvalidLength));
        assert_eq!(decoded, [0xa5; 24]);
        assert_eq!(
            decode(&[b'!'; 32], &mut decoded[..23]),
            Err(Error::OutputTooSmall)
        );
        assert_eq!(decoded, [0xa5; 24]);

        let mut noncanonical = [b'A'; 34];
        noncanonical[33] = b'B';
        let mut output = [0xa5; 26];
        assert_eq!(
            decode(&noncanonical, &mut output),
            Err(Error::NonCanonicalTail)
        );
        assert_eq!(&output[..24], &[0; 24]);
        assert_eq!(&output[24..], &[0xa5; 2]);
    }
}
