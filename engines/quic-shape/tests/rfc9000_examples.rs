//! RFC 9000 Appendix A through the engine's own functions: the published
//! variable-length integer and packet number examples, and the engine's
//! decoder against the Appendix A.3 algorithm over a sweep of inputs.

use fictionet_engine_quic_shape::*;

/// RFC 9000 section 16 and Appendix A.1: the published decodings,
/// including the non-shortest two-byte encoding of 37, which a receiver
/// must accept.
#[test]
fn published_varint_examples_decode() {
    let cases: [(&[u8], u64); 5] = [
        (
            &[0xc2, 0x19, 0x7c, 0x5e, 0xff, 0x14, 0xe8, 0x8c],
            151_288_809_941_952_652,
        ),
        (&[0x9d, 0x7f, 0x3e, 0x7d], 494_878_333),
        (&[0x7b, 0xbd], 15_293),
        (&[0x25], 37),
        (&[0x40, 0x25], 37),
    ];
    for (bytes, value) in cases {
        assert_eq!(read_varint(bytes, 0), Some((value, bytes.len())));
        let mut shifted = vec![0xffu8; 3];
        shifted.extend_from_slice(bytes);
        assert_eq!(read_varint(&shifted, 3), Some((value, 3 + bytes.len())));
    }
}

/// RFC 9000 section 16: a varint whose length prefix runs past the end of
/// the buffer is not a value.
#[test]
fn truncated_varints_are_refused() {
    let full = [0xc2, 0x19, 0x7c, 0x5e, 0xff, 0x14, 0xe8, 0x8c];
    for end in 0..full.len() {
        assert_eq!(read_varint(&full[..end], 0), None);
    }
    assert_eq!(read_varint(&[0x9d, 0x7f, 0x3e], 0), None);
    assert_eq!(read_varint(&[0x7b], 0), None);
    assert_eq!(read_varint(&[0x25], 1), None);
}

/// RFC 9000 section 16: every value below 2^62 encodes in the length its
/// two-bit prefix names, and reads back.
#[test]
fn varints_round_trip_at_every_length_boundary() {
    for value in [
        0,
        63,
        64,
        16_383,
        16_384,
        1_073_741_823,
        1_073_741_824,
        (1 << 62) - 1,
    ] {
        let mut buf = [0u8; 8];
        let end = write_varint(&mut buf, 0, value);
        assert_eq!(end, varint_len(value));
        assert_eq!(1usize << (buf[0] >> 6), end);
        assert_eq!(read_varint(&buf[..end], 0), Some((value, end)));
    }
}

/// RFC 9000 section 17.1 and Appendix A.2: with packet 0xabe8b3
/// acknowledged, packet 0xac5c02 needs at least 16 bits and 0xace8fe at
/// least 24. A sender may use more; it must represent more than twice the
/// distance.
#[test]
fn published_packet_number_encoding_examples() {
    let largest_acked = 0x00ab_e8b3;
    for (number, at_least) in [(0x00ac_5c02u64, 2usize), (0x00ac_e8fe, 3)] {
        let octets = packet_number_octets(true, largest_acked, number);
        assert!(octets >= at_least);
        assert!(octets <= 4);
        assert!(2 * (number - largest_acked) < 1u64 << (8 * octets));
    }
}

/// RFC 9000 Appendix A.3: with 0xa82f30ea the largest processed number, the
/// 16-bit value 0x9b32 decodes to 0xa82f9b32.
#[test]
fn published_packet_number_decoding_example() {
    assert_eq!(
        decode_number(Some(0xa82f_30ea), 2, 0x9b32),
        Some(0xa82f_9b32)
    );
}

/// The Appendix A.3 algorithm, transcribed with wide arithmetic so that
/// none of its steps wraps.
fn appendix_a3(largest: u64, truncated: u64, octets: usize) -> u64 {
    let expected = largest as i128 + 1;
    let win = 1i128 << (8 * octets);
    let hwin = win / 2;
    let candidate = (expected & !(win - 1)) | truncated as i128;
    if candidate <= expected - hwin && candidate < (1i128 << 62) - win {
        return (candidate + win) as u64;
    }
    if candidate > expected + hwin && candidate >= win {
        return (candidate - win) as u64;
    }
    candidate as u64
}

/// RFC 9000 Appendix A.3: the engine's decoder gives the algorithm's
/// value for every length, around every window edge, near zero and near
/// the 2^62 limit.
#[test]
fn decoding_agrees_with_appendix_a3() {
    let mut largests = vec![0u64, 1, 2, 0xff, 0x100, 0xa82f_30ea, (1 << 62) - 2];
    for octets in 1..=4u32 {
        let win = 1u64 << (8 * octets);
        for base in [win, 3 * win, (1u64 << 62) - win, (1u64 << 62) - 2 * win] {
            for d in [0u64, 1, 2] {
                largests.push(base - 1 - d);
                largests.push(base + d);
                largests.push(base + win / 2 - d);
                largests.push(base + win / 2 + d);
            }
        }
    }
    largests.retain(|&l| l < (1 << 62) - 1);
    for &largest in &largests {
        for octets in 1..=4usize {
            let win = 1u64 << (8 * octets);
            for truncated in [0, 1, win / 2 - 1, win / 2, win / 2 + 1, win - 2, win - 1] {
                for low in [largest & (win - 1), (largest + 1) & (win - 1)] {
                    let t = (truncated ^ low) & (win - 1);
                    let want = appendix_a3(largest, t, octets);
                    if want < (1 << 62) {
                        assert_eq!(
                            decode_number(Some(largest), octets, t),
                            Some(want),
                            "largest {largest} octets {octets} truncated {t}"
                        );
                    }
                }
            }
        }
    }
}

/// RFC 9000 section 17.1: the length the engine chooses lets a receiver
/// whose largest processed number is the largest acknowledged one recover
/// the full number, and before any acknowledgment the full number is sent
/// untruncated.
#[test]
fn chosen_lengths_decode_at_the_receiver() {
    for number in [
        0u64,
        1,
        0xff,
        0x100,
        0xffff,
        0x1_0000,
        0xff_ffff,
        0xffff_ffff,
    ] {
        let octets = packet_number_octets(false, 0, number);
        assert!((1..=4).contains(&octets));
        assert!(number < 1u64 << (8 * octets));
    }
    assert_eq!(packet_number_octets(false, 0, 1 << 32), 0);
    for largest_acked in [0u64, 7, 0x00ab_e8b3, 1 << 40] {
        for distance in [1u64, 2, 127, 128, 32_767, 32_768, (1 << 23) - 1, 1 << 23] {
            let number = largest_acked + distance;
            let octets = packet_number_octets(true, largest_acked, number);
            if 2 * distance >= 1 << 32 {
                assert_eq!(octets, 0);
                continue;
            }
            assert!((1..=4).contains(&octets));
            assert!(2 * distance < 1u64 << (8 * octets));
            let truncated = number & ((1u64 << (8 * octets)) - 1);
            assert_eq!(
                decode_number(Some(largest_acked), octets, truncated),
                Some(number)
            );
        }
    }
}
