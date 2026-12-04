//! The codec's building blocks: fixed and variable numbers, arrays, lines,
//! BER, base64, ASCII helpers and checksums, each read and
//! written at every cut of the input.

use crate::drive;

use drive::{Varied, emit_in, run, same_however_cut, same_in_any_room};
use fictionet_codec::FromIter;
use fictionet_codec::ascii::{self, PercentDecode};
use fictionet_codec::base64::{self, Decode, Encode, Padding};
use fictionet_codec::ber::{Base128, Base128Error, Extent, Length, LengthError, PutBase128};
use fictionet_codec::checksum::{self, Crc, Internet};
use fictionet_codec::emit::{Each, PutArray, PutBytes, PutLine, PutUint};
use fictionet_codec::leb128::{self, Leb128, Leb128Error, PutLeb128};
use fictionet_codec::parse::{
    Be, Item, Le, LineError, Part, ReadArray, Repeat, Seq, Span, Uint, UintError, Until,
};
use fictionet_codec::{Fed, Parse};
use fictionet_codec::{SM, Source};
use fictionet_core::{Piece, Time};

macro_rules! numbers {
    ($($width:literal),*) => {
        #[test]
        fn fixed_numbers_follow_byte_order_and_ignore_chunk_boundaries() -> Result<(), UintError> {
            let mut varied = Varied(1);
            $(
                let stream = varied.bytes($width * 3);
                for big in [true, false] {
                    let expected: Vec<_> = stream.chunks($width).map(|bytes| {
                        let value = if big {
                            bytes.iter().fold(0u64, |n, b| n.wrapping_mul(256) | u64::from(*b))
                        } else {
                            bytes.iter().rev().fold(0u64, |n, b| n.wrapping_mul(256) | u64::from(*b))
                        };
                        Fed::Last(value)
                    }).collect();
                    let found = if big {
                        same_however_cut(Uint::<$width, Be>::new, &stream)?
                    } else {
                        same_however_cut(Uint::<$width, Le>::new, &stream)?
                    };
                    assert_eq!(found, expected);
                }
                let n = varied.next() >> (64 - 8 * $width);
                let big = same_in_any_room(|| PutUint::<$width, Be>::new(n));
                let little = same_in_any_room(|| PutUint::<$width, Le>::new(n));
                assert_eq!(run(Uint::<$width, Be>::new(), &[&big])?, vec![Fed::Last(n)]);
                assert_eq!(run(Uint::<$width, Le>::new(), &[&little])?, vec![Fed::Last(n)]);
            )*
            Ok(())
        }
    }
}
numbers!(1, 2, 3, 4, 5, 6, 7, 8);

#[test]
fn numeric_limits_and_partial_numbers_report_errors() {
    for width in [0usize, 1] {
        let mut bad = Uint::<0, Be>::new();
        let mut source = Piece::new([u8::try_from(width).unwrap()]);
        bad.step(Time(0), &mut source);
        assert!(matches!(bad.next(), Some(Err(UintError::Large))));
        assert!(!source.is_empty());
    }
    let mut input = Piece::new([1, 0, 0]);
    let mut narrow = Uint::<2, Be, u8>::new();
    narrow.step(Time(0), &mut input);
    assert!(matches!(narrow.next(), Some(Err(UintError::Large))));
    assert!(!input.is_empty(), "errors stop at the failing field");
    assert!(narrow.step(Time(0), &mut input).is_none());
    let mut partial = Uint::<4, Be>::new();
    partial.step(Time(0), &mut Piece::new([1, 2]));
    assert!(matches!(partial.end(), Err(UintError::Cut)));
    partial.step(Time(0), &mut Piece::new([3, 4]));
    assert!(matches!(partial.next(), Some(Ok(Fed::Last(_)))));
}

#[test]
fn arrays_round_trip_and_empty_arrays_leave_input_alone() -> Result<(), fictionet_codec::Cut> {
    let input: Vec<u8> = (0..15).collect();
    let values = same_however_cut(ReadArray::<5>::new, &input)?;
    let mut joined = Vec::new();
    for value in values {
        joined.extend(value.found());
    }
    assert_eq!(joined, input);
    let bytes = [3, 4, 5];
    let wire = same_in_any_room(|| PutArray::new(bytes));
    assert_eq!(
        run(ReadArray::<3>::new(), &[&wire])?,
        vec![Fed::Last(bytes)]
    );
    let mut empty = ReadArray::<0>::new();
    let mut piece = Piece::new(bytes);
    empty.step(Time(0), &mut piece);
    assert!(matches!(empty.next(), Some(Ok(Fed::Last([])))));
    assert_eq!(piece.as_ref(), bytes);
    assert!(empty.step(Time(0), &mut piece).is_none());
    let mut partial = ReadArray::<3>::new();
    partial.step(Time(0), &mut Piece::new([1]));
    assert!(partial.end().is_err());
    Ok(())
}

#[test]
fn lines_are_positions_in_the_message_at_every_cut() -> Result<(), LineError> {
    let input = b"short\na longer line\n\n";
    let found = same_however_cut(Until::<b'\n'>::new, input)?;
    let expected: Vec<_> = input
        .split_inclusive(|b| *b == b'\n')
        .map(|line| {
            Fed::Last(Span {
                start: 0,
                end: line.len().saturating_sub(1),
            })
        })
        .collect();
    assert_eq!(found, expected);
    let mut partial = Until::<b'\n'>::new();
    partial.step(Time(0), &mut Piece::new(b"unfinished"));
    assert!(partial.end().is_err());
    let line = b"an emitted line";
    if let Ok(emitter) = PutLine::<b'\n'>::new(line) {
        let wire = emit_in(emitter, 1);
        let found = run(Until::<b'\n'>::new(), &[&wire])?;
        assert!(matches!(found.as_slice(), [Fed::Last(span)] if span.of(&wire) == Some(&line[..])));
    } else {
        panic!("the source line contains no delimiter");
    }
    Ok(())
}

#[test]
fn sequential_parsers_and_emitters_keep_their_order()
-> Result<(), fictionet_codec::parse::SeqError<UintError, LineError>> {
    let mut wire = Vec::new();
    let mut expected = Vec::new();
    for (number, line) in [(123u16, &b"one"[..]), (456, &b"another"[..])] {
        wire.extend(number.to_be_bytes());
        wire.extend(line);
        wire.push(b'\n');
        expected.push(Fed::More(Part::First(number)));
        expected.push(Fed::Last(Part::Second(Span {
            start: 0,
            end: line.len(),
        })));
    }
    let found = same_however_cut(
        || Seq::new(Uint::<2, Be, u16>::new(), Until::<b'\n'>::new()),
        &wire,
    )?;
    assert_eq!(found, expected);
    let first = [1, 2];
    let second = [3, 4, 5];
    let wire = same_in_any_room(|| Seq::new(PutBytes::new(&first), PutBytes::new(&second)));
    assert!(wire.starts_with(&first) && wire.ends_with(&second));
    Ok(())
}

#[test]
fn repeated_values_end_once_without_taking_the_next_message()
-> Result<(), fictionet_codec::parse::RepeatError<UintError>> {
    let values = [17u16, 256, 900];
    let wire =
        same_in_any_room(|| Each::new(values.into_iter().map(|n| PutUint::<2, Be>::new(n.into()))));
    let found = same_however_cut(
        || Repeat::new(Uint::<2, Be, u16>::new(), values.len()),
        &wire,
    )?;
    let expected: Vec<_> = values
        .into_iter()
        .enumerate()
        .map(|(i, n)| Fed::More(Item::Nth(i, n)))
        .chain(core::iter::once(Fed::Last(Item::End)))
        .collect();
    assert_eq!(found, expected);
    let mut empty = Repeat::new(Uint::<1, Be>::new(), 0);
    let mut piece = Piece::new([8]);
    empty.step(Time(0), &mut piece);
    assert!(matches!(empty.next(), Some(Ok(Fed::Last(Item::End)))));
    assert!(!piece.is_empty());
    assert!(empty.next().is_none());
    Ok(())
}

#[test]
fn variable_numbers_round_trip_across_all_cuts() -> Result<(), Leb128Error> {
    let numbers = [0, 127, 128, 8192, u64::MAX];
    let mut wire = Vec::new();
    for number in numbers {
        wire.extend(same_in_any_room(|| PutLeb128::new(number)));
    }
    assert_eq!(
        same_however_cut(|| Leb128::new(10, u64::MAX), &wire)?,
        numbers.map(Fed::Last)
    );
    for n in [i64::MIN, -8192, -1, 0, 1, 8192, i64::MAX] {
        assert_eq!(leb128::zigzag_decode64(leb128::zigzag_encode64(n)), n);
    }
    for n in [i32::MIN, -127, -1, 0, 1, 127, i32::MAX] {
        assert_eq!(leb128::zigzag_decode32(leb128::zigzag_encode32(n)), n);
    }
    Ok(())
}

#[test]
fn base128_round_trips_and_refuses_nonminimal_or_large_numbers() -> Result<(), Base128Error> {
    let numbers = [0, 127, 128, 8192, u128::MAX];
    let mut wire = Vec::new();
    for number in numbers {
        wire.extend(emit_in(PutBase128::new(number, u128::MAX)?, 2));
    }
    assert_eq!(
        same_however_cut(|| Base128::new(u128::MAX), &wire)?,
        numbers.map(Fed::Last)
    );
    assert!(run(Base128::new(u128::MAX), &[&[0x80, 0]]).is_err());
    assert!(run(Base128::new(127), &[&[0x81, 0]]).is_err());
    assert!(run(Base128::new(u128::MAX), &[&[0x81]]).is_err());
    assert!(run(Leb128::new(1, u64::MAX), &[&[0x81, 0]]).is_err());
    assert!(run(Leb128::new(10, u64::MAX), &[&[0xff; 10]]).is_err());
    Ok(())
}

#[test]
fn ber_lengths_respect_canonical_form_limits_and_input_end() -> Result<(), LengthError> {
    let values = [0usize, 1, 127, 128, 256, 65536];
    let mut wire = Vec::new();
    for value in values {
        if value < 128 {
            wire.push(u8::try_from(value).unwrap());
        } else {
            let bytes = value.to_be_bytes();
            let body: Vec<_> = bytes.into_iter().skip_while(|b| *b == 0).collect();
            wire.push(0x80 | u8::try_from(body.len()).unwrap());
            wire.extend(body);
        }
    }
    let expected = values.map(|n| Fed::Last(Extent::Definite(n)));
    assert_eq!(same_however_cut(|| Length::new(8, true), &wire)?, expected);
    for invalid in [
        &[0xff][..],
        &[0x81, 1][..],
        &[0x82, 0, 128][..],
        &[0x82, 1][..],
    ] {
        assert!(run(Length::new(8, true), &[invalid]).is_err());
    }
    assert!(run(Length::new(1, false), &[&[0x82, 1, 0]]).is_err());
    assert!(matches!(
        run(Length::new(8, true), &[&[0x80]])?.as_slice(),
        [Fed::Last(Extent::Indefinite)]
    ));
    Ok(())
}

#[test]
fn base64_round_trips_and_validation_checks_padding_and_unused_bits()
-> Result<(), base64::NotBase64> {
    let mut varied = Varied(9);
    for len in 0..32 {
        let data = varied.bytes(len);
        let encoded = same_in_any_room(|| Encode::new(&data));
        assert!(base64::is_valid(&encoded, Padding::Canonical));
        assert_eq!(
            encoded.len(),
            Encode::encoded_len(data.len()).into_iter().sum()
        );
        assert_eq!(emit_in(Decode::new(&encoded, Padding::Canonical)?, 1), data);
        for byte in &encoded {
            if *byte != b'=' {
                assert_eq!(base64::digit(*byte).map(base64::symbol), Some(*byte));
            }
        }
    }
    for invalid in [
        &b"A"[..],
        &b"===="[..],
        &b"AA=A"[..],
        &b"AB=="[..],
        &b"AA\nA"[..],
    ] {
        assert!(!base64::is_valid(invalid, Padding::Canonical));
    }
    Ok(())
}

#[test]
fn ascii_helpers_follow_their_definitions() -> Result<(), ascii::BadEscape> {
    for byte in 0..=u8::MAX {
        if let Some(n) = ascii::hex_value(byte) {
            assert!(byte.is_ascii_hexdigit());
            assert_eq!(ascii::hex_value(ascii::hex_lower(n)), Some(n));
            assert_eq!(ascii::hex_value(ascii::hex_upper(n)), Some(n));
        } else {
            assert!(!byte.is_ascii_hexdigit());
        }
    }
    for n in [0u64, 1, 100, u64::MAX] {
        let digits = n.to_string();
        assert_eq!(ascii::decimal(digits.as_bytes(), digits.len(), n), Some(n));
        assert!(ascii::decimal(digits.as_bytes(), digits.len().saturating_sub(1), n).is_none());
    }
    let bytes: Vec<_> = (0..=u8::MAX).collect();
    let escaped: Vec<_> = bytes
        .iter()
        .flat_map(|b| [b'%', ascii::hex_upper(*b >> 4), ascii::hex_lower(*b)])
        .collect();
    assert!(ascii::is_percent_encoded(&escaped, |_| false));
    assert_eq!(emit_in(PercentDecode::strict(&escaped)?, 1), bytes);
    assert!(PercentDecode::strict(b"%x0").is_err());
    let text = "words";
    let padded = std::format!(" \t{text}\t ");
    assert_eq!(ascii::trim_ows(padded.as_bytes()), text.as_bytes());
    assert_eq!(ascii::trim_ows_str(&padded), text);
    assert_eq!(ascii::trim_cr(b"words\r"), text.as_bytes());
    assert!(ascii::is_uri_ip_literal(b"::1"));
    assert!(ascii::is_uri_ip_literal(b"v1.example"));
    assert!(!ascii::is_uri_ip_literal(b"not an address"));
    Ok(())
}

#[test]
fn checksums_follow_their_definitions_and_are_independent_of_chunks() {
    let mut varied = Varied(10);
    for len in [0, 1, 2, 7, 21, 100, 1500] {
        let data = varied.bytes(len);
        let mut sum: u128 = data
            .chunks(2)
            .map(|chunk| match chunk {
                [a, b] => u128::from(*a) * 256 + u128::from(*b),
                [a] => u128::from(*a) * 256,
                _ => 0,
            })
            .sum();
        while sum > 65535 {
            sum = (sum & 65535) + (sum >> 16);
        }
        assert_eq!(checksum::internet(&data), !u16::try_from(sum).unwrap());
        for cut in 0..=data.len() {
            let (before, after) = data.split_at(cut);
            let mut internet = Internet::new();
            internet.step(Time(0), &mut Piece::new(before));
            internet.step(Time(0), &mut Piece::new(after));
            assert_eq!(internet.value(), checksum::internet(&data));
            for polynomial in [0xedb8_8320, 0x82f6_3b78] {
                let mut model = !0u32;
                for b in &data {
                    model ^= u32::from(*b);
                    for _ in 0..8 {
                        model = (model >> 1) ^ if model & 1 != 0 { polynomial } else { 0 };
                    }
                }
                let actual = if polynomial == 0xedb8_8320 {
                    checksum::crc32(&data)
                } else {
                    checksum::crc32c(&data)
                };
                assert_eq!(actual, !model);
            }
            let mut crc = Crc::<0xedb8_8320>::new();
            crc.step(Time(0), &mut Piece::new(before));
            crc.step(Time(0), &mut Piece::new(after));
            assert_eq!(crc.value(), checksum::crc32(&data));
        }
    }
}

#[test]
fn checksum_of_all_ones_folds_every_carry() {
    // Every word 0xffff: the largest high halves and the most carries.
    for length in [
        7, 8, 9, 31, 32, 33, 40, 41, 47, 48, 64, 71, 72, 65535, 65536, 65537,
    ] {
        let bytes = vec![0xffu8; length];
        let mut byte = Internet::new();
        byte.step(Time(0), &mut FromIter(bytes.iter().copied()));
        assert_eq!(checksum::internet(&bytes), byte.value());
        let mut split = Internet::new();
        split.step(Time(0), &mut Piece::new(&bytes[..3]));
        split.step(Time(0), &mut Piece::new(&bytes[3..]));
        assert_eq!(split.value(), byte.value());
    }
}

#[test]
fn checksum_of_every_short_length_matches_bytes_one_at_a_time() {
    // Across the short-run threshold and every tail of 8-, 4- and 2-byte
    // words, from a start with nothing pending and with a byte pending.
    let mut varied = Varied(53);
    let bytes = varied.bytes(73);
    for length in 0..=72 {
        let data = &bytes[1..=length];
        let mut byte = Internet::new();
        byte.step(Time(0), &mut FromIter(data.iter().copied()));
        assert_eq!(checksum::internet(data), byte.value());
        let mut run = Internet::new();
        run.step(Time(0), &mut Piece::new(data));
        assert_eq!(run.value(), byte.value());
        let mut odd = Internet::new();
        odd.step(Time(0), &mut Piece::new(&bytes[..1]));
        odd.step(Time(0), &mut Piece::new(data));
        let mut odd_bytes = Internet::new();
        odd_bytes.step(Time(0), &mut FromIter(bytes[..=length].iter().copied()));
        assert_eq!(odd.value(), odd_bytes.value());
    }
}

#[test]
fn checksum_runs_and_byte_sources_agree_across_words_and_fold_boundaries() {
    fn crc<const POLY: u32>(bytes: &[u8]) {
        let mut run = Crc::<POLY>::new();
        let mut byte = Crc::<POLY>::new();
        let mut piece = Piece::new(bytes);
        run.step(Time(0), &mut piece);
        byte.step(Time(0), &mut FromIter(bytes.iter().copied()));
        assert!(piece.is_empty());
        assert_eq!(run.value(), byte.value());
        assert!(run.step(Time(0), &mut piece).is_none());
    }

    let mut varied = Varied(37);
    for length in [0, 1, 3, 4, 7, 8, 9, (1 << 20) - 1, 1 << 20, (1 << 20) + 1] {
        let bytes = varied.bytes(length);
        let mut run = Internet::new();
        let mut byte = Internet::new();
        run.step(Time(0), &mut Piece::new(bytes.as_slice()));
        byte.step(Time(0), &mut FromIter(bytes.iter().copied()));
        assert_eq!(run.value(), byte.value());
        for cut in [0, 1, 3, 4, 7, 8, length / 2, length] {
            if let Some((first, last)) = bytes.split_at_checked(cut) {
                let mut split = Internet::new();
                split.step(Time(0), &mut Piece::new(first));
                let _ = split.value();
                split.step(Time(0), &mut Piece::new(last));
                assert_eq!(split.value(), run.value());
            }
        }
        crc::<0xedb8_8320>(&bytes);
        crc::<0x82f6_3b78>(&bytes);
        crc::<0>(&bytes);
        crc::<{ u32::MAX }>(&bytes);
    }
}

#[test]
fn checksum_copies_and_runs_of_every_length_to_300_match_bytes_one_at_a_time() {
    // Across both short-run thresholds (64-byte chains, 128 bytes) and
    // every tail, from a start with nothing pending and with a byte
    // pending, whole and cut in two.
    let mut varied = Varied(71);
    let bytes = varied.bytes(301);
    for length in 0..=300 {
        let data = &bytes[1..=length];
        let mut byte = Internet::new();
        byte.step(Time(0), &mut FromIter(data.iter().copied()));
        assert_eq!(checksum::internet(data), byte.value());
        let mut run = Internet::new();
        run.step(Time(0), &mut Piece::new(data));
        assert_eq!(run.value(), byte.value());
        let mut copied = Internet::new();
        let mut to = vec![0u8; length];
        assert_eq!(copied.copy(data, &mut to), length);
        assert_eq!(to.as_slice(), data);
        assert_eq!(copied.value(), byte.value());
        let mut odd_bytes = Internet::new();
        odd_bytes.step(Time(0), &mut FromIter(bytes[..=length].iter().copied()));
        let mut odd = Internet::new();
        odd.step(Time(0), &mut Piece::new(&bytes[..1]));
        let mut to = vec![0u8; length];
        assert_eq!(odd.copy(data, &mut to), length);
        assert_eq!(to.as_slice(), data);
        assert_eq!(odd.value(), odd_bytes.value());
        for cut in [0, 1, 7, length / 2, length] {
            if let Some((first, last)) = data.split_at_checked(cut) {
                let mut split = Internet::new();
                let mut to = vec![0u8; length];
                let (to_first, to_last) = to.split_at_mut(cut);
                assert_eq!(split.copy(first, to_first), first.len());
                assert_eq!(split.copy(last, to_last), last.len());
                assert_eq!(to.as_slice(), data);
                assert_eq!(split.value(), byte.value());
            }
        }
        let mut short = vec![0u8; length + 1];
        let mut refused = Internet::new();
        assert_eq!(refused.copy(data, &mut short), 0);
        assert!(short.iter().all(|&b| b == 0));
        assert_eq!(refused.value(), Internet::new().value());
    }
}
