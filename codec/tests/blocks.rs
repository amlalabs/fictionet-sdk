//! Each building block: the input may be cut anywhere, the room may be of
//! any size, and what an emitter writes its parser reads back.

mod drive;

use drive::{Token, Varied, emit_in, same_however_cut, same_in_any_room};
use fictionet_codec::ascii::{self, PercentDecode};
use fictionet_codec::base64::{self, Decode, Encode, Padding};
use fictionet_codec::ber::{Base128, Extent, Length, LengthError, PutBase128};
use fictionet_codec::checksum::{Crc, Crc32, Crc32c, Internet, crc32, crc32c, internet};
use fictionet_codec::emit::{Each, PutArray, PutBytes, PutLine, PutUint};
use fictionet_codec::layout::{Layout, Prefixed};
use fictionet_codec::leb128::{self, Leb128, PutLeb128};
use fictionet_codec::parse::{
    Alt, AltError, Arm, Array, Be, Bytes, Item, Le, LineError, Part, Repeat, RepeatError, Rest,
    Seq, SeqError, Side, Span, Uint, UintError, Until,
};
use fictionet_codec::{Cut, Fed, Flaw, Parse, Text};

fn mark(text: impl core::fmt::Debug) -> Token {
    Token::Mark(format!("{text:?}"))
}

fn data(span: Span, input: &[u8]) -> Token {
    Token::Data(
        span.of(input)
            .expect("a piece is inside its input")
            .to_vec(),
    )
}

/// The numbers a stream of `width`-byte numbers holds, read by the standard
/// library.
fn numbers(stream: &[u8], width: usize, big: bool) -> Vec<Token> {
    stream
        .chunks(width)
        .map(|bytes| {
            let mut wide = [0u8; 8];
            if big {
                wide[8 - width..].copy_from_slice(bytes);
                mark(u64::from_be_bytes(wide))
            } else {
                wide[..width].copy_from_slice(bytes);
                mark(u64::from_le_bytes(wide))
            }
        })
        .collect()
}

macro_rules! uint_widths {
    ($($width:literal),*) => {
        #[test]
        fn a_number_is_the_same_however_its_bytes_are_cut() {
            let mut varied = Varied(1);
            $(
                let stream = varied.bytes($width * 4);
                let found = same_however_cut(
                    Uint::<$width, Be, u64>::new,
                    &stream,
                    |_, _, number, _, tokens| tokens.push(mark(number)),
                );
                assert_eq!(found, Ok(numbers(&stream, $width, true)));
                let found = same_however_cut(
                    Uint::<$width, Le, u64>::new,
                    &stream,
                    |_, _, number, _, tokens| tokens.push(mark(number)),
                );
                assert_eq!(found, Ok(numbers(&stream, $width, false)));
            )*
        }

        #[test]
        fn a_number_is_written_as_the_standard_library_writes_it() {
            let mut varied = Varied(2);
            $(
                for _ in 0..8 {
                    let value = varied.next() >> (64 - 8 * $width);
                    let big = same_in_any_room(|| PutUint::<$width, Be>::new(value));
                    assert_eq!(big, &value.to_be_bytes()[8 - $width..]);
                    let little = same_in_any_room(|| PutUint::<$width, Le>::new(value));
                    assert_eq!(little, &value.to_le_bytes()[..$width]);
                    assert_eq!(
                        Uint::<$width, Be>::new().feed(&big),
                        Ok(($width, Fed::Last(value)))
                    );
                    assert_eq!(
                        Uint::<$width, Le>::new().feed(&little),
                        Ok(($width, Fed::Last(value)))
                    );
                }
            )*
        }
    };
}
uint_widths!(1, 2, 3, 4, 5, 6, 7, 8);

#[test]
fn a_number_too_large_for_its_type_is_refused_however_it_is_cut() {
    let narrow = Uint::<4, Be, u16>::new;
    let found = same_however_cut(narrow, &[0, 0, 0x12, 0x34], |_, _, number, _, tokens| {
        tokens.push(mark(number))
    });
    assert_eq!(found, Ok(vec![mark(0x1234u16)]));
    let found = same_however_cut(narrow, &[0, 1, 0, 0], |_, _, number, _, tokens| {
        tokens.push(mark(number))
    });
    assert_eq!(found, Err(UintError::Large));
}

#[test]
fn the_end_of_input_inside_a_number_is_an_error() {
    let mut parser = Uint::<4, Be, u64>::new();
    assert_eq!(parser.end(), Ok(None));
    assert_eq!(parser.feed(&[1, 2]), Ok((2, Fed::Nothing)));
    assert_eq!(parser.end(), Err(UintError::Cut));
    assert_eq!(parser.feed(&[3, 4]), Ok((2, Fed::Last(0x0102_0304))));
    assert_eq!(parser.end(), Ok(None));
}

#[test]
fn a_finished_parser_gives_nothing_more_until_it_is_reset() {
    // A number, a payload of no bytes and a list of no values: each is
    // given once, however often the parser is fed after it.
    let mut number = Uint::<2, Be, u16>::new();
    assert_eq!(number.feed(&[1, 2, 3, 4]), Ok((2, Fed::Last(0x0102))));
    assert_eq!(number.feed(&[3, 4]), Ok((0, Fed::Nothing)));
    number.reset();
    assert_eq!(number.feed(&[3, 4]), Ok((2, Fed::Last(0x0304))));

    let mut empty = Bytes::new(0);
    assert_eq!(empty.feed(&[7]), Ok((0, Fed::Last(Span::EMPTY))));
    assert_eq!(empty.feed(&[7]), Ok((0, Fed::Nothing)));
    assert_eq!(empty.feed(&[]), Ok((0, Fed::Nothing)));
    assert_eq!(empty.end(), Ok(None));
    empty.reset();
    assert_eq!(empty.feed(&[]), Ok((0, Fed::Last(Span::EMPTY))));

    let mut none = Repeat::new(Uint::<2, Le, u16>::new(), 0);
    assert_eq!(none.feed(&[7, 7]), Ok((0, Fed::Last(Item::End))));
    assert_eq!(none.feed(&[7, 7]), Ok((0, Fed::Nothing)));
    assert_eq!(none.end(), Ok(None));
    none.reset();
    // The end of input gives the empty list too, and also only once.
    assert_eq!(none.end(), Ok(Some(Item::End)));
    assert_eq!(none.end(), Ok(None));
    assert_eq!(none.feed(&[]), Ok((0, Fed::Nothing)));
}

#[test]
fn a_payload_to_the_end_gives_its_last_piece_when_the_input_ends() {
    let mut varied = Varied(13);
    let stream = varied.bytes(9);
    let found = same_however_cut(Rest::new, &stream, |_, input, span, last, tokens| {
        tokens.push(data(span, input));
        if last {
            tokens.push(mark("end"));
        }
    });
    assert_eq!(found, Ok(vec![Token::Data(stream), mark("end")]));
    // With no bytes at all, the end still gives the payload, which is empty.
    let mut rest = Rest::new();
    assert_eq!(rest.end(), Ok(Some(Span::EMPTY)));
    assert_eq!(rest.end(), Ok(None));
    assert_eq!(rest.feed(&[1]), Ok((0, Fed::Nothing)));
}

#[test]
fn fixed_bytes_are_the_same_however_cut_and_read_back() {
    let mut varied = Varied(3);
    let stream = varied.bytes(15);
    let found = same_however_cut(Array::<5>::new, &stream, |_, _, bytes, _, tokens| {
        tokens.push(mark(bytes))
    });
    let want: Vec<Token> = stream
        .chunks(5)
        .map(|bytes| mark(<[u8; 5]>::try_from(bytes).expect("five bytes")))
        .collect();
    assert_eq!(found, Ok(want));

    let bytes: [u8; 5] = stream[..5].try_into().expect("five bytes");
    let written = same_in_any_room(|| PutArray::new(bytes));
    assert_eq!(written, bytes);
    assert_eq!(Array::<5>::new().feed(&written), Ok((5, Fed::Last(bytes))));
    let mut cut_short = Array::<5>::new();
    assert_eq!(cut_short.feed(&written[..2]), Ok((2, Fed::Nothing)));
    assert_eq!(cut_short.end(), Err(Cut));
}

#[test]
fn a_payload_comes_out_as_its_own_bytes_however_cut() {
    let mut varied = Varied(4);
    for count in 1..7 {
        let stream = varied.bytes(count * 3);
        let found = same_however_cut(
            || Bytes::new(count),
            &stream,
            |_, input, span, last, tokens| {
                tokens.push(data(span, input));
                if last {
                    tokens.push(mark("end"));
                }
            },
        );
        let want: Vec<Token> = stream
            .chunks(count)
            .flat_map(|bytes| [Token::Data(bytes.to_vec()), mark("end")])
            .collect();
        assert_eq!(found, Ok(want));
    }
}

#[test]
fn a_payload_copies_nothing_and_ends_exactly() {
    let mut parser = Bytes::new(5);
    assert_eq!(
        parser.feed(&[1, 2, 3]),
        Ok((3, Fed::More(Span { start: 0, end: 3 })))
    );
    assert_eq!(parser.left(), 2);
    assert_eq!(parser.end(), Err(Cut));
    assert_eq!(
        parser.feed(&[4, 5, 6, 7]),
        Ok((2, Fed::Last(Span { start: 0, end: 2 })))
    );
    assert_eq!(parser.end(), Ok(None));
}

fn line_tokens<const CAP: usize>(
    parser: &Until<b'\n', CAP>,
    input: &[u8],
    line: Text,
    _: bool,
    tokens: &mut Vec<Token>,
) {
    let bytes = line
        .of(parser.held(), input)
        .expect("a line is in the parser or the input");
    assert_eq!(bytes.len(), line.len());
    tokens.push(Token::Data(bytes.to_vec()));
    tokens.push(mark("line"));
}

#[test]
fn lines_are_the_same_however_cut() {
    let text = b"first\n\nsecond\r\nabcdefgh\nx\n";
    let found = same_however_cut(Until::<b'\n', 8>::new, text, line_tokens::<8>);
    let want: Vec<Token> = text
        .strip_suffix(b"\n")
        .expect("ends with a line feed")
        .split(|&byte| byte == b'\n')
        .flat_map(|line| [Token::Data(line.to_vec()), mark("line")])
        .filter(|token| *token != Token::Data(Vec::new()))
        .collect();
    assert_eq!(found, Ok(want));
}

#[test]
fn a_line_longer_than_its_scratch_is_refused_however_cut() {
    let found = same_however_cut(Until::<b'\n', 8>::new, b"ok\nabcdefghi\n", line_tokens::<8>);
    assert_eq!(found, Err(LineError::Long));
    let mut unended = Until::<b'\n', 4>::new();
    assert_eq!(unended.feed(b"abc"), Ok((3, Fed::Nothing)));
    assert_eq!(unended.end(), Err(LineError::Cut));
    assert_eq!(unended.feed(b"de"), Err(LineError::Long));
}

#[test]
fn a_line_inside_one_input_is_not_copied() {
    let mut parser = Until::<b'\n', 8>::new();
    let input = b"whole\nrest";
    let Ok((6, Fed::Last(line))) = parser.feed(input) else {
        panic!("a line ends in this input");
    };
    assert!(!line.is_held());
    assert_eq!(line.of(&[], input), Some(&b"whole"[..]));
    assert!(parser.held().is_empty());
}

#[test]
fn a_handle_reads_a_part_of_its_bytes() {
    let mut parser = Until::<b'\n', 16>::new();
    assert_eq!(parser.feed(b"key: va"), Ok((7, Fed::Nothing)));
    let input = b"lue\n";
    let Ok((4, Fed::Last(line))) = parser.feed(input) else {
        panic!("a line ends in this input");
    };
    assert!(line.is_held());
    let whole = line.of(parser.held(), input).expect("kept by the parser");
    // Every part of a handle is the same part of the bytes it points at.
    for start in 0..=whole.len() + 1 {
        for end in 0..=whole.len() + 1 {
            let part = line.part(start, end).of(parser.held(), input);
            let end = end.min(whole.len());
            assert_eq!(part, Some(&whole[start.min(end)..end]));
        }
    }
}

#[test]
fn a_written_line_reads_back() {
    let mut varied = Varied(5);
    for len in 0..8 {
        let line: Vec<u8> = varied.bytes(len).into_iter().map(|b| b | 1).collect();
        let written = same_in_any_room(|| PutLine::<0>::new(&line).expect("no delimiter inside"));
        assert_eq!(written.len(), len + 1);
        let found = same_however_cut(
            Until::<0, 8>::new,
            &written,
            |parser, input, found, _, tokens| {
                let bytes = found
                    .of(parser.held(), input)
                    .expect("kept or in the input");
                tokens.push(Token::Data(bytes.to_vec()));
                tokens.push(mark("line"));
            },
        );
        let mut want = vec![Token::Data(line.clone()), mark("line")];
        want.retain(|token| *token != Token::Data(Vec::new()));
        assert_eq!(found, Ok(want));
    }
    assert!(PutLine::<b'\n'>::new(b"two\nlines").is_err());
}

fn header_then_body() -> Seq<Uint<2, Be>, Bytes> {
    Seq::new(Uint::new(), Bytes::new(3))
}

fn part_tokens(
    _: &Seq<Uint<2, Be>, Bytes>,
    input: &[u8],
    part: Part<u64, Span>,
    last: bool,
    tokens: &mut Vec<Token>,
) {
    match part {
        Part::First(number) => tokens.push(mark(number)),
        Part::Second(span) => tokens.push(data(span, input)),
    }
    if last {
        tokens.push(mark("end"));
    }
}

#[test]
fn one_part_after_another_is_the_same_however_cut() {
    let mut varied = Varied(6);
    let stream = varied.bytes(15);
    let found = same_however_cut(header_then_body, &stream, part_tokens);
    let want: Vec<Token> = stream
        .chunks(5)
        .flat_map(|message| {
            [
                mark(u64::from(u16::from_be_bytes([message[0], message[1]]))),
                Token::Data(message[2..].to_vec()),
                mark("end"),
            ]
        })
        .collect();
    assert_eq!(found, Ok(want));

    let mut cut_short = header_then_body();
    assert_eq!(cut_short.feed(&stream[..2]).map(|(used, _)| used), Ok(2));
    assert_eq!(cut_short.end(), Err(SeqError::Cut));
    let mut cut_shorter = header_then_body();
    assert_eq!(cut_shorter.feed(&stream[..1]), Ok((1, Fed::Nothing)));
    assert_eq!(cut_shorter.end(), Err(SeqError::First(UintError::Cut)));
}

#[test]
fn two_emitters_in_order_write_what_the_two_parsers_read() {
    let mut varied = Varied(7);
    let body = varied.bytes(3);
    let number = varied.next() & 0xffff;
    let written =
        same_in_any_room(|| Seq::new(PutUint::<2, Be>::new(number), PutBytes::new(&body)));
    let found = same_however_cut(header_then_body, &written, part_tokens);
    assert_eq!(
        found,
        Ok(vec![mark(number), Token::Data(body), mark("end")])
    );
}

type Pick = fn(u8) -> Option<Side>;

fn short_or_line() -> Alt<Uint<2, Be, u16>, Until<0xff, 8>, Pick> {
    fn pick(first: u8) -> Option<Side> {
        match first {
            0..=0x3f => Some(Side::A),
            0x40..=0x7f => Some(Side::B),
            _ => None,
        }
    }
    Alt::new(Uint::new(), Until::new(), pick)
}

#[test]
fn one_of_two_is_chosen_by_its_first_byte_however_cut() {
    let stream = [0x12, 0x34, 0x41, 0x42, 0x43, 0xff, 0x00, 0x99, 0x40, 0xff];
    let found = same_however_cut(
        short_or_line,
        &stream,
        |parser, input, arm, _, tokens| match arm {
            Arm::A(number) => tokens.push(mark(number)),
            Arm::B(line) => {
                let bytes = line
                    .of(parser.b().held(), input)
                    .expect("kept or in the input");
                tokens.push(Token::Data(bytes.to_vec()));
                tokens.push(mark("line"));
            }
        },
    );
    assert_eq!(
        found,
        Ok(vec![
            mark(0x1234u16),
            Token::Data(vec![0x41, 0x42, 0x43]),
            mark("line"),
            mark(0x0099u16),
            Token::Data(vec![0x40]),
            mark("line"),
        ])
    );
    assert_eq!(
        short_or_line().feed(&[0x80]).err(),
        Some(AltError::Unknown(0x80))
    );
}

#[test]
fn a_list_is_the_same_however_cut_and_ends_once() {
    let mut varied = Varied(8);
    for count in 1..4usize {
        let stream = varied.bytes(count * 2);
        let found = same_however_cut(
            || Repeat::new(Uint::<2, Le, u16>::new(), count),
            &stream,
            |_, _, item, last, tokens| match item {
                Item::Nth(place, number) => tokens.push(mark((place, number))),
                Item::End => tokens.push(mark(("end", last))),
            },
        );
        // One list of `count` numbers: the whole stream.
        let mut want: Vec<Token> = stream
            .chunks(2)
            .enumerate()
            .map(|(place, bytes)| mark((place, u16::from_le_bytes([bytes[0], bytes[1]]))))
            .collect();
        want.push(mark(("end", true)));
        assert_eq!(found, Ok(want));
    }
    let mut cut_short = Repeat::new(Uint::<2, Le, u16>::new(), 2);
    assert!(cut_short.feed(&[1, 2]).is_ok());
    assert_eq!(cut_short.end(), Err(RepeatError::Cut));
}

#[test]
fn a_list_of_emitters_writes_what_the_list_parser_reads() {
    let mut varied = Varied(9);
    let values: Vec<u16> = (0..5).map(|_| varied.next() as u16).collect();
    let written = same_in_any_room(|| {
        Each::new(
            values
                .iter()
                .map(|&value| PutUint::<2, Le>::new(u64::from(value))),
        )
    });
    let found = same_however_cut(
        || Repeat::new(Uint::<2, Le, u16>::new(), values.len()),
        &written,
        |_, _, item, _, tokens| {
            if let Item::Nth(_, number) = item {
                tokens.push(mark(number));
            }
        },
    );
    assert_eq!(found, Ok(values.iter().map(mark).collect::<Vec<_>>()));
    assert!(same_in_any_room(|| Each::new(core::iter::empty::<PutBytes<'_>>())).is_empty());
}

#[test]
fn one_of_two_emitters_writes_the_one_it_is() {
    type Either = Arm<PutUint<2, Be>, PutBytes<'static>>;
    let number = same_in_any_room(|| Either::A(PutUint::new(0x0102)));
    let bytes = same_in_any_room(|| Either::B(PutBytes::new(b"abc")));
    assert_eq!(
        (number.as_slice(), bytes.as_slice()),
        (&[1, 2][..], &b"abc"[..])
    );
}

#[test]
fn counted_bytes_give_their_span_however_cut() {
    let mut varied = Varied(10);
    for len in [0usize, 1, 5, 200] {
        let mut stream = vec![len as u8];
        stream.extend(varied.bytes(len));
        let found = same_however_cut(
            <Prefixed<u8> as Layout>::parser,
            &stream,
            |_, _, span, _, tokens| tokens.push(mark(span)),
        );
        assert_eq!(
            found,
            Ok(vec![mark(Span {
                start: 1,
                end: 1 + len
            })])
        );

        let span = Span {
            start: 1,
            end: 1 + len,
        };
        let written = same_in_any_room(|| {
            <Prefixed<u8> as Layout>::emitter(&span, &stream).expect("the span is inside")
        });
        assert_eq!(written, stream);
    }
    let long = vec![0u8; 300];
    let all = Span { start: 0, end: 300 };
    assert_eq!(
        <Prefixed<u8> as Layout>::emitter(&all, &long).err(),
        Some(Flaw::Size)
    );
    assert_eq!(
        <Prefixed<u8> as Layout>::emitter(&all, &long[..10]).err(),
        Some(Flaw::Span)
    );
}

#[test]
fn leb128_reads_back_what_it_writes_however_cut() {
    let mut varied = Varied(11);
    let mut values = vec![0, 1, 127, 128, 16383, 16384, u64::from(u32::MAX), u64::MAX];
    values.extend((0..24).map(|shift| varied.next() >> (shift * 2)));
    for value in values {
        let written = same_in_any_room(|| PutLeb128::new(value));
        assert_eq!(
            written.len(),
            (64 - value.leading_zeros()).div_ceil(7).max(1) as usize
        );
        let found = same_however_cut(
            || Leb128::new(10, u64::MAX),
            &written,
            |_, _, number, _, tokens| tokens.push(mark(number)),
        );
        assert_eq!(found, Ok(vec![mark(value)]));
        if value > 0 {
            assert!(Leb128::new(10, value - 1).feed(&written).is_err());
        }
        if written.len() > 1 {
            assert!(
                Leb128::new(written.len() as u8 - 1, u64::MAX)
                    .feed(&written)
                    .is_err()
            );
        }
    }
    // Ten bytes that would need a 65th bit.
    let over = [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0x02];
    assert!(Leb128::new(10, u64::MAX).feed(&over).is_err());
    let mut cut_short = Leb128::new(10, u64::MAX);
    assert_eq!(cut_short.feed(&[0x80]), Ok((1, Fed::Nothing)));
    assert!(cut_short.end().is_err());
}

#[test]
fn zigzag_maps_small_numbers_of_either_sign_to_small_numbers() {
    for value in [0i64, -1, 1, -2, 2, i64::MAX, i64::MIN, 123_456, -123_456] {
        let mapped = leb128::zigzag_encode64(value);
        assert_eq!(leb128::zigzag_decode64(mapped), value);
        assert_eq!(
            u128::from(mapped),
            (value.unsigned_abs() as u128 * 2) - u128::from(value < 0)
        );
    }
    for value in [0i32, -1, 1, i32::MAX, i32::MIN, 77, -77] {
        let mapped = leb128::zigzag_encode32(value);
        assert_eq!(leb128::zigzag_decode32(mapped), value);
        assert_eq!(
            u64::from(mapped),
            u64::from(leb128::zigzag_encode64(i64::from(value)) as u32)
        );
    }
}

#[test]
fn base128_reads_back_what_it_writes_however_cut() {
    let mut varied = Varied(12);
    let mut values = vec![
        0u128,
        127,
        128,
        16383,
        16384,
        u128::from(u64::MAX),
        u128::MAX,
    ];
    values.extend((0..20).map(|shift| u128::from(varied.next()) << (shift * 3)));
    for value in values {
        let written = same_in_any_room(|| PutBase128::new(value, u128::MAX).expect("in range"));
        assert_eq!(
            written.len(),
            (128 - value.leading_zeros()).div_ceil(7).max(1) as usize
        );
        assert!(written.iter().rev().skip(1).all(|byte| byte & 0x80 != 0));
        assert!(written.last().is_some_and(|byte| byte & 0x80 == 0));
        let found = same_however_cut(
            || Base128::new(u128::MAX),
            &written,
            |_, _, number, _, tokens| tokens.push(mark(number)),
        );
        assert_eq!(found, Ok(vec![mark(value)]));
        if value > 0 {
            assert!(Base128::new(value - 1).feed(&written).is_err());
            assert!(PutBase128::new(value, value - 1).is_err());
        }
    }
    assert!(Base128::new(u128::MAX).feed(&[0x80, 0x01]).is_err());
    let mut over = [0xffu8; 20];
    over[19] = 0x7f;
    assert!(Base128::new(u128::MAX).feed(&over).is_err());
}

#[test]
fn ber_lengths_are_the_same_however_cut() {
    fn found(most: u8, shortest: bool, bytes: &[u8]) -> Result<Vec<Token>, LengthError> {
        same_however_cut(
            || Length::new(most, shortest),
            bytes,
            |_, _, extent, _, tokens| tokens.push(mark(extent)),
        )
    }
    assert_eq!(found(4, true, &[0x00]), Ok(vec![mark(Extent::Definite(0))]));
    assert_eq!(
        found(4, true, &[0x7f]),
        Ok(vec![mark(Extent::Definite(127))])
    );
    assert_eq!(found(4, true, &[0x80]), Ok(vec![mark(Extent::Indefinite)]));
    assert_eq!(
        found(4, true, &[0x81, 0x80]),
        Ok(vec![mark(Extent::Definite(128))])
    );
    assert_eq!(
        found(4, true, &[0x82, 0x01, 0x00, 0x05]),
        Ok(vec![mark(Extent::Definite(256)), mark(Extent::Definite(5))])
    );
    // Not the shortest form: allowed by BER, refused when DER is asked for.
    assert_eq!(
        found(4, false, &[0x81, 0x05]),
        Ok(vec![mark(Extent::Definite(5))])
    );
    assert_eq!(found(4, true, &[0x81, 0x05]), Err(LengthError::Padded));
    assert_eq!(
        found(4, false, &[0x82, 0x00, 0x80]),
        Ok(vec![mark(Extent::Definite(128))])
    );
    assert_eq!(
        found(4, true, &[0x82, 0x00, 0x80]),
        Err(LengthError::Padded)
    );
    assert_eq!(found(4, false, &[0xff]), Err(LengthError::Reserved));
    assert_eq!(
        found(1, false, &[0x82, 0x01, 0x00]),
        Err(LengthError::Octets)
    );
    let mut wide = vec![0x80 | (usize::BITS / 8 + 1) as u8];
    wide.extend(vec![0xff; usize::BITS as usize / 8 + 1]);
    assert_eq!(found(126, false, &wide), Err(LengthError::Large));
    let mut cut_short = Length::new(4, true);
    assert_eq!(cut_short.feed(&[0x82, 0x01]), Ok((2, Fed::Nothing)));
    assert_eq!(cut_short.end(), Err(LengthError::Cut));
}

/// The Internet checksum by its definition: 16-bit words summed with the
/// carries added back in.
fn internet_by_definition(data: &[u8]) -> u16 {
    let mut sum: u128 = data
        .chunks(2)
        .map(|pair| u128::from(pair[0]) << 8 | u128::from(pair.get(1).copied().unwrap_or(0)))
        .sum();
    while sum >> 16 != 0 {
        sum = (sum & 0xffff) + (sum >> 16);
    }
    !(sum as u16)
}

#[test]
fn the_internet_checksum_matches_its_definition_however_fed() {
    let mut varied = Varied(13);
    for len in [0usize, 1, 2, 3, 4, 5, 7, 8, 9, 20, 21, 63, 64, 65, 1500] {
        let mut bytes = varied.bytes(len);
        if len > 8 {
            bytes[..8].fill(0xff);
        }
        let want = internet_by_definition(&bytes);
        assert_eq!(internet(&bytes), want);
        for cut in 0..=len {
            let mut state = Internet::new();
            state.feed(&bytes[..cut]);
            state.feed(&bytes[cut..]);
            assert_eq!(state.value(), want, "cut at {cut} of {len}");
        }
        let mut state = Internet::new();
        for byte in &bytes {
            state.feed(core::slice::from_ref(byte));
        }
        assert_eq!(state.value(), want);
    }
}

#[test]
fn bytes_that_hold_their_own_internet_checksum_sum_to_zero() {
    let mut varied = Varied(14);
    for len in [2usize, 4, 20, 40, 61] {
        let mut bytes = varied.bytes(len);
        bytes[0] = 0;
        bytes[1] = 0;
        let sum = internet(&bytes);
        bytes[..2].copy_from_slice(&sum.to_be_bytes());
        assert_eq!(internet(&bytes), 0);
    }
}

/// A cyclic redundancy check by its definition, one bit at a time.
fn crc_by_definition(poly: u32, data: &[u8]) -> u32 {
    let mut state = !0u32;
    for &byte in data {
        state ^= u32::from(byte);
        for _ in 0..8 {
            state = if state & 1 != 0 {
                poly ^ (state >> 1)
            } else {
                state >> 1
            };
        }
    }
    !state
}

#[test]
fn the_cyclic_checks_match_their_definition_however_fed() {
    let mut varied = Varied(15);
    for len in [0usize, 1, 7, 8, 9, 15, 16, 17, 100, 1027] {
        let bytes = varied.bytes(len);
        assert_eq!(crc32(&bytes), crc_by_definition(0xedb8_8320, &bytes));
        assert_eq!(crc32c(&bytes), crc_by_definition(0x82f6_3b78, &bytes));
        for cut in 0..=len {
            let (mut ieee, mut castagnoli) = (Crc32::new(), Crc32c::new());
            ieee.feed(&bytes[..cut]);
            ieee.feed(&bytes[cut..]);
            castagnoli.feed(&bytes[..cut]);
            castagnoli.feed(&bytes[cut..]);
            assert_eq!(ieee.value(), crc32(&bytes));
            assert_eq!(castagnoli.value(), crc32c(&bytes));
        }
    }
    // The check values the two standards publish for "123456789".
    assert_eq!(crc32(b"123456789"), 0xcbf4_3926);
    assert_eq!(crc32c(b"123456789"), 0xe306_9283);
    let mut other = Crc::<0xeb31_d82e>::new();
    other.feed(b"123456789");
    assert_eq!(other.value(), crc_by_definition(0xeb31_d82e, b"123456789"));
}

#[test]
fn base64_reads_back_what_it_writes_in_any_room() {
    let mut varied = Varied(16);
    for len in 0..20 {
        let plain = varied.bytes(len);
        let text = same_in_any_room(|| Encode::new(&plain));
        assert_eq!(Some(text.len()), Encode::encoded_len(len));
        assert!(text.len().is_multiple_of(4));
        for padding in [Padding::Optional, Padding::Required, Padding::Canonical] {
            assert!(base64::is_valid(&text, padding));
            let back = same_in_any_room(|| Decode::new(&text, padding).expect("valid base64"));
            assert_eq!(back, plain);
        }
        let bare: Vec<u8> = text.iter().copied().filter(|&c| c != b'=').collect();
        let back = same_in_any_room(|| Decode::new(&bare, Padding::Optional).expect("valid"));
        assert_eq!(back, plain);
        assert_eq!(
            Decode::new(&bare, Padding::Required).is_ok(),
            bare.len() == text.len()
        );
    }
    // The vectors of RFC 4648 section 10.
    for (plain, text) in [
        ("f", "Zg=="),
        ("fo", "Zm8="),
        ("foo", "Zm9v"),
        ("foobar", "Zm9vYmFy"),
    ] {
        assert_eq!(emit_in(Encode::new(plain.as_bytes()), 64), text.as_bytes());
    }
}

#[test]
fn base64_refuses_what_is_not_base64() {
    for text in [
        &b"="[..],
        b"==",
        b"====",
        b"Z",
        b"Zg=",
        b"Zg===",
        b"Zg==Zg==",
        b" Zg==",
        b"Z_==",
    ] {
        for padding in [Padding::Optional, Padding::Required, Padding::Canonical] {
            assert!(!base64::is_valid(text, padding), "{text:?}");
            assert!(Decode::new(text, padding).is_err());
        }
    }
    // Unused bits set: read by the loose rules, refused by the canonical one.
    assert_eq!(
        emit_in(Decode::new(b"Zh==", Padding::Required).expect("valid"), 8),
        b"f"
    );
    assert!(Decode::new(b"Zh==", Padding::Canonical).is_err());
    assert!(Decode::new(b"Zm9=", Padding::Canonical).is_err());
    for value in 0..64u8 {
        assert_eq!(base64::digit(base64::symbol(value)), Some(value));
    }
    assert_eq!(
        (0..=255u8).filter(|&c| base64::digit(c).is_some()).count(),
        64
    );
}

#[test]
fn hex_digits_and_token_classes_match_their_definitions() {
    for c in 0..=255u8 {
        assert_eq!(
            ascii::hex_value(c).map(u32::from),
            char::from(c).to_digit(16)
        );
        assert_eq!(
            ascii::is_tchar(c),
            c.is_ascii_graphic() && !b"()<>@,;:\\\"/[]?={}".contains(&c)
        );
        assert_eq!(
            ascii::is_sip_token_byte(c),
            ascii::is_tchar(c) && !b"#$&^|".contains(&c)
        );
    }
    for value in 0..=255u8 {
        assert_eq!(ascii::hex_value(ascii::hex_lower(value)), Some(value & 15));
        assert_eq!(ascii::hex_value(ascii::hex_upper(value)), Some(value & 15));
        assert!(!ascii::hex_lower(value).is_ascii_uppercase());
        assert!(!ascii::hex_upper(value).is_ascii_lowercase());
    }
}

#[test]
fn trimming_and_decimal_numbers_match_the_standard_library() {
    for text in ["", " \t", " \tx \t", "\rx\n", " é ", "x"] {
        assert_eq!(
            ascii::trim_ows(text.as_bytes()),
            text.trim_matches([' ', '\t']).as_bytes()
        );
        assert_eq!(ascii::trim_ows_str(text), text.trim_matches([' ', '\t']));
    }
    assert_eq!(ascii::trim_cr(b"line\r"), b"line");
    assert_eq!(ascii::trim_cr(b"line\r\r"), b"line\r");
    assert_eq!(ascii::trim_cr(b"li\rne"), b"li\rne");
    let mut varied = Varied(17);
    for _ in 0..50 {
        let number = varied.next() >> (varied.next() % 64);
        let text = number.to_string();
        assert_eq!(ascii::decimal(text.as_bytes(), 20, u64::MAX), Some(number));
        assert_eq!(
            ascii::decimal(text.as_bytes(), text.len() - 1, u64::MAX),
            None
        );
        if number > 0 {
            assert_eq!(ascii::decimal(text.as_bytes(), 20, number - 1), None);
        }
    }
    for text in [
        &b""[..],
        b"+1",
        b"-1",
        b" 1",
        b"1 ",
        b"a",
        b"18446744073709551616",
    ] {
        assert_eq!(ascii::decimal(text, usize::MAX, u64::MAX), None);
    }
    assert_eq!(ascii::decimal(b"0001", 4, 1), Some(1));
}

#[test]
fn percent_escapes_are_checked_and_decoded() {
    assert!(ascii::is_percent_encoded(b"", |_| false));
    assert!(ascii::is_percent_encoded(b"%00%2f%FF", |_| false));
    for bad in [&b"%"[..], b"%4", b"%gg", b"%0G", b"%G0", b"%%41", b"%41%"] {
        assert!(!ascii::is_percent_encoded(bad, |_| true), "{bad:?}");
        assert!(PercentDecode::strict(bad).is_err());
    }
    assert!(ascii::is_uri_component(b"name%2f+part", b""));
    assert!(ascii::is_uri_component(b"/a:b?x=y", b":@/?"));
    assert!(!ascii::is_uri_component(b"/path", b""));
    assert!(!ascii::is_uri_component(b"%", b"%"));
    assert!(ascii::is_uri_ip_literal("::1") && ascii::is_uri_ip_literal("v1.a:b"));
    assert!(!ascii::is_uri_ip_literal("v.x") && !ascii::is_uri_ip_literal("1.2.3.4"));

    // Escape every byte, then decode: the bytes come back, in any room.
    let mut varied = Varied(18);
    let plain = varied.bytes(40);
    let mut escaped = Vec::new();
    for &byte in &plain {
        if byte.is_ascii_alphanumeric() {
            escaped.push(byte);
        } else {
            escaped.extend([b'%', ascii::hex_upper(byte >> 4), ascii::hex_lower(byte)]);
        }
    }
    let back = same_in_any_room(|| PercentDecode::strict(&escaped).expect("well formed"));
    assert_eq!(back, plain);
    let loose = same_in_any_room(|| PercentDecode::lenient(b"a+b%2Bc%zz%4", true));
    assert_eq!(loose, b"a b+c%zz%4");
    let kept = same_in_any_room(|| PercentDecode::lenient(b"a+b", false));
    assert_eq!(kept, b"a+b");
}
