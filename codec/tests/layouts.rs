//! Struct and choice layouts: field order, covering lengths, field rules,
//! bits, lists and tagged choices, with message spans at every cut.

mod drive;
use drive::{Kept, Tree, Varied, emit_in, same_however_cut};
use fictionet_codec::layout::{Layout, List};
use fictionet_codec::parse::Span;
use fictionet_codec::view::{Name, read};
use fictionet_codec::{Fed, Flaw, Parse, layout};
use fictionet_core::{Piece, SM, Source, Time};

/// Why the layouts below refuse bytes or a value.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Refused {
    /// The kind is outside its range.
    Kind,
    /// The length is too short for the count.
    Count,
    /// A reserved bit is set.
    Reserved,
    /// The bytes or the value do not fit the layout.
    Shape(Flaw),
}

impl From<Flaw> for Refused {
    fn from(flaw: Flaw) -> Self {
        Self::Shape(flaw)
    }
}

layout! {
    /// Every fixed wire type.
    pub struct Header {
        /// A byte.
        kind: u8,
        /// Two bytes, big-endian.
        flags: u16 be,
        /// Four bytes, little-endian.
        serial: u32 le,
        /// Eight bytes, big-endian.
        stamp: u64 be,
        /// Six bytes as they are.
        station: [u8; 6],
        /// Two bytes, little-endian.
        small: u16 le,
        /// Four bytes, big-endian.
        wide: u32 be,
        /// Eight bytes, little-endian.
        last: u64 le,
    }
}

layout! {
    /// A nested layout and bytes after each width of length.
    pub struct Record {
        /// A nested layout.
        header: Header,
        /// Bytes after a length of one byte.
        name: bytes(u8),
        /// Bytes after a length of two bytes.
        body: bytes(u16 be),
        /// Bytes after a length of four bytes.
        tail: bytes(u32 le),
    }
}

layout! {
    /// The bits of one byte, with a rule on some of them.
    pub struct Control: u8 else Refused {
        /// The top bit.
        urgent: 1,
        /// Three bits that must be zero.
        reserved: 3 where (0, else Refused::Reserved),
        /// The low four bits.
        kind: 4,
    }
}

layout! {
    /// The bits of a number of two bytes.
    pub struct Split: u16 le {
        /// The top four bits.
        top: 4,
        /// The low twelve bits.
        low: 12,
    }
}

layout! {
    /// One entry of a list: a number and its bytes.
    pub struct Entry {
        /// The entry's number.
        id: u8,
        /// Its bytes, after a length of one byte.
        value: bytes(u8),
    }
}

layout! {
    /// Rules, a length that covers three fields, a list to a count and a
    /// list to the end of the length.
    pub struct Batch else Refused {
        /// A kind from 1 to 9.
        kind: u8 where (1..=9, else Refused::Kind),
        /// The count of entries.
        quantity: u16 be,
        /// The length of the fields it covers, more than twice `quantity`.
        length: u16 be where { u32::from(length) > 2 * u32::from(quantity), else Refused::Count }
        covers {
            /// Control bits.
            control: Control,
            /// `quantity` entries.
            entries: list(Entry; quantity),
            /// Numbers to the end of the length.
            extra: list(u16 be),
        },
        /// A byte after the length.
        check: u8,
    }
}

layout! {
    /// One number.
    pub struct Ping {
        /// Four bytes.
        token: u32 be,
    }
}

layout! {
    /// Empty fields before, around and after one byte.
    #[allow(
        clippy::trailing_empty_array,
        reason = "the layout ends in an empty field on purpose; it is no C flexible array"
    )]
    pub struct EmptyFields {
        /// An empty field first.
        first: [u8; 0],
        /// A second empty field.
        second: [u8; 0],
        /// The one byte.
        value: u8,
        /// An empty field last.
        last: [u8; 0],
    }
}

#[test]
fn empty_fields_settle_before_the_driver_checks_fullness() {
    let mut parser = EmptyFields::parser();
    for byte in [42, 17] {
        let bytes = [byte, 99];
        let mut input = Piece::new(&bytes[..]);
        assert_eq!(parser.step(Time(0), &mut input), Some(Time(0)));
        assert_eq!(
            parser.next(),
            Some(Ok(Fed::Last(EmptyFields {
                first: [],
                second: [],
                value: byte,
                last: [],
            })))
        );
        assert_eq!(parser.next(), None);
        assert_eq!(input.next(), Some(99));
        assert_eq!(input.next(), None);
        parser.reset();
    }
}

layout! {
    /// Bytes after a length.
    pub struct Note {
        /// Bytes after a length of two bytes.
        text: bytes(u16 be),
    }
}

layout! {
    /// A tagged choice with an arm for flagged tags and one for the rest.
    pub enum Message: u16 be else Refused {
        /// Tag 1.
        Ping(Ping) = 1,
        /// Tag 2.
        Note(Note) = 2,
        /// Tag 3.
        Batch(Batch) = 3,
        _ & 0x8000 => Failed(u8),
        _ => Other(bytes),
    }
}

layout! {
    /// A tagged choice that refuses every other tag.
    pub enum Strict: u8 {
        /// Tag 1.
        Ping(Ping) = 1,
        /// Tag 2.
        Byte(u8) = 2,
    }
}

layout! {
    /// A choice inside a length, so its bytes to the end stop there.
    pub struct Envelope else Refused {
        /// A byte.
        version: u8,
        /// The length of the message.
        length: u16 be covers {
            /// A choice, to the end of the length.
            message: Message,
        },
        /// Two bytes after the length.
        check: u16 be,
    }
}

fn one<'wire, L: Layout<'wire>>(wire: &[u8]) -> Result<L::Value, L::Error> {
    let mut parser = L::parser();
    let mut piece = Piece::new(wire);
    parser.step(Time(0), &mut piece);
    let out = if let Some(out) = parser.next() {
        out.map_err(Into::into)?
    } else {
        parser.end().map_err(Into::into)?;
        parser.next().ok_or(Flaw::Cut)?.map_err(Into::into)?
    };
    assert!(piece.is_empty());
    match out {
        Fed::Last(value) => Ok(value),
        Fed::More(_) => Err(Flaw::Cut.into()),
    }
}

fn written<'wire, L: Layout<'wire>>(
    value: &L::Value,
    bytes: &'wire [u8],
) -> Result<Vec<u8>, L::Error> {
    let wire = emit_in(L::emitter(value, bytes)?, 4096);
    for room in 1..=wire.len().saturating_add(1) {
        assert_eq!(
            emit_in(L::emitter(value, bytes)?, room),
            wire,
            "room does not alter the encoding"
        );
    }
    Ok(wire)
}

const fn header(varied: &mut Varied) -> Header {
    Header {
        kind: varied.next_u8(),
        flags: varied.next_u16(),
        serial: varied.next_u32(),
        stamp: varied.next(),
        station: [
            varied.next_u8(),
            varied.next_u8(),
            varied.next_u8(),
            varied.next_u8(),
            varied.next_u8(),
            varied.next_u8(),
        ],
        small: varied.next_u16(),
        wide: varied.next_u32(),
        last: varied.next(),
    }
}
fn append(wire: &mut Vec<u8>, data: &[u8]) -> Span {
    let start = wire.len();
    wire.extend(data);
    Span {
        start,
        end: wire.len(),
    }
}
fn record(varied: &mut Varied, lengths: [usize; 3]) -> (Vec<u8>, Record) {
    let header = header(varied);
    let mut wire = Vec::new();
    wire.push(header.kind);
    wire.extend(header.flags.to_be_bytes());
    wire.extend(header.serial.to_le_bytes());
    wire.extend(header.stamp.to_be_bytes());
    wire.extend(header.station);
    wire.extend(header.small.to_le_bytes());
    wire.extend(header.wide.to_be_bytes());
    wire.extend(header.last.to_le_bytes());
    wire.push(u8::try_from(lengths[0]).unwrap());
    let name = append(&mut wire, &varied.bytes(lengths[0]));
    wire.extend(u16::try_from(lengths[1]).unwrap().to_be_bytes());
    let body = append(&mut wire, &varied.bytes(lengths[1]));
    wire.extend(u32::try_from(lengths[2]).unwrap().to_le_bytes());
    let tail = append(&mut wire, &varied.bytes(lengths[2]));
    (
        wire,
        Record {
            header,
            name,
            body,
            tail,
        },
    )
}

#[test]
fn nested_records_keep_message_spans_across_every_pair_of_cuts() -> Result<(), Flaw> {
    let mut varied = Varied(13);
    let mut stream = Vec::new();
    let mut expected = Vec::new();
    for lengths in [[1, 2, 3], [0, 0, 0], [3, 1, 2]] {
        let (wire, value) = record(&mut varied, lengths);
        assert_eq!(one::<Record>(&wire)?, value);
        assert_eq!(written::<Record>(&value, &wire)?, wire);
        stream.extend(wire);
        expected.push(Fed::Last(value));
    }
    assert_eq!(same_however_cut(Record::parser, &stream)?, expected);
    Ok(())
}

#[test]
fn invalid_spans_and_lengths_are_not_emitted() {
    let mut value = Record::EMPTY;
    value.name = Span { start: 1, end: 2 };
    assert!(Record::emitter(&value, &[]).is_err());
    let bytes = vec![0; 256];
    value.name = Span {
        start: 0,
        end: bytes.len(),
    };
    assert!(Record::emitter(&value, &bytes).is_err());
}

#[test]
fn all_strict_prefixes_of_a_fixed_message_are_incomplete() -> Result<(), Flaw> {
    let mut varied = Varied(15);
    let value = header(&mut varied);
    let wire = written::<Header>(&value, &[])?;
    for end in 1..wire.len() {
        let mut parser = Header::parser();
        parser.step(Time(0), &mut Piece::new(wire.get(..end).ok_or(Flaw::Span)?));
        assert!(parser.next().is_none());
        assert!(parser.end().is_err());
    }
    assert!(Header::parser().end().is_ok());
    Ok(())
}

#[test]
fn bits_round_trip_with_both_byte_orders_and_enforce_rules() -> Result<(), Refused> {
    for urgent in 0..2 {
        for kind in 0..16 {
            let value = Control {
                urgent,
                reserved: 0,
                kind,
            };
            let wire = written::<Control>(&value, &[])?;
            assert_eq!(one::<Control>(&wire)?, value);
        }
    }
    let wrong = Control {
        urgent: 2,
        reserved: 0,
        kind: 0,
    };
    assert!(Control::emitter(&wrong, &[]).is_err());
    let wrong = Control {
        urgent: 0,
        reserved: 1,
        kind: 0,
    };
    assert!(Control::emitter(&wrong, &[]).is_err());
    let mut wire = Vec::new();
    let mut expected = Vec::new();
    for n in [0u16, 1, 0x1234, u16::MAX] {
        wire.extend(n.to_le_bytes());
        expected.push(Fed::Last(Split {
            top: n >> 12,
            low: n & 4095,
        }));
    }
    assert_eq!(
        same_however_cut(Split::parser, &wire).map_err(Refused::from)?,
        expected
    );
    Ok(())
}

fn batch(quantity: u16) -> (Vec<u8>, Batch) {
    let mut body = vec![0x83];
    let mut entries = Vec::new();
    for id in 0..quantity {
        entries.push(u8::try_from(id).unwrap());
        entries.push(1);
        entries.push(u8::try_from(id.wrapping_add(1)).unwrap());
    }
    body.extend(&entries);
    let extra_start = body.len();
    for n in [123u16, 456] {
        body.extend(n.to_be_bytes());
    }
    let mut wire = vec![1];
    wire.extend(quantity.to_be_bytes());
    wire.extend(u16::try_from(body.len()).unwrap().to_be_bytes());
    let start = wire.len();
    wire.extend(&body);
    wire.push(9);
    let value = Batch {
        kind: 1,
        quantity,
        control: Control {
            urgent: 1,
            reserved: 0,
            kind: 3,
        },
        entries: List::new(
            Span {
                start: start + 1,
                end: start + extra_start,
            },
            usize::from(quantity),
        ),
        extra: List::new(
            Span {
                start: start + extra_start,
                end: start + body.len(),
            },
            2,
        ),
        check: 9,
    };
    (wire, value)
}

#[test]
fn covered_lists_read_and_write_their_counts_and_positions() -> Result<(), Refused> {
    let mut stream = Vec::new();
    let mut expected = Vec::new();
    for quantity in 0..3 {
        let (wire, value) = batch(quantity);
        assert_eq!(one::<Batch>(&wire)?, value);
        assert_eq!(written::<Batch>(&value, &wire)?, wire);
        let entries: Vec<_> = value.entries.items(&wire).collect();
        assert_eq!(entries.len(), usize::from(quantity));
        for (nth, entry) in entries.iter().enumerate() {
            assert_eq!(entry.id as usize, nth);
            assert_eq!(entry.value.len(), 1);
            assert!(
                entry.value.start >= value.entries.span.start
                    && entry.value.end <= value.entries.span.end
            );
        }
        assert_eq!(value.extra.items(&wire).collect::<Vec<_>>(), [123u16, 456]);
        stream.extend(wire);
        expected.push(Fed::Last(value));
    }
    assert_eq!(same_however_cut(Batch::parser, &stream)?, expected);
    Ok(())
}

#[test]
fn field_rules_refuse_before_the_following_field_is_consumed() {
    let (mut wire, _) = batch(1);
    if let Some(kind) = wire.first_mut() {
        *kind = 0;
    }
    let mut piece = Piece::new(&wire[..]);
    let mut parser = Batch::parser();
    parser.step(Time(0), &mut piece);
    assert!(matches!(parser.next(), Some(Err(Refused::Kind))));
    assert_eq!(piece.start(), 1, "the bad kind is refused as it arrives");
    assert!(parser.step(Time(0), &mut piece).is_none());
}

layout! {
    /// A length that covers one number, then a byte.
    pub struct Covered {
        /// The length of the number.
        length: u8 covers {
            /// Two bytes, big-endian.
            number: u16 be,
        },
        /// A byte after the length.
        following: u8,
    }
}

#[test]
fn covering_lengths_cannot_end_early_or_leave_spare_bytes() {
    for length in [0u8, 1, 3] {
        let wire = [length, 0, 0, 8, 9];
        assert!(same_however_cut(Covered::parser, &wire).is_err());
    }
    let (wire, mut value) = batch(1);
    value.entries.count = value.entries.count.saturating_add(1);
    assert!(Batch::emitter(&value, &wire).is_err());
    value.entries.count = 1;
    value.extra.count = 3;
    assert!(Batch::emitter(&value, &wire).is_err());
}

#[test]
fn tagged_choices_read_the_selected_arm_at_every_cut() -> Result<(), Refused> {
    let values = [
        Message::Ping(Ping { token: 901 }),
        Message::Note(Note {
            text: Span { start: 4, end: 4 },
        }),
        Message::Failed(12, 7),
    ];
    let mut stream = Vec::new();
    let mut expected = Vec::new();
    for value in values {
        let wire = written::<Message>(&value, &[0; 4])?;
        assert_eq!(one::<Message>(&wire)?, value);
        stream.extend(wire);
        expected.push(Fed::Last(value));
    }
    assert_eq!(same_however_cut(Message::parser, &stream)?, expected);
    assert!(same_however_cut(Strict::parser, &[0, 1, 2, 3]).is_err());
    assert!(Message::emitter(&Message::Other(1, Span::EMPTY), &[]).is_err());
    assert!(Message::emitter(&Message::Failed(0x8000, 0), &[]).is_err());
    Ok(())
}

#[test]
fn unbounded_choice_bytes_end_at_the_covering_length() -> Result<(), Refused> {
    let mut stream = Vec::new();
    for data in [&b"abc"[..], &b""[..], &b"a longer body"[..]] {
        let mut body = 17u16.to_be_bytes().to_vec();
        body.extend(data);
        let mut wire = vec![1];
        wire.extend(u16::try_from(body.len()).unwrap().to_be_bytes());
        let start = wire.len() + 2;
        wire.extend(body);
        wire.extend(99u16.to_be_bytes());
        let value = one::<Envelope>(&wire)?;
        assert!(
            matches!(value.message, Message::Other(tag, span) if tag == 17 && span.of(&wire) == Some(data) && span.start == start)
        );
        assert_eq!(written::<Envelope>(&value, &wire)?, wire);
        stream.extend(wire);
    }
    assert!(same_however_cut(Envelope::parser, &stream).is_ok());
    let mut wire = 17u16.to_be_bytes().to_vec();
    wire.extend(b"to the end");
    let value = one::<Message>(&wire)?;
    assert!(matches!(value, Message::Other(_, span) if span.end == wire.len()));
    Ok(())
}

#[test]
fn layout_views_cover_the_supplied_bytes_and_keep_their_values() -> Result<(), Flaw> {
    let (wire, value) = record(&mut Varied(19), [2, 3, 4]);
    let mut tree = Tree::default();
    assert_eq!(
        read(&mut Record::parser(), &wire, 0, &mut tree)?,
        wire.len()
    );
    tree.closed();
    tree.covers(Span {
        start: 0,
        end: wire.len(),
    });
    for leaf in &tree.leaves {
        if let Kept::Bytes(bytes) = &leaf.value {
            assert_eq!(Some(bytes.as_slice()), leaf.span.of(&wire));
        }
    }
    let mut direct = Tree::default();
    Record::show(&value, Name::Is("Record"), 0, &wire, &mut direct);
    assert_eq!(tree.leaves, direct.leaves);
    Ok(())
}

#[test]
fn list_and_choice_views_cover_the_wire() -> Result<(), Refused> {
    let (wire, _) = batch(2);
    let mut tree = Tree::default();
    read(&mut Batch::parser(), &wire, 0, &mut tree)?;
    tree.closed();
    tree.covers(Span {
        start: 0,
        end: wire.len(),
    });
    let wire = written::<Message>(&Message::Failed(3, 9), &[])?;
    let mut tree = Tree::default();
    read(&mut Message::parser(), &wire, 0, &mut tree)?;
    tree.closed();
    tree.covers(Span {
        start: 0,
        end: wire.len(),
    });
    Ok(())
}

/// What `L::read` gives for `wire`, checked against the parser: a value
/// read from the slice is the parser's value, after as many bytes. Gives
/// whether the slice read gave a value.
fn read_agrees<L: Layout<'static>>(wire: &[u8]) -> bool
where
    L::Value: PartialEq + core::fmt::Debug,
{
    let Some((value, used)) = L::read(wire) else {
        return false;
    };
    let mut parser = L::parser();
    let mut piece = Piece::new(wire);
    parser.step(Time(0), &mut piece);
    let out = parser.next().unwrap_or_else(|| {
        assert!(
            parser.end().is_ok(),
            "the parser ends where the read gave a value"
        );
        parser.next().expect("the parser gives a value")
    });
    assert!(
        matches!(out, Ok(Fed::Last(ref found)) if *found == value),
        "the parser gives the value the read gave"
    );
    assert_eq!(
        piece.start(),
        used,
        "the parser takes the bytes the read took"
    );
    true
}

#[test]
fn slice_reads_give_what_the_parser_gives() {
    let mut varied = Varied(29);
    let mut given = [0usize; 5];
    for len in 0..48 {
        for _ in 0..64 {
            let mut wire = varied.bytes(len);
            given[0] += usize::from(read_agrees::<Header>(&wire));
            given[1] += usize::from(read_agrees::<Control>(&wire));
            given[2] += usize::from(read_agrees::<Split>(&wire));
            given[3] += usize::from(read_agrees::<Ping>(&wire));
            if let Some(tag) = wire.first_mut() {
                *tag &= 3;
            }
            given[4] += usize::from(read_agrees::<Strict>(&wire));
        }
    }
    assert!(
        given.iter().all(|&count| count > 0),
        "every layout read some values"
    );
}
