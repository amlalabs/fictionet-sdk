//! Layouts declared with `layout!`: the input may be cut anywhere, the
//! room may be of any size, what the emitter writes the parser reads back,
//! and each rule a layout declares is checked where its field ends.

mod drive;

use core::fmt::Debug;

use drive::{Token, Varied, run, same_however_cut, same_in_any_room};
use fictionet_codec::layout;
use fictionet_codec::layout::{Layout, List};
use fictionet_codec::parse::Span;
use fictionet_codec::{Fed, Flaw, Parse};

/// Why the layouts below refuse bytes or a value.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Refused {
    Kind,
    Count,
    Reserved,
    Shape(Flaw),
}

impl From<Flaw> for Refused {
    fn from(flaw: Flaw) -> Refused {
        Refused::Shape(flaw)
    }
}

layout! {
    /// Every fixed wire type.
    pub struct Header {
        kind: u8,
        flags: u16 be,
        serial: u32 le,
        stamp: u64 be,
        station: [u8; 6],
        small: u16 le,
        wide: u32 be,
        last: u64 le,
    }
}

layout! {
    /// A nested layout and bytes after each width of length.
    pub struct Record {
        header: Header,
        name: bytes(u8),
        body: bytes(u16 be),
        tail: bytes(u32 le),
    }
}

layout! {
    /// The bits of one byte, with a rule on some of them.
    pub struct Control: u8 else Refused {
        urgent: 1,
        reserved: 3 where (0, else Refused::Reserved),
        kind: 4,
    }
}

layout! {
    /// The bits of a number of two bytes.
    pub struct Split: u16 le {
        top: 4,
        low: 12,
    }
}

layout! {
    pub struct Entry {
        id: u8,
        value: bytes(u8),
    }
}

layout! {
    /// Rules, a length that covers three fields, a list to a count and a
    /// list to the end of the length.
    pub struct Batch else Refused {
        kind: u8 where (1..=9, else Refused::Kind),
        quantity: u16 be,
        length: u16 be where { u32::from(length) > 2 * u32::from(quantity), else Refused::Count }
        covers {
            control: Control,
            entries: list(Entry; quantity),
            extra: list(u16 be),
        },
        check: u8,
    }
}

layout! {
    pub struct Ping {
        token: u32 be,
    }
}

layout! {
    pub struct Note {
        text: bytes(u16 be),
    }
}

layout! {
    /// A tagged choice with an arm for flagged tags and one for the rest.
    pub enum Message: u16 be else Refused {
        Ping(Ping) = 1,
        Note(Note) = 2,
        Batch(Batch) = 3,
        _ & 0x8000 => Failed(u8),
        _ => Other(bytes),
    }
}

layout! {
    /// A tagged choice that refuses every other tag.
    pub enum Strict: u8 {
        Ping(Ping) = 1,
        Byte(u8) = 2,
    }
}

layout! {
    /// A choice inside a length, so its bytes to the end stop there.
    pub struct Envelope else Refused {
        version: u8,
        length: u16 be covers {
            message: Message,
        },
        check: u16 be,
    }
}

/// A message being built, with the span of each payload put in it.
#[derive(Default)]
struct Wire(Vec<u8>);

impl Wire {
    fn put(&mut self, bytes: &[u8]) -> Span {
        let start = self.0.len();
        self.0.extend_from_slice(bytes);
        Span {
            start,
            end: self.0.len(),
        }
    }
}

fn mark(value: impl Debug) -> Token {
    Token::Mark(format!("{value:?}"))
}

/// What the layout's parser finds in `wire`, read as a stream of values,
/// checked to be the same however the bytes are cut.
fn found<L: Layout>(wire: &[u8]) -> Result<Vec<Token>, L::Error>
where
    L::Value: Debug,
    L::Error: Debug + PartialEq,
    <L::Parser as Parse>::Error: Debug + PartialEq,
{
    same_however_cut(L::parser, wire, |_, _, value, _, tokens| {
        tokens.push(mark(value))
    })
    .map_err(Into::into)
}

fn marks<T: Debug, E>(values: &[T]) -> Result<Vec<Token>, E> {
    Ok(values.iter().map(mark).collect())
}

/// The one value in `wire`, which may run to its end.
fn one<L: Layout>(wire: &[u8]) -> Result<L::Value, L::Error> {
    let mut parser = L::parser();
    let (used, fed) = parser.feed(wire).map_err(Into::into)?;
    assert_eq!(used, wire.len(), "a value uses every byte it is given");
    match fed {
        Fed::Last(value) => Ok(value),
        _ => parser
            .end()
            .map_err(Into::into)?
            .ok_or_else(|| Flaw::Cut.into()),
    }
}

/// The bytes the layout's emitter writes for `value`, the same in any room.
fn written<L: Layout>(value: &L::Value, bytes: &[u8]) -> Result<Vec<u8>, L::Error> {
    L::emitter(value, bytes)?;
    Ok(same_in_any_room(|| match L::emitter(value, bytes) {
        Ok(emitter) => emitter,
        Err(_) => panic!("the value was written a moment ago"),
    }))
}

fn some_header(varied: &mut Varied) -> Header {
    Header {
        kind: varied.next() as u8,
        flags: varied.next() as u16,
        serial: varied.next() as u32,
        stamp: varied.next(),
        station: varied.bytes(6).try_into().expect("six bytes"),
        small: varied.next() as u16,
        wide: varied.next() as u32,
        last: varied.next(),
    }
}

fn put_header(wire: &mut Wire, header: &Header) {
    wire.put(&[header.kind]);
    wire.put(&header.flags.to_be_bytes());
    wire.put(&header.serial.to_le_bytes());
    wire.put(&header.stamp.to_be_bytes());
    wire.put(&header.station);
    wire.put(&header.small.to_le_bytes());
    wire.put(&header.wide.to_be_bytes());
    wire.put(&header.last.to_le_bytes());
}

fn put_record(wire: &mut Wire, varied: &mut Varied, lengths: [usize; 3]) -> Record {
    let header = some_header(varied);
    put_header(wire, &header);
    wire.put(&[lengths[0] as u8]);
    let name = wire.put(&varied.bytes(lengths[0]));
    wire.put(&(lengths[1] as u16).to_be_bytes());
    let body = wire.put(&varied.bytes(lengths[1]));
    wire.put(&(lengths[2] as u32).to_le_bytes());
    let tail = wire.put(&varied.bytes(lengths[2]));
    Record {
        header,
        name,
        body,
        tail,
    }
}

#[test]
fn a_fixed_header_is_the_same_however_cut_and_in_any_room() {
    let mut varied = Varied(21);
    let mut wire = Wire::default();
    let headers: Vec<Header> = (0..3).map(|_| some_header(&mut varied)).collect();
    for header in &headers {
        put_header(&mut wire, header);
    }
    assert_eq!(found::<Header>(&wire.0), marks(&headers));
    let each = wire.0.len() / 3;
    for (place, header) in headers.iter().enumerate() {
        assert_eq!(Header::size(header), each);
        assert_eq!(
            written::<Header>(header, &[]),
            Ok(wire.0[place * each..][..each].to_vec())
        );
    }
}

#[test]
fn a_record_gives_spans_of_its_message_however_cut() {
    let mut varied = Varied(22);
    for lengths in [[0, 0, 0], [1, 2, 3], [5, 0, 9], [255, 300, 70]] {
        let mut wire = Wire::default();
        let record = put_record(&mut wire, &mut varied, lengths);
        assert_eq!(found::<Record>(&wire.0), marks(&[record]));
        assert_eq!(Record::size(&record), wire.0.len());
        assert_eq!(written::<Record>(&record, &wire.0), Ok(wire.0.clone()));
    }
    // Two records in a row: each one's spans count from its own start.
    let mut first = Wire::default();
    let a = put_record(&mut first, &mut varied, [3, 4, 5]);
    let mut second = Wire::default();
    let b = put_record(&mut second, &mut varied, [6, 0, 1]);
    let both = [first.0, second.0].concat();
    assert_eq!(found::<Record>(&both), marks(&[a, b]));
}

#[test]
fn a_record_built_over_other_bytes_reads_back_the_same() {
    let mut varied = Varied(23);
    let store = varied.bytes(64);
    let record = Record {
        header: some_header(&mut varied),
        name: Span { start: 40, end: 47 },
        body: Span { start: 0, end: 30 },
        tail: Span { start: 47, end: 47 },
    };
    let wire = written::<Record>(&record, &store).expect("the spans are inside the store");
    let back = one::<Record>(&wire).expect("a record");
    assert_eq!(back.header, record.header);
    for (read, kept) in [
        (back.name, record.name),
        (back.body, record.body),
        (back.tail, record.tail),
    ] {
        assert_eq!(read.of(&wire), kept.of(&store));
    }
}

#[test]
fn a_record_that_cannot_be_written_is_refused_before_any_byte() {
    let mut varied = Varied(24);
    let store = varied.bytes(300);
    let mut record = Record {
        header: some_header(&mut varied),
        name: Span { start: 0, end: 255 },
        body: Span::EMPTY,
        tail: Span::EMPTY,
    };
    assert!(Record::emitter(&record, &store).is_ok());
    // One byte more than a length of one byte can say.
    record.name.end = 256;
    assert_eq!(Record::emitter(&record, &store).err(), Some(Flaw::Size));
    record.name = Span {
        start: 290,
        end: 301,
    };
    assert_eq!(Record::emitter(&record, &store).err(), Some(Flaw::Span));
}

#[test]
fn the_end_of_input_inside_a_message_is_an_error_and_before_one_is_not() {
    let mut varied = Varied(25);
    let mut wire = Wire::default();
    put_record(&mut wire, &mut varied, [2, 2, 2]);
    for cut in 0..wire.0.len() {
        let mut parser = Record::parser();
        assert_eq!(parser.feed(&wire.0[..cut]), Ok((cut, Fed::Nothing)));
        if cut == 0 {
            assert_eq!(parser.end(), Ok(None));
        } else {
            assert_eq!(parser.end(), Err(Flaw::Cut), "cut at {cut}");
        }
    }
}

#[test]
fn bits_are_the_parts_of_their_number_most_significant_first() {
    for byte in 0..=255u8 {
        let read = one::<Control>(&[byte]);
        if byte & 0x70 != 0 {
            assert_eq!(read, Err(Refused::Reserved));
            continue;
        }
        let control = read.expect("the reserved bits are zero");
        assert_eq!(
            (control.urgent, control.reserved, control.kind),
            (byte >> 7, 0, byte & 0x0f)
        );
        assert_eq!(written::<Control>(&control, &[]), Ok(vec![byte]));
    }
    let mut varied = Varied(26);
    for _ in 0..64 {
        let number = varied.next() as u16;
        let split = one::<Split>(&number.to_le_bytes()).expect("any two bytes");
        assert_eq!((split.top, split.low), (number >> 12, number & 0x0fff));
        assert_eq!(
            written::<Split>(&split, &[]),
            Ok(number.to_le_bytes().to_vec())
        );
    }
}

#[test]
fn bits_too_wide_for_their_field_or_against_its_rule_are_not_written() {
    let fits = Control {
        urgent: 1,
        reserved: 0,
        kind: 15,
    };
    assert!(Control::emitter(&fits, &[]).is_ok());
    let wide = Control { kind: 16, ..fits };
    assert_eq!(
        Control::emitter(&wide, &[]).err(),
        Some(Refused::Shape(Flaw::Size))
    );
    let reserved = Control {
        reserved: 2,
        ..fits
    };
    assert_eq!(
        Control::emitter(&reserved, &[]).err(),
        Some(Refused::Reserved)
    );
}

/// A batch on the wire, with its entries and extra numbers, and the
/// values the test expects its parser to give.
struct Built {
    batch: Batch,
    entries: Vec<(u8, Vec<u8>)>,
    extra: Vec<u16>,
}

fn put_batch(wire: &mut Wire, varied: &mut Varied, entries: usize, extra: usize) -> Built {
    let kind = 1 + (varied.next() % 9) as u8;
    wire.put(&[kind]);
    wire.put(&(entries as u16).to_be_bytes());
    let length_at = wire.put(&[0, 0]);
    let control = Control {
        urgent: (varied.next() & 1) as u8,
        reserved: 0,
        kind: (varied.next() & 15) as u8,
    };
    let covered = wire.put(&[control.urgent << 7 | control.kind]).start;
    let mut made = Vec::new();
    let list_start = wire.0.len();
    for _ in 0..entries {
        let length = (varied.next() % 5) as usize;
        let value = varied.bytes(length);
        let id = varied.next() as u8;
        wire.put(&[id, value.len() as u8]);
        wire.put(&value);
        made.push((id, value));
    }
    let entries_span = Span {
        start: list_start,
        end: wire.0.len(),
    };
    let numbers: Vec<u16> = (0..extra).map(|_| varied.next() as u16).collect();
    let extra_start = wire.0.len();
    for number in &numbers {
        wire.put(&number.to_be_bytes());
    }
    let extra_span = Span {
        start: extra_start,
        end: wire.0.len(),
    };
    let length = (wire.0.len() - covered) as u16;
    wire.0[length_at.start..length_at.end].copy_from_slice(&length.to_be_bytes());
    let check = varied.next() as u8;
    wire.put(&[check]);
    Built {
        batch: Batch {
            kind,
            quantity: entries as u16,
            control,
            entries: List::new(entries_span, entries),
            extra: List::new(extra_span, extra),
            check,
        },
        entries: made,
        extra: numbers,
    }
}

#[test]
fn a_length_and_its_lists_are_the_same_however_cut_and_in_any_room() {
    let mut varied = Varied(27);
    for (entries, extra) in [(0, 0), (1, 0), (0, 3), (3, 2), (7, 5)] {
        let mut wire = Wire::default();
        let built = put_batch(&mut wire, &mut varied, entries, extra);
        assert_eq!(found::<Batch>(&wire.0), marks(&[built.batch]));
        assert_eq!(Batch::size(&built.batch), wire.0.len());
        assert_eq!(written::<Batch>(&built.batch, &wire.0), Ok(wire.0.clone()));

        // The lists read back as the values that were put on the wire.
        let read: Vec<(u8, Vec<u8>)> = built
            .batch
            .entries
            .items(&wire.0)
            .map(|entry| {
                (
                    entry.id,
                    entry.value.of(&wire.0).expect("in the wire").to_vec(),
                )
            })
            .collect();
        assert_eq!(read, built.entries);
        let numbers: Vec<u16> = built.batch.extra.items(&wire.0).collect();
        assert_eq!(numbers, built.extra);
    }
}

#[test]
fn a_written_length_is_the_count_of_the_bytes_it_covers() {
    let mut varied = Varied(28);
    let mut wire = Wire::default();
    let built = put_batch(&mut wire, &mut varied, 4, 3);
    // The same batch, with its lists kept at other places in other bytes.
    let mut store = Wire::default();
    store.put(&varied.bytes(11));
    let extra = store.put(built.batch.extra.span.of(&wire.0).expect("in the wire"));
    store.put(&varied.bytes(3));
    let entries = store.put(built.batch.entries.span.of(&wire.0).expect("in the wire"));
    let moved = Batch {
        entries: List::new(entries, 4),
        extra: List::new(extra, 3),
        ..built.batch
    };
    let out = written::<Batch>(&moved, &store.0).expect("the lists are whole");
    assert_eq!(out, wire.0);
    let length = usize::from(u16::from_be_bytes([out[3], out[4]]));
    // What the length covers is everything between it and the last byte.
    assert_eq!(length, out.len() - 5 - 1);
}

#[test]
fn a_rule_refuses_its_field_as_soon_as_the_field_has_arrived() {
    let mut varied = Varied(29);
    let mut wire = Wire::default();
    put_batch(&mut wire, &mut varied, 3, 2);
    let good = wire.0;

    // (the last byte of the offending field, the bytes, the error)
    let mut bad_kind = good.clone();
    bad_kind[0] = 10;
    let mut bad_length = good.clone();
    bad_length[3..5].copy_from_slice(&6u16.to_be_bytes());
    let mut bad_bits = good.clone();
    bad_bits[5] |= 0x20;
    for (ends, bytes, error) in [
        (1, bad_kind, Refused::Kind),
        (5, bad_length, Refused::Count),
        (6, bad_bits, Refused::Reserved),
    ] {
        // Refused however the bytes are cut, and by the field alone: the
        // bytes after it are never looked at.
        assert_eq!(found::<Batch>(&bytes), Err(error));
        let mut parser = Batch::parser();
        assert_eq!(
            parser.feed(&bytes[..ends - 1]),
            Ok((ends - 1, Fed::Nothing))
        );
        assert_eq!(parser.feed(&bytes[ends - 1..ends]), Err(error));
        let mut other = bytes[..ends].to_vec();
        other.extend(varied.bytes(9));
        assert_eq!(Batch::parser().feed(&other), Err(error));
    }
}

#[test]
fn a_length_that_does_not_fit_its_fields_is_refused() {
    let mut varied = Varied(30);
    let mut wire = Wire::default();
    let built = put_batch(&mut wire, &mut varied, 2, 1);
    let good = wire.0;
    let length = u16::from_be_bytes([good[3], good[4]]);
    let entries = built.batch.entries.span.len() as u16;

    // The length ends inside the entries: it cuts the last one short.
    let mut short = good.clone();
    short[3..5].copy_from_slice(&entries.to_be_bytes());
    assert_eq!(found::<Batch>(&short), Err(Refused::Shape(Flaw::Cut)));
    // The length ends inside a number of the last list.
    let mut odd = good.clone();
    odd[3..5].copy_from_slice(&(length - 1).to_be_bytes());
    assert_eq!(found::<Batch>(&odd), Err(Refused::Shape(Flaw::Cut)));
    // The input ends before the length does.
    let mut long = good.clone();
    long[3..5].copy_from_slice(&(length + 40).to_be_bytes());
    assert_eq!(one::<Batch>(&long), Err(Refused::Shape(Flaw::Cut)));
}

layout! {
    /// A length whose fields are all of a fixed size.
    pub struct Boxed {
        length: u8 covers {
            first: u16 be,
            second: u8,
        },
    }
}

#[test]
fn a_length_longer_than_its_fields_is_refused_where_they_end() {
    assert_eq!(
        found::<Boxed>(&[3, 0, 7, 9]),
        marks(&[Boxed {
            first: 7,
            second: 9
        }])
    );
    assert_eq!(found::<Boxed>(&[4, 0, 7, 9, 0]), Err(Flaw::Spare));
    assert_eq!(found::<Boxed>(&[2, 0, 7, 9]), Err(Flaw::Short));
}

#[test]
fn a_list_that_does_not_hold_its_count_is_not_written() {
    let mut varied = Varied(31);
    let mut wire = Wire::default();
    let built = put_batch(&mut wire, &mut varied, 3, 2);
    // The count field and the list disagree.
    let miscounted = Batch {
        quantity: 2,
        ..built.batch
    };
    assert_eq!(
        Batch::emitter(&miscounted, &wire.0).err(),
        Some(Refused::Shape(Flaw::Size))
    );
    // The list's bytes hold fewer values than the list says.
    let mut entries = built.batch.entries;
    entries.count = 4;
    let overcounted = Batch {
        quantity: 4,
        entries,
        ..built.batch
    };
    assert_eq!(
        Batch::emitter(&overcounted, &wire.0).err(),
        Some(Refused::Shape(Flaw::Size))
    );
    // The list's bytes end inside a value.
    let mut extra = built.batch.extra;
    extra.span.end -= 1;
    let cut = Batch {
        extra,
        ..built.batch
    };
    assert_eq!(
        Batch::emitter(&cut, &wire.0).err(),
        Some(Refused::Shape(Flaw::Cut))
    );
}

/// An envelope around `message`, whose bytes are already in `wire` from
/// `from` on.
fn close_envelope(wire: &mut Wire, from: usize, varied: &mut Varied) -> u16 {
    let length = (wire.0.len() - from) as u16;
    wire.0[from - 2..from].copy_from_slice(&length.to_be_bytes());
    let check = varied.next() as u16;
    wire.put(&check.to_be_bytes());
    check
}

fn some_envelope(varied: &mut Varied, which: u8) -> (Vec<u8>, Envelope) {
    let mut wire = Wire::default();
    let version = varied.next() as u8;
    wire.put(&[version, 0, 0]);
    let from = wire.0.len();
    let message = match which {
        0 => {
            let token = varied.next() as u32;
            wire.put(&1u16.to_be_bytes());
            wire.put(&token.to_be_bytes());
            Message::Ping(Ping { token })
        }
        1 => {
            let text = varied.bytes(6);
            wire.put(&2u16.to_be_bytes());
            wire.put(&(text.len() as u16).to_be_bytes());
            Message::Note(Note {
                text: wire.put(&text),
            })
        }
        2 => {
            wire.put(&3u16.to_be_bytes());
            Message::Batch(put_batch(&mut wire, varied, 2, 2).batch)
        }
        3 => {
            let code = varied.next() as u8;
            wire.put(&(0x8000u16 | 2).to_be_bytes());
            wire.put(&[code]);
            Message::Failed(2, code)
        }
        _ => {
            let tag = 0x0100 + (varied.next() % 0x7000) as u16;
            wire.put(&tag.to_be_bytes());
            let length = (varied.next() % 9) as usize;
            Message::Other(tag, wire.put(&varied.bytes(length)))
        }
    };
    let check = close_envelope(&mut wire, from, varied);
    (
        wire.0,
        Envelope {
            version,
            message,
            check,
        },
    )
}

#[test]
fn a_tagged_choice_is_the_same_however_cut_and_in_any_room() {
    let mut varied = Varied(32);
    let mut stream = Vec::new();
    let mut envelopes = Vec::new();
    for which in [0, 1, 2, 3, 4, 4, 1, 0] {
        let (wire, envelope) = some_envelope(&mut varied, which);
        assert_eq!(found::<Envelope>(&wire), marks(&[envelope]));
        assert_eq!(Envelope::size(&envelope), wire.len());
        assert_eq!(written::<Envelope>(&envelope, &wire), Ok(wire.clone()));
        stream.extend(wire);
        envelopes.push(envelope);
    }
    // In a stream, each envelope's spans count from its own first byte.
    let read = run(
        &mut Envelope::parser(),
        &[&stream],
        |_, _, value, _, tokens| tokens.push(mark(value)),
    );
    assert_eq!(read, marks(&envelopes));
}

#[test]
fn a_choice_that_runs_to_the_end_comes_out_when_the_input_ends() {
    let mut varied = Varied(33);
    for length in [0usize, 1, 7] {
        let mut wire = Wire::default();
        wire.put(&0x0777u16.to_be_bytes());
        let rest = wire.put(&varied.bytes(length));
        let message = Message::Other(0x0777, rest);
        // Nothing comes from feeding, however the bytes are cut. The value
        // comes once, from the end.
        assert_eq!(found::<Message>(&wire.0), marks(&[message]));
        let mut parser = Message::parser();
        assert_eq!(parser.feed(&wire.0), Ok((wire.0.len(), Fed::Nothing)));
        assert_eq!(parser.end(), Ok(Some(message)));
        assert_eq!(parser.end(), Ok(None));
        assert_eq!(parser.feed(&[1, 2, 3]), Ok((0, Fed::Nothing)));
        assert_eq!(written::<Message>(&message, &wire.0), Ok(wire.0.clone()));
    }
}

#[test]
fn a_tag_that_names_no_choice_is_refused_at_the_tag() {
    assert_eq!(found::<Strict>(&[2, 9]), marks(&[Strict::Byte(9)]));
    assert_eq!(found::<Strict>(&[3, 9]), Err(Flaw::Tag));
    assert_eq!(Strict::parser().feed(&[3]), Err(Flaw::Tag));
}

#[test]
fn a_tag_that_would_read_back_as_another_choice_is_not_written() {
    let rest = Span::EMPTY;
    // A tag that names a choice, and tags with the flag bit set.
    for (message, writes) in [
        (Message::Other(0x0004, rest), true),
        (Message::Other(0x0002, rest), false),
        (Message::Other(0x8004, rest), false),
        (Message::Failed(0x0002, 1), true),
        (Message::Failed(0x8002, 1), false),
    ] {
        let made = Message::emitter(&message, &[]);
        assert_eq!(made.is_ok(), writes, "{message:?}");
        if let Err(error) = made {
            assert_eq!(error, Refused::Shape(Flaw::Tag));
        }
    }
}
