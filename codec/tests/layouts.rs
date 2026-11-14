//! Three declared layouts: a fixed header, a record with counted bytes and
//! a nested layout, and an envelope around a tagged choice. For each, the
//! input may be cut anywhere, the room may be of any size, and what the
//! emitter writes the parser reads back.

mod drive;

use drive::{Token, Varied, same_however_cut, same_in_any_room};
use fictionet_codec::layout;
use fictionet_codec::layout::Layout;
use fictionet_codec::parse::Span;
use fictionet_codec::{Invalid, Parse};

layout! {
    /// A header of fixed fields in both byte orders.
    pub struct Header {
        kind: u8,
        flags: u16 be,
        serial: u32 le,
        /// When it was sent.
        stamp: u64 be,
        window: u16 le,
        station: [u8; 6],
    }
}

layout! {
    /// A header, then counted bytes with a length of each width.
    pub struct Record {
        header: Header,
        name: bytes(u8),
        code: u32 be,
        body: bytes(u16 be),
        tail: bytes(u32 le),
    }
}

layout! {
    pub struct Ping {
        token: u64 le,
    }
}

layout! {
    pub struct Note {
        level: u8,
        text: bytes(u16 le),
    }
}

layout! {
    /// One of three messages, named by a two-byte tag.
    pub enum Message: u16 be {
        Ping(Ping) = 1,
        Note(Note) = 0x0203,
        Record(Record) = 7,
    }
}

layout! {
    /// A tagged choice between other fields.
    pub struct Envelope {
        version: u8,
        message: Message,
        trailer: bytes(u8),
    }
}

/// A writer the tests keep by hand, with the standard library: it appends
/// to a wire image and says where payload landed.
struct Wire(Vec<u8>);

impl Wire {
    fn put(&mut self, bytes: &[u8]) {
        self.0.extend_from_slice(bytes);
    }

    fn payload(&mut self, length: &[u8], bytes: &[u8]) -> Span {
        self.put(length);
        let start = self.0.len();
        self.put(bytes);
        Span {
            start,
            end: self.0.len(),
        }
    }
}

fn some_header(varied: &mut Varied) -> Header {
    Header {
        kind: varied.next() as u8,
        flags: varied.next() as u16,
        serial: varied.next() as u32,
        stamp: varied.next(),
        window: varied.next() as u16,
        station: varied.bytes(6).try_into().expect("six bytes"),
    }
}

fn put_header(wire: &mut Wire, header: &Header) {
    wire.put(&[header.kind]);
    wire.put(&header.flags.to_be_bytes());
    wire.put(&header.serial.to_le_bytes());
    wire.put(&header.stamp.to_be_bytes());
    wire.put(&header.window.to_le_bytes());
    wire.put(&header.station);
}

/// Appends a record with payloads of the given lengths and gives the
/// value its parser should find, with spans counted from `wire`'s start.
fn put_record(wire: &mut Wire, varied: &mut Varied, lengths: [usize; 3]) -> Record {
    let header = some_header(varied);
    put_header(wire, &header);
    let name = wire.payload(&[lengths[0] as u8], &varied.bytes(lengths[0]));
    let code = varied.next() as u32;
    wire.put(&code.to_be_bytes());
    let body = wire.payload(
        &(lengths[1] as u16).to_be_bytes(),
        &varied.bytes(lengths[1]),
    );
    let tail = wire.payload(
        &(lengths[2] as u32).to_le_bytes(),
        &varied.bytes(lengths[2]),
    );
    Record {
        header,
        name,
        code,
        body,
        tail,
    }
}

fn found<L: Layout>(wire: &[u8]) -> Result<Vec<Token>, Invalid>
where
    L::Value: core::fmt::Debug + fictionet_codec::parse::Found,
{
    same_however_cut(L::parser, wire, |_, _, value, tokens| {
        tokens.push(Token::Mark(format!("{value:?}")))
    })
}

fn marks<T: core::fmt::Debug>(values: &[T]) -> Result<Vec<Token>, Invalid> {
    Ok(values
        .iter()
        .map(|value| Token::Mark(format!("{value:?}")))
        .collect())
}

fn one<L: Layout>(wire: &[u8]) -> L::Value {
    let (used, value) = L::parser().feed(wire).expect("a valid message");
    assert_eq!(used, wire.len());
    value.expect("a whole message")
}

#[test]
fn a_fixed_header_is_the_same_however_cut_and_in_any_room() {
    let mut varied = Varied(21);
    let headers = [some_header(&mut varied), some_header(&mut varied)];
    let mut wire = Wire(Vec::new());
    for header in &headers {
        put_header(&mut wire, header);
    }
    assert_eq!(wire.0.len(), 2 * 23);
    assert_eq!(found::<Header>(&wire.0), marks(&headers));

    let written = same_in_any_room(|| Header::emitter(&headers[0], &[]).expect("no spans"));
    assert_eq!(written, &wire.0[..23]);
    assert_eq!(one::<Header>(&written), headers[0]);
}

#[test]
fn a_record_gives_spans_of_its_message_however_cut() {
    let mut varied = Varied(22);
    for lengths in [[0, 0, 0], [1, 2, 3], [255, 300, 70], [3, 0, 9]] {
        let mut wire = Wire(Vec::new());
        let first = put_record(&mut wire, &mut varied, lengths);
        let mut second_wire = Wire(Vec::new());
        let second = put_record(&mut second_wire, &mut varied, [2, 1, 0]);
        let mut both = wire.0.clone();
        both.extend_from_slice(&second_wire.0);
        // Each record's spans count from its own first byte.
        assert_eq!(found::<Record>(&both), marks(&[first, second]));
        assert_eq!(
            [first.name.len(), first.body.len(), first.tail.len()],
            lengths
        );

        let written = same_in_any_room(|| Record::emitter(&first, &wire.0).expect("spans inside"));
        assert_eq!(written, wire.0);
    }
}

#[test]
fn a_record_built_over_other_bytes_reads_back_the_same() {
    let mut varied = Varied(23);
    let backing = varied.bytes(64);
    let value = Record {
        header: some_header(&mut varied),
        // The payloads lie in the backing in another order than on the wire.
        name: Span { start: 40, end: 47 },
        code: 0xdead_beef,
        body: Span { start: 0, end: 33 },
        tail: Span { start: 60, end: 64 },
    };
    let written = same_in_any_room(|| Record::emitter(&value, &backing).expect("spans inside"));
    let back = one::<Record>(&written);
    assert_eq!((back.header, back.code), (value.header, value.code));
    assert_eq!(back.name.of(&written), value.name.of(&backing));
    assert_eq!(back.body.of(&written), value.body.of(&backing));
    assert_eq!(back.tail.of(&written), value.tail.of(&backing));
    // And the value read back writes the same bytes again.
    let again = same_in_any_room(|| Record::emitter(&back, &written).expect("spans inside"));
    assert_eq!(again, written);
}

#[test]
fn a_record_that_cannot_be_written_is_refused_before_any_byte() {
    let backing = vec![0u8; 300];
    let mut varied = Varied(24);
    let value = Record {
        header: some_header(&mut varied),
        name: Span { start: 0, end: 5 },
        code: 1,
        body: Span { start: 5, end: 9 },
        tail: Span::EMPTY,
    };
    assert!(Record::emitter(&value, &backing).is_ok());
    let outside = Record {
        body: Span {
            start: 299,
            end: 301,
        },
        ..value
    };
    assert!(Record::emitter(&outside, &backing).is_err());
    let too_long = Record {
        name: Span { start: 0, end: 256 },
        ..value
    };
    assert!(Record::emitter(&too_long, &backing).is_err());
    let backwards = Record {
        tail: Span { start: 9, end: 3 },
        ..value
    };
    assert!(Record::emitter(&backwards, &backing).is_err());
}

/// Appends an envelope around `message` and gives the value its parser
/// should find. `put` appends the message's body and gives the body as
/// found.
fn put_envelope(
    wire: &mut Wire,
    varied: &mut Varied,
    tag: u16,
    put: impl FnOnce(&mut Wire, &mut Varied) -> Message,
) -> Envelope {
    let version = varied.next() as u8;
    wire.put(&[version]);
    wire.put(&tag.to_be_bytes());
    let message = put(wire, varied);
    let trailer_len = (varied.next() % 5) as usize;
    let trailer = wire.payload(&[trailer_len as u8], &varied.bytes(trailer_len));
    Envelope {
        version,
        message,
        trailer,
    }
}

fn some_envelope(wire: &mut Wire, varied: &mut Varied, which: u8) -> Envelope {
    match which {
        0 => put_envelope(wire, varied, 1, |wire, varied| {
            let token = varied.next();
            wire.put(&token.to_le_bytes());
            Message::Ping(Ping { token })
        }),
        1 => put_envelope(wire, varied, 0x0203, |wire, varied| {
            let level = varied.next() as u8;
            wire.put(&[level]);
            let len = (varied.next() % 40) as usize;
            let text = wire.payload(&(len as u16).to_le_bytes(), &varied.bytes(len));
            Message::Note(Note { level, text })
        }),
        _ => put_envelope(wire, varied, 7, |wire, varied| {
            Message::Record(put_record(wire, varied, [4, 5, 6]))
        }),
    }
}

#[test]
fn a_tagged_choice_is_the_same_however_cut_and_in_any_room() {
    let mut varied = Varied(25);
    for which in 0..3 {
        let mut wire = Wire(Vec::new());
        let first = some_envelope(&mut wire, &mut varied, which);
        let mut next_wire = Wire(Vec::new());
        let next = some_envelope(&mut next_wire, &mut varied, (which + 1) % 3);
        let mut both = wire.0.clone();
        both.extend_from_slice(&next_wire.0);
        // Spans inside the choice count from the envelope's first byte.
        assert_eq!(found::<Envelope>(&both), marks(&[first, next]));

        let written = same_in_any_room(|| Envelope::emitter(&first, &wire.0).expect("inside"));
        assert_eq!(written, wire.0);
        assert_eq!(one::<Envelope>(&written), first);
    }
}

#[test]
fn a_tag_that_names_no_choice_is_refused_however_cut() {
    let mut wire = vec![9u8];
    wire.extend_from_slice(&5u16.to_be_bytes());
    wire.extend_from_slice(&[0; 12]);
    assert!(found::<Envelope>(&wire).is_err());
    assert!(found::<Message>(&[0, 0, 1]).is_err());
}

#[test]
fn the_end_of_input_inside_a_message_is_an_error() {
    let mut varied = Varied(26);
    let mut wire = Wire(Vec::new());
    some_envelope(&mut wire, &mut varied, 2);
    for cut in 0..=wire.0.len() {
        let mut parser = Envelope::parser();
        let (used, value) = parser.feed(&wire.0[..cut]).expect("a valid start");
        assert_eq!(used, cut);
        assert_eq!(value.is_some(), cut == wire.0.len());
        assert_eq!(
            parser.end().is_ok(),
            cut == 0 || cut == wire.0.len(),
            "cut at {cut}"
        );
    }
}
