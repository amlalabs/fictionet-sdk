//! Messages: string literals, indexed fields, literal fields with incremental,
//! without, or never indexing, and dynamic table size updates; RFC 7541.
//!
//! Literal octets are opaque. Their codec text handles point into bounded
//! parser scratch, including decoded Huffman strings. A block gives each wire
//! representation before resolving table references, so captures can be read
//! without a connection's table. Table storage, settings acknowledgments and
//! choosing which fields to index belong to the engine.

use fictionet_codec::emit::{PutBytes, room};
use fictionet_codec::parse::{Arm, Seq, rest};
use fictionet_codec::view::{Name as FieldName, Place, Show, Value, View};
use fictionet_codec::{Emit, Fed, Parse, Scratch, Text};

use crate::huffman::{self, Decode, Encode};
use crate::prefix_int::{self, Integer, PutInteger};

/// Bytes charged for an entry in addition to its name and value.
pub const ENTRY_OVERHEAD: usize = 32;

/// RFC 7541 Appendix A, in one-based index order.
pub const STATIC_TABLE: [(&str, &str); 61] = [
    (":authority", ""),
    (":method", "GET"),
    (":method", "POST"),
    (":path", "/"),
    (":path", "/index.html"),
    (":scheme", "http"),
    (":scheme", "https"),
    (":status", "200"),
    (":status", "204"),
    (":status", "206"),
    (":status", "304"),
    (":status", "400"),
    (":status", "404"),
    (":status", "500"),
    ("accept-charset", ""),
    ("accept-encoding", "gzip, deflate"),
    ("accept-language", ""),
    ("accept-ranges", ""),
    ("accept", ""),
    ("access-control-allow-origin", ""),
    ("age", ""),
    ("allow", ""),
    ("authorization", ""),
    ("cache-control", ""),
    ("content-disposition", ""),
    ("content-encoding", ""),
    ("content-language", ""),
    ("content-length", ""),
    ("content-location", ""),
    ("content-range", ""),
    ("content-type", ""),
    ("cookie", ""),
    ("date", ""),
    ("etag", ""),
    ("expect", ""),
    ("expires", ""),
    ("from", ""),
    ("host", ""),
    ("if-match", ""),
    ("if-modified-since", ""),
    ("if-none-match", ""),
    ("if-range", ""),
    ("if-unmodified-since", ""),
    ("last-modified", ""),
    ("link", ""),
    ("location", ""),
    ("max-forwards", ""),
    ("proxy-authenticate", ""),
    ("proxy-authorization", ""),
    ("range", ""),
    ("referer", ""),
    ("refresh", ""),
    ("retry-after", ""),
    ("server", ""),
    ("set-cookie", ""),
    ("strict-transport-security", ""),
    ("transfer-encoding", ""),
    ("user-agent", ""),
    ("vary", ""),
    ("via", ""),
    ("www-authenticate", ""),
];

/// A malformed representation or an unavailable text handle.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Error {
    /// Input ended inside an integer, name, or value.
    Cut,
    /// A number exceeded the supported integer range.
    Integer,
    /// A decoded string exceeds the parser's scratch.
    TooLong,
    /// A string has an invalid Huffman code, EOS, or padding.
    Huffman,
    /// An indexed field uses the forbidden index zero.
    Index,
    /// A size update follows a field in the same block.
    SizeUpdateOrder,
    /// A text handle does not fit the supplied storage.
    Text,
}

impl From<prefix_int::Error> for Error {
    fn from(error: prefix_int::Error) -> Self {
        match error {
            prefix_int::Error::Cut => Self::Cut,
            _ => Self::Integer,
        }
    }
}

impl From<huffman::Error> for Error {
    fn from(_: huffman::Error) -> Self {
        Self::Huffman
    }
}

impl core::fmt::Display for Error {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.write_str(match self {
            Self::Cut => "incomplete HPACK representation",
            Self::Integer => "HPACK integer exceeds its range",
            Self::TooLong => "HPACK strings exceed scratch space",
            Self::Huffman => "invalid HPACK Huffman string",
            Self::Index => "HPACK indexed field uses zero",
            Self::SizeUpdateOrder => "HPACK size update follows a field",
            Self::Text => "HPACK text handle does not fit its storage",
        })
    }
}

impl core::error::Error for Error {}

/// A decoded string with the Huffman flag preserved for inspection.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Literal {
    /// Decoded octets, read with the parser's held bytes and current input.
    pub value: Text,
    /// Whether the wire string used the Huffman code.
    pub huffman: bool,
}

/// The length prefix followed by raw octets or their Huffman code.
pub type PutText<'a> = Seq<PutInteger, Arm<PutBytes<'a>, Encode<'a>>>;

impl Literal {
    /// Writes this string, deriving the encoded length from its octets.
    pub fn emitter<'a>(&self, held: &'a [u8], input: &'a [u8]) -> Result<PutText<'a>, Error> {
        let bytes = self.value.of(held, input).ok_or(Error::Text)?;
        let (length, body) = if self.huffman {
            (huffman::encoded_len(bytes), Arm::B(Encode::new(bytes)))
        } else {
            (bytes.len(), Arm::A(PutBytes::new(bytes)))
        };
        let length = u64::try_from(length).map_err(|_| Error::TooLong)?;
        Ok(Seq::new(
            PutInteger::new(7, if self.huffman { 0x80 } else { 0 }, length)?,
            body,
        ))
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum TextState {
    Start,
    Length,
    Body,
    Given,
}

/// Reads one RFC 7541 section 5.2 string. Decoded octets fit in `CAP`.
#[derive(Clone, Copy, Debug)]
pub struct LiteralParser<const CAP: usize> {
    scratch: Scratch<CAP>,
    length: Integer,
    decode: Decode,
    state: TextState,
    coded: bool,
    left: u64,
    start: usize,
}

impl<const CAP: usize> LiteralParser<CAP> {
    /// Starts at the Huffman flag and length prefix.
    pub const fn new() -> Self {
        Self {
            scratch: Scratch::new(),
            length: Integer::new(7),
            decode: Decode::new(),
            state: TextState::Start,
            coded: false,
            left: 0,
            start: 0,
        }
    }

    /// Storage for the last output's decoded text.
    pub fn held(&self) -> &[u8] {
        self.scratch.bytes()
    }

    // The name must remain readable while the value is assembled beside it.
    fn next(&mut self) {
        self.length.reset();
        self.decode.reset();
        self.state = TextState::Start;
        self.start = self.scratch.len();
    }
}

impl<const CAP: usize> Default for LiteralParser<CAP> {
    fn default() -> Self {
        Self::new()
    }
}

impl<const CAP: usize> Parse for LiteralParser<CAP> {
    type Out<'a> = Literal;
    type Error = Error;

    fn feed(&mut self, input: &[u8]) -> Result<(usize, Fed<Literal>), Error> {
        let mut used = 0usize;
        loop {
            let more = rest(input, used);
            match self.state {
                TextState::Given => return Ok((used, Fed::Nothing)),
                TextState::Start => {
                    let Some(first) = more.first() else {
                        return Ok((used, Fed::Nothing));
                    };
                    self.coded = first & 0x80 != 0;
                    self.state = TextState::Length;
                }
                TextState::Length => {
                    let (count, fed) = self.length.feed(more)?;
                    used = used.saturating_add(count);
                    let Fed::Last(length) = fed else {
                        return Ok((used, Fed::Nothing));
                    };
                    if !self.coded && length > CAP.saturating_sub(self.start) as u64 {
                        return Err(Error::TooLong);
                    }
                    self.left = length;
                    self.state = TextState::Body;
                }
                TextState::Body if self.left == 0 => {
                    if self.coded {
                        self.decode.end()?;
                    }
                    self.state = TextState::Given;
                    return Ok((
                        used,
                        Fed::Last(Literal {
                            value: self.scratch.since(self.start),
                            huffman: self.coded,
                        }),
                    ));
                }
                TextState::Body => {
                    let limit = match usize::try_from(self.left) {
                        Ok(limit) => limit,
                        Err(_) => usize::MAX,
                    };
                    let take = more.len().min(limit);
                    let bytes = more.get(..take).ok_or(Error::TooLong)?;
                    if bytes.is_empty() {
                        return Ok((used, Fed::Nothing));
                    }
                    let count = if self.coded {
                        let (count, fed) = self.decode.feed(bytes)?;
                        if let Some(decoded) = fed.found() {
                            self.scratch
                                .extend(decoded.as_slice())
                                .map_err(|_| Error::TooLong)?;
                        }
                        count
                    } else {
                        self.scratch.extend(bytes).map_err(|_| Error::TooLong)?;
                        take
                    };
                    self.left = self.left.saturating_sub(count as u64);
                    used = used.saturating_add(count);
                }
            }
        }
    }

    fn end(&mut self) -> Result<Option<Literal>, Error> {
        match self.state {
            TextState::Start | TextState::Given => Ok(None),
            _ => Err(Error::Cut),
        }
    }

    fn reset(&mut self) {
        self.scratch.clear();
        self.next();
    }
}

/// The indexing instruction on a literal field.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Indexing {
    /// Insert this field in the dynamic table.
    Incremental,
    /// Leave the table alone.
    Without,
    /// Leave the table alone and retain this instruction when forwarding.
    Never,
}

impl Indexing {
    const fn prefix(self) -> (u8, u8) {
        match self {
            Self::Incremental => (6, 0x40),
            Self::Without => (4, 0),
            Self::Never => (4, 0x10),
        }
    }
}

/// A literal name or an unresolved one-based table reference.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Name {
    /// A name carried as a string.
    Literal(Literal),
    /// A name in the static or dynamic table. Zero is forbidden here.
    Index(u64),
}

/// One wire representation, with its string handles read through
/// [`Representations::held`]. Table bounds depend on the engine's state.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Representation {
    /// A field referenced by a nonzero static or dynamic table index.
    Indexed(u64),
    /// A field carrying a literal value.
    Literal {
        name: Name,
        value: Literal,
        indexing: Indexing,
    },
    /// A dynamic table size update, permitted only before any field.
    SizeUpdate(u64),
    /// The end of the block, given by `end`, including for an empty block.
    End,
}

/// Writes one representation, borrowing its decoded text.
#[derive(Clone, Debug)]
pub enum Put<'a> {
    /// A field index or table size update.
    Number(PutInteger),
    /// A literal field's prefix, optional name, and value.
    Literal {
        prefix: PutInteger,
        name: Option<PutText<'a>>,
        value: PutText<'a>,
    },
    /// The block boundary has no wire bytes.
    End,
}

impl Emit for Put<'_> {
    fn emit(&mut self, out: &mut [u8]) -> (usize, bool) {
        match self {
            Self::Number(number) => number.emit(out),
            Self::End => (0, true),
            Self::Literal {
                prefix,
                name,
                value,
            } => {
                let (mut written, done) = prefix.emit(out);
                if !done {
                    return (written, false);
                }
                if let Some(name) = name {
                    let (count, done) = name.emit(room(out, written));
                    written = written.saturating_add(count);
                    if !done {
                        return (written, false);
                    }
                }
                let (count, done) = value.emit(room(out, written));
                (written.saturating_add(count), done)
            }
        }
    }
}

impl Representation {
    /// Writes a representation. A block writer places size updates before
    /// fields; table settings and reference bounds belong to the engine.
    pub fn emitter<'a>(&self, held: &'a [u8], input: &'a [u8]) -> Result<Put<'a>, Error> {
        Ok(match *self {
            Self::Indexed(0) => return Err(Error::Index),
            Self::Indexed(index) => Put::Number(PutInteger::new(7, 0x80, index)?),
            Self::SizeUpdate(size) => Put::Number(PutInteger::new(5, 0x20, size)?),
            Self::End => Put::End,
            Self::Literal {
                name,
                value,
                indexing,
            } => {
                let (bits, flags) = indexing.prefix();
                let (index, name) = match name {
                    Name::Index(0) => return Err(Error::Index),
                    Name::Index(index) => (index, None),
                    Name::Literal(name) => (0, Some(name.emitter(held, input)?)),
                };
                Put::Literal {
                    prefix: PutInteger::new(bits, flags, index)?,
                    name,
                    value: value.emitter(held, input)?,
                }
            }
        })
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum State {
    Start,
    Index,
    Name,
    Value,
    Ready,
    Given,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Kind {
    Indexed,
    Update,
    Literal(Indexing),
}

/// Reads one block without owning connection state. `CAP` bounds the
/// decoded name and value of one representation together. Outputs retain
/// representation choices, indexes, and Huffman flags for a packet view.
#[derive(Clone, Copy, Debug)]
pub struct Representations<const CAP: usize> {
    strings: LiteralParser<CAP>,
    number: Integer,
    state: State,
    kind: Kind,
    fields_started: bool,
    name: Name,
}

impl<const CAP: usize> Representations<CAP> {
    /// Starts a block, before any field or size update.
    pub const fn new() -> Self {
        Self {
            strings: LiteralParser::new(),
            number: Integer::new(7),
            state: State::Start,
            kind: Kind::Indexed,
            fields_started: false,
            name: Name::Index(0),
        }
    }

    /// Storage for both strings in the last representation. It stays
    /// readable until the next representation starts or the parser resets.
    pub fn held(&self) -> &[u8] {
        self.strings.held()
    }
}

impl<const CAP: usize> Default for Representations<CAP> {
    fn default() -> Self {
        Self::new()
    }
}

impl<const CAP: usize> Parse for Representations<CAP> {
    type Out<'a> = Representation;
    type Error = Error;

    fn feed(&mut self, input: &[u8]) -> Result<(usize, Fed<Representation>), Error> {
        let mut used = 0usize;
        loop {
            let more = rest(input, used);
            match self.state {
                State::Given => return Ok((used, Fed::Nothing)),
                State::Start | State::Ready => {
                    let Some(&first) = more.first() else {
                        return Ok((used, Fed::Nothing));
                    };
                    self.strings.reset();
                    let (kind, prefix) = if first & 0x80 != 0 {
                        (Kind::Indexed, 7)
                    } else if first & 0x40 != 0 {
                        (Kind::Literal(Indexing::Incremental), 6)
                    } else if first & 0x20 != 0 {
                        if self.fields_started {
                            return Err(Error::SizeUpdateOrder);
                        }
                        (Kind::Update, 5)
                    } else {
                        let indexing = if first & 0x10 != 0 {
                            Indexing::Never
                        } else {
                            Indexing::Without
                        };
                        (Kind::Literal(indexing), 4)
                    };
                    self.kind = kind;
                    self.fields_started |= kind != Kind::Update;
                    self.number = Integer::new(prefix);
                    self.state = State::Index;
                }
                State::Index => {
                    let (count, fed) = self.number.feed(more)?;
                    used = used.saturating_add(count);
                    let Fed::Last(index) = fed else {
                        return Ok((used, Fed::Nothing));
                    };
                    match self.kind {
                        Kind::Indexed => {
                            if index == 0 {
                                return Err(Error::Index);
                            }
                            self.state = State::Ready;
                            return Ok((used, Fed::More(Representation::Indexed(index))));
                        }
                        Kind::Update => {
                            self.state = State::Ready;
                            return Ok((used, Fed::More(Representation::SizeUpdate(index))));
                        }
                        Kind::Literal(_) if index == 0 => self.state = State::Name,
                        Kind::Literal(_) => {
                            self.name = Name::Index(index);
                            self.state = State::Value;
                        }
                    }
                }
                State::Name | State::Value => {
                    let (count, fed) = self.strings.feed(more)?;
                    used = used.saturating_add(count);
                    let Fed::Last(literal) = fed else {
                        return Ok((used, Fed::Nothing));
                    };
                    if self.state == State::Name {
                        self.name = Name::Literal(literal);
                        self.strings.next();
                        self.state = State::Value;
                    } else {
                        let Kind::Literal(indexing) = self.kind else {
                            return Err(Error::Index);
                        };
                        self.state = State::Ready;
                        return Ok((
                            used,
                            Fed::More(Representation::Literal {
                                name: self.name,
                                value: literal,
                                indexing,
                            }),
                        ));
                    }
                }
            }
        }
    }

    fn end(&mut self) -> Result<Option<Representation>, Error> {
        match self.state {
            State::Given => Ok(None),
            State::Start | State::Ready => {
                self.state = State::Given;
                Ok(Some(Representation::End))
            }
            _ => Err(Error::Cut),
        }
    }

    fn reset(&mut self) {
        self.strings.reset();
        self.state = State::Start;
        self.fields_started = false;
    }
}

fn show_literal<V: View>(
    name: &'static str,
    literal: Literal,
    held: &[u8],
    place: Place<'_>,
    view: &mut V,
) {
    view.open(FieldName::Is(name), place.at);
    view.field(
        FieldName::Is("huffman"),
        place.at,
        Value::Flag(literal.huffman),
    );
    let (span, value) = place.text(literal.value, held);
    view.field(FieldName::Is("text"), span, value);
    view.close();
}

impl<const CAP: usize> Show for LiteralParser<CAP> {
    fn show<V: View>(&self, found: &Literal, place: Place<'_>, view: &mut V) {
        show_literal("string", *found, self.held(), place, view);
    }
}

fn show_index<V: View>(index: u64, both: bool, place: Place<'_>, view: &mut V) {
    view.field(
        FieldName::Is("index"),
        place.at,
        Value::Number(index.into()),
    );
    if let Some((name, value)) = index
        .checked_sub(1)
        .and_then(|index| usize::try_from(index).ok())
        .and_then(|index| STATIC_TABLE.get(index))
    {
        view.field(
            FieldName::Is("name"),
            place.at,
            Value::Text(name.as_bytes()),
        );
        if both {
            view.field(
                FieldName::Is("value"),
                place.at,
                Value::Text(value.as_bytes()),
            );
        }
    }
}

impl<const CAP: usize> Show for Representations<CAP> {
    fn show<V: View>(&self, found: &Representation, place: Place<'_>, view: &mut V) {
        match *found {
            Representation::End => {}
            Representation::SizeUpdate(size) => {
                view.field(
                    FieldName::Is("table size update"),
                    place.at,
                    Value::Number(size.into()),
                );
            }
            Representation::Indexed(index) => {
                view.open(FieldName::Is("indexed field"), place.at);
                show_index(index, true, place, view);
                view.close();
            }
            Representation::Literal {
                name,
                value,
                indexing,
            } => {
                view.open(FieldName::Is("literal field"), place.at);
                let indexing = match indexing {
                    Indexing::Incremental => "incremental",
                    Indexing::Without => "without",
                    Indexing::Never => "never",
                };
                view.field(FieldName::Is("indexing"), place.at, Value::Word(indexing));
                match name {
                    Name::Index(index) => show_index(index, false, place, view),
                    Name::Literal(name) => show_literal("name", name, self.held(), place, view),
                }
                show_literal("value", value, self.held(), place, view);
                view.close();
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::drive::{Token, emit_in, same_however_cut};
    use fictionet_codec::parse::Span;
    use std::string::ToString;
    use std::vec::Vec;

    fn literal(start: usize, end: usize, huffman: bool) -> Literal {
        Literal {
            value: Text::input(Span { start, end }),
            huffman,
        }
    }

    fn written(message: Representation, storage: &[u8]) -> Vec<u8> {
        let make = || message.emitter(&[], storage).expect("valid representation");
        let bytes = emit_in(make(), 4096);
        for room in [1, 2, 7] {
            assert_eq!(emit_in(make(), room), bytes);
        }
        bytes
    }

    fn note(message: Representation, held: &[u8], input: &[u8]) -> Token {
        let text = |literal: Literal| {
            (
                literal.huffman,
                literal
                    .value
                    .of(held, input)
                    .expect("text storage")
                    .to_vec(),
            )
        };
        Token::Mark(match message {
            Representation::Indexed(index) => format!("index {index}"),
            Representation::SizeUpdate(size) => format!("size {size}"),
            Representation::End => "end".into(),
            Representation::Literal {
                name,
                value,
                indexing,
            } => {
                let name = match name {
                    Name::Index(index) => format!("index {index}"),
                    Name::Literal(name) => format!("literal {:?}", text(name)),
                };
                format!("{indexing:?} {name} {:?}", text(value))
            }
        })
    }

    fn read(bytes: &[u8]) -> Result<Vec<Token>, Error> {
        same_however_cut(
            Representations::<1024>::new,
            bytes,
            |parser, input, message, _, tokens| tokens.push(note(message, parser.held(), input)),
        )
    }

    #[test]
    fn hpack_every_representation_round_trips_across_input_and_output_boundaries() {
        let storage = b"custom-keycustom-value\0\xff";
        for indexed in [1, 61, 62, 127, 128, u64::MAX] {
            let message = Representation::Indexed(indexed);
            assert_eq!(
                read(&written(message, storage)),
                Ok(vec![
                    note(message, &[], storage),
                    note(Representation::End, &[], &[])
                ])
            );
        }
        for size in [0, 1, 31, 4096, u64::MAX] {
            let message = Representation::SizeUpdate(size);
            assert_eq!(
                read(&written(message, storage)),
                Ok(vec![
                    note(message, &[], storage),
                    note(Representation::End, &[], &[])
                ])
            );
        }
        for indexing in [Indexing::Incremental, Indexing::Without, Indexing::Never] {
            for coded_name in [false, true] {
                for coded_value in [false, true] {
                    for name in [
                        Name::Literal(literal(0, 10, coded_name)),
                        Name::Literal(literal(0, 0, coded_name)),
                        Name::Index(1),
                        Name::Index(62),
                        Name::Index(u64::MAX),
                    ] {
                        for value in [
                            literal(10, storage.len(), coded_value),
                            literal(0, 0, coded_value),
                        ] {
                            let message = Representation::Literal {
                                name,
                                value,
                                indexing,
                            };
                            let bytes = written(message, storage);
                            assert_eq!(
                                read(&bytes),
                                Ok(vec![
                                    note(message, &[], storage),
                                    note(Representation::End, &[], &[])
                                ])
                            );
                        }
                    }
                }
            }
        }
    }

    #[test]
    fn hpack_string_lengths_count_encoded_octets_and_strings_round_trip() {
        for plain in [
            &b""[..],
            b"abc",
            b"www.example.com",
            &[0, 255, 128, 127],
            &[b'a'; 200],
        ] {
            for coded in [false, true] {
                let message = literal(0, plain.len(), coded);
                let make = || message.emitter(&[], plain).expect("literal");
                let bytes = emit_in(make(), 4096);
                for room in [1, 2, 7] {
                    assert_eq!(emit_in(make(), room), bytes);
                }
                let (used, length) = Integer::new(7).feed(&bytes).expect("length");
                assert_eq!(length, Fed::Last((bytes.len() - used) as u64));
                assert_eq!(bytes[0] & 0x80 != 0, coded);
                let output = same_however_cut(
                    LiteralParser::<1024>::new,
                    &bytes,
                    |parser, input, found, last, tokens| {
                        assert!(last);
                        tokens.push(Token::Mark(found.huffman.to_string()));
                        tokens.push(Token::Data(
                            found
                                .value
                                .of(parser.held(), input)
                                .expect("decoded text")
                                .to_vec(),
                        ));
                    },
                )
                .expect("literal parses");
                let mut expected = vec![Token::Mark(coded.to_string())];
                if !plain.is_empty() {
                    expected.push(Token::Data(plain.to_vec()));
                }
                assert_eq!(output, expected);
            }
        }
    }

    #[test]
    fn hpack_index_zero_is_invalid_for_a_reference_but_starts_a_literal_name() {
        assert_eq!(read(&[0x80]), Err(Error::Index));
        assert_eq!(
            Representation::Indexed(0).emitter(&[], &[]).err(),
            Some(Error::Index)
        );
        for indexing in [Indexing::Incremental, Indexing::Without, Indexing::Never] {
            let bad = Representation::Literal {
                name: Name::Index(0),
                value: literal(0, 0, false),
                indexing,
            };
            assert_eq!(bad.emitter(&[], &[]).err(), Some(Error::Index));
            let good = Representation::Literal {
                name: Name::Literal(literal(0, 0, false)),
                value: literal(0, 0, false),
                indexing,
            };
            assert!(read(&written(good, &[])).is_ok());
        }
    }

    #[test]
    fn hpack_size_updates_precede_fields_and_decoder_does_not_limit_their_count() {
        let mut updates = Vec::new();
        for size in [4096, 128, 0, 256] {
            updates.extend(written(Representation::SizeUpdate(size), &[]));
        }
        assert!(read(&updates).is_ok());
        for field in [
            Representation::Indexed(2),
            Representation::Literal {
                name: Name::Index(1),
                value: literal(0, 0, false),
                indexing: Indexing::Never,
            },
        ] {
            let mut before = updates.clone();
            before.extend(written(field, &[]));
            assert!(read(&before).is_ok());
            let mut after = written(field, &[]);
            after.extend_from_slice(&updates);
            assert_eq!(read(&after), Err(Error::SizeUpdateOrder));
        }
    }

    #[test]
    fn hpack_strings_are_bounded_by_decoded_size_even_when_coded() {
        for coded in [false, true] {
            let bytes = emit_in(
                literal(0, 4, coded).emitter(&[], b"aaaa").expect("literal"),
                7,
            );
            assert!(LiteralParser::<4>::new().feed(&bytes).is_ok());
            assert_eq!(LiteralParser::<3>::new().feed(&bytes), Err(Error::TooLong));
            let field = Representation::Literal {
                name: Name::Literal(literal(0, 4, coded)),
                value: literal(0, 4, coded),
                indexing: Indexing::Without,
            };
            let bytes = written(field, b"aaaa");
            assert!(Representations::<8>::new().feed(&bytes).is_ok());
            assert_eq!(
                Representations::<7>::new().feed(&bytes),
                Err(Error::TooLong)
            );
        }
        assert!(LiteralParser::<0>::new().feed(&[0]).is_ok());
    }

    #[test]
    fn hpack_invalid_huffman_eos_and_padding_are_errors() {
        // EOS as data, more than seven padding bits, and a zero padding bit.
        for code in [&[0xff, 0xff, 0xff, 0xff][..], &[0xff], &[0]] {
            let mut bytes = vec![0x80 | code.len() as u8];
            bytes.extend_from_slice(code);
            assert_eq!(LiteralParser::<32>::new().feed(&bytes), Err(Error::Huffman));
        }
    }

    #[test]
    fn hpack_truncation_and_integer_overflow_are_errors() {
        for message in [
            Representation::Indexed(1000),
            Representation::SizeUpdate(1000),
            Representation::Literal {
                name: Name::Literal(literal(0, 4, false)),
                value: literal(4, 8, true),
                indexing: Indexing::Incremental,
            },
        ] {
            let bytes = written(message, b"namevalue");
            for cut in 1..bytes.len() {
                assert_eq!(read(&bytes[..cut]), Err(Error::Cut));
            }
        }
        assert_eq!(read(&[0xff; 12]), Err(Error::Integer));
        assert_eq!(
            LiteralParser::<32>::new().feed(&[0x7f; 12]),
            Err(Error::TooLong)
        );
        assert_eq!(read(&[]), Ok(vec![note(Representation::End, &[], &[])]));
    }

    #[test]
    fn hpack_unavailable_text_storage_is_an_error() {
        let invalid = literal(0, 10, true);
        assert_eq!(invalid.emitter(&[], &[]).err(), Some(Error::Text));
    }

    #[test]
    fn hpack_views_preserve_decoded_text_and_representation_choices() {
        use crate::drive::{Kept, Tree};
        use fictionet_codec::view::read;

        let storage = b"custom-keycustom-value";
        for coded in [false, true] {
            for indexing in [Indexing::Incremental, Indexing::Without, Indexing::Never] {
                let message = Representation::Literal {
                    name: Name::Literal(literal(0, 10, coded)),
                    value: literal(10, storage.len(), coded),
                    indexing,
                };
                let wire = written(message, storage);
                let mut tree = Tree::default();
                let end = read(&mut Representations::<64>::new(), &wire, 0, &mut tree)
                    .expect("view a field");
                assert_eq!(end, wire.len());
                tree.closed();
                for (name, bytes) in [("name", &storage[..10]), ("value", &storage[10..])] {
                    let path = [FieldName::Is("literal field"), FieldName::Is(name)];
                    let mut text = path.to_vec();
                    text.push(FieldName::Is("text"));
                    assert_eq!(tree.one(&text).value, Kept::Text(bytes.to_vec()));
                    let mut flag = path.to_vec();
                    flag.push(FieldName::Is("huffman"));
                    assert_eq!(tree.one(&flag).value, Kept::Flag(coded));
                }
                let wire = emit_in(
                    literal(0, storage.len(), coded)
                        .emitter(&[], storage)
                        .expect("string"),
                    7,
                );
                let mut tree = Tree::default();
                read(&mut LiteralParser::<64>::new(), &wire, 0, &mut tree).expect("view a string");
                tree.closed();
                assert_eq!(
                    tree.one(&[FieldName::Is("string"), FieldName::Is("text")])
                        .value,
                    Kept::Text(storage.to_vec())
                );
            }
        }
        for (offset, (name, value)) in STATIC_TABLE.iter().enumerate() {
            let wire = written(Representation::Indexed(offset as u64 + 1), &[]);
            let mut tree = Tree::default();
            read(&mut Representations::<0>::new(), &wire, 0, &mut tree)
                .expect("view a static reference");
            tree.closed();
            for (field, text) in [("name", name), ("value", value)] {
                assert_eq!(
                    tree.one(&[FieldName::Is("indexed field"), FieldName::Is(field)])
                        .value,
                    Kept::Text(text.as_bytes().to_vec())
                );
            }
        }
    }

    #[test]
    fn hpack_agrees_with_httlib_hpack_on_built_messages() {
        let storage = b"custom-keycustom-value";
        for coded in [false, true] {
            let mut bytes = Vec::new();
            let mut expected = Vec::new();
            bytes.extend(written(Representation::SizeUpdate(4096), &[]));
            for (offset, &(name, value)) in STATIC_TABLE.iter().enumerate() {
                bytes.extend(written(Representation::Indexed(offset as u64 + 1), &[]));
                expected.push((name.as_bytes().to_vec(), value.as_bytes().to_vec()));
            }
            for indexing in [Indexing::Incremental, Indexing::Without, Indexing::Never] {
                let message = Representation::Literal {
                    name: Name::Literal(literal(0, 10, coded)),
                    value: literal(10, storage.len(), coded),
                    indexing,
                };
                bytes.extend(written(message, storage));
                expected.push((storage[..10].to_vec(), storage[10..].to_vec()));
                for index in [1, 61, 62] {
                    bytes.extend(written(
                        Representation::Literal {
                            name: Name::Index(index),
                            value: literal(10, storage.len(), coded),
                            indexing: Indexing::Without,
                        },
                        storage,
                    ));
                    let name = if index == 62 {
                        &storage[..10]
                    } else {
                        STATIC_TABLE[index as usize - 1].0.as_bytes()
                    };
                    expected.push((name.to_vec(), storage[10..].to_vec()));
                }
            }
            bytes.extend(written(Representation::Indexed(62), &[]));
            expected.push((storage[..10].to_vec(), storage[10..].to_vec()));
            assert!(read(&bytes).is_ok());
            let mut decoded = Vec::new();
            httlib_hpack::Decoder::default()
                .decode(&mut bytes, &mut decoded)
                .expect("independent decode");
            assert!(bytes.is_empty());
            assert_eq!(
                decoded
                    .into_iter()
                    .map(|(name, value, _)| (name, value))
                    .collect::<Vec<_>>(),
                expected
            );

            // Independently encoded fields are literal strings or static
            // references whose decoded octets our parser can inspect.
            let fields = [
                (b":method".as_slice(), b"GET".as_slice()),
                (b"custom-key", b"custom-value"),
            ];
            let mut encoder = httlib_hpack::Encoder::default();
            let mut wire = Vec::new();
            for (name, value) in fields {
                let flags = httlib_hpack::Encoder::BEST_FORMAT
                    | if coded {
                        httlib_hpack::Encoder::HUFFMAN_NAME | httlib_hpack::Encoder::HUFFMAN_VALUE
                    } else {
                        0
                    };
                encoder
                    .encode((name.to_vec(), value.to_vec(), flags), &mut wire)
                    .expect("independent encoding");
            }
            let mut parser = Representations::<1024>::new();
            let mut rest = wire.as_slice();
            let mut ours = Vec::new();
            loop {
                let (used, fed) = parser.feed(rest).expect("independent encoding parses");
                if let Some(message) = fed.found() {
                    match message {
                        Representation::Indexed(index) => {
                            let (name, value) = STATIC_TABLE[index as usize - 1];
                            ours.push((name.as_bytes().to_vec(), value.as_bytes().to_vec()));
                        }
                        Representation::Literal { name, value, .. } => {
                            let name = match name {
                                Name::Index(index) => STATIC_TABLE[index as usize - 1].0.as_bytes(),
                                Name::Literal(name) => {
                                    name.value.of(parser.held(), rest).expect("name")
                                }
                            };
                            ours.push((
                                name.to_vec(),
                                value.value.of(parser.held(), rest).expect("value").to_vec(),
                            ));
                        }
                        _ => {}
                    }
                }
                rest = &rest[used..];
                if rest.is_empty() {
                    break;
                }
            }
            assert_eq!(
                ours,
                fields.map(|(name, value)| (name.to_vec(), value.to_vec()))
            );
        }
    }
}
