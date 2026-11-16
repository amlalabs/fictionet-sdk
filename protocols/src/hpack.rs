//! HPACK representations without a connection table, RFC 7541.
//! Literal spans identify wire octets. Huffman text is validated without
//! retaining its decoded symbols; their storage belongs to the consumer.

use crate::prefix_int::{Integer, PutInteger};
use crate::{huffman, prefix_int};
use fictionet_codec::emit::PutBytes;
use fictionet_codec::parse::Bytewise;
use fictionet_codec::parse::{Seq, Span};
use fictionet_codec::view::{Name as FieldName, Place, Value, View};
use fictionet_codec::{Emit, Fed, Parse};
use fictionet_core::{SM, Source, Time};

pub const ENTRY_OVERHEAD: usize = 32;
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

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Error {
    Cut,
    Integer,
    TooLong,
    Huffman,
    Index,
    SizeUpdateOrder,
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
            Self::TooLong => "HPACK string position exceeds its range",
            Self::Huffman => "invalid HPACK Huffman string",
            Self::Index => "HPACK indexed field uses zero",
            Self::SizeUpdateOrder => "HPACK size update follows a field",
            Self::Text => "HPACK string is unavailable",
        })
    }
}
impl core::error::Error for Error {}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Literal {
    pub value: Span,
    pub huffman: bool,
}
pub type PutText<'a> = Seq<PutInteger, huffman::Body<'a>>;
impl Literal {
    /// Writes the wire span, including its existing Huffman coding.
    pub fn emitter<'a>(&self, input: &'a [u8]) -> Result<PutText<'a>, Error> {
        let bytes = self.value.of(input).ok_or(Error::Text)?;
        let length = u64::try_from(bytes.len()).map_err(|_| Error::TooLong)?;
        Ok(Seq::new(
            PutInteger::new(7, if self.huffman { 128 } else { 0 }, length)?,
            huffman::Body::Plain(PutBytes::new(bytes)),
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

#[derive(Clone, Copy, Debug)]
pub struct LiteralParser {
    length: Integer,
    decode: huffman::Decode,
    state: TextState,
    coded: bool,
    left: u64,
    position: usize,
    start: usize,
    out: Option<Result<Fed<Literal>, Error>>,
}
impl LiteralParser {
    pub const fn new() -> Self {
        Self {
            length: Integer::new(7),
            decode: huffman::Decode::new(),
            state: TextState::Start,
            coded: false,
            left: 0,
            position: 0,
            start: 0,
            out: None,
        }
    }
    fn advance_byte(&mut self, byte: u8) -> Result<(), Error> {
        self.position = match self.position.checked_add(1) {
            Some(position) => position,
            None => return Err(Error::TooLong),
        };
        if self.state == TextState::Start {
            self.coded = byte & 128 != 0;
            self.state = TextState::Length;
        }
        match self.state {
            TextState::Length => {
                self.length.byte(byte);
                if let Some(length) = self.length.next() {
                    self.left = length?.found();
                    self.start = self.position;
                    let length = usize::try_from(self.left).map_err(|_| Error::TooLong)?;
                    if self.start.checked_add(length).is_none() {
                        return Err(Error::TooLong);
                    }
                    self.state = TextState::Body;
                }
            }
            TextState::Body => {
                if self.coded {
                    self.decode.byte(byte);
                    let mut valid = Ok(());
                    let mut reading = true;
                    while reading && valid.is_ok() {
                        match self.decode.next() {
                            Some(found) => valid = found.map(|_| ()).map_err(|_| Error::Huffman),
                            None => reading = false,
                        }
                    }
                    valid?;
                }
                self.left = match self.left.checked_sub(1) {
                    Some(left) => left,
                    None => return Err(Error::TooLong),
                };
            }
            _ => {}
        }
        if self.state == TextState::Body && self.left == 0 {
            if self.coded {
                self.decode.end().map_err(|_| Error::Huffman)?;
            }
            self.state = TextState::Given;
            self.out = Some(Ok(Fed::Last(Literal {
                value: Span {
                    start: self.start,
                    end: self.position,
                },
                huffman: self.coded,
            })));
        }
        Ok(())
    }
}
impl Default for LiteralParser {
    fn default() -> Self {
        Self::new()
    }
}
impl Bytewise for LiteralParser {
    fn full(&self) -> bool {
        self.state == TextState::Given || self.out.is_some()
    }

    fn byte(&mut self, byte: u8) {
        if self.full() {
            return;
        }

        if let Err(error) = self.advance_byte(byte) {
            self.state = TextState::Given;
            self.out = Some(Err(error));
        }
        if self.out.is_some() {
            return;
        }
    }

    fn run(&mut self, bytes: &[u8]) -> usize {
        if self.full() || self.state != TextState::Body || self.coded {
            return 0;
        }
        let Ok(left) = usize::try_from(self.left) else {
            return 0;
        };
        let count = bytes
            .len()
            .min(left)
            .min(usize::MAX.saturating_sub(self.position));
        let Some((last, before)) = bytes.get(..count).and_then(|part| part.split_last()) else {
            return 0;
        };
        let skipped = before.len();
        self.position = self.position.saturating_add(skipped);
        self.left = self.left.saturating_sub(skipped as u64);
        self.byte(*last);
        count
    }
}
impl SM<u8> for LiteralParser {
    fn step<I: Source<u8>>(&mut self, now: Time, inputs: &mut I) -> Option<Time> {
        fictionet_codec::parse::pull(self, now, inputs)
    }
}
impl Source<Result<Fed<Literal>, Error>> for LiteralParser {
    fn next(&mut self) -> Option<Result<Fed<Literal>, Error>> {
        self.out.take()
    }
}
impl Parse for LiteralParser {
    type Out = Literal;
    type Error = Error;
    fn end(&mut self) -> Result<(), Error> {
        match self.state {
            TextState::Start | TextState::Given => Ok(()),
            _ => Err(Error::Cut),
        }
    }
    fn reset(&mut self) {
        *self = Self::new();
    }
    fn show<V: View>(&self, found: &Literal, place: Place<'_>, view: &mut V) {
        show_literal("string", *found, place, view);
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Indexing {
    Incremental,
    Without,
    Never,
}
impl Indexing {
    const fn prefix(self) -> (u8, u8) {
        match self {
            Self::Incremental => (6, 64),
            Self::Without => (4, 0),
            Self::Never => (4, 16),
        }
    }
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Name {
    Index(u64),
    Literal(Literal),
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Representation {
    Indexed(u64),
    SizeUpdate(u64),
    Literal {
        name: Name,
        value: Literal,
        indexing: Indexing,
    },
    End,
}

pub enum Put<'a> {
    Indexed(PutInteger),
    SizeUpdate(PutInteger),
    Literal {
        index: PutInteger,
        name: Option<PutText<'a>>,
        value: PutText<'a>,
    },
    End,
}
impl Emit for Put<'_> {
    fn emit(&mut self, out: &mut [u8]) -> (usize, bool) {
        match self {
            Self::Indexed(p) | Self::SizeUpdate(p) => p.emit(out),
            Self::End => (0, true),
            Self::Literal { index, name, value } => {
                let (mut written, done) = index.emit(out);
                if !done {
                    return (written, false);
                }
                if let Some(name) = name {
                    let (count, done) = name.emit(fictionet_codec::emit::room(out, written));
                    written = written.saturating_add(count);
                    if !done {
                        return (written, false);
                    }
                }
                let (count, done) = value.emit(fictionet_codec::emit::room(out, written));
                (written.saturating_add(count), done)
            }
        }
    }
}
impl Representation {
    pub fn emitter<'a>(&self, input: &'a [u8]) -> Result<Put<'a>, Error> {
        Ok(match *self {
            Self::End => Put::End,
            Self::Indexed(0) => return Err(Error::Index),
            Self::Indexed(index) => Put::Indexed(PutInteger::new(7, 128, index)?),
            Self::SizeUpdate(size) => Put::SizeUpdate(PutInteger::new(5, 32, size)?),
            Self::Literal {
                name,
                value,
                indexing,
            } => {
                let (prefix, flags) = indexing.prefix();
                let (index, name) = match name {
                    Name::Index(0) => return Err(Error::Index),
                    Name::Index(index) => (index, None),
                    Name::Literal(name) => (0, Some(name.emitter(input)?)),
                };
                Put::Literal {
                    index: PutInteger::new(prefix, flags, index)?,
                    name,
                    value: value.emitter(input)?,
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
    Given,
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Kind {
    Indexed,
    Update,
    Literal(Indexing),
}

#[derive(Clone, Copy, Debug)]
pub struct Representations {
    strings: LiteralParser,
    number: Integer,
    state: State,
    kind: Kind,
    fields_started: bool,
    name: Name,
    position: usize,
    string_start: usize,
    out: Option<Result<Fed<Representation>, Error>>,
}
impl Representations {
    pub const fn new() -> Self {
        Self {
            strings: LiteralParser::new(),
            number: Integer::new(7),
            state: State::Start,
            kind: Kind::Indexed,
            fields_started: false,
            name: Name::Index(0),
            position: 0,
            string_start: 0,
            out: None,
        }
    }
    fn emit(&mut self, value: Representation) {
        self.state = State::Start;
        self.out = Some(Ok(Fed::More(value)));
    }
    fn advance_byte(&mut self, byte: u8) -> Result<(), Error> {
        self.position = match self.position.checked_add(1) {
            Some(position) => position,
            None => return Err(Error::TooLong),
        };
        if self.state == State::Start {
            let (kind, prefix) = if byte & 128 != 0 {
                (Kind::Indexed, 7)
            } else if byte & 64 != 0 {
                (Kind::Literal(Indexing::Incremental), 6)
            } else if byte & 32 != 0 {
                if self.fields_started {
                    return Err(Error::SizeUpdateOrder);
                }
                (Kind::Update, 5)
            } else {
                (
                    Kind::Literal(if byte & 16 != 0 {
                        Indexing::Never
                    } else {
                        Indexing::Without
                    }),
                    4,
                )
            };
            self.kind = kind;
            self.fields_started |= kind != Kind::Update;
            self.number = Integer::new(prefix);
            self.state = State::Index;
        }
        if self.state == State::Index {
            self.number.byte(byte);
            if let Some(number) = self.number.next() {
                let number = number?.found();
                match self.kind {
                    Kind::Indexed if number == 0 => return Err(Error::Index),
                    Kind::Indexed => self.emit(Representation::Indexed(number)),
                    Kind::Update => self.emit(Representation::SizeUpdate(number)),
                    Kind::Literal(_) => {
                        self.name = Name::Index(number);
                        self.state = if number == 0 {
                            State::Name
                        } else {
                            State::Value
                        };
                        self.string_start = self.position;
                        self.strings.reset();
                    }
                }
            }
        } else if matches!(self.state, State::Name | State::Value) {
            self.strings.byte(byte);
            if let Some(literal) = self.strings.next() {
                let mut literal = literal?.found();
                literal.value = match literal.value.shifted(self.string_start) {
                    Some(value) => value,
                    None => return Err(Error::TooLong),
                };
                if self.state == State::Name {
                    self.name = Name::Literal(literal);
                    self.state = State::Value;
                    self.string_start = self.position;
                    self.strings.reset();
                } else if let Kind::Literal(indexing) = self.kind {
                    self.emit(Representation::Literal {
                        name: self.name,
                        value: literal,
                        indexing,
                    });
                } else {
                    return Err(Error::Index);
                }
            }
        }
        Ok(())
    }
}
impl Default for Representations {
    fn default() -> Self {
        Self::new()
    }
}
impl Bytewise for Representations {
    fn run(&mut self, bytes: &[u8]) -> usize {
        if self.full() || !matches!(self.state, State::Name | State::Value) || self.strings.coded {
            return 0;
        }
        let Ok(left) = usize::try_from(self.strings.left.saturating_sub(1)) else {
            return 0;
        };
        let available = bytes
            .len()
            .min(left)
            .min(usize::MAX.saturating_sub(self.position));
        let Some(bytes) = bytes.get(..available) else {
            return 0;
        };
        let count = self.strings.run(bytes);
        self.position = self.position.saturating_add(count);
        count
    }

    fn full(&self) -> bool {
        (self.state == State::Given || self.out.is_some()) || self.out.is_some()
    }

    fn byte(&mut self, byte: u8) {
        if self.full() {
            return;
        }

        if let Err(error) = self.advance_byte(byte) {
            self.state = State::Given;
            self.out = Some(Err(error));
        }
    }
}
impl SM<u8> for Representations {
    fn step<I: Source<u8>>(&mut self, now: Time, inputs: &mut I) -> Option<Time> {
        fictionet_codec::parse::pull(self, now, inputs)
    }
}
impl Source<Result<Fed<Representation>, Error>> for Representations {
    fn next(&mut self) -> Option<Result<Fed<Representation>, Error>> {
        self.out.take()
    }
}
impl Parse for Representations {
    type Out = Representation;
    type Error = Error;
    fn end(&mut self) -> Result<(), Error> {
        if self.state == State::Given {
            return Ok(());
        }
        if self.state != State::Start || self.out.is_some() {
            return Err(Error::Cut);
        }
        self.state = State::Given;
        self.out = Some(Ok(Fed::Last(Representation::End)));
        Ok(())
    }
    fn reset(&mut self) {
        *self = Self::new();
    }
    fn show<V: View>(&self, found: &Representation, place: Place<'_>, view: &mut V) {
        match *found {
            Representation::End => {}
            Representation::SizeUpdate(size) => view.field(
                FieldName::Is("table size update"),
                place.at,
                Value::Number(size.into()),
            ),
            Representation::Indexed(index) => show_index(index, true, place, view),
            Representation::Literal {
                name,
                value,
                indexing,
            } => {
                view.open(FieldName::Is("literal field"), place.at);
                view.field(
                    FieldName::Is("indexing"),
                    place.at,
                    Value::Word(match indexing {
                        Indexing::Incremental => "incremental",
                        Indexing::Without => "without",
                        Indexing::Never => "never",
                    }),
                );
                match name {
                    Name::Index(i) => show_index(i, false, place, view),
                    Name::Literal(n) => show_literal("name", n, place, view),
                }
                show_literal("value", value, place, view);
                view.close();
            }
        }
    }
}

fn show_literal<V: View>(name: &'static str, literal: Literal, place: Place<'_>, view: &mut V) {
    let span = place.span(literal.value);
    view.open(FieldName::Is(name), span);
    view.field(FieldName::Is("huffman"), span, Value::Flag(literal.huffman));
    view.field(
        FieldName::Is("text"),
        span,
        literal_value(span, place.input, literal.huffman),
    );
    view.close();
}
fn literal_value(span: Span, input: &[u8], huffman: bool) -> Value<'_> {
    if huffman {
        match span.of(input) {
            Some(bytes) => Value::Bytes(bytes),
            None => Value::Missing,
        }
    } else {
        match span.of(input) {
            Some(bytes) => Value::Text(bytes),
            None => Value::Missing,
        }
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
        .and_then(|i| usize::try_from(i).ok())
        .and_then(|i| STATIC_TABLE.get(i))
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

#[cfg(test)]
mod tests {
    use super::*;
    use fictionet_core::Piece;
    use std::vec::Vec;

    #[test]
    fn literals_preserve_wire_spans_at_every_cut() -> Result<(), Error> {
        for coded in [false, true] {
            let plain = b"all octets stay with the caller";
            let mut body = [0; 128];
            let n = if coded {
                let (n, done) = huffman::Encode::new(plain).emit(&mut body);
                assert!(done);
                n
            } else {
                for (to, from) in body.iter_mut().zip(plain) {
                    *to = *from;
                }
                plain.len()
            };
            let literal = Literal {
                value: Span { start: 0, end: n },
                huffman: coded,
            };
            let mut wire = [0; 256];
            let (size, done) = literal.emitter(&body)?.emit(&mut wire);
            assert!(done);
            let Some(wire) = wire.get(..size) else {
                return Err(Error::Text);
            };
            for cut in 0..=size {
                let (before, after) = wire.split_at(cut);
                let mut parser = LiteralParser::new();
                parser.step(Time(0), &mut Piece::new(before));
                parser.step(Time(0), &mut Piece::new(after));
                let Some(Ok(Fed::Last(found))) = parser.next() else {
                    return Err(Error::Cut);
                };
                assert!(found.huffman == coded);
                assert!(found.value.of(wire) == body.get(..n));
                assert!(parser.end().is_ok());
            }
        }
        Ok(())
    }

    #[test]
    fn representations_stop_before_the_next_and_enforce_table_update_order() -> Result<(), Error> {
        let instructions = [
            Representation::SizeUpdate(4096),
            Representation::Indexed(2),
            Representation::SizeUpdate(0),
        ];
        let mut wire = Vec::new();
        for instruction in instructions {
            let mut bytes = [0; 16];
            let (n, done) = instruction.emitter(&[])?.emit(&mut bytes);
            assert!(done);
            wire.extend_from_slice(bytes.get(..n).ok_or(Error::Integer)?);
        }
        let mut source = Piece::new(wire);
        let mut parser = Representations::new();
        for instruction in instructions.into_iter().take(2) {
            parser.step(Time(0), &mut source);
            let held = source.as_ref().len();
            assert!(parser.step(Time(0), &mut source).is_none());
            assert!(source.as_ref().len() == held);
            assert!(matches!(parser.next(), Some(Ok(Fed::More(found))) if found == instruction));
        }
        parser.step(Time(0), &mut source);
        assert!(matches!(parser.next(), Some(Err(Error::SizeUpdateOrder))));
        let mut parser = Representations::new();
        parser.step(Time(0), &mut Piece::new([128]));
        assert!(matches!(parser.next(), Some(Err(Error::Index))));
        Ok(())
    }
}
