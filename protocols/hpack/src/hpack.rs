//! HPACK representations without a connection table, RFC 7541.
//! Literal spans identify wire octets. Huffman text is validated without
//! retaining its decoded symbols; their storage belongs to the consumer.

use fictionet_codec::emit::PutBytes;
use fictionet_codec::parse::Bytewise;
use fictionet_codec::parse::{Seq, Span};
use fictionet_codec::view::{Name as FieldName, Place, Value, View};
use fictionet_codec::{Emit, Fed, Parse};
use fictionet_codec::{SM, Source};
use fictionet_core::Time;
use fictionet_proto_huffman::huffman;
use fictionet_proto_prefix_int::prefix_int;
use fictionet_proto_prefix_int::prefix_int::{Integer, PutInteger};

/// Per-entry accounting overhead in octets (RFC 7541 §4.1).
pub const ENTRY_OVERHEAD: usize = 32;

const STATIC_BYTES: [u8; 684] = *b":authority:methodGET:methodPOST:path/:path/index.html:schemehttp:schemehttps:status200:status204:status206:status304:status400:status404:status500accept-charsetaccept-encodinggzip, deflateaccept-languageaccept-rangesacceptaccess-control-allow-originageallowauthorizationcache-controlcontent-dispositioncontent-encodingcontent-languagecontent-lengthcontent-locationcontent-rangecontent-typecookiedateetagexpectexpiresfromhostif-matchif-modified-sinceif-none-matchif-rangeif-unmodified-sincelast-modifiedlinklocationmax-forwardsproxy-authenticateproxy-authorizationrangerefererrefreshretry-afterserverset-cookiestrict-transport-securitytransfer-encodinguser-agentvaryviawww-authenticate";

const STATIC_ROWS: [(u16, u16, u16, u16); 61] = [
    (0, 10, 10, 0),
    (10, 7, 17, 3),
    (20, 7, 27, 4),
    (31, 5, 36, 1),
    (37, 5, 42, 11),
    (53, 7, 60, 4),
    (64, 7, 71, 5),
    (76, 7, 83, 3),
    (86, 7, 93, 3),
    (96, 7, 103, 3),
    (106, 7, 113, 3),
    (116, 7, 123, 3),
    (126, 7, 133, 3),
    (136, 7, 143, 3),
    (146, 14, 160, 0),
    (160, 15, 175, 13),
    (188, 15, 203, 0),
    (203, 13, 216, 0),
    (216, 6, 222, 0),
    (222, 27, 249, 0),
    (249, 3, 252, 0),
    (252, 5, 257, 0),
    (257, 13, 270, 0),
    (270, 13, 283, 0),
    (283, 19, 302, 0),
    (302, 16, 318, 0),
    (318, 16, 334, 0),
    (334, 14, 348, 0),
    (348, 16, 364, 0),
    (364, 13, 377, 0),
    (377, 12, 389, 0),
    (389, 6, 395, 0),
    (395, 4, 399, 0),
    (399, 4, 403, 0),
    (403, 6, 409, 0),
    (409, 7, 416, 0),
    (416, 4, 420, 0),
    (420, 4, 424, 0),
    (424, 8, 432, 0),
    (432, 17, 449, 0),
    (449, 13, 462, 0),
    (462, 8, 470, 0),
    (470, 19, 489, 0),
    (489, 13, 502, 0),
    (502, 4, 506, 0),
    (506, 8, 514, 0),
    (514, 12, 526, 0),
    (526, 18, 544, 0),
    (544, 19, 563, 0),
    (563, 5, 568, 0),
    (568, 7, 575, 0),
    (575, 7, 582, 0),
    (582, 11, 593, 0),
    (593, 6, 599, 0),
    (599, 10, 609, 0),
    (609, 25, 634, 0),
    (634, 17, 651, 0),
    (651, 10, 661, 0),
    (661, 4, 665, 0),
    (665, 3, 668, 0),
    (668, 16, 684, 0),
];

/// The static table (RFC 7541 Appendix A): the name and value at `index`,
/// which counts from 1, if there is one.
#[must_use]
pub fn static_entry(index: u64) -> Option<(&'static [u8], &'static [u8])> {
    if index == 0 || index > STATIC_ROWS.len() as u64 {
        return None;
    }
    let Some(&(name_start, name_len, value_start, value_len)) =
        STATIC_ROWS.get((index - 1) as usize)
    else {
        return None;
    };
    let name_start = usize::from(name_start);
    let Some(name_end) = name_start.checked_add(usize::from(name_len)) else {
        return None;
    };
    let value_start = usize::from(value_start);
    let Some(value_end) = value_start.checked_add(usize::from(value_len)) else {
        return None;
    };
    let Some(name) = STATIC_BYTES.get(name_start..name_end) else {
        return None;
    };
    let Some(value) = STATIC_BYTES.get(value_start..value_end) else {
        return None;
    };
    Some((name, value))
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
/// HPACK wire parsing or emission error.
pub enum Error {
    /// The input ended inside a representation.
    Cut,
    /// A prefix integer exceeded its allowed range.
    Integer,
    /// A string length or position exceeded its allowed range.
    TooLong,
    /// The string contained invalid HPACK Huffman coding.
    Huffman,
    /// An indexed field used the reserved zero index.
    Index,
    /// A table size update appeared after a header field.
    SizeUpdateOrder,
    /// The span of the string fell outside the input.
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
/// One HPACK string literal and its encoding flag.
pub struct Literal {
    /// Span of the encoded string in the supplied bytes.
    pub value: Span,
    /// Whether the span contains HPACK Huffman coding.
    pub huffman: bool,
}
/// Incremental emitter for the string length and encoded bytes.
pub type PutText<'a> = Seq<PutInteger, huffman::Body<'a>>;
impl Literal {
    /// Writes the wire span, including its existing Huffman coding.
    ///
    /// # Errors
    ///
    /// Returns an error if the span is outside the input or its length does not fit the wire format,
    /// and [`Error::Huffman`] if the literal is marked Huffman coded and the span is not a Huffman
    /// code (RFC 7541 Section 5.2: with H set, the data is the Huffman encoding of the string).
    pub fn emitter<'a>(&self, input: &'a [u8]) -> Result<PutText<'a>, Error> {
        let bytes = self.value.of(input).ok_or(Error::Text)?;
        if bytes.len() as u128 > u128::from(u64::MAX) {
            return Err(Error::TooLong);
        }
        check_coding(self.huffman, bytes)?;
        let length = bytes.len() as u64;
        Ok(Seq::new(
            PutInteger::new(7, if self.huffman { 128 } else { 0 }, length)?,
            huffman::Body::Plain(PutBytes::new(bytes)),
        ))
    }
}

/// Refuses a span marked Huffman coded that is not a Huffman code: one holding EOS, or ending in
/// padding longer than seven bits or of bits that are not ones (RFC 7541 Section 5.2). A Rust slice
/// holds at most `isize::MAX` octets, so the length check never refuses one; it keeps
/// `huffman::decoded_len`'s count of decoded symbols within `usize`.
fn check_coding(coded: bool, bytes: &[u8]) -> Result<(), Error> {
    if !coded {
        return Ok(());
    }
    if bytes.len() > usize::MAX / 2 {
        return Err(Error::TooLong);
    }
    match huffman::decoded_len(bytes) {
        Ok(_) => Ok(()),
        Err(_) => Err(Error::Huffman),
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
/// Incremental parser for an HPACK string literal.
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
    /// Creates a parser before the first length octet.
    #[must_use]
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
                    if self.left > usize::MAX as u64 {
                        return Err(Error::TooLong);
                    }
                    let length = self.left as usize;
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
        self.finish_byte()
    }
    fn finish_byte(&mut self) -> Result<(), Error> {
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
    }

    fn run(&mut self, bytes: &[u8]) -> usize {
        if self.full() || self.state != TextState::Body || self.coded {
            return 0;
        }
        if self.left > usize::MAX as u64 {
            return 0;
        }
        let left = self.left as usize;
        let count = bytes
            .len()
            .min(left)
            .min(usize::MAX.saturating_sub(self.position));
        let Some(part) = bytes.get(..count) else {
            return 0;
        };
        if part.is_empty() {
            return 0;
        }
        let skipped = part.len() - 1;
        let last = match part.get(skipped) {
            Some(last) => *last,
            None => return 0,
        };
        self.position = self.position.saturating_add(skipped);
        self.left = self.left.saturating_sub(skipped as u64);
        self.byte(last);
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
/// Indexing instruction carried by a literal field.
pub enum Indexing {
    /// Insert the field into the dynamic table.
    Incremental,
    /// Leave the field out of the dynamic table.
    Without,
    /// Leave the field out of the table and never index it when forwarding.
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
    const fn label(self) -> &'static str {
        match self {
            Self::Incremental => "incremental",
            Self::Without => "without",
            Self::Never => "never",
        }
    }
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
/// A field name supplied as a table index or a string.
pub enum Name {
    /// One-based index into the combined static and dynamic tables.
    Index(u64),
    /// Encoded string carrying the name.
    Literal(Literal),
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
/// One representation in an HPACK header block.
pub enum Representation {
    /// A complete field referenced by its table index.
    Indexed(u64),
    /// A new dynamic table size limit in octets.
    SizeUpdate(u64),
    /// A field whose value is a literal string.
    Literal {
        /// Indexed or literal field name.
        name: Name,
        /// Encoded string carrying the value.
        value: Literal,
        /// Indexing instruction for the field.
        indexing: Indexing,
    },
    /// End of the header block. This event occupies no wire octets.
    End,
}

/// Incremental emitter for one HPACK representation.
pub enum Put<'a> {
    /// Emitter for a complete field index.
    Indexed(PutInteger),
    /// Emitter for the new dynamic table size limit.
    SizeUpdate(PutInteger),
    /// Emitter for a literal field.
    Literal {
        /// Indexed name, or zero when a string supplies the name.
        index: PutInteger,
        /// Name string emitter when the name is literal.
        name: Option<PutText<'a>>,
        /// Field value string emitter.
        value: PutText<'a>,
    },
    /// Completed block with no more octets to emit.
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
    /// Prepares this representation for incremental emission.
    ///
    /// # Errors
    ///
    /// Returns an error if an index, integer, or borrowed string span is invalid.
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
/// Incremental parser for the representations in one HPACK header block.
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
    /// Creates a parser before the first representation.
    #[must_use]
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
    const fn emit(&mut self, value: Representation) {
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
        self.payload_byte(byte)
    }

    fn payload_byte(&mut self, byte: u8) -> Result<(), Error> {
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
        let remaining = self.strings.left.saturating_sub(1);
        if remaining > usize::MAX as u64 {
            return 0;
        }
        let left = remaining as usize;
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
                    Value::Word(indexing.label()),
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
    let Some(bytes) = span.of(input) else {
        return Value::Missing;
    };
    if huffman {
        Value::Bytes(bytes)
    } else {
        Value::Text(bytes)
    }
}

fn show_index<V: View>(index: u64, both: bool, place: Place<'_>, view: &mut V) {
    view.field(
        FieldName::Is("index"),
        place.at,
        Value::Number(index.into()),
    );
    if let Some((name, value)) = static_entry(index) {
        view.field(FieldName::Is("name"), place.at, Value::Text(name));
        if both {
            view.field(FieldName::Is("value"), place.at, Value::Text(value));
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
                assert_eq!(found.huffman, coded);
                assert_eq!(found.value.of(wire), body.get(..n));
                assert!(parser.end().is_ok());
            }
        }
        Ok(())
    }

    #[test]
    fn huffman_literals_that_do_not_decode_are_refused() {
        // EOS (thirty ones) inside the data, then padding of zero bits after `0` (00000).
        for coded in [&[0xff_u8, 0xff, 0xff, 0xff][..], &[0x00][..]] {
            let literal = Literal {
                value: Span {
                    start: 0,
                    end: coded.len(),
                },
                huffman: true,
            };
            assert!(matches!(literal.emitter(coded), Err(Error::Huffman)));
            let field = Representation::Literal {
                name: Name::Index(1),
                value: literal,
                indexing: Indexing::Without,
            };
            assert!(matches!(field.emitter(coded), Err(Error::Huffman)));
            let raw = Literal {
                huffman: false,
                ..literal
            };
            assert!(raw.emitter(coded).is_ok());
        }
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
            assert_eq!(source.as_ref().len(), held);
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
