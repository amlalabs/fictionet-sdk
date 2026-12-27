//! BER and DER state machines following X.690. All spans are relative to
//! the first byte of the element. Input bytes remain with their owner.

use fictionet_codec::Feed;
use fictionet_codec::ber::{Base128, Length as GetLength};
use fictionet_codec::emit::{PutBytes, room};
use fictionet_codec::parse::{Borrowed, Bytewise, Span};
use fictionet_codec::view::{Name, Place, Value as ViewValue, View};
use fictionet_codec::{Emit, Fed, Parse};
use fictionet_core::Piece;
use fictionet_proto_charsets::repertoire::{is_ia5, is_numeric, is_printable, is_ucs, is_visible};

/// Maximum encoded size accepted for one element, in bytes.
pub const MAX_INPUT: usize = 1_048_576;
/// Maximum nesting depth for constructed elements.
pub const MAX_DEPTH: usize = 32;
/// Maximum number of octets in the long form of a definite length: X.690
/// 8.1.3.5 c) leaves 126 once the initial octet FF is reserved. A length
/// that does not fit a `usize` is refused as too long.
pub const MAX_LENGTH_OCTETS: usize = 126;
/// Capacity of the header emitter buffer, in bytes.
pub const HEADER_ROOM: usize = 16;
pub use fictionet_codec::ber::Extent as Length;

/// Encoding rules used to parse or emit an element.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Rules {
    /// Basic Encoding Rules, including constructed and indefinite-length forms.
    Ber,
    /// Distinguished Encoding Rules, requiring canonical encodings.
    Der,
}
/// ASN.1 encoding or validation error.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Error {
    /// Input ended before an element was complete.
    Truncated,
    /// An element exceeded a configured size limit.
    TooLong,
    /// Constructed values exceeded the nesting limit.
    TooDeep,
    /// An identifier octet sequence was invalid.
    Tag,
    /// A length encoding or calculation was invalid.
    Length,
    /// DER required a shorter length encoding.
    NonMinimalLength,
    /// The encoding rules or the tag do not allow an indefinite length.
    Indefinite,
    /// An end-of-contents marker was invalid or appeared outside an indefinite value.
    Eoc,
    /// The value or parser state did not match the expected structure.
    Unexpected,
    /// A tag requiring constructed form was encoded as primitive.
    Primitive,
    /// A tag requiring primitive form was encoded as constructed.
    Constructed,
    /// A boolean value had an invalid encoding.
    Boolean,
    /// An integer or enumerated value had an invalid encoding.
    Integer,
    /// A null value had nonempty contents.
    Null,
    /// A bit string had invalid padding or an invalid segment.
    Bits,
    /// An object identifier arc was invalid or incomplete.
    Oid,
    /// A character string contained an invalid code unit or sequence.
    Charset,
    /// A time value had an invalid syntax or calendar value.
    Time,
    /// DER SET components were not in tag order.
    SetOrder,
}
impl core::fmt::Display for Error {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        write!(f, "malformed ASN.1: {self:?}")
    }
}
impl core::error::Error for Error {}

/// Tag class encoded in the high two bits of the identifier.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Class {
    /// Type defined by ASN.1.
    Universal,
    /// Type defined by the application.
    Application,
    /// Type interpreted in the context of its enclosing value.
    ContextSpecific,
    /// Type defined by a private agreement.
    Private,
}
/// ASN.1 identifier, consisting of a class, encoding form, and tag number.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Tag {
    /// Class encoded in the identifier.
    pub class: Class,
    /// Whether the contents consist of encoded child elements.
    pub constructed: bool,
    /// Tag number within the class.
    pub number: u32,
}
impl Tag {
    /// Universal `BOOLEAN` tag.
    pub const BOOLEAN: Self = Self::universal(1);
    /// Universal `INTEGER` tag.
    pub const INTEGER: Self = Self::universal(2);
    /// Universal `BIT STRING` tag.
    pub const BIT_STRING: Self = Self::universal(3);
    /// Universal `OCTET STRING` tag.
    pub const OCTET_STRING: Self = Self::universal(4);
    /// Universal `NULL` tag.
    pub const NULL: Self = Self::universal(5);
    /// Universal `OBJECT IDENTIFIER` tag.
    pub const OID: Self = Self::universal(6);
    /// Universal `ENUMERATED` tag.
    pub const ENUMERATED: Self = Self::universal(10);
    /// Universal `UTF8String` tag.
    pub const UTF8_STRING: Self = Self::universal(12);
    /// Universal `SEQUENCE` tag.
    pub const SEQUENCE: Self = Self::universal(16).as_constructed();
    /// Universal `SET` tag.
    pub const SET: Self = Self::universal(17).as_constructed();
    /// Universal `NumericString` tag.
    pub const NUMERIC_STRING: Self = Self::universal(18);
    /// Universal `PrintableString` tag.
    pub const PRINTABLE_STRING: Self = Self::universal(19);
    /// Universal `TeletexString` tag.
    pub const TELETEX_STRING: Self = Self::universal(20);
    /// Universal `VideotexString` tag.
    pub const VIDEOTEX_STRING: Self = Self::universal(21);
    /// Universal `IA5String` tag.
    pub const IA5_STRING: Self = Self::universal(22);
    /// Universal `UTCTime` tag.
    pub const UTC_TIME: Self = Self::universal(23);
    /// Universal `GeneralizedTime` tag.
    pub const GENERALIZED_TIME: Self = Self::universal(24);
    /// Universal `GraphicString` tag.
    pub const GRAPHIC_STRING: Self = Self::universal(25);
    /// Universal `VisibleString` tag.
    pub const VISIBLE_STRING: Self = Self::universal(26);
    /// Universal `GeneralString` tag.
    pub const GENERAL_STRING: Self = Self::universal(27);
    /// Universal `UniversalString` tag.
    pub const UNIVERSAL_STRING: Self = Self::universal(28);
    /// Universal `BMPString` tag.
    pub const BMP_STRING: Self = Self::universal(30);
    /// Creates a primitive universal tag.
    #[must_use]
    pub const fn universal(number: u32) -> Self {
        Self {
            class: Class::Universal,
            constructed: false,
            number,
        }
    }
    /// Creates a primitive application tag.
    #[must_use]
    pub const fn application(number: u32) -> Self {
        Self {
            class: Class::Application,
            ..Self::universal(number)
        }
    }
    /// Creates a primitive context-specific tag.
    #[must_use]
    pub const fn context(number: u32) -> Self {
        Self {
            class: Class::ContextSpecific,
            ..Self::universal(number)
        }
    }
    /// Creates a primitive private tag.
    #[must_use]
    pub const fn private(number: u32) -> Self {
        Self {
            class: Class::Private,
            ..Self::universal(number)
        }
    }
    /// Returns the tag with the constructed bit set.
    #[must_use]
    pub const fn as_constructed(self) -> Self {
        Self {
            constructed: true,
            ..self
        }
    }
    fn string(self) -> bool {
        self.class == Class::Universal && matches!(self.number, 3 | 4 | 12 | 18..=28 | 30)
    }
    fn check(self, rules: Rules) -> Result<(), Error> {
        if self.class == Class::Universal {
            // X.680 8.4 Table 1 reserves universal 15 and 37 up.
            if (self.number == 15) | (self.number >= 37) {
                return Err(Error::Tag);
            }
            if self.constructed
                && (matches!(self.number, 1 | 2 | 5 | 6 | 9 | 10 | 13)
                    || rules == Rules::Der && self.string())
            {
                return Err(Error::Constructed);
            }
            if !self.constructed && matches!(self.number, 8 | 11 | 16 | 17) {
                return Err(Error::Primitive);
            }
        }
        Ok(())
    }
}

/// Identifier and encoded length at the start of an ASN.1 element.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Header {
    /// Identifier of the element.
    pub tag: Tag,
    /// Definite contents length or the indefinite-length marker.
    pub length: Length,
}
impl Header {
    /// Creates an incremental parser for one header.
    #[must_use]
    pub const fn parser(rules: Rules) -> GetHeader {
        GetHeader {
            rules,
            phase: 0,
            tag: Tag::universal(0),
            number: Base128::new(u32::MAX as u128),
            length: GetLength::new(MAX_LENGTH_OCTETS as u8, matches!(rules, Rules::Der)),
            octets: 0,
            out: None,
        }
    }
    /// Creates an incremental emitter for this header.
    ///
    /// # Errors
    ///
    /// Returns an error if the length or identifier cannot be encoded under the selected rules.
    pub fn emitter(self, rules: Rules) -> Result<PutHeader, Error> {
        if self.length == Length::Indefinite && (rules == Rules::Der || !self.tag.constructed) {
            return Err(Error::Indefinite);
        }
        let mut bytes = [0; HEADER_ROOM];
        let mut used = 0usize;
        put(&mut bytes, &mut used, self.first_octet())?;
        if self.tag.number >= 31 {
            put_tag_number(&mut bytes, &mut used, self.tag.number)?;
        }
        self.finish_emitter(bytes, used)
    }
    fn first_octet(self) -> u8 {
        let class = match self.tag.class {
            Class::Universal => 0,
            Class::Application => 64,
            Class::ContextSpecific => 128,
            Class::Private => 192,
        };
        class | if self.tag.constructed { 32 } else { 0 } | self.tag.number.min(31) as u8
    }
    fn finish_emitter(
        self,
        mut bytes: [u8; HEADER_ROOM],
        mut used: usize,
    ) -> Result<PutHeader, Error> {
        match self.length {
            Length::Indefinite => put(&mut bytes, &mut used, 128)?,
            Length::Definite(n) => {
                if n < 128 {
                    put(&mut bytes, &mut used, n as u8)?;
                } else {
                    let width = (usize::BITS - n.leading_zeros()).div_ceil(8);
                    put(&mut bytes, &mut used, 128 | width as u8)?;
                    // width is at most usize::BITS / 8, so every shift
                    // below is under usize::BITS.
                    let mut remaining = width;
                    while remaining != 0 {
                        remaining -= 1;
                        put(&mut bytes, &mut used, (n >> (remaining * 8)) as u8)?;
                    }
                }
            }
        }
        Ok(PutHeader {
            bytes,
            len: used,
            at: 0,
        })
    }
}
/// Writes the subsequent identifier octets of a tag number from 31 up
/// (X.690 8.1.2.4.2): the number in base 128, most significant group
/// first, bit 8 set on every group but the last. A u32 has at most five
/// groups, so every shift is under 32 bits.
fn put_tag_number(bytes: &mut [u8], used: &mut usize, number: u32) -> Result<(), Error> {
    let mut remaining = (u32::BITS - number.leading_zeros()).div_ceil(7);
    while remaining != 0 {
        remaining -= 1;
        let group = (number >> (remaining * 7)) as u8 & 0x7f;
        let octet = if remaining == 0 { group } else { group | 0x80 };
        put(bytes, used, octet)?;
    }
    Ok(())
}
fn put(bytes: &mut [u8], used: &mut usize, byte: u8) -> Result<(), Error> {
    let Some(slot) = bytes.get_mut(*used) else {
        return Err(Error::TooLong);
    };
    *slot = byte;
    *used = used.checked_add(1).ok_or(Error::TooLong)?;
    Ok(())
}

/// Incremental parser for one ASN.1 identifier and length.
#[derive(Debug)]
pub struct GetHeader {
    rules: Rules,
    phase: u8,
    tag: Tag,
    number: Base128,
    length: GetLength,
    octets: usize,
    out: Option<Result<Fed<Header>, Error>>,
}
// Written out rather than derived: the derive clones `out` through
// `Option::clone` and `Result::clone`, which Aeneas leaves as axioms. Every
// field is `Copy`, so each is copied.
impl Clone for GetHeader {
    fn clone(&self) -> Self {
        Self {
            rules: self.rules,
            phase: self.phase,
            tag: self.tag,
            number: self.number,
            length: self.length,
            octets: self.octets,
            out: self.out,
        }
    }
}
impl GetHeader {
    fn advance_byte(&mut self, byte: u8) -> Result<Option<Header>, Error> {
        self.octets = self.octets.checked_add(1).ok_or(Error::TooLong)?;
        match self.phase {
            0 => {
                self.tag = Tag {
                    class: match byte >> 6 {
                        0 => Class::Universal,
                        1 => Class::Application,
                        2 => Class::ContextSpecific,
                        _ => Class::Private,
                    },
                    constructed: byte & 32 != 0,
                    number: u32::from(byte & 31),
                };
                self.phase = if self.tag.number == 31 { 1 } else { 2 };
                Ok(None)
            }
            1 => {
                self.number.byte(byte);
                if let Some(value) = self.number.next() {
                    let n = value.map_err(|_| Error::Tag)?.found();
                    if n < 31 {
                        return Err(Error::Tag);
                    }
                    // The base-128 reader stops at u32::MAX; the check keeps
                    // the cast exact without TryFrom, which Aeneas leaves
                    // opaque.
                    if n > u128::from(u32::MAX) {
                        return Err(Error::Tag);
                    }
                    self.tag.number = n as u32;
                    self.phase = 2;
                }
                Ok(None)
            }
            2 => {
                self.length.byte(byte);
                let Some(value) = self.length.next() else {
                    return Ok(None);
                };
                let length = value
                    .map_err(|e| match e {
                        fictionet_codec::ber::LengthError::Padded => Error::NonMinimalLength,
                        fictionet_codec::ber::LengthError::Large => Error::TooLong,
                        _ => Error::Length,
                    })?
                    .found();
                if length == Length::Indefinite
                    && (self.rules == Rules::Der || !self.tag.constructed)
                {
                    return Err(Error::Indefinite);
                }
                Ok(Some(self.finish_header(length)))
            }
            _ => Ok(None),
        }
    }

    const fn finish_header(&mut self, length: Length) -> Header {
        self.phase = 3;
        Header {
            tag: self.tag,
            length,
        }
    }
}
impl Bytewise for GetHeader {
    fn full(&self) -> bool {
        self.phase == 3 || self.out.is_some()
    }

    fn byte(&mut self, byte: u8) {
        if self.full() {
            return;
        }
        self.out = match self.advance_byte(byte) {
            Ok(None) => None,
            Ok(Some(header)) => Some(Ok(Fed::Last(header))),
            Err(error) => {
                self.phase = 3;
                Some(Err(error))
            }
        };
    }
}

const fn class_label(class: Class) -> &'static str {
    match class {
        Class::Universal => "universal",
        Class::Application => "application",
        Class::ContextSpecific => "context_specific",
        Class::Private => "private",
    }
}

const fn length_value(length: Length) -> ViewValue<'static> {
    match length {
        Length::Definite(n) => ViewValue::Number(n as u128),
        Length::Indefinite => ViewValue::Word("indefinite"),
    }
}

impl Parse for GetHeader {
    type Out = Header;
    type Error = Error;
    fn next(&mut self) -> Option<Result<Fed<Header>, Error>> {
        self.out.take()
    }
    fn end(&mut self) -> Result<(), Error> {
        if matches!(self.phase, 0 | 3) {
            Ok(())
        } else {
            Err(Error::Truncated)
        }
    }
    fn reset(&mut self) {
        *self = Header::parser(self.rules);
    }
    fn show<V: View>(&self, found: &Header, place: Place<'_>, view: &mut V) {
        view.open(Name::Is("asn1_header"), place.at);
        view.field(
            Name::Is("class"),
            place.at,
            ViewValue::Word(class_label(found.tag.class)),
        );
        view.field(
            Name::Is("constructed"),
            place.at,
            ViewValue::Flag(found.tag.constructed),
        );
        view.field(
            Name::Is("tag"),
            place.at,
            ViewValue::Number(u128::from(found.tag.number)),
        );
        view.field(Name::Is("length"), place.at, length_value(found.length));
        view.close();
    }
}
/// Incremental emitter for an ASN.1 identifier and length.
#[derive(Clone, Debug)]
pub struct PutHeader {
    bytes: [u8; HEADER_ROOM],
    len: usize,
    at: usize,
}
impl Emit for PutHeader {
    fn emit(&mut self, out: &mut [u8]) -> (usize, bool) {
        let mut written = 0usize;
        let mut exhausted = false;
        while written < out.len() && self.at < self.len && !exhausted {
            match self.bytes.get(self.at) {
                Some(&byte) => {
                    if let Some(slot) = out.get_mut(written) {
                        *slot = byte;
                        self.at = self.at.saturating_add(1);
                        written = written.saturating_add(1);
                    }
                }
                None => exhausted = true,
            }
        }
        (written, self.at >= self.len)
    }
}

/// A header, primitive contents span, or element boundary reported by the parser.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Event {
    /// Start of an element once its header is complete.
    Header {
        /// Decoded identifier and length.
        header: Header,
        /// Range occupied by the header.
        span: Span,
        /// Number of enclosing elements.
        depth: usize,
    },
    /// Range occupied by primitive contents bytes.
    Contents(Span),
    /// End of an element, including its outermost end-of-contents marker when present.
    End {
        /// Identifier of the completed element.
        tag: Tag,
        /// Range occupied by the complete element.
        span: Span,
        /// Number of enclosing elements.
        depth: usize,
    },
}

/// Scalar validation state; no input encoding is retained.
#[derive(Clone, Copy, Debug)]
struct Check {
    result: Result<(), Error>,
    tag: Tag,
    count: usize,
    first: u8,
    last: u8,
    continued: bool,
    code: u32,
    digits: u8,
    minimum: u32,
    escape: bool,
    /// The date and time digits read so far, as one decimal number.
    time_value: u64,
    time_digits: usize,
    time_phase: u8,
    fraction: usize,
    offset: u32,
    offset_digits: usize,
}
impl Check {
    const fn new(tag: Tag) -> Self {
        Self {
            result: Ok(()),
            tag,
            count: 0,
            first: 0,
            last: 0,
            continued: false,
            code: 0,
            digits: 0,
            minimum: 0,
            escape: false,
            time_value: 0,
            time_digits: 0,
            time_phase: 0,
            fraction: 0,
            offset: 0,
            offset_digits: 0,
        }
    }

    /// Checks one more contents octet unless an error is already held.
    fn feed(&mut self, byte: u8, rules: Rules) {
        if self.result.is_ok() {
            self.result = self.advance_byte(byte, rules);
        }
    }

    fn advance_byte(&mut self, byte: u8, rules: Rules) -> Result<(), Error> {
        if self.tag.class != Class::Universal {
            return Ok(());
        }
        self.content_byte(byte, rules)?;
        self.finish_byte(byte);
        Ok(())
    }

    /// Checks one contents octet against the rule of the element's universal
    /// type. One step per type keeps each rule in a function of its own.
    fn content_byte(&mut self, byte: u8, rules: Rules) -> Result<(), Error> {
        match self.tag.number {
            1 => boolean_byte(self.count, byte, rules),
            2 | 10 => integer_byte(self.count, self.first, byte),
            3 => bits_byte(self.count, byte),
            5 => Err(Error::Null),
            6 | 13 => self.oid_byte(byte),
            12 => self.utf8(byte),
            18 => text_byte(is_numeric(u32::from(byte))),
            19 => text_byte(is_printable(u32::from(byte))),
            22 => self.ia5_byte(byte),
            23 | 24 => self.time_byte(byte, rules),
            26 => text_byte(is_visible(u32::from(byte))),
            28 | 30 => self.ucs_byte(byte),
            _ => Ok(()),
        }
    }

    /// Keeps the first and last octets and counts the octets. The checks
    /// compare the count only with 0 and 1, so it stops at `usize::MAX`
    /// instead of refusing longer contents.
    const fn finish_byte(&mut self, byte: u8) {
        if self.count == 0 {
            self.first = byte;
        }
        self.last = byte;
        self.count = self.count.saturating_add(1);
    }

    /// X.690 8.19.2: each subidentifier ends at an octet with bit 8 clear,
    /// and its leading octet is not 80 hex.
    const fn oid_byte(&mut self, byte: u8) -> Result<(), Error> {
        if (byte == 128) & !self.continued {
            return Err(Error::Oid);
        }
        self.continued = byte >= 128;
        Ok(())
    }

    /// X.680 41 Table 8: `IA5String` holds 00 to 7F; X.690 Table 3: no
    /// escape sequences.
    fn ia5_byte(&mut self, byte: u8) -> Result<(), Error> {
        if !is_ia5(u32::from(byte)) {
            return Err(Error::Charset);
        }
        self.escape_char(u32::from(byte))
    }

    /// ISO/IEC 2022 13.1: an escape sequence is ESC, intermediates 20 to 2F,
    /// then a final character 30 to 7E. NUL may stand anywhere (ISO-IR 1), so
    /// it neither starts nor ends one. `escape` holds whether the characters
    /// so far end in ESC and intermediates.
    const fn escape_char(&mut self, ch: u32) -> Result<(), Error> {
        let final_char = (ch >= 0x30) & (ch <= 0x7E);
        if self.escape & final_char {
            return Err(Error::Charset);
        }
        let intermediate = (ch >= 0x20) & (ch <= 0x2F);
        self.escape = (ch == 0x1B) | (self.escape & ((ch == 0) | intermediate));
        Ok(())
    }

    fn utf8(&mut self, byte: u8) -> Result<(), Error> {
        if self.digits == 0 {
            if byte < 128 {
                return self.escape_char(u32::from(byte));
            }
            let Some((digits, code, minimum)) = utf8_lead(byte) else {
                return Err(Error::Charset);
            };
            self.digits = digits;
            self.code = code;
            self.minimum = minimum;
            return Ok(());
        }
        if byte & 0xC0 != 0x80 {
            return Err(Error::Charset);
        }
        let Some(code) = self.code.checked_mul(64) else {
            return Err(Error::Charset);
        };
        let Some(code) = code.checked_add(u32::from(byte & 63)) else {
            return Err(Error::Charset);
        };
        self.code = code;
        self.digits = self.digits.checked_sub(1).ok_or(Error::Charset)?;
        if self.digits != 0 {
            return Ok(());
        }
        if code < self.minimum {
            return Err(Error::Charset);
        }
        if !is_ucs(code) {
            return Err(Error::Charset);
        }
        self.escape_char(code)
    }

    /// `UniversalString` (four octets) and `BMPString` (two octets) characters.
    fn ucs_byte(&mut self, byte: u8) -> Result<(), Error> {
        let Some(code) = self.code.checked_mul(256) else {
            return Err(Error::Charset);
        };
        let Some(code) = code.checked_add(u32::from(byte)) else {
            return Err(Error::Charset);
        };
        self.code = code;
        self.digits = self.digits.checked_add(1).ok_or(Error::Charset)?;
        let width = if self.tag.number == 28 { 4 } else { 2 };
        if self.digits != width {
            return Ok(());
        }
        if !is_ucs(code) {
            return Err(Error::Charset);
        }
        if matches!(code, 14 | 15 | 142 | 143) {
            return Err(Error::Charset);
        }
        if self.escape & matches!(code, 32..=47 | 78 | 79 | 110 | 111 | 124..=126) {
            return Err(Error::Charset);
        }
        self.escape = code == 27;
        self.code = 0;
        self.digits = 0;
        Ok(())
    }

    fn time_byte(&mut self, byte: u8, rules: Rules) -> Result<(), Error> {
        let utc = self.tag.number == 23;
        if (byte >= b'0') & (byte <= b'9') {
            return self.time_digit(byte, utc);
        }
        self.time_mark(byte, rules, utc)
    }
    fn time_digit(&mut self, byte: u8, utc: bool) -> Result<(), Error> {
        let digit = byte.saturating_sub(b'0');
        match self.time_phase {
            0 => self.date_digit(digit, utc),
            1 => {
                // X.680 46.3: a fraction has any number of digits; only
                // whether it has one matters, so the count stops at
                // usize::MAX.
                self.fraction = self.fraction.saturating_add(1);
                Ok(())
            }
            2 | 4 => self.offset_digit(digit),
            _ => Err(Error::Time),
        }
    }
    /// A digit of the date and time: `UTCTime` has at most 12 (`YYMMDDhhmmss`),
    /// `GeneralizedTime` at most 14 (`YYYYMMDDhhmmss`).
    fn date_digit(&mut self, digit: u8, utc: bool) -> Result<(), Error> {
        let full = if utc { 12 } else { 14 };
        if self.time_digits >= full {
            return Err(Error::Time);
        }
        let Some(value) = self.time_value.checked_mul(10) else {
            return Err(Error::Time);
        };
        let Some(value) = value.checked_add(u64::from(digit)) else {
            return Err(Error::Time);
        };
        self.time_value = value;
        self.time_digits = self.time_digits.checked_add(1).ok_or(Error::Time)?;
        Ok(())
    }
    /// A digit of the time differential, at most four (hhmm).
    fn offset_digit(&mut self, digit: u8) -> Result<(), Error> {
        let Some(next) = self.offset.checked_mul(10) else {
            return Err(Error::Time);
        };
        let Some(next) = next.checked_add(u32::from(digit)) else {
            return Err(Error::Time);
        };
        self.offset = next;
        self.offset_digits = self.offset_digits.checked_add(1).ok_or(Error::Time)?;
        if self.offset_digits > 4 {
            return Err(Error::Time);
        }
        Ok(())
    }
    /// A fraction mark, the Z, or an offset sign. Phases: 0 digits, 1
    /// fraction, 2 positive offset, 3 after the Z, 4 negative offset.
    const fn time_mark(&mut self, byte: u8, rules: Rules, utc: bool) -> Result<(), Error> {
        if (byte == b'.') | (byte == b',') {
            return self.fraction_mark(byte, rules, utc);
        }
        if byte == b'Z' {
            return self.zone_mark(rules);
        }
        if (byte == b'+') | (byte == b'-') {
            return self.offset_mark(rules, byte == b'-');
        }
        Err(Error::Time)
    }
    /// The decimal mark: `GeneralizedTime` only, after the digits; DER takes
    /// only a period.
    const fn fraction_mark(&mut self, byte: u8, rules: Rules, utc: bool) -> Result<(), Error> {
        if (self.time_phase != 0) | utc {
            return Err(Error::Time);
        }
        if matches!(rules, Rules::Der) & (byte == b',') {
            return Err(Error::Time);
        }
        self.time_phase = 1;
        Ok(())
    }
    /// The Z: after the digits, or after a fraction of at least one digit,
    /// which in DER does not end in 0.
    const fn zone_mark(&mut self, rules: Rules) -> Result<(), Error> {
        if self.time_phase > 1 {
            return Err(Error::Time);
        }
        if (self.time_phase == 1) & (self.fraction == 0) {
            return Err(Error::Time);
        }
        if (self.time_phase == 1) & matches!(rules, Rules::Der) & (self.last == b'0') {
            return Err(Error::Time);
        }
        self.time_phase = 3;
        Ok(())
    }
    /// The sign of a time differential: BER only.
    const fn offset_mark(&mut self, rules: Rules, negative: bool) -> Result<(), Error> {
        if (self.time_phase > 1) | matches!(rules, Rules::Der) {
            return Err(Error::Time);
        }
        if (self.time_phase == 1) & (self.fraction == 0) {
            return Err(Error::Time);
        }
        self.time_phase = if negative { 4 } else { 2 };
        Ok(())
    }
    fn time_finish(&self, rules: Rules) -> Result<(), Error> {
        let utc = self.tag.number == 23;
        self.time_digits_finish(rules, utc)?;
        let ber = rules == Rules::Ber;
        let (offset, negative) = match self.time_phase {
            3 => (0, false),
            0 if !utc & ber => (0, false),
            1 if !utc & ber & (self.fraction != 0) => (0, false),
            2 | 4 if ber & ((self.offset_digits == 4) | (!utc & (self.offset_digits == 2))) => {
                let (hours, minutes) = if self.offset_digits == 2 {
                    (self.offset, 0)
                } else {
                    (self.offset / 100, self.offset % 100)
                };
                if hours <= 23 && minutes <= 59 {
                    (
                        u64::from(hours) * 60 + u64::from(minutes),
                        self.time_phase == 4,
                    )
                } else {
                    return Err(Error::Time);
                }
            }
            _ => return Err(Error::Time),
        };
        self.calendar_finish(utc, offset, negative)
    }
    fn time_digits_finish(&self, rules: Rules, utc: bool) -> Result<(), Error> {
        let full = if utc { 12usize } else { 14 };
        if self.time_digits > full {
            return Err(Error::Time);
        }
        if !self.time_digits.is_multiple_of(2) {
            return Err(Error::Time);
        }
        if self.time_digits < 10 {
            return Err(Error::Time);
        }
        if rules == Rules::Der && self.time_digits != full {
            return Err(Error::Time);
        }
        Ok(())
    }
    /// The date and time the digits give, with the minutes and seconds BER
    /// may leave out counted as zero, checked against the calendar.
    fn calendar_finish(&self, utc: bool, offset: u64, negative: bool) -> Result<(), Error> {
        let full = if utc { 12 } else { 14 };
        let scale = match full - self.time_digits.min(full) {
            0 => 1,
            1 => 10,
            2 => 100,
            3 => 1000,
            _ => 10_000,
        };
        let Some(value) = self.time_value.checked_mul(scale) else {
            return Err(Error::Time);
        };
        let days = days_in_month(
            full_year(value / 10_000_000_000, utc),
            value / 100_000_000 % 100,
        )?;
        let day = value / 1_000_000 % 100;
        if day == 0 {
            return Err(Error::Time);
        }
        if day > days {
            return Err(Error::Time);
        }
        clock_finish(value % 1_000_000, day, days, utc, offset, negative)
    }
    fn finish(&self, rules: Rules) -> Result<(), Error> {
        if self.tag.class != Class::Universal {
            return Ok(());
        }
        match self.tag.number {
            1 => boolean_finish(self.count),
            2 | 10 => integer_finish(self.count),
            3 => bits_finish(self.count, self.first, self.last, rules),
            6 | 13 => oid_finish(self.count, self.continued),
            12 => text_finish(self.digits == 0),
            28 | 30 => text_finish((self.digits == 0) & !self.escape),
            23 | 24 => self.time_finish(rules),
            _ => Ok(()),
        }
    }
}
/// X.690 8.2.1, 11.1: one contents octet, and in DER 00 or FF.
const fn boolean_byte(count: usize, byte: u8, rules: Rules) -> Result<(), Error> {
    if count != 0 {
        return Err(Error::Boolean);
    }
    if matches!(rules, Rules::Der) & (byte != 0) & (byte != 255) {
        return Err(Error::Boolean);
    }
    Ok(())
}
const fn boolean_finish(count: usize) -> Result<(), Error> {
    if count != 1 {
        return Err(Error::Boolean);
    }
    Ok(())
}
/// X.690 8.3.2: the first octet and bit 8 of the second are neither all zero
/// nor all one.
const fn integer_byte(count: usize, first: u8, byte: u8) -> Result<(), Error> {
    if count != 1 {
        return Ok(());
    }
    if (first == 0) & (byte < 128) {
        return Err(Error::Integer);
    }
    if (first == 255) & (byte >= 128) {
        return Err(Error::Integer);
    }
    Ok(())
}
/// X.690 8.3.1: at least one contents octet.
const fn integer_finish(count: usize) -> Result<(), Error> {
    if count == 0 {
        return Err(Error::Integer);
    }
    Ok(())
}
/// X.690 8.6.2.2: the initial octet counts at most seven unused bits.
const fn bits_byte(count: usize, byte: u8) -> Result<(), Error> {
    if (count == 0) & (byte > 7) {
        return Err(Error::Bits);
    }
    Ok(())
}
/// X.690 8.6.2, 8.6.2.3, 11.2.1: an initial octet, zero when it is alone,
/// and in DER unused bits that are zero.
fn bits_finish(count: usize, first: u8, last: u8, rules: Rules) -> Result<(), Error> {
    if count == 0 {
        return Err(Error::Bits);
    }
    if (count == 1) & (first != 0) {
        return Err(Error::Bits);
    }
    if matches!(rules, Rules::Ber) {
        return Ok(());
    }
    if last & mask(first)? != 0 {
        return Err(Error::Bits);
    }
    Ok(())
}
/// X.690 8.19.2: at least one subidentifier, and the last one ends.
const fn oid_finish(count: usize, continued: bool) -> Result<(), Error> {
    if count == 0 {
        return Err(Error::Oid);
    }
    if continued {
        return Err(Error::Oid);
    }
    Ok(())
}
/// A character string contents octet that is or is not allowed.
const fn text_byte(allowed: bool) -> Result<(), Error> {
    if allowed {
        return Ok(());
    }
    Err(Error::Charset)
}
/// The end of character string contents, which is or is not complete.
const fn text_finish(complete: bool) -> Result<(), Error> {
    if complete {
        return Ok(());
    }
    Err(Error::Charset)
}
/// The time of day, `hhmmss`: hours to 23, minutes to 59, and seconds to 59,
/// or 60 for a positive leap second, which is 23:59:60 UTC on the last day
/// of a UTC month (ITU-R TF.460-6 Annex 1 2.2) and which `UTCTime` cannot
/// hold. `offset` is the magnitude of the BER time differential in minutes
/// (at most 1439); `negative` is true for `-HHMM` (local behind UTC).
const fn clock_finish(
    clock: u64,
    day: u64,
    days: u64,
    utc: bool,
    offset: u64,
    negative: bool,
) -> Result<(), Error> {
    let hour = clock / 10_000;
    let minute = clock / 100 % 100;
    let second = clock % 100;
    if hour > 23 {
        return Err(Error::Time);
    }
    if minute > 59 {
        return Err(Error::Time);
    }
    if second < 60 {
        return Ok(());
    }
    if utc | (second != 60) {
        return Err(Error::Time);
    }
    let local = hour * 60 + minute;
    if negative {
        let sum = local + offset;
        if sum < 1440 {
            if sum == 1439 && day == days {
                return Ok(());
            }
        } else if sum - 1440 == 1439 && day + 1 == days {
            return Ok(());
        }
    } else if local >= offset {
        if local - offset == 1439 && day == days {
            return Ok(());
        }
    } else if local + 1440 - offset == 1439 && day == 1 {
        return Ok(());
    }
    Err(Error::Time)
}
/// What a UTF-8 lead octet above 7F announces (ISO/IEC 10646 Annex D, RFC 3629
/// 3): the continuation octets to come, its payload bits, and the smallest code
/// point that many octets may carry.
const fn utf8_lead(byte: u8) -> Option<(u8, u32, u32)> {
    if (byte >= 194) & (byte <= 223) {
        return Some((1, (byte & 31) as u32, 128));
    }
    if (byte >= 224) & (byte <= 239) {
        return Some((2, (byte & 15) as u32, 2048));
    }
    if (byte >= 240) & (byte <= 244) {
        return Some((3, (byte & 7) as u32, 65536));
    }
    None
}
/// `UTCTime` writes two digits of the year: 50 to 99 are 1950 to 1999, 00 to 49 are 2000 to 2049.
const fn full_year(year: u64, utc: bool) -> u64 {
    if !utc {
        return year;
    }
    if year >= 50 { year + 1900 } else { year + 2000 }
}
/// Gregorian leap years (ISO 8601).
const fn leap_year(year: u64) -> bool {
    year.is_multiple_of(4) && (!year.is_multiple_of(100) || year.is_multiple_of(400))
}
const fn days_in_month(year: u64, month: u64) -> Result<u64, Error> {
    match month {
        1 | 3 | 5 | 7 | 8 | 10 | 12 => Ok(31),
        4 | 6 | 9 | 11 => Ok(30),
        2 => Ok(if leap_year(year) { 29 } else { 28 }),
        _ => Err(Error::Time),
    }
}
/// The unused bits of a final bit string octet: the low `unused` bits.
const fn mask(unused: u8) -> Result<u8, Error> {
    match unused {
        0 => Ok(0),
        1 => Ok(1),
        2 => Ok(3),
        3 => Ok(7),
        4 => Ok(15),
        5 => Ok(31),
        6 => Ok(63),
        7 => Ok(127),
        _ => Err(Error::Bits),
    }
}

#[derive(Clone, Copy, Debug)]
struct Open {
    tag: Tag,
    start: usize,
    end: Option<usize>,
    check: Check,
    ordered: bool,
    previous: Option<Tag>,
    unused: u8,
}
impl Open {
    const EMPTY: Self = Self {
        tag: Tag::NULL,
        start: 0,
        end: None,
        check: Check::new(Tag::NULL),
        ordered: false,
        previous: None,
        unused: 0,
    };
    /// Checks that this frame may hold a child with this tag, and records it.
    fn admit(&mut self, tag: Tag, rules: Rules) -> Result<(), Error> {
        if self.tag.string() {
            let expected = if self.tag.number == 3 { 3 } else { 4 };
            if tag.class != Class::Universal {
                return Err(Error::Unexpected);
            }
            if tag.number != expected {
                return Err(Error::Unexpected);
            }
            if (self.tag.number == 3) & (self.unused != 0) {
                return Err(Error::Bits);
            }
        }
        // X.680 8.6: universal, application, context-specific, private,
        // then by number; a repeated tag is out of order too.
        let out_of_order = match self.previous {
            Some(p) => {
                let before = p.class as u8;
                let after = tag.class as u8;
                (before > after) | ((before == after) & (p.number >= tag.number))
            }
            None => false,
        };
        if (rules == Rules::Der) & self.ordered & out_of_order {
            return Err(Error::SetOrder);
        }
        self.previous = Some(tag);
        Ok(())
    }
}
/// Incremental parser for one ASN.1 element and its children.
///
/// Use the universal tag number to constrain the outer element, or
/// use the default to accept any tag. The ordering flag selects DER SET ordering.
#[derive(Debug)]
pub struct Value<const UNIVERSAL: u32 = { u32::MAX }, const ORDERED: bool = false> {
    rules: Rules,
    header: GetHeader,
    open: [Open; MAX_DEPTH + 1],
    depth: usize,
    position: usize,
    given: bool,
    out: Option<Result<Fed<Event>, Error>>,
}
// Written out rather than derived, for the reason given at `GetHeader`'s.
impl<const UNIVERSAL: u32, const ORDERED: bool> Clone for Value<UNIVERSAL, ORDERED> {
    fn clone(&self) -> Self {
        Self {
            rules: self.rules,
            header: self.header.clone(),
            open: self.open,
            depth: self.depth,
            position: self.position,
            given: self.given,
            out: self.out,
        }
    }
}
/// Parser for a SET whose components are ordered by tag in DER.
pub type Set = Value<17, true>;
/// Parser for a SET OF without the SET tag-order check.
pub type SetOf = Value<17, false>;
impl<const UNIVERSAL: u32, const ORDERED: bool> Value<UNIVERSAL, ORDERED> {
    /// Creates a parser using the supplied encoding rules.
    #[must_use]
    pub const fn new(rules: Rules) -> Self {
        Self {
            rules,
            header: Header::parser(rules),
            open: [Open::EMPTY; MAX_DEPTH + 1],
            depth: 0,
            position: 0,
            given: false,
            out: None,
        }
    }
    /// Enables DER SET tag ordering for the innermost open element.
    ///
    /// # Errors
    ///
    /// Returns an error unless a SET is open and parsing its first child has yet to begin.
    pub fn order_set(&mut self) -> Result<(), Error> {
        let index = self.depth.checked_sub(1).ok_or(Error::Unexpected)?;
        let Some(frame) = self.open.get_mut(index) else {
            return Err(Error::TooDeep);
        };
        if frame.tag != Tag::SET || frame.previous.is_some() || self.header.octets != 0 {
            return Err(Error::Unexpected);
        }
        frame.ordered = true;
        Ok(())
    }
    fn bound(&self) -> usize {
        let mut bound = MAX_INPUT;
        let mut index = 0;
        while index < self.depth.min(self.open.len()) {
            if let Some(frame) = self.open.get(index)
                && let Some(end) = frame.end
            {
                bound = bound.min(end);
            }
            index += 1;
        }
        bound
    }
    fn close(&mut self) -> Result<Fed<Event>, Error> {
        self.depth = self.depth.checked_sub(1).ok_or(Error::Eoc)?;
        let frame = *self.open.get(self.depth).ok_or(Error::TooDeep)?;
        if !frame.tag.constructed || frame.tag.string() && frame.tag.number != 3 {
            frame.check.finish(self.rules)?;
        }
        if frame.tag == Tag::BIT_STRING {
            let mut index = 0;
            while index < self.depth.min(self.open.len()) {
                if let Some(parent) = self.open.get_mut(index)
                    && parent.tag == Tag::BIT_STRING.as_constructed()
                {
                    parent.unused = frame.check.first;
                }
                index += 1;
            }
        }
        let event = Event::End {
            tag: frame.tag,
            span: Span {
                start: frame.start,
                end: self.position,
            },
            depth: self.depth,
        };
        self.given = self.depth == 0;
        Ok(if self.given {
            Fed::Last(event)
        } else {
            Fed::More(event)
        })
    }
    fn ends_here(&self) -> bool {
        if self.header.octets != 0 {
            return false;
        }
        let Some(index) = self.depth.checked_sub(1) else {
            return false;
        };
        let Some(frame) = self.open.get(index) else {
            return false;
        };
        match frame.end {
            Some(end) => end == self.position,
            None => false,
        }
    }

    pub(crate) fn pending(&mut self) -> Result<Option<Fed<Event>>, Error> {
        if self.given {
            return Ok(None);
        }
        if self.ends_here() {
            return match self.close() {
                Ok(value) => Ok(Some(value)),
                Err(error) => Err(error),
            };
        }
        if self.position >= self.bound() {
            return Err(if self.position == MAX_INPUT {
                Error::TooLong
            } else {
                Error::Truncated
            });
        }
        Ok(None)
    }
    fn advance_byte(&mut self, byte: u8) -> Result<Option<Fed<Event>>, Error> {
        if self.given {
            return Ok(None);
        }
        if self.position >= self.bound() {
            return Err(Error::Truncated);
        }
        let start_byte = self.position;
        self.position = self.position.checked_add(1).ok_or(Error::TooLong)?;
        if let Some(top) = self.depth.checked_sub(1)
            && !self.open.get(top).ok_or(Error::TooDeep)?.tag.constructed
        {
            self.contents_byte(byte, top)?;
            return Ok(Some(Fed::More(Event::Contents(Span {
                start: start_byte,
                end: self.position,
            }))));
        }
        self.header_byte(byte)
    }
    fn contents_byte(&mut self, byte: u8, top: usize) -> Result<(), Error> {
        let Some(frame) = self.open.get_mut(top) else {
            return Err(Error::TooDeep);
        };
        frame.check.feed(byte, self.rules);
        frame.check.result?;
        let mut at = 0usize;
        let mut result = Ok(());
        while at < top && result.is_ok() {
            if let Some(parent) = self.open.get_mut(at)
                && parent.tag.string()
                && parent.tag.number != 3
            {
                parent.check.feed(byte, self.rules);
                result = parent.check.result;
            }
            at = at.saturating_add(1);
        }
        result?;
        Ok(())
    }
    fn header_byte(&mut self, byte: u8) -> Result<Option<Fed<Event>>, Error> {
        self.header.byte(byte);
        let Some(found) = self.header.next() else {
            return Ok(None);
        };
        let header = match found {
            Ok(fed) => fed.found(),
            Err(error) => return Err(error),
        };
        let start = self
            .position
            .checked_sub(self.header.octets)
            .ok_or(Error::Truncated)?;
        let header_len = self.header.octets;
        self.header.reset();
        self.start_header(header, start, header_len)
    }
    /// Where contents of this length that start here end, if the length is definite.
    fn contents_end(&self, length: Length) -> Result<Option<usize>, Error> {
        let Length::Definite(n) = length else {
            return Ok(None);
        };
        let end = self.position.checked_add(n).ok_or(Error::TooLong)?;
        if end > MAX_INPUT {
            return Err(Error::TooLong);
        }
        if end > self.bound() {
            return Err(Error::Truncated);
        }
        Ok(Some(end))
    }
    /// Lets the innermost open frame, if any, check and record a child with this tag.
    fn admit(&mut self, tag: Tag) -> Result<(), Error> {
        let Some(top) = self.depth.checked_sub(1) else {
            return Ok(());
        };
        let Some(parent) = self.open.get_mut(top) else {
            return Err(Error::TooDeep);
        };
        parent.admit(tag, self.rules)
    }
    fn start_header(
        &mut self,
        header: Header,
        start: usize,
        header_len: usize,
    ) -> Result<Option<Fed<Event>>, Error> {
        if (header.tag.class == Class::Universal) & (header.tag.number == 0) {
            let frame = self
                .open
                .get(self.depth.checked_sub(1).ok_or(Error::Eoc)?)
                .ok_or(Error::Eoc)?;
            if header.tag.constructed {
                return Err(Error::Eoc);
            }
            if header.length != Length::Definite(0) {
                return Err(Error::Eoc);
            }
            if header_len != 2 {
                return Err(Error::Eoc);
            }
            if frame.end.is_some() {
                return Err(Error::Eoc);
            }
            return match self.close() {
                Ok(value) => Ok(Some(value)),
                Err(error) => Err(error),
            };
        }
        header.tag.check(self.rules)?;
        if (self.depth == 0)
            & (UNIVERSAL != u32::MAX)
            & ((header.tag.class != Class::Universal) | (header.tag.number != UNIVERSAL))
        {
            return Err(Error::Unexpected);
        }
        let end = self.contents_end(header.length)?;
        if header.tag.constructed & (self.depth >= MAX_DEPTH) {
            return Err(Error::TooDeep);
        }
        self.admit(header.tag)?;
        let ordered = (self.depth == 0) & ORDERED;
        let check = Check::new(header.tag);
        let open = Open {
            tag: header.tag,
            start,
            end,
            check,
            ordered,
            previous: None,
            unused: 0,
        };
        let Some(slot) = self.open.get_mut(self.depth) else {
            return Err(Error::TooDeep);
        };
        *slot = open;
        let event = Event::Header {
            header,
            span: Span {
                start,
                end: self.position,
            },
            depth: self.depth,
        };
        self.depth = self.depth.checked_add(1).ok_or(Error::TooDeep)?;
        Ok(Some(Fed::More(event)))
    }
    fn validate(&mut self, input: &[u8]) -> Result<(), Error> {
        let mut piece = Piece::new(Borrowed(input));
        let mut done = false;
        let mut result = Ok(());
        while !done && result.is_ok() {
            if self.given {
                result = if piece.is_empty() {
                    Ok(())
                } else {
                    Err(Error::Unexpected)
                };
                done = true;
            } else {
                let progress = self.feed(&mut piece);
                match self.next() {
                    Some(out) => result = out.map(|_| ()),
                    None => done = !progress,
                }
            }
        }
        result
    }
    /// Validates the element with this parser and creates an incremental emitter.
    ///
    /// # Errors
    ///
    /// Returns an error if the tag, length, or contents violate the selected rules or parser constraints.
    pub fn emitter(element: Element<'_>, rules: Rules) -> Result<PutElement<'_>, Error> {
        let header = Header {
            tag: element.tag,
            length: if element.indefinite {
                Length::Indefinite
            } else {
                Length::Definite(element.contents.len())
            },
        }
        .emitter(rules)?;
        let mut parser = Self::new(rules);
        parser.validate(header.bytes.get(..header.len).ok_or(Error::TooLong)?)?;
        parser.validate(element.contents)?;
        if element.indefinite {
            parser.validate(&[0, 0])?;
        }
        parser.end()?;
        if !parser.given {
            return Err(Error::Truncated);
        }
        Ok(PutElement {
            header,
            contents: PutBytes::new(element.contents),
            ending: PutBytes::new(if element.indefinite { &[0, 0] } else { &[] }),
        })
    }
}
impl<const U: u32, const O: bool> Bytewise for Value<U, O> {
    fn full(&self) -> bool {
        self.given || self.out.is_some() || self.ends_here() || self.position >= self.bound()
    }

    fn byte(&mut self, byte: u8) {
        if self.full() {
            return;
        }
        self.out = match self.advance_byte(byte) {
            Ok(None) => None,
            Ok(Some(event)) => Some(Ok(event)),
            Err(error) => {
                self.given = true;
                Some(Err(error))
            }
        };
    }
}

impl<const U: u32, const O: bool> Parse for Value<U, O> {
    type Out = Event;
    type Error = Error;
    fn next(&mut self) -> Option<Result<Fed<Event>, Error>> {
        if self.out.is_none() && !self.given {
            self.out = match self.pending() {
                Ok(Some(event)) => Some(Ok(event)),
                Ok(None) => None,
                Err(error) => {
                    self.given = true;
                    Some(Err(error))
                }
            };
        }
        self.out.take()
    }
    fn end(&mut self) -> Result<(), Error> {
        if self.given || self.position == 0 {
            Ok(())
        } else {
            Err(Error::Truncated)
        }
    }
    fn reset(&mut self) {
        *self = Self::new(self.rules);
    }
    fn show<V: View>(&self, event: &Event, place: Place<'_>, view: &mut V) {
        match *event {
            Event::Header {
                header,
                span,
                depth,
            } => {
                let span = place.span(span);
                let end = match header.length {
                    Length::Definite(n) => span.end.saturating_add(n),
                    Length::Indefinite => place.at.end,
                };
                view.open(
                    Name::Nth(depth),
                    Span {
                        start: span.start,
                        end,
                    },
                );
                view.field(Name::Is("header"), span, place.bytes(span));
            }
            Event::Contents(span) => {
                let at = place.span(span);
                view.field(Name::Is("contents"), at, place.bytes(at));
            }
            Event::End { .. } => view.close(),
        }
    }
}

/// ASN.1 element ready to validate and emit from borrowed contents.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Element<'a> {
    /// Identifier to emit.
    pub tag: Tag,
    /// Encoded contents excluding the header and any end-of-contents marker.
    pub contents: &'a [u8],
    /// Whether to use indefinite length and append an end-of-contents marker.
    pub indefinite: bool,
}
impl<'a> Element<'a> {
    /// Validates and prepares the element for incremental emission.
    ///
    /// # Errors
    ///
    /// Returns an error if the element violates the selected encoding rules.
    pub fn emitter(self, rules: Rules) -> Result<PutElement<'a>, Error> {
        Value::<{ u32::MAX }>::emitter(self, rules)
    }
}
/// Incremental emitter for a complete ASN.1 element.
#[derive(Clone, Debug)]
pub struct PutElement<'a> {
    header: PutHeader,
    contents: PutBytes<'a>,
    ending: PutBytes<'a>,
}
impl Emit for PutElement<'_> {
    fn emit(&mut self, out: &mut [u8]) -> (usize, bool) {
        let (head, done) = self.header.emit(out);
        if !done {
            return (head, false);
        }
        let (body, done) = self.contents.emit(room(out, head));
        let written = head.saturating_add(body);
        if !done {
            return (written, false);
        }
        let (end, done) = self.ending.emit(room(out, written));
        (written.saturating_add(end), done)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::drive::{emit_in, run, same_however_cut, same_in_any_room};
    use der::{Decode, Encode};
    use std::vec::Vec;

    fn element(tag: Tag, contents: &[u8]) -> Element<'_> {
        Element {
            tag,
            contents,
            indefinite: false,
        }
    }
    fn roundtrip(value: Element<'_>, rules: Rules) -> Result<Vec<u8>, Error> {
        let wire = emit_in(value.emitter(rules)?, 7);
        let events = run(Value::<{ u32::MAX }>::new(rules), &[&wire])?;
        let mut stack = Vec::new();
        for event in events {
            match event.found() {
                Event::Header {
                    header,
                    span,
                    depth,
                } => {
                    assert_eq!(depth, stack.len());
                    stack.push((header, span));
                }
                Event::Contents(span) => {
                    assert!(span.of(&wire).is_some());
                }
                Event::End { tag, span, depth } => {
                    let (header, head) = stack.pop().ok_or(Error::Unexpected)?;
                    assert_eq!(stack.len(), depth);
                    assert_eq!(header.tag, tag);
                    assert_eq!(head.start, span.start);
                    if let Length::Definite(n) = header.length {
                        assert_eq!(span.end.checked_sub(head.end), Some(n));
                    }
                    if depth == 0 {
                        let end = if value.indefinite {
                            span.end.checked_sub(2).ok_or(Error::Truncated)?
                        } else {
                            span.end
                        };
                        assert_eq!(wire.get(head.end..end), Some(value.contents));
                    }
                }
            }
        }
        assert_eq!(stack, []);
        for cut in 0..=wire.len() {
            let pieces: [&[u8]; 2] = wire.split_at(cut).into();
            assert_eq!(
                run(Value::<{ u32::MAX }>::new(rules), &pieces)?,
                run(Value::<{ u32::MAX }>::new(rules), &[&wire])?
            );
        }
        Ok(wire)
    }
    fn refused(value: Element<'_>, rules: Rules) -> Result<(), Error> {
        assert!(value.emitter(rules).is_err());
        let mut wire = emit_in(
            Header {
                tag: value.tag,
                length: if value.indefinite {
                    Length::Indefinite
                } else {
                    Length::Definite(value.contents.len())
                },
            }
            .emitter(Rules::Ber)?,
            1,
        );
        wire.extend_from_slice(value.contents);
        if value.indefinite {
            wire.extend_from_slice(&[0, 0]);
        }
        for cut in 0..=wire.len() {
            let pieces: [&[u8]; 2] = wire.split_at(cut).into();
            assert!(run(Value::<{ u32::MAX }>::new(rules), &pieces).is_err());
        }
        Ok(())
    }
    #[test]
    fn header_lengths_take_any_usize() -> Result<(), Error> {
        // X.690 8.1.3.5 sets no limit on a definite length but the 126
        // subsequent octets; the reader takes every length a usize holds.
        let header = |length| Header {
            tag: Tag::OCTET_STRING,
            length: Length::Definite(length),
        };
        let found = same_however_cut(|| Header::parser(Rules::Der), &[4, 131, 16, 0, 1])?;
        assert_eq!(found, [Fed::Last(header(MAX_INPUT + 1))]);
        let mut wire = vec![4, 0x88];
        wire.extend_from_slice(&usize::MAX.to_be_bytes());
        if usize::BITS == 64 {
            let found = same_however_cut(|| Header::parser(Rules::Der), &wire)?;
            assert_eq!(found, [Fed::Last(header(usize::MAX))]);
        }
        let mut wire = vec![4, 0xFE, 1];
        wire.extend_from_slice(&[0; 125]);
        assert_eq!(
            same_however_cut(|| Header::parser(Rules::Der), &wire),
            Err(Error::TooLong)
        );
        Ok(())
    }
    #[test]
    fn headers_roundtrip_all_classes_and_widths() -> Result<(), Error> {
        for class in [
            Class::Universal,
            Class::Application,
            Class::ContextSpecific,
            Class::Private,
        ] {
            for number in [0, 30, 31, 127, 128, 16384, u32::MAX] {
                for constructed in [false, true] {
                    for length in [
                        Length::Definite(0),
                        Length::Definite(127),
                        Length::Definite(128),
                        Length::Definite(MAX_INPUT),
                        Length::Definite(MAX_INPUT + 1),
                        Length::Definite(usize::MAX),
                        Length::Indefinite,
                    ] {
                        for rules in [Rules::Ber, Rules::Der] {
                            let header = Header {
                                tag: Tag {
                                    class,
                                    constructed,
                                    number,
                                },
                                length,
                            };
                            if length == Length::Indefinite && (!constructed || rules == Rules::Der)
                            {
                                assert!(header.emitter(rules).is_err());
                                continue;
                            }
                            let emitter = header.emitter(rules)?;
                            let bytes = same_in_any_room(|| emitter.clone());
                            let parsed = same_however_cut(|| Header::parser(rules), &bytes)?;
                            assert!(parsed.iter().all(|fed| *fed == Fed::Last(header)));
                        }
                    }
                }
            }
        }
        Ok(())
    }
    #[test]
    fn tags_lengths_ancestors_and_end_markers_are_checked() -> Result<(), Error> {
        for bytes in [
            &[31, 128, 31, 0][..],
            &[31, 30, 0],
            &[31, 144, 128, 128, 128, 0, 0],
            &[4, 255],
            &[4, 133],
            &[4, 132, 255, 255, 255, 255],
            &[4, 128, 0, 0],
            &[0, 0],
            &[32, 0],
            &[48, 2, 0, 0],
            &[48, 128, 0, 129, 0],
            &[48, 128, 32, 0],
            &[48, 128, 0, 1, 0],
            &[48, 2, 4, 1, 9],
            &[48, 1, 4, 0],
            &[48, 4, 48, 128, 0, 129, 0],
            &[48, 4, 48, 128, 4, 0, 0, 0],
        ] {
            assert!(run(Value::<{ u32::MAX }>::new(Rules::Ber), &[bytes]).is_err());
        }
        for bytes in [&[4, 129, 1, 9][..], &[4, 130, 0, 1, 9], &[4, 129, 0]] {
            assert!(run(Value::<{ u32::MAX }>::new(Rules::Ber), &[bytes]).is_ok());
            assert!(run(Value::<{ u32::MAX }>::new(Rules::Der), &[bytes]).is_err());
        }
        for number in [31, 128, 65536, u32::MAX] {
            roundtrip(element(Tag::context(number), &[9, 8, 7]), Rules::Der)?;
        }
        let child = roundtrip(element(Tag::NULL, &[]), Rules::Der)?;
        roundtrip(
            Element {
                tag: Tag::SEQUENCE,
                contents: &child,
                indefinite: true,
            },
            Rules::Ber,
        )?;
        Ok(())
    }
    #[test]
    fn scalar_forms_and_padding_follow_the_encoding_rules() -> Result<(), Error> {
        for rules in [Rules::Ber, Rules::Der] {
            for bytes in [&[][..], &[0, 0]] {
                refused(element(Tag::BOOLEAN, bytes), rules)?;
            }
            for bytes in [&[][..], &[0, 0], &[0, 127], &[255, 128], &[255, 255]] {
                refused(element(Tag::INTEGER, bytes), rules)?;
                refused(element(Tag::ENUMERATED, bytes), rules)?;
            }
            refused(element(Tag::NULL, &[0]), rules)?;
            for tag in [
                Tag::BOOLEAN,
                Tag::INTEGER,
                Tag::ENUMERATED,
                Tag::NULL,
                Tag::OID,
            ] {
                refused(element(tag.as_constructed(), &[]), rules)?;
            }
            for tag in [Tag::universal(16), Tag::universal(17)] {
                refused(element(tag, &[]), rules)?;
            }
            for bytes in [&[][..], &[1], &[8], &[8, 0]] {
                refused(element(Tag::BIT_STRING, bytes), rules)?;
            }
        }
        for byte in 1..255 {
            let wire = roundtrip(element(Tag::BOOLEAN, &[byte]), Rules::Ber)?;
            assert_ne!(wire, []);
            refused(element(Tag::BOOLEAN, &[byte]), Rules::Der)?;
        }
        for unused in 1..=7 {
            roundtrip(element(Tag::BIT_STRING, &[unused, 255]), Rules::Ber)?;
            refused(element(Tag::BIT_STRING, &[unused, 255]), Rules::Der)?;
        }
        for number in [i128::MIN, -129, -1, 0, 1, 128, i128::MAX] {
            let independent = number.to_der().map_err(|_| Error::Integer)?;
            assert!(run(Value::<2>::new(Rules::Der), &[&independent]).is_ok());
            let canonical = i128::from_der(&independent).map_err(|_| Error::Integer)?;
            assert_eq!(canonical, number);
        }
        Ok(())
    }
    #[test]
    fn only_the_final_constructed_bit_segment_can_have_padding() -> Result<(), Error> {
        let full = emit_in(element(Tag::BIT_STRING, &[0, 255]).emitter(Rules::Ber)?, 1);
        let padded = emit_in(element(Tag::BIT_STRING, &[3, 248]).emitter(Rules::Ber)?, 1);
        let valid = [full.as_slice(), &padded].concat();
        for indefinite in [false, true] {
            roundtrip(
                Element {
                    tag: Tag::BIT_STRING.as_constructed(),
                    contents: &valid,
                    indefinite,
                },
                Rules::Ber,
            )?;
        }
        for after in [full.as_slice(), &[35, 0]] {
            refused(
                element(
                    Tag::BIT_STRING.as_constructed(),
                    &[padded.as_slice(), after].concat(),
                ),
                Rules::Ber,
            )?;
        }
        let nested = emit_in(
            element(Tag::BIT_STRING.as_constructed(), &padded).emitter(Rules::Ber)?,
            1,
        );
        refused(
            element(Tag::BIT_STRING.as_constructed(), &[nested, full].concat()),
            Rules::Ber,
        )?;
        refused(
            element(Tag::BIT_STRING.as_constructed(), &[4, 0]),
            Rules::Ber,
        )?;
        Ok(())
    }
    #[test]
    fn oid_arcs_are_minimal_and_complete() -> Result<(), Error> {
        for bytes in [&[][..], &[128, 0], &[42, 128, 0], &[42, 129], &[255; 20]] {
            refused(element(Tag::OID, bytes), Rules::Ber)?;
        }
        // X.690 8.19 sets no limit on the number of subidentifiers.
        roundtrip(element(Tag::OID, &[42; 4096]), Rules::Der)?;
        let mut largest = emit_in(
            fictionet_codec::ber::PutBase128::new(u128::MAX, u128::MAX).map_err(|_| Error::Oid)?,
            1,
        );
        largest.push(1);
        roundtrip(element(Tag::OID, &largest), Rules::Der)?;
        for text in [
            "2.5.4.3",
            "1.2.840.113549.1.1.11",
            "1.2.840.10045.4.3.2",
            "2.5.29.17",
        ] {
            let oid = der::asn1::ObjectIdentifier::new(text).map_err(|_| Error::Oid)?;
            let wire = roundtrip(element(Tag::OID, oid.as_bytes()), Rules::Der)?;
            assert_eq!(
                der::asn1::ObjectIdentifier::from_der(&wire).map_err(|_| Error::Oid)?,
                oid
            );
        }
        Ok(())
    }
    #[test]
    fn character_repertoires_codepoints_and_segmented_text_are_validated() -> Result<(), Error> {
        for (tag, bytes) in [
            (Tag::UTF8_STRING, &[192, 128][..]),
            (Tag::UTF8_STRING, &[237, 160, 128]),
            (Tag::UTF8_STRING, &[244, 144, 128, 128]),
            (Tag::UTF8_STRING, &[226, 130]),
            (Tag::NUMERIC_STRING, b"1+"),
            (Tag::PRINTABLE_STRING, b"a@b"),
            (Tag::IA5_STRING, &[128]),
            (Tag::VISIBLE_STRING, &[31]),
            (Tag::VISIBLE_STRING, &[127]),
            (Tag::BMP_STRING, &[0]),
            (Tag::BMP_STRING, &[216, 0]),
            (Tag::UNIVERSAL_STRING, &[0, 0, 0]),
            (Tag::UNIVERSAL_STRING, &[0, 17, 0, 0]),
        ] {
            for rules in [Rules::Ber, Rules::Der] {
                refused(element(tag, bytes), rules)?;
            }
        }
        for tag in [Tag::BMP_STRING, Tag::UNIVERSAL_STRING] {
            let width = if tag == Tag::BMP_STRING { 2 } else { 4 };
            for codes in [
                &[14][..],
                &[15],
                &[142],
                &[143],
                &[27],
                &[27, 32],
                &[27, 78],
                &[27, 126],
            ] {
                let mut bytes = Vec::new();
                for code in codes {
                    let value = u32::to_be_bytes(*code);
                    bytes.extend_from_slice(
                        value
                            .get(4usize.saturating_sub(width)..)
                            .ok_or(Error::Charset)?,
                    );
                }
                refused(element(tag, &bytes), Rules::Der)?;
            }
        }
        for (tag, bytes) in [
            (Tag::UTF8_STRING, "€𐀀".as_bytes()),
            (Tag::BMP_STRING, &[32, 172][..]),
            (Tag::UNIVERSAL_STRING, &[0, 1, 0, 0]),
            (Tag::UTC_TIME, b"240229120000Z"),
            (Tag::GENERALIZED_TIME, b"20240229120000Z"),
        ] {
            for cut in 0..=bytes.len() {
                let (a, b) = bytes.split_at(cut);
                let segments = [
                    emit_in(element(Tag::OCTET_STRING, a).emitter(Rules::Ber)?, 1),
                    emit_in(element(Tag::OCTET_STRING, b).emitter(Rules::Ber)?, 1),
                ]
                .concat();
                roundtrip(element(tag.as_constructed(), &segments), Rules::Ber)?;
            }
        }
        refused(
            element(Tag::UTF8_STRING.as_constructed(), &[4, 1, 226]),
            Rules::Ber,
        )?;
        refused(
            element(Tag::NUMERIC_STRING.as_constructed(), &[4, 1, b'x']),
            Rules::Ber,
        )?;
        Ok(())
    }
    #[test]
    fn text_holds_no_escape_sequences_and_arcs_have_no_size_limit() -> Result<(), Error> {
        for tag in [Tag::IA5_STRING, Tag::UTF8_STRING] {
            for bytes in [&[27, b'(', b'B'][..], &[27, b'B'], &[27, 0, b'$', 0, b'B']] {
                for rules in [Rules::Ber, Rules::Der] {
                    refused(element(tag, bytes), rules)?;
                }
            }
            for bytes in [
                &[27][..],
                &[27, 1, b'B'],
                &[b'a', 27, 27],
                &[27, 0xC2, 0x80],
            ] {
                if tag == Tag::IA5_STRING && bytes.iter().any(|b| *b >= 128) {
                    continue;
                }
                roundtrip(element(tag, bytes), Rules::Der)?;
            }
        }
        for number in [15, 37, 1000] {
            for rules in [Rules::Ber, Rules::Der] {
                refused(element(Tag::universal(number), &[]), rules)?;
            }
        }
        // U+0378 is a scalar value ISO/IEC 10646:2003 does not allocate.
        for (tag, bytes) in [
            (Tag::UTF8_STRING, &[0xCD, 0xB8][..]),
            (Tag::BMP_STRING, &[0x03, 0x78]),
            (Tag::UNIVERSAL_STRING, &[0, 0, 0x03, 0x78]),
        ] {
            refused(element(tag, bytes), Rules::Der)?;
        }
        let mut long = std::vec![0x81; 30];
        long.push(1);
        roundtrip(element(Tag::OID, &long), Rules::Der)?;
        Ok(())
    }
    #[test]
    fn times_have_real_dates_offsets_and_minimal_der_fractions() -> Result<(), Error> {
        for text in [
            &b"230229120000Z"[..],
            b"240230120000Z",
            b"240200120000Z",
            b"241301120000Z",
            b"240229240000Z",
            b"240229126000Z",
            b"240229120060Z",
            b"240229120000+2400",
            b"240229120000+0060",
            b"2402291200",
            b"24a229120000Z",
        ] {
            refused(element(Tag::UTC_TIME, text), Rules::Ber)?;
        }
        for text in [
            &b"19000229120000Z"[..],
            b"20240001120000Z",
            b"20240100120000Z",
            b"20240101240000Z",
            b"20240101120061Z",
            b"20240101120000+24",
            b"20240101120000+0060",
            b"20240101120000+000000",
            b"20240229120000.Z",
            b"20240229120000,",
            b"20240229120000Zx",
            b"20240629235960Z",
            b"20240630225960Z",
            b"20240630235860Z",
        ] {
            refused(element(Tag::GENERALIZED_TIME, text), Rules::Ber)?;
        }
        for text in [
            &b"2024022912"[..],
            b"202402291200+01",
            b"20240229120000,1Z",
            b"20240229120000.120Z",
            b"2024022912.1",
            b"20240229120000+0130",
        ] {
            roundtrip(element(Tag::GENERALIZED_TIME, text), Rules::Ber)?;
            refused(element(Tag::GENERALIZED_TIME, text), Rules::Der)?;
        }
        for text in [
            &b"20000229120000Z"[..],
            b"20240630235960Z",
            b"20240229120000.123Z",
        ] {
            roundtrip(element(Tag::GENERALIZED_TIME, text), Rules::Der)?;
        }
        // X.680 46.3: a fraction of a second to any degree of accuracy.
        let long = [&b"20240229120000."[..], &[b'1'; 200], b"Z"].concat();
        roundtrip(element(Tag::GENERALIZED_TIME, &long), Rules::Der)?;
        Ok(())
    }
    #[test]
    fn sets_have_schema_selected_order_and_truncation_never_completes() -> Result<(), Error> {
        let a = emit_in(element(Tag::INTEGER, &[1]).emitter(Rules::Der)?, 1);
        let b = emit_in(element(Tag::NULL, &[]).emitter(Rules::Der)?, 1);
        let unsorted = [b, a].concat();
        let wire = emit_in(element(Tag::SET, &unsorted).emitter(Rules::Der)?, 1);
        assert!(run(Set::new(Rules::Der), &[&wire]).is_err());
        assert!(same_however_cut(|| SetOf::new(Rules::Der), &wire).is_ok());
        for cut in 1..wire.len() {
            assert!(
                run(
                    SetOf::new(Rules::Der),
                    &[wire.get(..cut).ok_or(Error::Truncated)?]
                )
                .is_err()
            );
        }
        let mut nested = Vec::new();
        for _ in 0..=MAX_DEPTH {
            nested = [
                emit_in(
                    Header {
                        tag: Tag::SEQUENCE,
                        length: Length::Definite(nested.len()),
                    }
                    .emitter(Rules::Der)?,
                    1,
                ),
                nested,
            ]
            .concat();
        }
        assert!(run(Value::<{ u32::MAX }>::new(Rules::Der), &[&nested]).is_err());
        Ok(())
    }
    #[test]
    fn nested_set_order_is_selected_before_its_children_are_read() -> Result<(), Error> {
        let first = emit_in(element(Tag::NULL, &[]).emitter(Rules::Der)?, 1);
        let second = emit_in(element(Tag::INTEGER, &[1]).emitter(Rules::Der)?, 1);
        let set = emit_in(
            element(Tag::SET, &[first, second].concat()).emitter(Rules::Der)?,
            1,
        );
        let wire = emit_in(element(Tag::SEQUENCE, &set).emitter(Rules::Der)?, 1);
        let mut parser = Value::<16>::new(Rules::Der);
        let mut piece = Piece::new(wire.as_slice());
        loop {
            assert!(parser.feed(&mut piece));
            let event = parser.next().ok_or(Error::Unexpected)??;
            if matches!(
                event.found(),
                Event::Header {
                    header: Header { tag: Tag::SET, .. },
                    ..
                }
            ) {
                parser.order_set()?;
                break;
            }
        }
        let mut rejected = false;
        loop {
            let progress = parser.feed(&mut piece);
            let mut emitted = false;
            while let Some(out) = parser.next() {
                emitted = true;
                rejected |= out.is_err();
            }
            if rejected || (!progress && !emitted) {
                break;
            }
        }
        assert!(rejected);
        Ok(())
    }
    #[test]
    fn utf8_validation_agrees_with_rust_and_errors_do_not_depend_on_cuts() {
        let mut seed = 23u32;
        for length in 0..64 {
            for _ in 0..8 {
                let mut bytes = Vec::new();
                for _ in 0..length {
                    seed = seed.wrapping_mul(1_664_525).wrapping_add(1_013_904_223);
                    bytes.push((seed >> 24) as u8);
                }
                let ours = element(Tag::UTF8_STRING, &bytes).emitter(Rules::Der);
                assert_eq!(ours.is_ok(), core::str::from_utf8(&bytes).is_ok());
            }
        }
        for rules in [Rules::Ber, Rules::Der] {
            for bytes in [
                &[48, 3, 4, 2, 7][..],
                &[12, 2, 226, 130],
                &[6, 1, 129],
                &[3, 2, 7, 1],
            ] {
                let whole = run(Value::<{ u32::MAX }>::new(rules), &[bytes]);
                for cut in 0..=bytes.len() {
                    let pieces: [&[u8]; 2] = bytes.split_at(cut).into();
                    assert_eq!(run(Value::<{ u32::MAX }>::new(rules), &pieces), whole);
                }
            }
        }
    }
    #[test]
    fn ber_leap_seconds_follow_utc_after_time_differential() -> Result<(), Error> {
        for text in [
            &b"20161231185960-0500"[..],
            b"20161231185960-05",
            b"20161231185960.5-0500",
            b"20161231202960-0330",
            b"20170101005960+0100",
            b"20170101052960+0530",
            b"20160301005960+0100",
            b"20170301005960+0100",
            b"20170228195960-0400",
            b"20161231235960+0000",
            b"20161231235960-0000",
        ] {
            roundtrip(element(Tag::GENERALIZED_TIME, text), Rules::Ber)?;
            refused(element(Tag::GENERALIZED_TIME, text), Rules::Der)?;
        }
        for text in [
            &b"20161231235960+0500"[..],
            b"20161231235960-0500",
            b"20170102005960+0100",
            b"20170101053060+0530",
            b"20160228195960-0400",
            b"20160229005960+0100",
            b"20161230235960-0100",
        ] {
            assert_eq!(
                element(Tag::GENERALIZED_TIME, text)
                    .emitter(Rules::Ber)
                    .err(),
                Some(Error::Time)
            );
            refused(element(Tag::GENERALIZED_TIME, text), Rules::Ber)?;
        }
        refused(element(Tag::UTC_TIME, b"161231185960-0500"), Rules::Ber)?;
        Ok(())
    }
    #[test]
    fn universal_encoding_forms_and_relative_oid_arcs_are_checked() -> Result<(), Error> {
        let real = Tag::universal(9);
        let relative_oid = Tag::universal(13);
        let external = Tag::universal(8);
        let embedded_pdv = Tag::universal(11);
        for rules in [Rules::Ber, Rules::Der] {
            for tag in [real.as_constructed(), relative_oid.as_constructed()] {
                assert_eq!(
                    element(tag, &[]).emitter(rules).err(),
                    Some(Error::Constructed)
                );
                refused(element(tag, &[]), rules)?;
            }
            for tag in [external, embedded_pdv] {
                assert_eq!(
                    element(tag, &[]).emitter(rules).err(),
                    Some(Error::Primitive)
                );
                refused(element(tag, &[]), rules)?;
            }
            roundtrip(element(real, &[]), rules)?;
            roundtrip(element(external.as_constructed(), &[]), rules)?;
            roundtrip(element(embedded_pdv.as_constructed(), &[]), rules)?;
            for bad in [
                &[][..],
                &[0x80],
                &[0x80, 0x00],
                &[0x01, 0x80, 0x00],
                &[0x01, 0x81],
            ] {
                assert_eq!(
                    element(relative_oid, bad).emitter(rules).err(),
                    Some(Error::Oid)
                );
                refused(element(relative_oid, bad), rules)?;
            }
            for good in [&[0x00][..], &[0x01, 0x81, 0x00], &[0x85, 0x47, 0x02]] {
                roundtrip(element(relative_oid, good), rules)?;
            }
        }
        Ok(())
    }
}
