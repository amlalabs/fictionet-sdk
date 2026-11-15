//! ASN.1 BER and DER elements: identifiers, lengths, BOOLEAN, INTEGER,
//! ENUMERATED, NULL, BIT STRING, OCTET STRING, OBJECT IDENTIFIER,
//! character strings, UTCTime, GeneralizedTime, SEQUENCE, SET, SET OF,
//! and application, context-specific and private values. Follows ITU-T
//! X.690 (02/2021) and the character and time types of X.680.
//!
//! [`Value`] gives headers, payload spans and ends in transmission order.
//! Header and end spans count from the start of the element; payload
//! spans count from the input of the call that gave them. No payload is
//! retained. BER constructed strings give their segments, without joining
//! or decoding them into owned text. Character validation crosses segments.
//!
//! [`Set`] and [`SetOf`] are separate parser types. DER SET checks ascending,
//! distinct tags. SET OF sort order is not checked, as webpki does not check
//! it. A schema decides which interpretation a nested tag 17 has: call
//! [`Value::order_set`] immediately after its header for a SET. Otherwise
//! its children retain their order without an ordering check.
//!
//! [`Element`] borrows content octets and creates an [`Emit`] after checking
//! them with the same parser. Lengths are derived from those octets. The
//! caller supplies constructed contents in their intended order.

use fictionet_codec::view::{Name, Place, Value as ViewValue, View};

use fictionet_codec::ber::{Base128, Extent, Length as GetLength};
use fictionet_codec::emit::{PutBytes, room};
use fictionet_codec::parse::{Span, rest};
use fictionet_codec::{Emit, Fed, Parse};

/// The maximum size of an element, including its header and any end marker.
pub const MAX_INPUT: usize = 1 << 20;
/// The maximum depth, with a root at depth zero.
pub const MAX_DEPTH: usize = 32;
/// The maximum octets following a long-form length's first octet.
pub const MAX_LENGTH_OCTETS: usize = 4;
/// The maximum content length of an object identifier.
pub const MAX_OID_LEN: usize = 255;
/// The maximum content length of a time.
pub const MAX_TIME_LEN: usize = 64;
/// Room sufficient for any supported identifier and length.
pub const HEADER_ROOM: usize = 16;

pub use fictionet_codec::ber::Extent as Length;

/// The encoding rules.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Rules {
    /// Basic Encoding Rules.
    Ber,
    /// Distinguished Encoding Rules, except SET OF ordering.
    Der,
}

/// A malformed element, or a value that cannot be emitted.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Error {
    Truncated,
    TooLong,
    TooDeep,
    Tag,
    Length,
    NonMinimalLength,
    Indefinite,
    Eoc,
    Unexpected,
    Primitive,
    Constructed,
    Boolean,
    Integer,
    Null,
    Bits,
    Oid,
    Charset,
    Time,
    SetOrder,
}

impl core::fmt::Display for Error {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        write!(f, "malformed ASN.1: {self:?}")
    }
}

impl core::error::Error for Error {}

/// Who assigned a tag number.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Class {
    Universal,
    Application,
    ContextSpecific,
    Private,
}

/// An identifier, independent of the number of octets it was encoded in.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Tag {
    pub class: Class,
    pub constructed: bool,
    pub number: u32,
}

// Universal tag assignments from ITU-T X.680.
impl Tag {
    pub const BOOLEAN: Tag = Tag::universal(1);
    pub const INTEGER: Tag = Tag::universal(2);
    pub const BIT_STRING: Tag = Tag::universal(3);
    pub const OCTET_STRING: Tag = Tag::universal(4);
    pub const NULL: Tag = Tag::universal(5);
    pub const OID: Tag = Tag::universal(6);
    pub const ENUMERATED: Tag = Tag::universal(10);
    pub const UTF8_STRING: Tag = Tag::universal(12);
    pub const SEQUENCE: Tag = Tag::universal(16).as_constructed();
    pub const SET: Tag = Tag::universal(17).as_constructed();
    pub const NUMERIC_STRING: Tag = Tag::universal(18);
    pub const PRINTABLE_STRING: Tag = Tag::universal(19);
    pub const TELETEX_STRING: Tag = Tag::universal(20);
    pub const VIDEOTEX_STRING: Tag = Tag::universal(21);
    pub const IA5_STRING: Tag = Tag::universal(22);
    pub const UTC_TIME: Tag = Tag::universal(23);
    pub const GENERALIZED_TIME: Tag = Tag::universal(24);
    pub const GRAPHIC_STRING: Tag = Tag::universal(25);
    pub const VISIBLE_STRING: Tag = Tag::universal(26);
    pub const GENERAL_STRING: Tag = Tag::universal(27);
    pub const UNIVERSAL_STRING: Tag = Tag::universal(28);
    pub const BMP_STRING: Tag = Tag::universal(30);

    pub const fn universal(number: u32) -> Self {
        Self {
            class: Class::Universal,
            constructed: false,
            number,
        }
    }

    pub const fn application(number: u32) -> Self {
        Self {
            class: Class::Application,
            ..Self::universal(number)
        }
    }

    pub const fn context(number: u32) -> Self {
        Self {
            class: Class::ContextSpecific,
            ..Self::universal(number)
        }
    }

    pub const fn private(number: u32) -> Self {
        Self {
            class: Class::Private,
            ..Self::universal(number)
        }
    }

    pub const fn as_constructed(self) -> Self {
        Self {
            constructed: true,
            ..self
        }
    }

    fn string(self) -> bool {
        self.class == Class::Universal && matches!(self.number, 3 | 4 | 12 | 18..=28 | 30)
    }

    fn checked(self, rules: Rules) -> Result<(), Error> {
        if self.class == Class::Universal {
            if self.constructed {
                if matches!(self.number, 1 | 2 | 5 | 6 | 10)
                    || (rules == Rules::Der && self.string())
                {
                    return Err(Error::Constructed);
                }
            } else if matches!(self.number, 16 | 17) {
                return Err(Error::Primitive);
            }
        }
        Ok(())
    }
}

/// Identifier and announced content length. This is framing alone;
/// [`Value`] also checks the content and the identifier's allowed form.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Header {
    pub tag: Tag,
    pub length: Length,
}

impl Header {
    pub const fn parser(rules: Rules) -> GetHeader {
        GetHeader {
            rules,
            phase: 0,
            tag: Tag::universal(0),
            number: Base128::new(u32::MAX as u128),
            length: GetLength::new(MAX_LENGTH_OCTETS as u8, matches!(rules, Rules::Der)),
            octets: 0,
        }
    }

    pub fn emitter(self, rules: Rules) -> Result<PutHeader, Error> {
        if matches!(self.length, Length::Indefinite)
            && (rules == Rules::Der || !self.tag.constructed)
        {
            return Err(Error::Indefinite);
        }
        let mut bytes = [0; HEADER_ROOM];
        let mut used = 0usize;
        let class = match self.tag.class {
            Class::Universal => 0,
            Class::Application => 0x40,
            Class::ContextSpecific => 0x80,
            Class::Private => 0xc0,
        };
        let first = class | if self.tag.constructed { 0x20 } else { 0 };
        put(&mut bytes, &mut used, first | self.tag.number.min(31) as u8)?;
        if self.tag.number >= 31 {
            let mut number = fictionet_codec::ber::PutBase128::new(
                u128::from(self.tag.number),
                u128::from(u32::MAX),
            )
            .map_err(|_| Error::Tag)?;
            let output = bytes.get_mut(used..).ok_or(Error::TooLong)?;
            let (count, done) = number.emit(output);
            if !done {
                return Err(Error::Tag);
            }
            used = used.checked_add(count).ok_or(Error::TooLong)?;
        }
        match self.length {
            Length::Indefinite => put(&mut bytes, &mut used, 0x80)?,
            Length::Definite(n) => {
                if n > MAX_INPUT {
                    return Err(Error::TooLong);
                }
                if n < 128 {
                    put(&mut bytes, &mut used, n as u8)?;
                } else {
                    let octets = (usize::BITS - n.leading_zeros()).div_ceil(8);
                    put(&mut bytes, &mut used, 0x80 | octets as u8)?;
                    for shift in (0..octets).rev() {
                        let byte = n
                            .checked_shr(shift.saturating_mul(8))
                            .ok_or(Error::Length)?;
                        put(&mut bytes, &mut used, byte as u8)?;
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

fn put(bytes: &mut [u8], used: &mut usize, byte: u8) -> Result<(), Error> {
    *bytes.get_mut(*used).ok_or(Error::TooLong)? = byte;
    *used = used.checked_add(1).ok_or(Error::TooLong)?;
    Ok(())
}

/// A header, including a partial high tag number or long length.
#[derive(Clone, Debug)]
pub struct GetHeader {
    rules: Rules,
    phase: u8,
    tag: Tag,
    number: Base128,
    length: GetLength,
    octets: usize,
}

impl Parse for GetHeader {
    type Out<'a> = Header;
    type Error = Error;

    fn feed(&mut self, input: &[u8]) -> Result<(usize, Fed<Header>), Error> {
        if self.phase == 3 {
            return Ok((0, Fed::Nothing));
        }
        let mut used = 0usize;
        if self.phase == 0 {
            let Some(&byte) = input.first() else {
                return Ok((0, Fed::Nothing));
            };
            self.tag = Tag {
                class: match byte >> 6 {
                    0 => Class::Universal,
                    1 => Class::Application,
                    2 => Class::ContextSpecific,
                    _ => Class::Private,
                },
                constructed: byte & 0x20 != 0,
                number: u32::from(byte & 0x1f),
            };
            used = 1;
            self.octets = 1;
            self.phase = if self.tag.number == 31 { 1 } else { 2 };
        }
        if self.phase == 1 {
            let (n, fed) = self
                .number
                .feed(rest(input, used))
                .map_err(|_| Error::Tag)?;
            used = used.checked_add(n).ok_or(Error::TooLong)?;
            self.octets = self.octets.checked_add(n).ok_or(Error::TooLong)?;
            match fed {
                Fed::Last(number) if number >= 31 => {
                    self.tag.number = u32::try_from(number).map_err(|_| Error::Tag)?;
                    self.phase = 2;
                }
                Fed::Last(_) => return Err(Error::Tag),
                _ => return Ok((used, Fed::Nothing)),
            }
        }
        let (n, fed) = self.length.feed(rest(input, used)).map_err(|e| match e {
            fictionet_codec::ber::LengthError::Padded => Error::NonMinimalLength,
            fictionet_codec::ber::LengthError::Large => Error::TooLong,
            _ => Error::Length,
        })?;
        used = used.checked_add(n).ok_or(Error::TooLong)?;
        self.octets = self.octets.checked_add(n).ok_or(Error::TooLong)?;
        let Fed::Last(length) = fed else {
            return Ok((used, Fed::Nothing));
        };
        if matches!(length, Extent::Indefinite)
            && (self.rules == Rules::Der || !self.tag.constructed)
        {
            return Err(Error::Indefinite);
        }
        if matches!(length, Extent::Definite(n) if n > MAX_INPUT) {
            return Err(Error::TooLong);
        }
        self.phase = 3;
        Ok((
            used,
            Fed::Last(Header {
                tag: self.tag,
                length,
            }),
        ))
    }

    fn end(&mut self) -> Result<Option<Header>, Error> {
        if self.phase == 0 || self.phase == 3 {
            Ok(None)
        } else {
            Err(Error::Truncated)
        }
    }

    fn reset(&mut self) {
        *self = Header::parser(self.rules);
    }

    fn show<V: View>(&self, found: &Self::Out<'_>, place: Place<'_>, view: &mut V) {
        view.open(Name::Is("asn1_header"), place.at);
        view.field(
            Name::Is("class"),
            place.at,
            ViewValue::Word(match found.tag.class {
                Class::Universal => "universal",
                Class::Application => "application",
                Class::ContextSpecific => "context_specific",
                Class::Private => "private",
            }),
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
        view.field(
            Name::Is("length"),
            place.at,
            match found.length {
                Length::Definite(length) => ViewValue::Number(length as u128),
                Length::Indefinite => ViewValue::Word("indefinite"),
            },
        );
        view.close();
    }
}

/// An identifier and shortest definite length, or a BER indefinite length.
#[derive(Clone, Debug)]
pub struct PutHeader {
    bytes: [u8; HEADER_ROOM],
    len: usize,
    at: usize,
}

impl Emit for PutHeader {
    fn emit(&mut self, out: &mut [u8]) -> (usize, bool) {
        let mut written = 0usize;
        for slot in out {
            if self.at >= self.len {
                break;
            }
            let Some(&byte) = self.bytes.get(self.at) else {
                break;
            };
            *slot = byte;
            self.at = self.at.saturating_add(1);
            written = written.saturating_add(1);
        }
        (written, self.at >= self.len)
    }
}

/// A dissection event. Empty values still have a header and an end.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Event {
    Header {
        header: Header,
        span: Span,
        depth: usize,
    },
    Contents(Span),
    End {
        tag: Tag,
        span: Span,
        depth: usize,
    },
}

#[derive(Clone, Copy, Debug)]
struct Check {
    tag: Tag,
    count: usize,
    first: u8,
    last: u8,
    number: u128,
    continued: bool,
    code: u32,
    digits: u8,
    minimum: u32,
    escape: bool,
    time: [u8; MAX_TIME_LEN],
}

impl Check {
    const fn new(tag: Tag) -> Self {
        Self {
            tag,
            count: 0,
            first: 0,
            last: 0,
            number: 0,
            continued: false,
            code: 0,
            digits: 0,
            minimum: 0,
            escape: false,
            time: [0; MAX_TIME_LEN],
        }
    }

    fn bytes(&mut self, bytes: &[u8], rules: Rules) -> Result<(), Error> {
        if self.tag.class != Class::Universal {
            return Ok(());
        }
        let kind = self.tag.number;
        if !matches!(kind, 1..=3 | 5 | 6 | 10 | 12 | 18 | 19 | 22..=24 | 26 | 28 | 30) {
            return Ok(());
        }
        for &byte in bytes {
            match kind {
                1 if self.count != 0 || (rules == Rules::Der && !matches!(byte, 0 | 255)) => {
                    return Err(Error::Boolean);
                }
                2 | 10
                    if self.count == 1
                        && ((self.first == 0 && byte & 0x80 == 0)
                            || (self.first == 255 && byte & 0x80 != 0)) =>
                {
                    return Err(Error::Integer);
                }
                3 if self.count == 0 && byte > 7 => return Err(Error::Bits),
                5 => return Err(Error::Null),
                6 => {
                    if self.count >= MAX_OID_LEN || (!self.continued && byte == 0x80) {
                        return Err(Error::Oid);
                    }
                    self.number = self
                        .number
                        .checked_mul(128)
                        .and_then(|n| n.checked_add(u128::from(byte & 0x7f)))
                        .ok_or(Error::Oid)?;
                    self.continued = byte & 0x80 != 0;
                    if !self.continued {
                        self.number = 0;
                    }
                }
                12 => self.utf8(byte)?,
                18 if !byte.is_ascii_digit() && byte != b' ' => return Err(Error::Charset),
                19 if !byte.is_ascii_alphanumeric() && !b" '()+,-./:=?".contains(&byte) => {
                    return Err(Error::Charset);
                }
                22 if !byte.is_ascii() => return Err(Error::Charset),
                23 | 24 => {
                    *self.time.get_mut(self.count).ok_or(Error::Time)? = byte;
                }
                26 if !(0x20..=0x7e).contains(&byte) => return Err(Error::Charset),
                28 | 30 => {
                    self.code = self
                        .code
                        .checked_mul(256)
                        .and_then(|n| n.checked_add(u32::from(byte)))
                        .ok_or(Error::Charset)?;
                    self.digits = self.digits.checked_add(1).ok_or(Error::Charset)?;
                    if self.digits == if kind == 28 { 4 } else { 2 } {
                        let c = self.code;
                        if char::from_u32(c).is_none()
                            || matches!(c, 0x0e | 0x0f | 0x8e | 0x8f)
                            || (self.escape
                                && matches!(c, 0x20..=0x2f | 0x4e | 0x4f | 0x6e | 0x6f | 0x7c..=0x7e))
                        {
                            return Err(Error::Charset);
                        }
                        self.escape = c == 0x1b;
                        self.code = 0;
                        self.digits = 0;
                    }
                }
                _ => {}
            }
            if self.count == 0 {
                self.first = byte;
            }
            self.last = byte;
            self.count = self.count.checked_add(1).ok_or(Error::TooLong)?;
        }
        Ok(())
    }

    fn utf8(&mut self, byte: u8) -> Result<(), Error> {
        if self.digits == 0 {
            let (digits, code, minimum) = match byte {
                0..=0x7f => return Ok(()),
                0xc2..=0xdf => (1, u32::from(byte & 0x1f), 0x80),
                0xe0..=0xef => (2, u32::from(byte & 0x0f), 0x800),
                0xf0..=0xf4 => (3, u32::from(byte & 7), 0x10000),
                _ => return Err(Error::Charset),
            };
            self.digits = digits;
            self.code = code;
            self.minimum = minimum;
        } else {
            if byte & 0xc0 != 0x80 {
                return Err(Error::Charset);
            }
            self.code = self
                .code
                .checked_mul(64)
                .and_then(|n| n.checked_add(u32::from(byte & 0x3f)))
                .ok_or(Error::Charset)?;
            self.digits = self.digits.checked_sub(1).ok_or(Error::Charset)?;
            if self.digits == 0 && (self.code < self.minimum || char::from_u32(self.code).is_none())
            {
                return Err(Error::Charset);
            }
        }
        Ok(())
    }

    fn finish(&self, rules: Rules) -> Result<(), Error> {
        if self.tag.class != Class::Universal {
            return Ok(());
        }
        match self.tag.number {
            1 if self.count != 1 => Err(Error::Boolean),
            2 | 10 if self.count == 0 => Err(Error::Integer),
            3 if self.count == 0
                || (self.count == 1 && self.first != 0)
                || (rules == Rules::Der && self.last & mask(self.first)? != 0) =>
            {
                Err(Error::Bits)
            }
            6 if self.count == 0 || self.continued => Err(Error::Oid),
            12 | 28 | 30 if self.digits != 0 || self.escape => Err(Error::Charset),
            23 | 24 => time(
                self.time.get(..self.count).ok_or(Error::Time)?,
                self.tag.number == 23,
                rules,
            ),
            _ => Ok(()),
        }
    }
}

fn mask(unused: u8) -> Result<u8, Error> {
    1u8.checked_shl(u32::from(unused))
        .and_then(|n| n.checked_sub(1))
        .ok_or(Error::Bits)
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
        tag: Tag::universal(0),
        start: 0,
        end: None,
        check: Check::new(Tag::universal(0)),
        ordered: false,
        previous: None,
        unused: 0,
    };
}

/// A streaming element parser. `UNIVERSAL` restricts the root to a universal
/// tag number; its default accepts any tag. `ORDERED` checks a root SET.
/// Schemas can select SET ordering for nested sets with [`Self::order_set`].
#[derive(Clone, Debug)]
pub struct Value<const UNIVERSAL: u32 = { u32::MAX }, const ORDERED: bool = false> {
    rules: Rules,
    header: GetHeader,
    open: [Open; MAX_DEPTH + 1],
    depth: usize,
    position: usize,
    given: bool,
}

/// A SET whose DER children have ascending, distinct tags.
pub type Set = Value<17, true>;
/// A SET OF. Encoding order is retained and not checked.
pub type SetOf = Value<17, false>;

impl<const UNIVERSAL: u32, const ORDERED: bool> Value<UNIVERSAL, ORDERED> {
    pub const fn new(rules: Rules) -> Self {
        Self {
            rules,
            header: Header::parser(rules),
            open: [Open::EMPTY; MAX_DEPTH + 1],
            depth: 0,
            position: 0,
            given: false,
        }
    }

    /// Select SET ordering after receiving its header, before reading children.
    pub fn order_set(&mut self) -> Result<(), Error> {
        let top = self.depth.checked_sub(1).ok_or(Error::Unexpected)?;
        let frame = self.open.get_mut(top).ok_or(Error::TooDeep)?;
        if frame.tag != Tag::SET || frame.previous.is_some() || self.header.octets != 0 {
            return Err(Error::Unexpected);
        }
        frame.ordered = true;
        Ok(())
    }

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
        let bytes = header.bytes.get(..header.len).ok_or(Error::TooLong)?;
        parser.validate(bytes)?;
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

    fn validate(&mut self, mut input: &[u8]) -> Result<(), Error> {
        loop {
            if self.given {
                return if input.is_empty() {
                    Ok(())
                } else {
                    Err(Error::Unexpected)
                };
            }
            let (used, fed) = self.feed(input)?;
            input = rest(input, used);
            if input.is_empty() && matches!(fed, Fed::Nothing) {
                return Ok(());
            }
        }
    }

    fn bound(&self) -> usize {
        self.open
            .iter()
            .take(self.depth)
            .filter_map(|frame| frame.end)
            .fold(MAX_INPUT, usize::min)
    }

    fn close(&mut self) -> Result<Fed<Event>, Error> {
        self.depth = self.depth.checked_sub(1).ok_or(Error::Eoc)?;
        let frame = *self.open.get(self.depth).ok_or(Error::TooDeep)?;
        if !frame.tag.constructed || frame.tag.string() && frame.tag.number != 3 {
            frame.check.finish(self.rules)?;
        }
        if frame.tag == Tag::BIT_STRING {
            for parent in self.open.iter_mut().take(self.depth) {
                if parent.tag == Tag::BIT_STRING.as_constructed() {
                    parent.unused = frame.check.first;
                }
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
        if self.depth == 0 {
            self.given = true;
            Ok(Fed::Last(event))
        } else {
            Ok(Fed::More(event))
        }
    }
}

impl<const UNIVERSAL: u32, const ORDERED: bool> Parse for Value<UNIVERSAL, ORDERED> {
    type Out<'a> = Event;
    type Error = Error;

    fn feed(&mut self, input: &[u8]) -> Result<(usize, Fed<Event>), Error> {
        if self.given {
            return Ok((0, Fed::Nothing));
        }
        if let Some(frame) = self
            .depth
            .checked_sub(1)
            .and_then(|n| self.open.get(n))
            .copied()
        {
            if self.header.octets == 0 && frame.end == Some(self.position) {
                return Ok((0, self.close()?));
            }
            if !frame.tag.constructed {
                let left = frame
                    .end
                    .ok_or(Error::Indefinite)?
                    .checked_sub(self.position)
                    .ok_or(Error::Truncated)?;
                let count = left.min(input.len());
                if count == 0 {
                    return Ok((0, Fed::Nothing));
                }
                let bytes = input.get(..count).ok_or(Error::Truncated)?;
                let top = self.depth.checked_sub(1).ok_or(Error::Truncated)?;
                self.open
                    .get_mut(top)
                    .ok_or(Error::TooDeep)?
                    .check
                    .bytes(bytes, self.rules)?;
                for parent in self.open.iter_mut().take(top) {
                    if parent.tag.string() && parent.tag.number != 3 {
                        parent.check.bytes(bytes, self.rules)?;
                    }
                }
                self.position = self.position.checked_add(count).ok_or(Error::TooLong)?;
                return Ok((
                    count,
                    Fed::More(Event::Contents(Span {
                        start: 0,
                        end: count,
                    })),
                ));
            }
        }
        let available = self
            .bound()
            .checked_sub(self.position)
            .ok_or(Error::Truncated)?;
        if available == 0 {
            return Err(if self.position == MAX_INPUT {
                Error::TooLong
            } else {
                Error::Truncated
            });
        }
        let portion = input
            .get(..input.len().min(available))
            .ok_or(Error::Truncated)?;
        let (used, fed) = self.header.feed(portion)?;
        self.position = self.position.checked_add(used).ok_or(Error::TooLong)?;
        let Fed::Last(header) = fed else {
            if self.position == self.bound() && self.header.octets != 0 {
                return Err(Error::Truncated);
            }
            return Ok((used, Fed::Nothing));
        };
        let start = self
            .position
            .checked_sub(self.header.octets)
            .ok_or(Error::Truncated)?;
        let header_len = self.header.octets;
        self.header.reset();
        if header.tag.class == Class::Universal && header.tag.number == 0 {
            let top = self.depth.checked_sub(1).ok_or(Error::Eoc)?;
            if header.tag.constructed
                || header.length != Length::Definite(0)
                || header_len != 2
                || self.open.get(top).ok_or(Error::Eoc)?.end.is_some()
            {
                return Err(Error::Eoc);
            }
            return Ok((used, self.close()?));
        }
        header.tag.checked(self.rules)?;
        if self.depth == 0
            && UNIVERSAL != u32::MAX
            && (header.tag.class != Class::Universal || header.tag.number != UNIVERSAL)
        {
            return Err(Error::Unexpected);
        }
        let end = match header.length {
            Length::Definite(n) => {
                let end = self.position.checked_add(n).ok_or(Error::TooLong)?;
                if end > MAX_INPUT {
                    return Err(Error::TooLong);
                }
                if end > self.bound() {
                    return Err(Error::Truncated);
                }
                Some(end)
            }
            Length::Indefinite => None,
        };
        if header.tag.constructed && self.depth >= MAX_DEPTH {
            return Err(Error::TooDeep);
        }
        if let Some(top) = self.depth.checked_sub(1) {
            let parent = self.open.get_mut(top).ok_or(Error::TooDeep)?;
            if parent.tag.string() {
                let expected = if parent.tag.number == 3 {
                    Tag::BIT_STRING
                } else {
                    Tag::OCTET_STRING
                };
                if header.tag.class != expected.class || header.tag.number != expected.number {
                    return Err(Error::Unexpected);
                }
                if parent.tag.number == 3 && parent.unused != 0 {
                    return Err(Error::Bits);
                }
            }
            if self.rules == Rules::Der
                && parent.ordered
                && parent
                    .previous
                    .is_some_and(|p| (p.class, p.number) >= (header.tag.class, header.tag.number))
            {
                return Err(Error::SetOrder);
            }
            parent.previous = Some(header.tag);
        }
        let frame = Open {
            tag: header.tag,
            start,
            end,
            check: Check::new(header.tag),
            ordered: self.depth == 0 && ORDERED,
            previous: None,
            unused: 0,
        };
        *self.open.get_mut(self.depth).ok_or(Error::TooDeep)? = frame;
        let event = Event::Header {
            header,
            span: Span {
                start,
                end: self.position,
            },
            depth: self.depth,
        };
        self.depth = self.depth.checked_add(1).ok_or(Error::TooDeep)?;
        Ok((used, Fed::More(event)))
    }

    fn end(&mut self) -> Result<Option<Event>, Error> {
        if self.given || self.depth == 0 && self.header.octets == 0 {
            Ok(None)
        } else {
            Err(Error::Truncated)
        }
    }

    fn reset(&mut self) {
        *self = Self::new(self.rules);
    }

    fn show<V: View>(&self, found: &Self::Out<'_>, place: Place<'_>, view: &mut V) {
        match found {
            Event::Header {
                header,
                span,
                depth,
            } => {
                view.open(Name::Nth(*depth), place.span(*span));
                self.header.show(header, place, view);
                view.close();
            }
            Event::Contents(span) => {
                let span = place.span(*span);
                view.field(Name::Is("contents"), span, place.bytes(span));
            }
            Event::End { tag, span, depth } => {
                view.open(Name::Nth(*depth), place.span(*span));
                view.field(
                    Name::Is("end"),
                    place.span(*span),
                    ViewValue::Number(u128::from(tag.number)),
                );
                view.close();
            }
        }
    }
}

/// Borrowed content octets, without the identifier, length or end marker.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Element<'a> {
    pub tag: Tag,
    pub contents: &'a [u8],
    pub indefinite: bool,
}

impl<'a> Element<'a> {
    pub fn emitter(self, rules: Rules) -> Result<PutElement<'a>, Error> {
        Value::<{ u32::MAX }>::emitter(self, rules)
    }
}

/// A checked element, borrowing its content until it has been emitted.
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

fn pair(input: &mut &[u8]) -> Result<u32, Error> {
    match *input {
        [a, b, tail @ ..] if a.is_ascii_digit() && b.is_ascii_digit() => {
            *input = tail;
            Ok(u32::from(a - b'0') * 10 + u32::from(b - b'0'))
        }
        _ => Err(Error::Time),
    }
}

fn digit(input: &[u8]) -> bool {
    input.first().is_some_and(u8::is_ascii_digit)
}

fn time(mut input: &[u8], utc: bool, rules: Rules) -> Result<(), Error> {
    let mut year = pair(&mut input)?;
    year = if utc {
        if year >= 50 { 1900 + year } else { 2000 + year }
    } else {
        year * 100 + pair(&mut input)?
    };
    let month = pair(&mut input)?;
    let day = pair(&mut input)?;
    let hour = pair(&mut input)?;
    let minute = if utc || rules == Rules::Der || digit(input) {
        pair(&mut input)?
    } else {
        0
    };
    let second = if rules == Rules::Der || digit(input) {
        pair(&mut input)?
    } else {
        0
    };
    let leap = year.is_multiple_of(4) && (!year.is_multiple_of(100) || year.is_multiple_of(400));
    let days = match month {
        1 | 3 | 5 | 7 | 8 | 10 | 12 => 31,
        4 | 6 | 9 | 11 => 30,
        2 if leap => 29,
        2 => 28,
        _ => return Err(Error::Time),
    };
    if day == 0 || day > days || hour > 23 || minute > 59 || second > if utc { 59 } else { 60 } {
        return Err(Error::Time);
    }
    if !utc && let [sep @ (b'.' | b','), tail @ ..] = input {
        if rules == Rules::Der && *sep != b'.' {
            return Err(Error::Time);
        }
        let count = tail.iter().take_while(|b| b.is_ascii_digit()).count();
        let (fraction, tail) = tail.split_at_checked(count).ok_or(Error::Time)?;
        if fraction.is_empty() || rules == Rules::Der && fraction.last() == Some(&b'0') {
            return Err(Error::Time);
        }
        input = tail;
    }
    match input {
        [b'Z'] => Ok(()),
        [] if !utc && rules == Rules::Ber => Ok(()),
        [b'+' | b'-', tail @ ..] if rules == Rules::Ber => {
            let mut tail = tail;
            let hours = pair(&mut tail)?;
            let minutes = if utc || !tail.is_empty() {
                pair(&mut tail)?
            } else {
                0
            };
            if hours <= 23 && minutes <= 59 && tail.is_empty() {
                Ok(())
            } else {
                Err(Error::Time)
            }
        }
        _ => Err(Error::Time),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::drive::{Token, Varied, emit_in, run, same_however_cut};
    use der::{Decode, Encode};
    use std::vec::Vec;

    type Get = Value;

    fn note<P>(_: &P, input: &[u8], event: Event, last: bool, out: &mut Vec<Token>) {
        match event {
            Event::Contents(span) => {
                out.push(Token::Data(span.of(input).expect("a payload").to_vec()))
            }
            event => out.push(Token::Mark(format!("{event:?} {last}"))),
        }
    }

    fn read<const TAG: u32, const ORDERED: bool>(
        bytes: &[u8],
        rules: Rules,
    ) -> Result<Vec<Token>, Error> {
        same_however_cut(|| Value::<TAG, ORDERED>::new(rules), bytes, note)
    }

    fn element(tag: Tag, contents: &[u8]) -> Element<'_> {
        Element {
            tag,
            contents,
            indefinite: false,
        }
    }

    fn encoded(value: Element<'_>, rules: Rules) -> Vec<u8> {
        let bytes = emit_in(value.emitter(rules).expect("a valid value"), 4096);
        for size in [1, 2, 7] {
            assert_eq!(
                emit_in(value.emitter(rules).expect("a valid value"), size),
                bytes
            );
        }
        bytes
    }

    // Reconstruct the borrowed value from events, and check every announced
    // extent against the actual span it encloses, including nested values.
    fn roundtrip(value: Element<'_>, rules: Rules) -> Vec<u8> {
        let bytes = encoded(value, rules);
        read::<{ u32::MAX }, false>(&bytes, rules).expect("all input cuts agree");
        let mut parser = Get::new(rules);
        let mut input = bytes.as_slice();
        let mut open = Vec::new();
        let mut rebuilt = None;
        loop {
            let (used, fed) = parser.feed(input).expect("a valid value");
            let last = fed.is_last();
            match fed.found().expect("an event") {
                Event::Header {
                    header,
                    span,
                    depth,
                } => {
                    assert_eq!(depth, open.len());
                    open.push((header, span));
                }
                Event::Contents(span) => {
                    assert!(span.of(input).is_some());
                }
                Event::End { tag, span, depth } => {
                    let (header, head) = open.pop().expect("an open value");
                    assert_eq!(depth, open.len());
                    assert_eq!(tag, header.tag);
                    assert_eq!(span.start, head.start);
                    let content_end = match header.length {
                        Length::Definite(length) => {
                            assert_eq!(span.end - head.end, length);
                            span.end
                        }
                        Length::Indefinite => span.end - 2,
                    };
                    if depth == 0 {
                        rebuilt = Some(Element {
                            tag,
                            contents: &bytes[head.end..content_end],
                            indefinite: matches!(header.length, Length::Indefinite),
                        });
                    }
                }
            }
            input = &input[used..];
            if last {
                break;
            }
        }
        assert!(input.is_empty());
        assert_eq!(rebuilt, Some(value));
        assert!(parser.end().expect("finished").is_none());
        assert!(matches!(parser.feed(&bytes), Ok((0, Fed::Nothing))));
        bytes
    }

    fn refused(value: Element<'_>, rules: Rules) {
        assert!(value.emitter(rules).is_err());
        let length = if value.indefinite {
            Length::Indefinite
        } else {
            Length::Definite(value.contents.len())
        };
        let header = Header {
            tag: value.tag,
            length,
        }
        .emitter(Rules::Ber)
        .expect("valid framing");
        let mut bytes = emit_in(header, 1);
        bytes.extend_from_slice(value.contents);
        if value.indefinite {
            bytes.extend_from_slice(&[0, 0]);
        }
        assert!(read::<{ u32::MAX }, false>(&bytes, rules).is_err());
    }

    #[test]
    fn asn1_headers_roundtrip_for_every_class_and_tag_width() {
        for class in [
            Class::Universal,
            Class::Application,
            Class::ContextSpecific,
            Class::Private,
        ] {
            for number in [0, 1, 30, 31, 127, 128, 16383, 16384, u32::MAX] {
                for constructed in [false, true] {
                    for length in [
                        Length::Definite(0),
                        Length::Definite(127),
                        Length::Definite(128),
                        Length::Definite(MAX_INPUT),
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
                            let bytes =
                                emit_in(header.emitter(rules).expect("valid framing"), 4096);
                            for size in [1, 2, 7] {
                                assert_eq!(
                                    emit_in(header.emitter(rules).expect("valid framing"), size),
                                    bytes
                                );
                            }
                            let record =
                                |_: &GetHeader,
                                 _: &[u8],
                                 found: Header,
                                 _: bool,
                                 out: &mut Vec<Token>| {
                                    out.push(Token::Mark(format!("{found:?}")));
                                };
                            same_however_cut(|| Header::parser(rules), &bytes, record)
                                .expect("all cuts agree");
                            let mut parser = Header::parser(rules);
                            let (used, fed) = parser.feed(&bytes).expect("a header");
                            assert_eq!(used, bytes.len());
                            assert_eq!(fed.found(), Some(header));
                        }
                    }
                }
            }
        }
    }

    #[test]
    fn asn1_high_tag_numbers_are_minimal_and_bounded() {
        for bytes in [
            &[0x1f, 0x80, 0x1f, 0][..],
            &[0x1f, 0x1e, 0],
            &[0x1f, 0x90, 0x80, 0x80, 0x80, 0, 0],
        ] {
            for rules in [Rules::Ber, Rules::Der] {
                assert!(read::<{ u32::MAX }, false>(bytes, rules).is_err());
            }
        }
        for number in [31, 128, 65536, u32::MAX] {
            roundtrip(element(Tag::context(number), &[9, 8, 7]), Rules::Der);
        }
    }

    #[test]
    fn asn1_lengths_are_shortest_in_der_and_bounded_in_ber() {
        for bytes in [&[4, 0x81, 1, 9][..], &[4, 0x82, 0, 1, 9], &[4, 0x81, 0]] {
            read::<{ u32::MAX }, false>(bytes, Rules::Ber).expect("BER permits spare octets");
            assert!(read::<{ u32::MAX }, false>(bytes, Rules::Der).is_err());
        }
        for bytes in [&[4, 0xff][..], &[4, 0x85], &[4, 0x84, 255, 255, 255, 255]] {
            for rules in [Rules::Ber, Rules::Der] {
                assert!(read::<{ u32::MAX }, false>(bytes, rules).is_err());
            }
        }
        for len in [0, 1, 7, 127, 128, 255, 256, 4096] {
            roundtrip(element(Tag::OCTET_STRING, &vec![0xa5; len]), Rules::Der);
        }
    }

    #[test]
    fn asn1_indefinite_lengths_require_ber_constructed_values_and_exact_markers() {
        for tag in [Tag::SEQUENCE, Tag::SET, Tag::context(77).as_constructed()] {
            let child = encoded(element(Tag::NULL, &[]), Rules::Der);
            for contents in [&[][..], child.as_slice()] {
                let value = Element {
                    tag,
                    contents,
                    indefinite: true,
                };
                roundtrip(value, Rules::Ber);
                refused(value, Rules::Der);
            }
        }
        for bytes in [
            &[4, 0x80, 0, 0][..],
            &[0, 0],
            &[0x20, 0],
            &[0x30, 2, 0, 0],
            &[0x30, 0x80, 0, 0x81, 0],
            &[0x30, 0x80, 0x20, 0],
            &[0x30, 0x80, 0, 1, 0],
        ] {
            assert!(read::<{ u32::MAX }, false>(bytes, Rules::Ber).is_err());
        }
        let inner = Element {
            tag: Tag::SEQUENCE,
            contents: &[],
            indefinite: true,
        };
        let contents = encoded(inner, Rules::Ber);
        roundtrip(
            Element {
                contents: &contents,
                ..inner
            },
            Rules::Ber,
        );
    }

    #[test]
    fn asn1_children_cannot_cross_an_ancestor_extent() {
        for bytes in [
            &[0x30, 2, 4, 1, 9][..],
            &[0x30, 1, 4, 0],
            &[0x30, 4, 0x30, 0x80, 0, 0x81, 0],
            &[0x30, 4, 0x30, 0x80, 4, 0, 0, 0],
            &[0x30, 5, 0x30, 0x80, 4, 2, 9, 9, 0, 0],
        ] {
            assert!(read::<{ u32::MAX }, false>(bytes, Rules::Ber).is_err());
        }
    }

    #[test]
    fn asn1_every_truncated_prefix_needs_more_input() {
        let primitive = encoded(element(Tag::OCTET_STRING, &[0; 128]), Rules::Der);
        let definite = encoded(element(Tag::SEQUENCE, &primitive), Rules::Der);
        let indefinite = encoded(
            Element {
                tag: Tag::SEQUENCE,
                contents: &definite,
                indefinite: true,
            },
            Rules::Ber,
        );
        for bytes in [primitive, definite, indefinite] {
            for cut in 1..bytes.len() {
                assert!(run(&mut Get::new(Rules::Ber), &[&bytes[..cut]], note).is_err());
            }
            read::<{ u32::MAX }, false>(&bytes, Rules::Ber).expect("the full value");
        }
    }

    #[test]
    fn asn1_boolean_has_one_octet_and_der_true_is_all_ones() {
        for (contents, boolean) in [(&[0][..], false), (&[255][..], true)] {
            let bytes = roundtrip(element(Tag::BOOLEAN, contents), Rules::Der);
            assert_eq!(
                bool::from_der(&bytes).expect("independent boolean"),
                boolean
            );
        }
        for contents in [&[][..], &[0, 0]] {
            for rules in [Rules::Ber, Rules::Der] {
                refused(element(Tag::BOOLEAN, contents), rules);
            }
        }
        for byte in 1..255 {
            roundtrip(element(Tag::BOOLEAN, &[byte]), Rules::Ber);
            refused(element(Tag::BOOLEAN, &[byte]), Rules::Der);
        }
    }

    #[test]
    fn asn1_integer_and_enumerated_have_minimal_twos_complement() {
        for (contents, number) in [
            (&[0][..], 0i128),
            (&[1][..], 1),
            (&[255][..], -1),
            (&[0, 128][..], 128),
            (&[255, 127][..], -129),
            (&[128][..], -128),
        ] {
            let bytes = roundtrip(element(Tag::INTEGER, contents), Rules::Der);
            assert_eq!(i128::from_der(&bytes).expect("independent integer"), number);
            roundtrip(element(Tag::ENUMERATED, contents), Rules::Der);
        }
        for contents in [&[][..], &[0, 0], &[0, 127], &[255, 128], &[255, 255]] {
            for rules in [Rules::Ber, Rules::Der] {
                refused(element(Tag::INTEGER, contents), rules);
                refused(element(Tag::ENUMERATED, contents), rules);
            }
        }
        for number in [i128::MIN, i128::MAX] {
            let bytes = roundtrip(element(Tag::INTEGER, &number.to_be_bytes()), Rules::Der);
            assert_eq!(i128::from_der(&bytes).expect("independent integer"), number);
        }
        roundtrip(element(Tag::INTEGER, &[0x3f; 1024]), Rules::Der);
    }

    #[test]
    fn asn1_null_has_no_content_and_primitives_have_no_children() {
        let bytes = roundtrip(element(Tag::NULL, &[]), Rules::Der);
        assert!(<()>::from_der(&bytes).is_ok());
        for rules in [Rules::Ber, Rules::Der] {
            refused(element(Tag::NULL, &[0]), rules);
            for tag in [
                Tag::BOOLEAN,
                Tag::INTEGER,
                Tag::ENUMERATED,
                Tag::NULL,
                Tag::OID,
            ] {
                refused(element(tag.as_constructed(), &[]), rules);
            }
            for tag in [Tag::universal(16), Tag::universal(17)] {
                refused(element(tag, &[]), rules);
            }
        }
    }

    #[test]
    fn asn1_bit_strings_have_an_unused_count_and_der_padding_is_zero() {
        for contents in [
            &[0][..],
            &[0, 0xff],
            &[1, 0xfe],
            &[7, 0x80],
            &[3, 0xff, 0xf8],
        ] {
            let bytes = roundtrip(element(Tag::BIT_STRING, contents), Rules::Der);
            let theirs = der::asn1::BitStringRef::from_der(&bytes).expect("independent bits");
            assert_eq!(theirs.unused_bits(), contents[0]);
            assert_eq!(theirs.raw_bytes(), &contents[1..]);
        }
        for contents in [&[][..], &[1], &[8], &[8, 0]] {
            for rules in [Rules::Ber, Rules::Der] {
                refused(element(Tag::BIT_STRING, contents), rules);
            }
        }
        for unused in 1..=7 {
            roundtrip(element(Tag::BIT_STRING, &[unused, 255]), Rules::Ber);
            refused(element(Tag::BIT_STRING, &[unused, 255]), Rules::Der);
        }
    }

    #[test]
    fn asn1_only_the_last_constructed_bit_segment_may_have_unused_bits() {
        let full = encoded(element(Tag::BIT_STRING, &[0, 0xff]), Rules::Ber);
        let padded = encoded(element(Tag::BIT_STRING, &[3, 0xf8]), Rules::Ber);
        let mut valid = full.clone();
        valid.extend_from_slice(&padded);
        for indefinite in [false, true] {
            let value = Element {
                tag: Tag::BIT_STRING.as_constructed(),
                contents: &valid,
                indefinite,
            };
            roundtrip(value, Rules::Ber);
            refused(value, Rules::Der);
        }
        for after in [full.as_slice(), &[0x23, 0][..]] {
            let mut invalid = padded.clone();
            invalid.extend_from_slice(after);
            refused(
                element(Tag::BIT_STRING.as_constructed(), &invalid),
                Rules::Ber,
            );
        }
        let nested = encoded(
            element(Tag::BIT_STRING.as_constructed(), &padded),
            Rules::Ber,
        );
        let mut invalid = nested;
        invalid.extend_from_slice(&full);
        refused(
            element(Tag::BIT_STRING.as_constructed(), &invalid),
            Rules::Ber,
        );
        refused(
            element(Tag::BIT_STRING.as_constructed(), &[4, 0]),
            Rules::Ber,
        );
    }

    #[test]
    fn asn1_oid_subidentifiers_are_complete_minimal_and_bounded() {
        for contents in [&[42, 3][..], &[85, 4, 3], &[0], &[0x88, 0x37, 3]] {
            roundtrip(element(Tag::OID, contents), Rules::Der);
        }
        for contents in [&[][..], &[0x80, 0], &[42, 0x80, 0], &[42, 0x81]] {
            for rules in [Rules::Ber, Rules::Der] {
                refused(element(Tag::OID, contents), rules);
            }
        }
        roundtrip(element(Tag::OID, &[42; MAX_OID_LEN]), Rules::Der);
        refused(element(Tag::OID, &[42; MAX_OID_LEN + 1]), Rules::Der);
        let mut huge = vec![0xff; 19];
        huge.push(0x7f);
        refused(element(Tag::OID, &huge), Rules::Ber);
        let mut largest = emit_in(
            fictionet_codec::ber::PutBase128::new(u128::MAX, u128::MAX).unwrap(),
            1,
        );
        largest.extend_from_slice(&[1]);
        roundtrip(element(Tag::OID, &largest), Rules::Der);
    }

    #[test]
    fn asn1_certificate_oids_agree_with_the_independent_decoder() {
        for text in [
            "2.5.4.3",
            "1.2.840.113549.1.1.11",
            "1.2.840.10045.4.3.2",
            "2.5.29.17",
        ] {
            let oid = der::asn1::ObjectIdentifier::new(text).expect("certificate oid");
            let bytes = roundtrip(element(Tag::OID, oid.as_bytes()), Rules::Der);
            let theirs = der::asn1::ObjectIdentifier::from_der(&bytes).expect("independent oid");
            assert_eq!(theirs, oid);
            assert_eq!(oid.to_der().expect("independent encoding"), bytes);
        }
    }

    #[test]
    fn asn1_text_repertoires_and_codepoint_widths_are_checked() {
        for (tag, contents) in [
            (Tag::UTF8_STRING, "a€𐀀".as_bytes()),
            (Tag::UTF8_STRING, &[][..]),
            (Tag::NUMERIC_STRING, b"01 234"),
            (Tag::NUMERIC_STRING, b""),
            (Tag::PRINTABLE_STRING, b"aZ09 '()+,-./:=?"),
            (Tag::PRINTABLE_STRING, b""),
            (Tag::IA5_STRING, &[0, 127]),
            (Tag::IA5_STRING, b""),
            (Tag::VISIBLE_STRING, b" ~"),
            (Tag::VISIBLE_STRING, b""),
            (Tag::BMP_STRING, &[0, b'a', 0x20, 0xac]),
            (Tag::BMP_STRING, b""),
            (Tag::UNIVERSAL_STRING, &[0, 0, 0, b'a', 0, 1, 0, 0]),
            (Tag::UNIVERSAL_STRING, b""),
        ] {
            roundtrip(element(tag, contents), Rules::Der);
        }
        for (tag, contents) in [
            (Tag::UTF8_STRING, &[0xc0, 0x80][..]),
            (Tag::UTF8_STRING, &[0xed, 0xa0, 0x80]),
            (Tag::UTF8_STRING, &[0xf4, 0x90, 0x80, 0x80]),
            (Tag::UTF8_STRING, &[0xe2, 0x82]),
            (Tag::NUMERIC_STRING, b"1+"),
            (Tag::PRINTABLE_STRING, b"a@b"),
            (Tag::IA5_STRING, &[128]),
            (Tag::VISIBLE_STRING, &[31]),
            (Tag::VISIBLE_STRING, &[127]),
            (Tag::BMP_STRING, &[0]),
            (Tag::BMP_STRING, &[0xd8, 0]),
            (Tag::UNIVERSAL_STRING, &[0, 0, 0]),
            (Tag::UNIVERSAL_STRING, &[0, 0x11, 0, 0]),
        ] {
            for rules in [Rules::Ber, Rules::Der] {
                refused(element(tag, contents), rules);
            }
        }
        for tag in [
            Tag::TELETEX_STRING,
            Tag::VIDEOTEX_STRING,
            Tag::GRAPHIC_STRING,
            Tag::GENERAL_STRING,
        ] {
            for contents in [&[][..], &[0, 255, 1, 128]] {
                roundtrip(element(tag, contents), Rules::Der);
            }
        }
    }

    #[test]
    fn asn1_ucs_encodings_refuse_iso_shifts_and_escape_designations() {
        for tag in [Tag::BMP_STRING, Tag::UNIVERSAL_STRING] {
            let width = if tag == Tag::BMP_STRING { 2 } else { 4 };
            let ucs = |codes: &[u32]| -> Vec<u8> {
                codes
                    .iter()
                    .flat_map(|c| c.to_be_bytes()[4 - width..].to_vec())
                    .collect()
            };
            for codes in [
                &[0x0e][..],
                &[0x0f],
                &[0x8e],
                &[0x8f],
                &[0x1b],
                &[0x1b, 0x20],
                &[0x1b, 0x4e],
                &[0x1b, 0x7e],
            ] {
                refused(element(tag, &ucs(codes)), Rules::Der);
            }
            roundtrip(
                element(tag, &ucs(&[9, 10, 13, 0x1b, 0x5b, 0x61])),
                Rules::Der,
            );
        }
    }

    #[test]
    fn asn1_constructed_text_validates_the_concatenated_octets() {
        for (tag, contents) in [
            (Tag::UTF8_STRING, "€𐀀".as_bytes()),
            (Tag::BMP_STRING, &[0x20, 0xac][..]),
            (Tag::UNIVERSAL_STRING, &[0, 1, 0, 0][..]),
            (Tag::UTC_TIME, &b"240229120000Z"[..]),
            (Tag::GENERALIZED_TIME, &b"20240229120000Z"[..]),
        ] {
            for cut in 0..=contents.len() {
                let mut segments =
                    encoded(element(Tag::OCTET_STRING, &contents[..cut]), Rules::Ber);
                let second = encoded(element(Tag::OCTET_STRING, &contents[cut..]), Rules::Ber);
                segments.extend_from_slice(&second);
                for indefinite in [false, true] {
                    let value = Element {
                        tag: tag.as_constructed(),
                        contents: &segments,
                        indefinite,
                    };
                    roundtrip(value, Rules::Ber);
                    refused(value, Rules::Der);
                }
                let nested = encoded(
                    element(Tag::OCTET_STRING.as_constructed(), &segments),
                    Rules::Ber,
                );
                roundtrip(element(tag.as_constructed(), &nested), Rules::Ber);
            }
        }
        refused(
            element(Tag::UTF8_STRING.as_constructed(), &[4, 1, 0xe2]),
            Rules::Ber,
        );
        refused(
            element(Tag::NUMERIC_STRING.as_constructed(), &[4, 1, b'x']),
            Rules::Ber,
        );
        refused(
            element(Tag::OCTET_STRING.as_constructed(), &[5, 0]),
            Rules::Ber,
        );
    }

    #[test]
    fn asn1_der_times_have_seconds_utc_and_minimal_fractions() {
        for text in [b"240229120000Z", b"500101000000Z", b"000229235959Z"] {
            roundtrip(element(Tag::UTC_TIME, text), Rules::Der);
        }
        for text in [
            &b"20240229120000Z"[..],
            b"20000229235959Z",
            b"20240229120000.123Z",
        ] {
            roundtrip(element(Tag::GENERALIZED_TIME, text), Rules::Der);
        }
        for text in [&b"2402291200Z"[..], b"240229120000+0100"] {
            roundtrip(element(Tag::UTC_TIME, text), Rules::Ber);
            refused(element(Tag::UTC_TIME, text), Rules::Der);
        }
        for text in [
            &b"2024022912"[..],
            b"202402291200+01",
            b"20240229120000,1Z",
            b"20240229120000.120Z",
            b"2024022912.1",
            b"20240229120000+0130",
        ] {
            roundtrip(element(Tag::GENERALIZED_TIME, text), Rules::Ber);
            refused(element(Tag::GENERALIZED_TIME, text), Rules::Der);
        }
        for text in [
            &b"20240229120000.Z"[..],
            b"20240229120000,",
            b"20240229120000Zx",
        ] {
            refused(element(Tag::GENERALIZED_TIME, text), Rules::Ber);
        }
        refused(
            element(Tag::UTC_TIME, &[b'0'; MAX_TIME_LEN + 1]),
            Rules::Ber,
        );
        refused(
            element(Tag::GENERALIZED_TIME, &[b'0'; MAX_TIME_LEN + 1]),
            Rules::Ber,
        );
    }

    #[test]
    fn asn1_time_dates_and_offsets_must_exist() {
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
            refused(element(Tag::UTC_TIME, text), Rules::Ber);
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
        ] {
            refused(element(Tag::GENERALIZED_TIME, text), Rules::Ber);
        }
        roundtrip(
            element(Tag::GENERALIZED_TIME, b"20000229120000Z"),
            Rules::Der,
        );
        roundtrip(
            element(Tag::GENERALIZED_TIME, b"20240630235960Z"),
            Rules::Der,
        );
    }

    #[test]
    fn asn1_set_and_set_of_have_distinct_ordering_rules() {
        let boolean = encoded(element(Tag::BOOLEAN, &[255]), Rules::Der);
        let integer = encoded(element(Tag::INTEGER, &[7]), Rules::Der);
        for (first, second, ordered) in [
            (&boolean, &integer, true),
            (&integer, &boolean, false),
            (&integer, &integer, false),
        ] {
            let mut contents = first.clone();
            contents.extend_from_slice(second);
            let value = element(Tag::SET, &contents);
            let bytes = roundtrip(value, Rules::Der);
            assert_eq!(read::<17, true>(&bytes, Rules::Der).is_ok(), ordered);
            read::<17, true>(&bytes, Rules::Ber).expect("BER has no tag order");
            read::<17, false>(&bytes, Rules::Der).expect("SET OF order is not checked");
            assert_eq!(Set::emitter(value, Rules::Der).is_ok(), ordered);
            let theirs = SetOf::emitter(value, Rules::Der).expect("SET OF");
            assert_eq!(emit_in(theirs, 1), bytes);
        }
        let duplicate_number = [
            encoded(element(Tag::context(1).as_constructed(), &[]), Rules::Der),
            encoded(element(Tag::context(1), &[]), Rules::Der),
        ]
        .concat();
        let bytes = encoded(element(Tag::SET, &duplicate_number), Rules::Der);
        assert!(read::<17, true>(&bytes, Rules::Der).is_err());
        for contents in [&[][..], boolean.as_slice()] {
            let bytes = roundtrip(element(Tag::SET, contents), Rules::Der);
            read::<17, true>(&bytes, Rules::Der).expect("a SET");
            read::<17, false>(&bytes, Rules::Der).expect("a SET OF");
        }
        let bytes = encoded(element(Tag::SEQUENCE, &[]), Rules::Der);
        assert!(read::<17, true>(&bytes, Rules::Der).is_err());
        assert!(read::<17, false>(&bytes, Rules::Der).is_err());
    }

    #[test]
    fn asn1_nested_set_order_is_selected_by_the_schema() {
        let contents = [
            encoded(element(Tag::INTEGER, &[7]), Rules::Der),
            encoded(element(Tag::BOOLEAN, &[255]), Rules::Der),
        ]
        .concat();
        let set = encoded(element(Tag::SET, &contents), Rules::Der);
        let outer = encoded(element(Tag::SEQUENCE, &set), Rules::Der);
        let parse = |chunks: &[&[u8]]| {
            let mut parser = Get::new(Rules::Der);
            let mut saw_set = false;
            for &chunk in chunks {
                let mut input = chunk;
                loop {
                    let (used, fed) = parser.feed(input)?;
                    if let Some(Event::Header { header, .. }) = fed.found()
                        && header.tag == Tag::SET
                    {
                        parser.order_set()?;
                        saw_set = true;
                    }
                    input = &input[used..];
                    if input.is_empty() && matches!(fed, Fed::Nothing | Fed::Last(_)) {
                        break;
                    }
                }
            }
            assert!(saw_set);
            parser.end()
        };
        for cut in 0..=outer.len() {
            assert!(parse(&[&outer[..cut], &outer[cut..]]).is_err());
        }
        let mut parser = Get::new(Rules::Der);
        assert!(parser.order_set().is_err());
        parser.feed(&outer).expect("sequence header");
        assert!(parser.order_set().is_err());
    }

    #[test]
    fn asn1_depth_and_total_extent_include_all_wrappers() {
        let mut bytes = encoded(element(Tag::NULL, &[]), Rules::Der);
        for _ in 0..MAX_DEPTH {
            bytes = encoded(element(Tag::SEQUENCE, &bytes), Rules::Der);
        }
        read::<{ u32::MAX }, false>(&bytes, Rules::Der)
            .expect("a primitive may sit at the maximum depth");
        refused(element(Tag::SEQUENCE, &bytes), Rules::Der);
        let mut contents = vec![7; MAX_INPUT - 5];
        let fitting = encoded(element(Tag::OCTET_STRING, &contents), Rules::Der);
        assert_eq!(fitting.len(), MAX_INPUT);
        let chunks: Vec<_> = fitting.chunks(4096).collect();
        run(&mut Get::new(Rules::Der), &chunks, note).expect("the maximum fits");
        contents.push(7);
        assert!(
            element(Tag::OCTET_STRING, &contents)
                .emitter(Rules::Der)
                .is_err()
        );
        let mut indefinite = vec![0x30, 0x80];
        for _ in 0..(MAX_INPUT / 2) {
            indefinite.extend_from_slice(&[5, 0]);
        }
        indefinite.extend_from_slice(&[0, 0]);
        let chunks: Vec<_> = indefinite.chunks(4096).collect();
        assert!(run(&mut Get::new(Rules::Ber), &chunks, note).is_err());
    }

    #[test]
    fn asn1_borrowed_values_reject_trailing_contents_and_reset_cleanly() {
        refused(element(Tag::SEQUENCE, &[5, 0, 1]), Rules::Der);
        let primitive = encoded(element(Tag::OCTET_STRING, &[1, 2, 3]), Rules::Der);
        let mut parser = Get::new(Rules::Der);
        let before = run(&mut parser, &[&primitive], note).expect("one value");
        parser.reset();
        let after = run(&mut parser, &[&primitive], note).expect("one value again");
        assert_eq!(before, after);
        let many = [primitive.clone(), primitive.clone()].concat();
        read::<{ u32::MAX }, false>(&many, Rules::Der).expect("consecutive independent roots");
        let mut emitter = element(Tag::OCTET_STRING, &[1, 2, 3])
            .emitter(Rules::Der)
            .unwrap();
        assert_eq!(emitter.emit(&mut []), (0, false));
    }

    #[test]
    fn asn1_utf8_acceptance_agrees_with_rust_for_varied_bytes() {
        let mut varied = Varied(81);
        for _ in 0..10000 {
            let len = (varied.next() % 12) as usize;
            let bytes = varied.bytes(len);
            let ours = element(Tag::UTF8_STRING, &bytes).emitter(Rules::Der);
            assert_eq!(ours.is_ok(), core::str::from_utf8(&bytes).is_ok());
        }
    }

    #[test]
    fn asn1_independent_der_encoders_and_decoders_agree_on_text_octets_and_times() {
        for text in ["", "hello", "héllø €𐀀"] {
            let bytes = roundtrip(element(Tag::UTF8_STRING, text.as_bytes()), Rules::Der);
            let theirs = der::asn1::Utf8StringRef::from_der(&bytes).unwrap();
            assert_eq!(theirs.as_str(), text);
            let mut out = [0; 128];
            assert_eq!(theirs.encode_to_slice(&mut out).unwrap(), bytes);
        }
        for octets in [&[][..], &[0, 255, 7], &[0xa5; 128]] {
            let bytes = roundtrip(element(Tag::OCTET_STRING, octets), Rules::Der);
            let theirs = der::asn1::OctetStringRef::from_der(&bytes).unwrap();
            assert_eq!(theirs.as_bytes(), octets);
            let mut out = [0; 256];
            assert_eq!(theirs.encode_to_slice(&mut out).unwrap(), bytes);
        }
        for (tag, text) in [
            (Tag::PRINTABLE_STRING, "aZ09 '()+,-./:=?"),
            (Tag::IA5_STRING, "a@b\0"),
        ] {
            let bytes = roundtrip(element(tag, text.as_bytes()), Rules::Der);
            if tag == Tag::PRINTABLE_STRING {
                assert_eq!(
                    der::asn1::PrintableStringRef::from_der(&bytes)
                        .unwrap()
                        .as_str(),
                    text
                );
            } else {
                assert_eq!(
                    der::asn1::Ia5StringRef::from_der(&bytes).unwrap().as_str(),
                    text
                );
            }
        }
        let bytes = roundtrip(
            element(Tag::GENERALIZED_TIME, b"20240229120000Z"),
            Rules::Der,
        );
        let theirs = der::asn1::GeneralizedTime::from_der(&bytes).unwrap();
        let mut out = [0; 64];
        assert_eq!(theirs.encode_to_slice(&mut out).unwrap(), bytes);
        // The independent implementation supports only years since the Unix epoch.
        for text in [b"700101000000Z", b"240229120000Z", b"000229235959Z"] {
            let bytes = roundtrip(element(Tag::UTC_TIME, text), Rules::Der);
            let theirs = der::asn1::UtcTime::from_der(&bytes).unwrap();
            assert_eq!(theirs.encode_to_slice(&mut out).unwrap(), bytes);
        }
        let bytes = roundtrip(element(Tag::BMP_STRING, &[0, b'a', 0x20, 0xac]), Rules::Der);
        assert_eq!(
            der::asn1::BmpString::from_der(&bytes).unwrap().as_bytes(),
            &[0, b'a', 0x20, 0xac]
        );
        let contents = [
            encoded(element(Tag::INTEGER, &[1]), Rules::Der),
            encoded(element(Tag::INTEGER, &[0, 128]), Rules::Der),
        ]
        .concat();
        let bytes = roundtrip(element(Tag::SEQUENCE, &contents), Rules::Der);
        let theirs = der::asn1::SequenceOf::<i128, 2>::from_der(&bytes).unwrap();
        assert_eq!(theirs.iter().copied().collect::<Vec<_>>(), vec![1, 128]);
    }
}
