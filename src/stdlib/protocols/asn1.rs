//! ASN.1 BER and DER: reading and writing tags, lengths and values, with no
//! I/O.
//!
//! This is an encoding layer. `Frame` implements `Wire`, `Elements` decodes a
//! stream, and `Reader` and `Writer` handle individual values. It does not
//! compile ASN.1 schemas or implement the sessions, services, or cryptography
//! of protocols that use ASN.1.
//!
//! ASN.1 describes data structures, and its encoding rules turn them into
//! bytes. The Basic Encoding Rules (BER) allow several encodings of one
//! value. The Distinguished Encoding Rules (DER) allow exactly one. LDAP,
//! Kerberos and SNMP speak BER. X.509 certificates, OCSP and most other
//! signed structures use DER. Each value is a TLV: a tag that says what it
//! is, a length, and the contents. A constructed value's contents are more
//! TLVs. This module follows ITU-T X.690 (02/2021), the BER and DER
//! specification, and the character sets and time formats of ITU-T X.680.
//!
//! Nothing here reads a socket. A world that plays an LDAP server pushes the
//! bytes it reads from a connection to a [`Stream<Elements>`](fictionet::stdlib::codec::Stream),
//! gets one message's bytes at a time, and walks each one with a [`Reader`]. A world that
//! checks a certificate reads it with [`Rules::Der`], so any encoding DER
//! does not allow is refused. Replies are built with a [`Writer`], which
//! always writes DER. DER is also valid BER, so a reader under either rules
//! accepts what a writer writes. What the values mean (which sequence is a
//! bind request, which object identifier names which algorithm) is up to
//! world code.
//!
//! Every reader checks lengths, nesting and character sets, because the
//! agent can send any bytes it likes. Elements are at most [`MAX_INPUT`]
//! bytes, and constructed values nest at most [`MAX_DEPTH`] deep.
//! [`validate_der`] checks one complete DER value without allocating.
//! [`validate_der_wrapped`] also accounts for enclosing wrappers without
//! writing them.
//!
//! ```
//! use fictionet::stdlib::protocols::asn1::{Error, Oid, Reader, Rules, Writer};
//!
//! // An AlgorithmIdentifier for sha256WithRSAEncryption, as X.509 writes it.
//! let oid: Oid = "1.2.840.113549.1.1.11".parse().unwrap();
//! let mut w = Writer::new();
//! w.sequence(|w| {
//!     w.oid(&oid);
//!     w.null();
//! });
//! let der = w.finish().unwrap();
//! assert_eq!(der, [0x30, 0x0d, 0x06, 0x09, 0x2a, 0x86, 0x48, 0x86, 0xf7, 0x0d, 0x01, 0x01, 0x0b, 0x05, 0x00]);
//!
//! let mut r = Reader::new(&der, Rules::Der);
//! let mut fields = r.read_sequence().unwrap();
//! assert_eq!(fields.read_oid().unwrap().to_string(), "1.2.840.113549.1.1.11");
//! fields.read_null().unwrap();
//! fields.finish().unwrap();
//! r.finish().unwrap();
//!
//! // The same value in BER with an indefinite length. BER reads it; DER
//! // refuses it.
//! let mut ber = vec![0x30, 0x80];
//! ber.extend_from_slice(&der[2..]);
//! ber.extend_from_slice(&[0x00, 0x00]);
//! let mut fields = Reader::new(&ber, Rules::Ber).read_sequence().unwrap();
//! assert_eq!(fields.read_oid().unwrap(), oid);
//! assert_eq!(Reader::new(&ber, Rules::Der).read_sequence().err(), Some(Error::Indefinite));
//! ```

use std::borrow::Cow;
use std::cmp::Ordering;
use std::fmt;

use fictionet::stdlib::codec::{Decode, Step, Wire, ber};

/// Implements DER [`Wire`] parsing and checked writing for a protocol item.
///
/// Pass the item and error types, the refusal value,
/// and optional docs for each method. Omitting docs uses the standard DER
/// refusals. The item supplies `encode` and `decode` methods.
#[macro_export]
macro_rules! der_wire {
    (impl Wire for $item:ty, $error:ty, $unwritable:expr) => {
        fictionet::der_wire!(impl Wire for $item, $error, $unwritable, [
            /// Reads one complete DER value. Refuses malformed fields,
            /// trailing bytes, and exceeded limits. See this type's docs.
        ], [
            /// Appends DER. Refuses invalid fields, exceeded limits, and
            /// values that change when encoded. See this type's docs.
            /// Leaves the destination unchanged on error.
        ]);
    };
    (impl Wire for $item:ty, $error:ty, $unwritable:expr,
     [$(#[$parse:meta])*], [$(#[$write:meta])*]) => {
        impl fictionet::stdlib::codec::Wire for $item {
            type ParseError = $error;
            type WriteError = $error;

            $(#[$parse])*
            fn parse(bytes: &[u8]) -> Result<Self, $error> {
                Self::decode(bytes)
            }

            $(#[$write])*
            fn write(&self, out: &mut Vec<u8>) -> Result<(), $error> {
                fictionet::stdlib::codec::write_checked(self, Self::encode, Self::decode, $unwritable, out)
            }
        }
    };
}

/// The longest element, header and contents together, a reader accepts and
/// a writer writes. A [`Stream<Elements>`](fictionet::stdlib::codec::Stream) never holds much more than this.
pub const MAX_INPUT: usize = 1 << 20;
/// How deep constructed values may nest. Elements read straight from the
/// input are at depth 0, their children at depth 1, and so on. A
/// constructed element at this depth can be read but not opened. One with
/// an indefinite length cannot be read either, since finding its end means
/// looking inside it.
pub const MAX_DEPTH: usize = 32;
/// The most octets a long-form length may have after its first octet. BER
/// allows up to 126, but no element under [`MAX_INPUT`] needs more than 3.
pub const MAX_LENGTH_OCTETS: usize = 4;
/// The longest object identifier's contents, in bytes.
pub const MAX_OID_LEN: usize = 255;
/// The longest UTCTime or GeneralizedTime text.
pub const MAX_TIME_LEN: usize = 64;

/// Which encoding rules a reader holds input to.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Rules {
    /// The Basic Encoding Rules: indefinite lengths, long-form lengths with
    /// spare octets, strings split into segments, and any nonzero byte for
    /// TRUE are all allowed.
    Ber,
    /// The Distinguished Encoding Rules: one encoding per value. Lengths
    /// are definite and as short as they can be, strings are primitive,
    /// and sets are in order.
    Der,
}

/// Why bytes are not the ASN.1 a reader asked for, or why a writer could
/// not write a value.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Error {
    /// The input ends inside an element, or an element runs past the end
    /// of the one holding it.
    Truncated,
    /// An element, or a value a writer was given, is longer than
    /// [`MAX_INPUT`].
    TooLong,
    /// Constructed values nest deeper than [`MAX_DEPTH`].
    TooDeep,
    /// The identifier octets are malformed: a number below 31 in the long
    /// form, a long form with a leading zero group, a number too large for
    /// 32 bits, or a tag a writer may not use.
    Tag,
    /// The length octets are malformed: the reserved value 0xFF, or more
    /// than [`MAX_LENGTH_OCTETS`] octets.
    Length,
    /// Under DER, a length written in more octets than it needs.
    NonMinimalLength,
    /// An indefinite length where it is not allowed: under DER, or on a
    /// primitive element.
    Indefinite,
    /// An end-of-contents marker (tag 0) outside an indefinite length, or
    /// one that is malformed.
    Eoc,
    /// The next element has another tag. For [`Reader::read_text`],
    /// `expected` is UTF8String and stands for any string type.
    Unexpected {
        /// The tag that was asked for.
        expected: Tag,
        /// The tag that came.
        found: Tag,
    },
    /// The reader has no more elements.
    Empty,
    /// Bytes remain after the last element that was expected.
    Trailing,
    /// A primitive element was opened as if it held other elements.
    Primitive,
    /// A constructed element where only the primitive form is allowed: a
    /// boolean, integer, null or object identifier, or under DER, a string.
    Constructed,
    /// A boolean's contents are not one byte, or under DER, not 0x00 or
    /// 0xFF.
    Boolean,
    /// An integer's contents are empty or start with a redundant byte, or
    /// the integer does not fit the type asked for.
    Integer,
    /// A null has contents.
    Null,
    /// A bit string's unused-bit count is above 7 or set on an empty
    /// string, a segment other than the last has unused bits, or under DER
    /// the unused bits are not zero.
    BitString,
    /// An object identifier is empty, too long, or has a malformed or
    /// oversized arc.
    Oid,
    /// A string holds characters its type does not allow, or a type whose
    /// character set this module does not decode was asked for as text.
    Charset,
    /// A UTCTime or GeneralizedTime is not well formed, names a date or
    /// time that does not exist, or under DER, is not in the one form DER
    /// allows.
    Time,
    /// Under DER, a set's elements are out of order, or a writer's set has
    /// two elements with the same tag.
    SetOrder,
    /// [`Writer::implicit`] or [`Writer::explicit`] was given a closure
    /// that did not write exactly one element.
    Implicit,
}

fictionet::error_display!(Error, f, {
    Error::Truncated => f.write_str("input ends inside an element"),
    Error::TooLong => write!(f, "element longer than {MAX_INPUT} bytes"),
    Error::TooDeep => write!(f, "values nested deeper than {MAX_DEPTH}"),
    Error::Tag => f.write_str("malformed tag"),
    Error::Length => f.write_str("malformed length"),
    Error::NonMinimalLength => f.write_str("length not in its shortest form (DER)"),
    Error::Indefinite => f.write_str("indefinite length not allowed here"),
    Error::Eoc => f.write_str("misplaced or malformed end-of-contents"),
    Error::Unexpected { expected, found } => {
        write!(f, "expected {expected}, found {found}")
    }
    Error::Empty => f.write_str("no more elements"),
    Error::Trailing => f.write_str("bytes after the last element"),
    Error::Primitive => {
        f.write_str("primitive element where a constructed one was expected")
    }
    Error::Constructed => {
        f.write_str("constructed element where a primitive one was expected")
    }
    Error::Boolean => f.write_str("malformed boolean"),
    Error::Integer => f.write_str("malformed or out-of-range integer"),
    Error::Null => f.write_str("null with contents"),
    Error::BitString => f.write_str("malformed bit string"),
    Error::Oid => f.write_str("malformed object identifier"),
    Error::Charset => f.write_str("characters outside the string type's set"),
    Error::Time => f.write_str("malformed time"),
    Error::SetOrder => f.write_str("set elements out of order or repeated"),
    Error::Implicit => f.write_str("a tag needs exactly one element under it"),
});

/// A tag's class: who defined its number.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Class {
    /// Defined by X.680 itself, such as INTEGER or SEQUENCE.
    Universal,
    /// Defined by one application's specification, such as LDAP's
    /// BindRequest.
    Application,
    /// Meaningful only inside the structure that holds it, such as `[0]`.
    ContextSpecific,
    /// Defined by a private agreement.
    Private,
}

impl Class {
    fn bits(self) -> u8 {
        (self as u8) << 6
    }

    fn from_bits(b: u8) -> Class {
        match b >> 6 {
            0 => Class::Universal,
            1 => Class::Application,
            2 => Class::ContextSpecific,
            _ => Class::Private,
        }
    }
}

/// An element's tag: its class, whether its contents are more elements,
/// and its number.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Tag {
    /// Who defined the number.
    pub class: Class,
    /// Whether the contents are more elements (constructed) or the value's
    /// own bytes (primitive).
    pub constructed: bool,
    /// The tag number.
    pub number: u32,
}
// Universal tag assignments from ITU-T X.680.
impl Tag {
    /// BOOLEAN (UNIVERSAL 1): a true or false value.
    pub const BOOLEAN: Tag = Tag::universal(1);
    /// INTEGER (UNIVERSAL 2): a signed whole number.
    pub const INTEGER: Tag = Tag::universal(2);
    /// BIT STRING (UNIVERSAL 3): an ordered sequence of bits.
    pub const BIT_STRING: Tag = Tag::universal(3);
    /// OCTET STRING (UNIVERSAL 4): an ordered sequence of bytes.
    pub const OCTET_STRING: Tag = Tag::universal(4);
    /// NULL (UNIVERSAL 5): a value with no contents.
    pub const NULL: Tag = Tag::universal(5);
    /// OBJECT IDENTIFIER (UNIVERSAL 6): a path of numeric arcs naming an object.
    pub const OID: Tag = Tag::universal(6);
    /// ENUMERATED (UNIVERSAL 10): a value from a named set of alternatives.
    pub const ENUMERATED: Tag = Tag::universal(10);
    /// UTF8String (UNIVERSAL 12): text encoded as UTF-8.
    pub const UTF8_STRING: Tag = Tag::universal(12);
    /// SEQUENCE or SEQUENCE OF (UNIVERSAL 16): an ordered collection of values.
    pub const SEQUENCE: Tag = Tag::universal(16).as_constructed();
    /// SET or SET OF (UNIVERSAL 17): an unordered collection of values.
    pub const SET: Tag = Tag::universal(17).as_constructed();
    /// NumericString (UNIVERSAL 18): digits and spaces.
    pub const NUMERIC_STRING: Tag = Tag::universal(18);
    /// PrintableString (UNIVERSAL 19): letters, digits, spaces, and selected punctuation.
    pub const PRINTABLE_STRING: Tag = Tag::universal(19);
    /// TeletexString (UNIVERSAL 20): text from the Teletex character repertoire.
    pub const TELETEX_STRING: Tag = Tag::universal(20);
    /// VideotexString (UNIVERSAL 21): text from the Videotex character repertoire.
    pub const VIDEOTEX_STRING: Tag = Tag::universal(21);
    /// IA5String (UNIVERSAL 22): text from the seven-bit IA5 character repertoire.
    pub const IA5_STRING: Tag = Tag::universal(22);
    /// UTCTime (UNIVERSAL 23): a date and time with a two-digit year.
    pub const UTC_TIME: Tag = Tag::universal(23);
    /// GeneralizedTime (UNIVERSAL 24): a date and time with a four-digit year.
    pub const GENERALIZED_TIME: Tag = Tag::universal(24);
    /// GraphicString (UNIVERSAL 25): graphic characters from registered character sets.
    pub const GRAPHIC_STRING: Tag = Tag::universal(25);
    /// VisibleString (UNIVERSAL 26): printing ASCII characters, including space.
    pub const VISIBLE_STRING: Tag = Tag::universal(26);
    /// GeneralString (UNIVERSAL 27): graphic and control characters from registered sets.
    pub const GENERAL_STRING: Tag = Tag::universal(27);
    /// UniversalString (UNIVERSAL 28): text from the ISO/IEC 10646 character repertoire.
    pub const UNIVERSAL_STRING: Tag = Tag::universal(28);
    /// BMPString (UNIVERSAL 30): text from the Unicode Basic Multilingual Plane.
    pub const BMP_STRING: Tag = Tag::universal(30);
}

impl Tag {
    /// A primitive universal tag.
    pub const fn universal(number: u32) -> Tag {
        Tag {
            class: Class::Universal,
            constructed: false,
            number,
        }
    }

    /// A primitive application tag, `[APPLICATION number]`.
    pub const fn application(number: u32) -> Tag {
        Tag {
            class: Class::Application,
            constructed: false,
            number,
        }
    }

    /// A primitive context-specific tag, `[number]`.
    pub const fn context(number: u32) -> Tag {
        Tag {
            class: Class::ContextSpecific,
            constructed: false,
            number,
        }
    }

    /// A primitive private tag, `[PRIVATE number]`.
    pub const fn private(number: u32) -> Tag {
        Tag {
            class: Class::Private,
            constructed: false,
            number,
        }
    }

    /// The same tag in constructed form.
    pub const fn as_constructed(self) -> Tag {
        Tag {
            class: self.class,
            constructed: true,
            number: self.number,
        }
    }

    /// Whether two tags have the same class and number, in either form.
    pub fn same_type(self, other: Tag) -> bool {
        self.class == other.class && self.number == other.number
    }

    /// Reads the identifier octets at the start of `b`, and how many bytes
    /// they took.
    pub fn parse(b: &[u8]) -> Result<(Tag, usize), Error> {
        read_tag(b, 0)
    }

    /// Appends the identifier octets to `out`: one byte for numbers below
    /// 31, and otherwise 0x1F-style long form in as few bytes as it takes.
    pub fn encode(self, out: &mut Vec<u8>) {
        let first = self.class.bits() | if self.constructed { 0x20 } else { 0 };
        if self.number < 31 {
            out.push(first | self.number as u8);
        } else {
            out.push(first | 0x1f);
            ber::write_base128(out, u128::from(self.number), u128::MAX)
                .expect("tag number fits u128");
        }
    }
}

impl fmt::Display for Tag {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let class = match self.class {
            Class::Universal => "UNIVERSAL ",
            Class::Application => "APPLICATION ",
            Class::ContextSpecific => "",
            Class::Private => "PRIVATE ",
        };
        write!(f, "[{class}{}]", self.number)?;
        if self.constructed {
            f.write_str(" constructed")?;
        }
        Ok(())
    }
}

/// An element's length.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Length {
    /// The contents are this many bytes.
    Definite(usize),
    /// The contents run to an end-of-contents marker, two zero bytes. BER
    /// allows this on constructed elements only.
    Indefinite,
}

/// An element's identifier and length octets.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Header {
    /// The tag.
    pub tag: Tag,
    /// The length of the contents.
    pub length: Length,
    /// How many bytes the identifier and length octets took.
    pub len: usize,
}

/// The capacity floor for ASN.1 message decoders. It leaves room for
/// any header [`Header::parse`] reads or refuses, even with a tiny limit.
pub const HEADER_ROOM: usize = 16;

impl Header {
    /// Reads the header at the start of `b` under `rules`. It returns
    /// [`Error::Truncated`] if `b` ends inside it.
    pub fn parse(b: &[u8], rules: Rules) -> Result<Header, Error> {
        read_header(b, 0, rules)
    }
}

/// A header and its announced extent, before applying message size limits.
///
/// BER constructed indefinite headers are retained so a protocol can check
/// its tag before refusing the indefinite length. This does not scan bodies.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Prefix {
    header: Header,
    /// Header and contents together, or `None` for an indefinite length.
    /// An extent that overflows `usize` is saturated to [`usize::MAX`].
    pub total: Option<usize>,
}

impl Prefix {
    /// Reads a header without allocating or moving a cursor. An unfinished
    /// header returns `Ok(None)`; the body need not be present. Tag syntax,
    /// [`MAX_LENGTH_OCTETS`], DER minimality, and indefinite-length rules
    /// match [`Header::parse`]. Announcements above [`MAX_INPUT`] are retained.
    /// Call [`Self::header`] for the usual content limit, then [`Self::frame_len`]
    /// with the protocol's total limit before consuming a frame.
    ///
    /// ```
    /// use fictionet::stdlib::protocols::asn1::{Error, Prefix, Rules, Tag};
    /// assert_eq!(Prefix::parse(&[0x30, 0x82, 1], Rules::Der), Ok(None));
    /// let prefix = Prefix::parse(&[0x30, 0x82, 1, 0], Rules::Der).unwrap().unwrap();
    /// assert_eq!(prefix.header().unwrap().tag, Tag::SEQUENCE);
    /// assert_eq!(prefix.total, Some(260));
    /// assert_eq!(prefix.frame_len(4, 260), Ok(None));
    /// assert_eq!(prefix.frame_len(260, 260), Ok(Some(260)));
    /// assert_eq!(prefix.frame_len(4, 259), Err(Error::TooLong));
    /// // Even a refused frame keeps its announced length for diagnostics.
    /// assert_eq!(prefix.total, Some(260));
    /// ```
    pub fn parse(b: &[u8], rules: Rules) -> Result<Option<Self>, Error> {
        let header = match read_header_prefix(b, 0, rules) {
            Ok(header) => header,
            Err(Error::Truncated) => return Ok(None),
            Err(e) => return Err(e),
        };
        let total = match header.length {
            Length::Definite(n) => Some(header.len.saturating_add(n)),
            Length::Indefinite => None,
        };
        Ok(Some(Self { header, total }))
    }

    /// The header, with the same content limit as [`Header::parse`].
    /// Returns [`Error::TooLong`] if the announced contents exceed [`MAX_INPUT`].
    /// The announced [`Self::total`] remains available on failure.
    pub fn header(&self) -> Result<Header, Error> {
        check_header_length(self.header)
    }

    /// The definite frame's length if `input_len` holds it, or `Ok(None)`
    /// if its body is incomplete. Checks [`Self::header`], then refuses
    /// indefinite lengths and totals above `limit` before checking body
    /// availability. No bytes are consumed or body contents checked.
    /// Callers translate errors and advance only after accepting the frame.
    pub fn frame_len(&self, input_len: usize, limit: usize) -> Result<Option<usize>, Error> {
        self.header()?;
        let total = self.total.ok_or(Error::Indefinite)?;
        if total > limit {
            return Err(Error::TooLong);
        }
        Ok((input_len >= total).then_some(total))
    }
}

/// Appends a definite length in its shortest form.
#[inline]
pub fn encode_length(n: usize, out: &mut Vec<u8>) {
    if n < 0x80 {
        out.push(n as u8);
    } else {
        let bytes = (n as u64).to_be_bytes();
        let skip = bytes.iter().take_while(|&&b| b == 0).count();
        out.push(0x80 | (8 - skip) as u8);
        out.extend_from_slice(&bytes[skip..]);
    }
}

/// The byte at `i` of an element that starts at `b[0]`. Past
/// [`MAX_INPUT`] the element is too long, whatever `b` holds.
fn at(b: &[u8], i: usize) -> Result<u8, Error> {
    if i >= MAX_INPUT {
        return Err(Error::TooLong);
    }
    b.get(i).copied().ok_or(Error::Truncated)
}

/// The tag at `b[start..]` and the index after it.
fn read_tag(b: &[u8], start: usize) -> Result<(Tag, usize), Error> {
    let first = at(b, start)?;
    let mut i = start + 1;
    let class = Class::from_bits(first);
    let constructed = first & 0x20 != 0;
    let mut number = u32::from(first & 0x1f);
    if number == 31 {
        number = 0;
        let mut leading = true;
        loop {
            let c = at(b, i)?;
            i += 1;
            // The first subsequent octet may not be a zero group (8.1.2.4.2 c).
            if leading && c == 0x80 {
                return Err(Error::Tag);
            }
            leading = false;
            if number >> 25 != 0 {
                return Err(Error::Tag);
            }
            number = number << 7 | u32::from(c & 0x7f);
            if c & 0x80 == 0 {
                break;
            }
        }
        // Numbers below 31 must use the one-byte form (8.1.2.2).
        if number < 31 {
            return Err(Error::Tag);
        }
    }
    Ok((
        Tag {
            class,
            constructed,
            number,
        },
        i,
    ))
}

/// The header at `b[start..]`, with `len` counted from `start`.
fn read_header(b: &[u8], start: usize, rules: Rules) -> Result<Header, Error> {
    check_header_length(read_header_prefix(b, start, rules)?)
}

fn check_header_length(header: Header) -> Result<Header, Error> {
    if matches!(header.length, Length::Definite(n) if n > MAX_INPUT) {
        return Err(Error::TooLong);
    }
    Ok(header)
}

fn read_header_prefix(b: &[u8], start: usize, rules: Rules) -> Result<Header, Error> {
    let (tag, i) = read_tag(b, start)?;
    let end = b.len().min(MAX_INPUT);
    let prefix = ber::read_length(
        &b[i..end],
        ber::LengthPolicy {
            max_octets: MAX_LENGTH_OCTETS,
            minimal: rules == Rules::Der,
        },
    )
    .map_err(|e| match e {
        ber::Error::Reserved | ber::Error::Octets => Error::Length,
        ber::Error::NonMinimal => Error::NonMinimalLength,
        ber::Error::Overflow => Error::TooLong,
        ber::Error::NonMinimalBase128 | ber::Error::Base128Limit => Error::Oid,
    })?
    .ok_or(if end == MAX_INPUT {
        Error::TooLong
    } else {
        Error::Truncated
    })?;
    let length = match prefix.value {
        None => {
            if rules == Rules::Der || !tag.constructed {
                return Err(Error::Indefinite);
            }
            Length::Indefinite
        }
        Some(v) => Length::Definite(v),
    };
    Ok(Header {
        tag,
        length,
        len: i + prefix.len - start,
    })
}

fn is_eoc_tag(tag: Tag) -> bool {
    tag.class == Class::Universal && tag.number == 0
}

/// Finds the element at the start of `b`, at nesting depth `depth`. It
/// returns the header, where the contents end, and where the element ends.
/// An indefinite length is followed to its end-of-contents marker without
/// recursion: only headers are read, and a count of open elements is kept.
fn extent(b: &[u8], rules: Rules, depth: usize) -> Result<(Header, usize, usize), Error> {
    let h = read_header(b, 0, rules)?;
    if is_eoc_tag(h.tag) {
        return Err(Error::Eoc);
    }
    let n = match h.length {
        Length::Definite(n) => n,
        Length::Indefinite => {
            if depth >= MAX_DEPTH {
                return Err(Error::TooDeep);
            }
            return match scan(
                b,
                rules,
                depth,
                Scan {
                    pos: h.len,
                    open: 1,
                },
            )? {
                Ok((eoc, end)) => Ok((h, eoc, end)),
                Err(_) => Err(Error::Truncated),
            };
        }
    };
    let end = end_of(b, h.len, n)?;
    Ok((h, end, end))
}

/// How far a scan of an indefinite length has come: the start of the next
/// header to read, and how many elements are still open.
#[derive(Clone, Copy, Debug)]
struct Scan {
    pos: usize,
    open: usize,
}

/// Follows an indefinite length in `b`, from `at`, to its end-of-contents
/// marker. It returns where the marker starts and where the element ends,
/// or, if `b` ends first, where to go on from once more bytes come.
fn scan(
    b: &[u8],
    rules: Rules,
    depth: usize,
    at: Scan,
) -> Result<Result<(usize, usize), Scan>, Error> {
    let Scan { mut pos, mut open } = at;
    loop {
        let here = Scan { pos, open };
        let c = match read_header(b, pos, rules) {
            Ok(c) => c,
            Err(Error::Truncated) => return Ok(Err(here)),
            Err(e) => return Err(e),
        };
        let next = pos + c.len;
        if is_eoc_tag(c.tag) {
            // The marker is exactly two zero octets (X.690 8.1.5).
            if c.tag.constructed || c.len != 2 || c.length != Length::Definite(0) {
                return Err(Error::Eoc);
            }
            open -= 1;
            if open == 0 {
                return Ok(Ok((pos, next)));
            }
            pos = next;
            continue;
        }
        match c.length {
            Length::Definite(n) => match end_of(b, next, n) {
                Ok(end) => pos = end,
                Err(Error::Truncated) => return Ok(Err(here)),
                Err(e) => return Err(e),
            },
            Length::Indefinite => {
                if depth + open >= MAX_DEPTH {
                    return Err(Error::TooDeep);
                }
                open += 1;
                pos = next;
            }
        }
    }
}

/// Where `n` bytes of contents starting at `start` end, if `b` holds them.
fn end_of(b: &[u8], start: usize, n: usize) -> Result<usize, Error> {
    let end = start.checked_add(n).ok_or(Error::TooLong)?;
    if end > MAX_INPUT {
        return Err(Error::TooLong);
    }
    if end > b.len() {
        return Err(Error::Truncated);
    }
    Ok(end)
}

/// How long the element at the start of `b` is, header, contents and any
/// end-of-contents marker together. It returns `Ok(None)` if `b` holds only
/// part of it. Only headers are checked; the values inside are read later,
/// with a [`Reader`].
pub fn element_len(b: &[u8], rules: Rules) -> Result<Option<usize>, Error> {
    match extent(b, rules, 0) {
        Ok((_, _, total)) => Ok(Some(total)),
        Err(Error::Truncated) => Ok(None),
        Err(e) => Err(e),
    }
}

/// One encoded BER element, bounded by [`MAX_INPUT`].
///
/// Only framing is checked. Use [`Reader`] to interpret its contents.
/// [`Wire`] reads exactly one element and writes its bytes unchanged.
/// The borrowed [`Element`] and [`Reader`] keep their existing APIs.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Frame(
    /// The tag, length, contents, and any end-of-contents marker.
    pub Vec<u8>,
);

impl Wire for Frame {
    type ParseError = Error;
    type WriteError = Error;

    /// Reads exactly one BER element. Refuses bad framing, trailing bytes,
    /// and input above [`MAX_INPUT`]. Does not interpret the contents.
    fn parse(bytes: &[u8]) -> Result<Self, Error> {
        check_frame(bytes)?;
        Ok(Self(bytes.to_vec()))
    }

    /// Appends the stored BER element unchanged. Refuses bad framing,
    /// trailing bytes, and input above [`MAX_INPUT`], leaving `out` unchanged.
    fn write(&self, out: &mut Vec<u8>) -> Result<(), Error> {
        check_frame(&self.0)?;
        out.extend_from_slice(&self.0);
        Ok(())
    }
}

fn check_frame(bytes: &[u8]) -> Result<(), Error> {
    if bytes.len() > MAX_INPUT {
        return Err(Error::TooLong);
    }
    match element_len(bytes, Rules::Ber)? {
        Some(n) if n == bytes.len() => Ok(()),
        Some(_) => Err(Error::Trailing),
        None => Err(Error::Truncated),
    }
}

/// Reads ASN.1 elements without holding input bytes.
///
/// Use with [`Stream<Elements>`](fictionet::stdlib::codec::Stream) for a buffer limited to [`MAX_INPUT`].
/// Partial elements return [`Step::Need`], including at EOF. The stream
/// reports truncation at EOF and framing errors once. An indefinite BER
/// length keeps a scan position relative to the unread start, so pushing
/// one byte at a time takes linear time. Only framing is checked.
///
/// ```
/// use fictionet::stdlib::{codec::{Stream, Wire, finish, pump}, protocols::asn1::{Elements, Frame, Rules}};
///
/// let bytes = Frame(vec![5, 0]).to_bytes()?;
/// let mut stream = Stream::new(Elements::new(Rules::Der));
/// let mut elements = Vec::new();
/// for byte in &bytes {
///     pump(&mut stream, core::slice::from_ref(byte), |item| elements.push(item))?;
/// }
/// finish(&mut stream, |item| elements.push(item))?;
/// assert_eq!(elements, [bytes]);
/// # Ok::<(), Box<dyn core::error::Error>>(())
/// ```
#[derive(Clone, Debug)]
pub struct Elements {
    rules: Rules,
    resume: Option<Scan>,
}

impl Elements {
    /// Creates an element decoder using `rules` and [`MAX_INPUT`].
    pub fn new(rules: Rules) -> Self {
        Self {
            rules,
            resume: None,
        }
    }

    /// The encoding rules used to frame elements.
    pub fn rules(&self) -> Rules {
        self.rules
    }
}

impl Decode for Elements {
    type Item = Vec<u8>;
    type Error = Error;
    const NAME: &'static str = "ASN.1";

    fn capacity(&self) -> usize {
        MAX_INPUT
    }

    fn decode(&mut self, input: &[u8], _eof: bool) -> Result<Step<Vec<u8>>, Error> {
        let at = match self.resume {
            Some(at) => Some(at),
            None => match read_header(input, 0, self.rules) {
                Ok(h) if h.length == Length::Indefinite && !is_eoc_tag(h.tag) => Some(Scan {
                    pos: h.len,
                    open: 1,
                }),
                _ => None,
            },
        };
        let total = match at {
            Some(at) => match scan(input, self.rules, 0, at)? {
                Ok((_, end)) => Some(end),
                Err(at) => {
                    self.resume = Some(at);
                    None
                }
            },
            None => element_len(input, self.rules)?,
        };
        let Some(total) = total else {
            return Ok(Step::Need);
        };
        let bytes = input.get(..total).ok_or(Error::Truncated)?;
        self.resume = None;
        Ok(Step::Item(bytes.to_vec(), total))
    }
}

/// One element: a tag, a length and contents, borrowed from the input.
/// Its methods read the contents as a value of some type. They do not
/// check the tag, so they read implicitly tagged values too.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Element<'a> {
    tag: Tag,
    contents: &'a [u8],
    raw: &'a [u8],
    indefinite: bool,
    rules: Rules,
    depth: usize,
}

impl<'a> Element<'a> {
    /// The tag.
    pub fn tag(&self) -> Tag {
        self.tag
    }

    /// The contents, without the header or any end-of-contents marker.
    pub fn contents(&self) -> &'a [u8] {
        self.contents
    }

    /// The whole element as it was read: header, contents and any
    /// end-of-contents marker.
    pub fn raw(&self) -> &'a [u8] {
        self.raw
    }

    /// Whether the element had an indefinite length.
    pub fn is_indefinite(&self) -> bool {
        self.indefinite
    }

    /// The rules it was read under.
    pub fn rules(&self) -> Rules {
        self.rules
    }

    /// How deep it is: 0 for an element read straight from the input.
    pub fn depth(&self) -> usize {
        self.depth
    }

    /// A reader over a constructed element's children.
    pub fn reader(&self) -> Result<Reader<'a>, Error> {
        if !self.tag.constructed {
            return Err(Error::Primitive);
        }
        if self.depth >= MAX_DEPTH {
            return Err(Error::TooDeep);
        }
        Ok(Reader {
            rest: self.contents,
            rules: self.rules,
            depth: self.depth + 1,
        })
    }

    /// A reader over a SET's children. Under DER it checks first that
    /// their tags are in ascending order, class first, then number, with
    /// none repeated (X.690 10.3). The order of a CHOICE inside a set
    /// depends on the schema, so a set holding one may need
    /// [`Element::reader`] instead.
    pub fn set_reader(&self) -> Result<Reader<'a>, Error> {
        let r = self.reader()?;
        if self.rules == Rules::Der {
            let mut prev: Option<Tag> = None;
            for e in r.clone() {
                let t = e?.tag;
                if prev.is_some_and(|p| (p.class, p.number) >= (t.class, t.number)) {
                    return Err(Error::SetOrder);
                }
                prev = Some(t);
            }
        }
        Ok(r)
    }

    /// A reader over a SET OF's children. Under DER it checks first that
    /// their encodings are in ascending order, compared as octet strings
    /// padded with zeros (X.690 11.6).
    pub fn set_of_reader(&self) -> Result<Reader<'a>, Error> {
        let r = self.reader()?;
        if self.rules == Rules::Der {
            let mut prev: Option<&[u8]> = None;
            for e in r.clone() {
                let raw = e?.raw;
                if prev.is_some_and(|p| padded_cmp(p, raw) == Ordering::Greater) {
                    return Err(Error::SetOrder);
                }
                prev = Some(raw);
            }
        }
        Ok(r)
    }

    fn primitive(&self) -> Result<&'a [u8], Error> {
        if self.tag.constructed {
            Err(Error::Constructed)
        } else {
            Ok(self.contents)
        }
    }

    /// The contents as a BOOLEAN. BER takes any nonzero byte as TRUE; DER
    /// takes only 0xFF.
    pub fn boolean(&self) -> Result<bool, Error> {
        match (self.primitive()?, self.rules) {
            ([0x00], _) => Ok(false),
            ([0xff], _) => Ok(true),
            ([_], Rules::Ber) => Ok(true),
            _ => Err(Error::Boolean),
        }
    }

    /// The contents as an INTEGER (or ENUMERATED) of any size.
    pub fn integer(&self) -> Result<Integer<'a>, Error> {
        Integer::from_bytes(self.primitive()?)
    }

    /// Checks the contents are a NULL: none at all.
    pub fn null(&self) -> Result<(), Error> {
        if self.primitive()?.is_empty() {
            Ok(())
        } else {
            Err(Error::Null)
        }
    }

    /// The contents as an OBJECT IDENTIFIER.
    pub fn oid(&self) -> Result<Oid, Error> {
        Oid::from_contents(self.primitive()?)
    }

    /// The contents as an OCTET STRING. Under BER a constructed one is put
    /// back together from its segments; DER refuses that form.
    pub fn octet_string(&self) -> Result<Cow<'a, [u8]>, Error> {
        if !self.tag.constructed {
            return Ok(Cow::Borrowed(self.contents));
        }
        if self.rules == Rules::Der {
            return Err(Error::Constructed);
        }
        let mut out = Vec::new();
        self.append_segments(&mut out)?;
        Ok(Cow::Owned(out))
    }

    /// Appends the bytes of a constructed string's segments, each an OCTET
    /// STRING (X.690 8.7.3.2 and 8.23.6). Nesting is bounded by
    /// [`Element::reader`]'s depth check.
    fn append_segments(&self, out: &mut Vec<u8>) -> Result<(), Error> {
        for child in self.reader()? {
            let child = child?;
            if !child.tag.same_type(Tag::OCTET_STRING) {
                return Err(Error::Unexpected {
                    expected: Tag::OCTET_STRING,
                    found: child.tag,
                });
            }
            if child.tag.constructed {
                child.append_segments(out)?;
            } else {
                out.extend_from_slice(child.contents);
            }
        }
        Ok(())
    }

    /// The contents as a BIT STRING. Under BER a constructed one is put
    /// back together from its segments, and unused bits may hold anything;
    /// DER refuses both.
    pub fn bit_string(&self) -> Result<BitString<'a>, Error> {
        if !self.tag.constructed {
            let (unused, bytes) = bit_segment(self.contents, self.rules)?;
            return Ok(BitString {
                unused,
                bytes: Cow::Borrowed(bytes),
            });
        }
        if self.rules == Rules::Der {
            return Err(Error::Constructed);
        }
        let mut out = Vec::new();
        let mut unused = 0;
        self.append_bit_segments(&mut out, &mut unused)?;
        Ok(BitString {
            unused,
            bytes: Cow::Owned(out),
        })
    }

    fn append_bit_segments(&self, out: &mut Vec<u8>, unused: &mut u8) -> Result<(), Error> {
        for child in self.reader()? {
            let child = child?;
            if !child.tag.same_type(Tag::BIT_STRING) {
                return Err(Error::Unexpected {
                    expected: Tag::BIT_STRING,
                    found: child.tag,
                });
            }
            // Only the last segment may leave bits unused (8.6.4). Any
            // segment after one that did is refused, even an empty
            // constructed one.
            if *unused != 0 {
                return Err(Error::BitString);
            }
            if child.tag.constructed {
                child.append_bit_segments(out, unused)?;
            } else {
                let (u, bytes) = bit_segment(child.contents, self.rules)?;
                out.extend_from_slice(bytes);
                *unused = u;
            }
        }
        Ok(())
    }

    /// The contents as a string of type `kind`, as bytes, with its
    /// character set checked. Under BER a constructed one is put back
    /// together from its segments.
    pub fn string_bytes(&self, kind: StringKind) -> Result<Cow<'a, [u8]>, Error> {
        let b = self.octet_string()?;
        kind.check(&b)?;
        Ok(b)
    }

    /// The contents as a string of type `kind`, decoded to text. Types
    /// whose character sets this module does not decode give
    /// [`Error::Charset`]; read those with [`Element::string_bytes`].
    pub fn text(&self, kind: StringKind) -> Result<String, Error> {
        kind.decode(&self.octet_string()?)
    }

    /// The contents as a UTCTime, checked and returned as text, such as
    /// `"910506234540Z"`.
    pub fn utc_time(&self) -> Result<String, Error> {
        let b = self.string_bytes(StringKind::Visible)?;
        check_utc_time(&b, self.rules)?;
        String::from_utf8(b.into_owned()).map_err(|_| Error::Charset)
    }

    /// The contents as a GeneralizedTime, checked and returned as text,
    /// such as `"19920521000000Z"`.
    pub fn generalized_time(&self) -> Result<String, Error> {
        let b = self.string_bytes(StringKind::Visible)?;
        check_generalized_time(&b, self.rules)?;
        String::from_utf8(b.into_owned()).map_err(|_| Error::Charset)
    }
}

/// One primitive BIT STRING's unused-bit count and data bytes.
fn bit_segment(contents: &[u8], rules: Rules) -> Result<(u8, &[u8]), Error> {
    let (&unused, bytes) = contents.split_first().ok_or(Error::BitString)?;
    if unused > 7 || (bytes.is_empty() && unused != 0) {
        return Err(Error::BitString);
    }
    if rules == Rules::Der && bytes.last().is_some_and(|&b| b & !(0xffu8 << unused) != 0) {
        return Err(Error::BitString);
    }
    Ok((unused, bytes))
}

/// Compares two encodings as X.690 11.6 orders a SET OF: as octet strings,
/// the shorter padded with zeros.
fn padded_cmp(a: &[u8], b: &[u8]) -> Ordering {
    for i in 0..a.len().max(b.len()) {
        let (x, y) = (
            a.get(i).copied().unwrap_or(0),
            b.get(i).copied().unwrap_or(0),
        );
        if x != y {
            return x.cmp(&y);
        }
    }
    Ordering::Equal
}

/// Reads elements one after another from a run of bytes: the input, or a
/// constructed element's contents. It is also an iterator over them,
/// which stops after the first error.
#[derive(Clone, Debug)]
pub struct Reader<'a> {
    rest: &'a [u8],
    rules: Rules,
    depth: usize,
}

impl<'a> Reader<'a> {
    /// A reader over `input`, holding it to `rules`. Its elements are at
    /// depth 0.
    pub fn new(input: &'a [u8], rules: Rules) -> Reader<'a> {
        Reader {
            rest: input,
            rules,
            depth: 0,
        }
    }

    /// The rules the reader holds input to.
    pub fn rules(&self) -> Rules {
        self.rules
    }

    /// The depth of the elements it reads.
    pub fn depth(&self) -> usize {
        self.depth
    }

    /// The bytes not read yet.
    pub fn remaining(&self) -> &'a [u8] {
        self.rest
    }

    /// Whether every element has been read.
    pub fn is_empty(&self) -> bool {
        self.rest.is_empty()
    }

    /// Checks every element has been read, as the end of a sequence must.
    pub fn finish(&self) -> Result<(), Error> {
        if self.rest.is_empty() {
            Ok(())
        } else {
            Err(Error::Trailing)
        }
    }

    /// The next element, without reading past it.
    pub fn peek(&self) -> Result<Element<'a>, Error> {
        if self.rest.is_empty() {
            return Err(Error::Empty);
        }
        let (h, end, total) = extent(self.rest, self.rules, self.depth)?;
        Ok(Element {
            tag: h.tag,
            contents: &self.rest[h.len..end],
            raw: &self.rest[..total],
            indefinite: h.length == Length::Indefinite,
            rules: self.rules,
            depth: self.depth,
        })
    }

    /// The next element, whatever its tag.
    pub fn read(&mut self) -> Result<Element<'a>, Error> {
        let e = self.peek()?;
        self.rest = &self.rest[e.raw.len()..];
        Ok(e)
    }

    /// The next element, which must have `tag`'s class and number. The form
    /// is not compared, since BER may split a string into segments. On an
    /// error nothing is read.
    pub fn read_expected(&mut self, tag: Tag) -> Result<Element<'a>, Error> {
        let e = self.peek()?;
        if !e.tag.same_type(tag) {
            return Err(Error::Unexpected {
                expected: tag,
                found: e.tag,
            });
        }
        self.rest = &self.rest[e.raw.len()..];
        Ok(e)
    }

    /// The next element if it has `tag`'s class and number, for an
    /// OPTIONAL or DEFAULT field. It returns `None`, and reads nothing,
    /// when the reader is empty or the next element has another tag.
    pub fn read_optional(&mut self, tag: Tag) -> Result<Option<Element<'a>>, Error> {
        if self.rest.is_empty() {
            return Ok(None);
        }
        let e = self.peek()?;
        if !e.tag.same_type(tag) {
            return Ok(None);
        }
        self.rest = &self.rest[e.raw.len()..];
        Ok(Some(e))
    }

    /// Reads an optional explicit context field and returns its contents reader.
    /// A matching outer element is consumed before its form is checked.
    #[inline]
    pub fn read_optional_explicit(&mut self, number: u32) -> Result<Option<Reader<'a>>, Error> {
        self.read_optional(Tag::context(number))?
            .map(|e| e.reader())
            .transpose()
    }

    /// Reads an optional explicit context field with `f` and checks its end.
    /// An absent field leaves the reader unchanged.
    #[inline]
    pub fn read_optional_explicit_with<T, E: From<Error>>(
        &mut self,
        number: u32,
        f: impl FnOnce(&mut Reader<'a>) -> Result<T, E>,
    ) -> Result<Option<T>, E> {
        if self.is_empty() || !self.peek()?.tag().same_type(Tag::context(number)) {
            return Ok(None);
        }
        self.read_explicit_with(number, f).map(Some)
    }

    /// Reads an explicit context field with `f`, then checks that it is exhausted.
    /// The callback's error type preserves the caller's field errors.
    #[inline]
    pub fn read_explicit_with<T, E: From<Error>>(
        &mut self,
        number: u32,
        f: impl FnOnce(&mut Reader<'a>) -> Result<T, E>,
    ) -> Result<T, E> {
        let mut inner = self.read_explicit(number)?;
        let value = f(&mut inner)?;
        inner.finish()?;
        Ok(value)
    }

    /// Reads a BOOLEAN.
    pub fn read_boolean(&mut self) -> Result<bool, Error> {
        self.read_with(Tag::BOOLEAN, |e| e.boolean())
    }

    /// Reads an INTEGER of any size.
    pub fn read_integer(&mut self) -> Result<Integer<'a>, Error> {
        self.read_with(Tag::INTEGER, |e| e.integer())
    }

    /// Reads an INTEGER that fits an `i64`.
    pub fn read_i64(&mut self) -> Result<i64, Error> {
        self.read_with(Tag::INTEGER, |e| {
            e.integer()?.to_i64().ok_or(Error::Integer)
        })
    }

    /// Reads an INTEGER that fits a `u64`.
    pub fn read_u64(&mut self) -> Result<u64, Error> {
        self.read_with(Tag::INTEGER, |e| {
            e.integer()?.to_u64().ok_or(Error::Integer)
        })
    }

    /// Reads an ENUMERATED.
    pub fn read_enumerated(&mut self) -> Result<Integer<'a>, Error> {
        self.read_with(Tag::ENUMERATED, |e| e.integer())
    }

    /// Reads a NULL.
    pub fn read_null(&mut self) -> Result<(), Error> {
        self.read_with(Tag::NULL, |e| e.null())
    }

    /// Reads a BIT STRING.
    pub fn read_bit_string(&mut self) -> Result<BitString<'a>, Error> {
        self.read_with(Tag::BIT_STRING, |e| e.bit_string())
    }

    /// Reads an OCTET STRING.
    pub fn read_octet_string(&mut self) -> Result<Cow<'a, [u8]>, Error> {
        self.read_with(Tag::OCTET_STRING, |e| e.octet_string())
    }

    /// Reads an OBJECT IDENTIFIER.
    pub fn read_oid(&mut self) -> Result<Oid, Error> {
        self.read_with(Tag::OID, |e| e.oid())
    }

    /// Reads a string of any of the types in [`StringKind`], as text, with
    /// the type it had.
    pub fn read_text(&mut self) -> Result<(StringKind, String), Error> {
        let e = self.peek()?;
        let kind = StringKind::from_tag(e.tag).ok_or(Error::Unexpected {
            expected: Tag::UTF8_STRING,
            found: e.tag,
        })?;
        let text = e.text(kind)?;
        self.rest = &self.rest[e.raw.len()..];
        Ok((kind, text))
    }

    /// Reads a string of type `kind`, as bytes with its character set
    /// checked. This reads the types [`Reader::read_text`] cannot decode.
    pub fn read_string_bytes(&mut self, kind: StringKind) -> Result<Cow<'a, [u8]>, Error> {
        self.read_with(kind.tag(), |e| e.string_bytes(kind))
    }

    /// Reads a UTCTime, as checked text.
    pub fn read_utc_time(&mut self) -> Result<String, Error> {
        self.read_with(Tag::UTC_TIME, |e| e.utc_time())
    }

    /// Reads a GeneralizedTime, as checked text.
    pub fn read_generalized_time(&mut self) -> Result<String, Error> {
        self.read_with(Tag::GENERALIZED_TIME, |e| e.generalized_time())
    }

    /// Reads a SEQUENCE (or SEQUENCE OF), and returns a reader over its
    /// children.
    pub fn read_sequence(&mut self) -> Result<Reader<'a>, Error> {
        self.read_with(Tag::SEQUENCE, |e| e.reader())
    }

    /// Reads a SET, and returns a reader over its children. See
    /// [`Element::set_reader`] for what DER checks.
    pub fn read_set(&mut self) -> Result<Reader<'a>, Error> {
        self.read_with(Tag::SET, |e| e.set_reader())
    }

    /// Reads a SET OF, and returns a reader over its children. See
    /// [`Element::set_of_reader`] for what DER checks.
    pub fn read_set_of(&mut self) -> Result<Reader<'a>, Error> {
        self.read_with(Tag::SET, |e| e.set_of_reader())
    }

    /// Reads an explicitly tagged `[number]`, and returns a reader over
    /// what it wraps.
    pub fn read_explicit(&mut self, number: u32) -> Result<Reader<'a>, Error> {
        self.read_with(Tag::context(number), |e| e.reader())
    }

    /// Reads the next element if it has `tag`'s class and number and `f`
    /// accepts it. On an error nothing is read.
    fn read_with<T>(
        &mut self,
        tag: Tag,
        f: impl FnOnce(&Element<'a>) -> Result<T, Error>,
    ) -> Result<T, Error> {
        let e = self.peek()?;
        if !e.tag.same_type(tag) {
            return Err(Error::Unexpected {
                expected: tag,
                found: e.tag,
            });
        }
        let v = f(&e)?;
        self.rest = &self.rest[e.raw.len()..];
        Ok(v)
    }
}

impl<'a> Iterator for Reader<'a> {
    type Item = Result<Element<'a>, Error>;

    fn next(&mut self) -> Option<Self::Item> {
        if self.rest.is_empty() {
            return None;
        }
        match self.read() {
            Ok(e) => Some(Ok(e)),
            Err(e) => {
                self.rest = &[];
                Some(Err(e))
            }
        }
    }
}

/// An INTEGER or ENUMERATED of any size: its two's-complement bytes, most
/// significant first, in their shortest form.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Integer<'a> {
    bytes: &'a [u8],
}

impl<'a> Integer<'a> {
    /// Checks `bytes` are an integer's contents: at least one byte, and no
    /// first byte that only repeats the sign (X.690 8.3.2).
    pub fn from_bytes(bytes: &'a [u8]) -> Result<Integer<'a>, Error> {
        match bytes {
            [] => Err(Error::Integer),
            [0x00, b, ..] if b & 0x80 == 0 => Err(Error::Integer),
            [0xff, b, ..] if b & 0x80 != 0 => Err(Error::Integer),
            _ => Ok(Integer { bytes }),
        }
    }

    /// The two's-complement bytes.
    pub fn as_bytes(&self) -> &'a [u8] {
        self.bytes
    }

    /// Whether the value is below zero.
    pub fn is_negative(&self) -> bool {
        self.bytes[0] & 0x80 != 0
    }

    /// For a value of zero or more, its magnitude's bytes without the sign
    /// byte, as an RSA modulus is used. Zero gives `[0]`.
    pub fn unsigned_bytes(&self) -> Option<&'a [u8]> {
        if self.is_negative() {
            return None;
        }
        match self.bytes {
            [0, rest @ ..] if !rest.is_empty() => Some(rest),
            b => Some(b),
        }
    }

    /// The value, if it fits.
    pub fn to_i128(&self) -> Option<i128> {
        if self.bytes.len() > 16 {
            return None;
        }
        let mut v: i128 = if self.is_negative() { -1 } else { 0 };
        for &b in self.bytes {
            v = v << 8 | i128::from(b);
        }
        Some(v)
    }

    /// The value, if it fits.
    pub fn to_u128(&self) -> Option<u128> {
        let m = self.unsigned_bytes()?;
        if m.len() > 16 {
            return None;
        }
        Some(m.iter().fold(0u128, |v, &b| v << 8 | u128::from(b)))
    }

    /// The value, if it fits.
    pub fn to_i64(&self) -> Option<i64> {
        self.to_i128().and_then(|v| i64::try_from(v).ok())
    }

    /// The value, if it fits.
    pub fn to_u64(&self) -> Option<u64> {
        self.to_u128().and_then(|v| u64::try_from(v).ok())
    }
}

/// A BIT STRING: bytes, and how many bits at the end of the last byte are
/// not part of it.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct BitString<'a> {
    unused: u8,
    bytes: Cow<'a, [u8]>,
}

impl<'a> BitString<'a> {
    /// A bit string of `bytes`, less `unused` bits at the end. `unused` is
    /// at most 7, and 0 if `bytes` is empty. More than [`MAX_INPUT`] bytes
    /// is [`Error::TooLong`].
    pub fn new(bytes: impl Into<Cow<'a, [u8]>>, unused: u8) -> Result<BitString<'a>, Error> {
        let bytes = bytes.into();
        if unused > 7 || (bytes.is_empty() && unused != 0) {
            return Err(Error::BitString);
        }
        if bytes.len() > MAX_INPUT {
            return Err(Error::TooLong);
        }
        Ok(BitString { unused, bytes })
    }

    /// The same bit string, owning its bytes, to keep past the input.
    pub fn into_owned(self) -> BitString<'static> {
        BitString {
            unused: self.unused,
            bytes: Cow::Owned(self.bytes.into_owned()),
        }
    }

    /// How many bits at the end of the last byte are unused.
    pub fn unused(&self) -> u8 {
        self.unused
    }

    /// The bytes, unused bits included as they were read.
    pub fn bytes(&self) -> &[u8] {
        &self.bytes
    }

    /// How many bits the string holds.
    pub fn len(&self) -> usize {
        self.bytes.len() * 8 - usize::from(self.unused)
    }

    /// Whether the string holds no bits.
    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }

    /// Bit `i`, counting from the most significant bit of the first byte,
    /// as X.690 numbers named bits. `None` past the end.
    pub fn bit(&self, i: usize) -> Option<bool> {
        if i >= self.len() {
            return None;
        }
        Some(self.bytes[i / 8] & (0x80 >> (i % 8)) != 0)
    }
}

/// An OBJECT IDENTIFIER, such as 2.5.4.3 (an X.509 common name). Each arc
/// fits a `u128`, so UUID-based identifiers under 2.25 fit too.
#[derive(Clone, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct Oid {
    bytes: Vec<u8>,
}

impl Oid {
    /// Checks `b` is an object identifier's contents (X.690 8.19): not
    /// empty, at most [`MAX_OID_LEN`] bytes, each subidentifier in its
    /// shortest form and small enough for a `u128`.
    pub fn from_contents(b: &[u8]) -> Result<Oid, Error> {
        check_oid(b)?;
        Ok(Oid { bytes: b.to_vec() })
    }

    /// The identifier with these arcs. There must be at least two, the
    /// first at most 2, and the second below 40 unless the first is 2.
    pub fn from_arcs(arcs: &[u128]) -> Result<Oid, Error> {
        let [first, second, rest @ ..] = arcs else {
            return Err(Error::Oid);
        };
        if *first > 2 || (*first < 2 && *second >= 40) {
            return Err(Error::Oid);
        }
        let head = (first * 40).checked_add(*second).ok_or(Error::Oid)?;
        let mut bytes = Vec::new();
        ber::write_base128(&mut bytes, head, u128::MAX).map_err(|_| Error::Oid)?;
        for &arc in rest {
            ber::write_base128(&mut bytes, arc, u128::MAX).map_err(|_| Error::Oid)?;
            if bytes.len() > MAX_OID_LEN {
                return Err(Error::Oid);
            }
        }
        if bytes.len() > MAX_OID_LEN {
            return Err(Error::Oid);
        }
        Ok(Oid { bytes })
    }

    /// The arcs.
    pub fn arcs(&self) -> Vec<u128> {
        let mut arcs = Vec::new();
        let mut rest = self.bytes.as_slice();
        while !rest.is_empty() {
            let prefix = ber::read_base128(rest, u128::MAX)
                .expect("validated OID subidentifier")
                .expect("complete OID subidentifier");
            let v = prefix.value;
            if arcs.is_empty() {
                let first = (v / 40).min(2);
                arcs.push(first);
                arcs.push(v - first * 40);
            } else {
                arcs.push(v);
            }
            rest = &rest[prefix.len..];
        }
        arcs
    }

    /// The contents bytes.
    pub fn as_bytes(&self) -> &[u8] {
        &self.bytes
    }
}

impl fmt::Display for Oid {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        for (i, arc) in self.arcs().iter().enumerate() {
            if i > 0 {
                f.write_str(".")?;
            }
            write!(f, "{arc}")?;
        }
        Ok(())
    }
}

impl std::str::FromStr for Oid {
    type Err = Error;

    /// Reads dotted decimal, such as `"1.2.840.113549"`.
    fn from_str(s: &str) -> Result<Oid, Error> {
        let mut arcs = Vec::new();
        for part in s.split('.') {
            if part.is_empty()
                || !part.bytes().all(|c| c.is_ascii_digit())
                || arcs.len() > MAX_OID_LEN
            {
                return Err(Error::Oid);
            }
            arcs.push(part.parse::<u128>().map_err(|_| Error::Oid)?);
        }
        Oid::from_arcs(&arcs)
    }
}

/// The character string types of X.680, and what each allows.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum StringKind {
    /// UTF8String: any valid UTF-8.
    Utf8,
    /// NumericString: digits and space.
    Numeric,
    /// PrintableString: letters, digits, space and `'()+,-./:=?`.
    Printable,
    /// TeletexString (T61String). Its bytes are not checked or decoded.
    Teletex,
    /// VideotexString. Its bytes are not checked or decoded.
    Videotex,
    /// IA5String: ASCII, 0x00 to 0x7F.
    Ia5,
    /// GraphicString. Its bytes are not checked or decoded.
    Graphic,
    /// VisibleString (ISO646String): printing ASCII, 0x20 to 0x7E.
    Visible,
    /// GeneralString, as Kerberos uses it. Its bytes are not checked or
    /// decoded.
    General,
    /// UniversalString: UCS-4, four bytes per character, big-endian.
    Universal,
    /// BMPString: UCS-2, two bytes per character, big-endian, no
    /// surrogates.
    Bmp,
}

impl StringKind {
    /// The universal tag the type is written with.
    pub fn tag(self) -> Tag {
        match self {
            StringKind::Utf8 => Tag::UTF8_STRING,
            StringKind::Numeric => Tag::NUMERIC_STRING,
            StringKind::Printable => Tag::PRINTABLE_STRING,
            StringKind::Teletex => Tag::TELETEX_STRING,
            StringKind::Videotex => Tag::VIDEOTEX_STRING,
            StringKind::Ia5 => Tag::IA5_STRING,
            StringKind::Graphic => Tag::GRAPHIC_STRING,
            StringKind::Visible => Tag::VISIBLE_STRING,
            StringKind::General => Tag::GENERAL_STRING,
            StringKind::Universal => Tag::UNIVERSAL_STRING,
            StringKind::Bmp => Tag::BMP_STRING,
        }
    }

    /// The type a universal tag names, in either form.
    pub fn from_tag(tag: Tag) -> Option<StringKind> {
        if tag.class != Class::Universal {
            return None;
        }
        Some(match tag.number {
            12 => StringKind::Utf8,
            18 => StringKind::Numeric,
            19 => StringKind::Printable,
            20 => StringKind::Teletex,
            21 => StringKind::Videotex,
            22 => StringKind::Ia5,
            25 => StringKind::Graphic,
            26 => StringKind::Visible,
            27 => StringKind::General,
            28 => StringKind::Universal,
            30 => StringKind::Bmp,
            _ => return None,
        })
    }

    /// Whether this module decodes the type's characters to text.
    pub fn is_decoded(self) -> bool {
        !matches!(
            self,
            StringKind::Teletex | StringKind::Videotex | StringKind::Graphic | StringKind::General
        )
    }

    /// Checks `b` holds only characters the type allows.
    pub fn check(self, b: &[u8]) -> Result<(), Error> {
        let ok = match self {
            StringKind::Utf8 => std::str::from_utf8(b).is_ok(),
            StringKind::Numeric => b.iter().all(|&c| c.is_ascii_digit() || c == b' '),
            StringKind::Printable => b
                .iter()
                .all(|&c| c.is_ascii_alphanumeric() || b" '()+,-./:=?".contains(&c)),
            StringKind::Ia5 => b.is_ascii(),
            StringKind::Visible => b.iter().all(|&c| (0x20..=0x7e).contains(&c)),
            StringKind::Universal => {
                b.len().is_multiple_of(4)
                    && b.as_chunks::<4>().0.iter().all(|c| {
                        char::from_u32(u32::from_be_bytes([c[0], c[1], c[2], c[3]])).is_some()
                    })
                    && no_shifts(
                        b.as_chunks::<4>()
                            .0
                            .iter()
                            .map(|c| u32::from_be_bytes([c[0], c[1], c[2], c[3]])),
                    )
            }
            StringKind::Bmp => {
                b.len().is_multiple_of(2)
                    && b.as_chunks::<2>()
                        .0
                        .iter()
                        .all(|c| !(0xd800..=0xdfff).contains(&u16::from_be_bytes([c[0], c[1]])))
                    && no_shifts(
                        b.as_chunks::<2>()
                            .0
                            .iter()
                            .map(|c| u32::from(u16::from_be_bytes([c[0], c[1]]))),
                    )
            }
            StringKind::Teletex
            | StringKind::Videotex
            | StringKind::Graphic
            | StringKind::General => true,
        };
        if ok { Ok(()) } else { Err(Error::Charset) }
    }

    /// Decodes `b` to text, after checking it. More than [`MAX_INPUT`]
    /// bytes is [`Error::TooLong`].
    pub fn decode(self, b: &[u8]) -> Result<String, Error> {
        if !self.is_decoded() {
            return Err(Error::Charset);
        }
        if b.len() > MAX_INPUT {
            return Err(Error::TooLong);
        }
        self.check(b)?;
        Ok(match self {
            StringKind::Universal => b
                .as_chunks::<4>()
                .0
                .iter()
                .filter_map(|c| char::from_u32(u32::from_be_bytes([c[0], c[1], c[2], c[3]])))
                .collect(),
            StringKind::Bmp => b
                .as_chunks::<2>()
                .0
                .iter()
                .filter_map(|c| char::from_u32(u32::from(u16::from_be_bytes([c[0], c[1]]))))
                .collect(),
            _ => String::from_utf8_lossy(b).into_owned(),
        })
    }

    /// Encodes `s` as contents octets, without a tag or length, if every
    /// character is allowed.
    /// An encoding of more than [`MAX_INPUT`] bytes is [`Error::TooLong`],
    /// so whatever [`StringKind::decode`] gives, this takes back.
    pub fn encode(self, s: &str) -> Result<Vec<u8>, Error> {
        if !self.is_decoded() {
            return Err(Error::Charset);
        }
        // Every character takes at most 4 bytes of UTF-8, and at least 2
        // bytes in a BMPString and 4 in a UniversalString, so a longer `s`
        // is too long in every type. Below that, counting is cheap.
        if s.len() > 4 * MAX_INPUT {
            return Err(Error::TooLong);
        }
        let len = match self {
            StringKind::Universal => 4 * s.chars().count(),
            StringKind::Bmp => 2 * s.chars().count(),
            _ => s.len(),
        };
        if len > MAX_INPUT {
            return Err(Error::TooLong);
        }
        let out = match self {
            StringKind::Universal => s.chars().flat_map(|c| u32::from(c).to_be_bytes()).collect(),
            StringKind::Bmp => {
                let mut out = Vec::with_capacity(2 * s.len());
                for c in s.chars() {
                    let v = u16::try_from(u32::from(c)).map_err(|_| Error::Charset)?;
                    out.extend_from_slice(&v.to_be_bytes());
                }
                out
            }
            _ => s.as_bytes().to_vec(),
        };
        self.check(&out)?;
        Ok(out)
    }
}

/// Whether UCS characters, as a BMPString or UniversalString holds them,
/// stay clear of the ISO/IEC 2022 shifts and escape sequences X.690 8.23.9
/// forbids: SHIFT OUT, SHIFT IN, SINGLE SHIFT TWO and THREE, and ESC
/// followed by an intermediate byte (announcers, designations and the
/// identifying sequences of ISO/IEC 10646), by `N` or `O` (single shifts),
/// or by `n`, `o`, `|`, `}` or `~` (locking shifts). An ESC at the end is
/// an unfinished sequence and is refused too. Other control functions of
/// ISO/IEC 6429, such as TAB, LF, CR and CSI sequences, are allowed.
fn no_shifts(chars: impl Iterator<Item = u32>) -> bool {
    let mut after_esc = false;
    for c in chars {
        if matches!(c, 0x0e | 0x0f | 0x8e | 0x8f)
            || (after_esc && matches!(c, 0x20..=0x2f | 0x4e | 0x4f | 0x6e | 0x6f | 0x7c..=0x7e))
        {
            return false;
        }
        after_esc = c == 0x1b;
    }
    !after_esc
}

/// A cursor over time text.
struct Text<'a> {
    b: &'a [u8],
    i: usize,
}

impl Text<'_> {
    fn peek(&self) -> Option<u8> {
        self.b.get(self.i).copied()
    }

    fn digit(&self) -> bool {
        self.peek().is_some_and(|c| c.is_ascii_digit())
    }

    fn two(&mut self) -> Result<u32, Error> {
        match self.b.get(self.i..self.i + 2) {
            Some(&[a, b]) if a.is_ascii_digit() && b.is_ascii_digit() => {
                self.i += 2;
                Ok(u32::from(a - b'0') * 10 + u32::from(b - b'0'))
            }
            _ => Err(Error::Time),
        }
    }

    /// The time zone and the end of the text: `Z`, `+hhmm` or `-hhmm`.
    /// GeneralizedTime may also give hours alone, or no zone (local time).
    /// DER allows only `Z`.
    fn zone(&mut self, utc: bool, rules: Rules) -> Result<(), Error> {
        match self.peek() {
            Some(b'Z') => self.i += 1,
            Some(b'+' | b'-') if rules == Rules::Ber => {
                self.i += 1;
                let h = self.two()?;
                let m = if utc || self.digit() { self.two()? } else { 0 };
                if h > 23 || m > 59 {
                    return Err(Error::Time);
                }
            }
            None if !utc && rules == Rules::Ber => {}
            _ => return Err(Error::Time),
        }
        if self.i == self.b.len() {
            Ok(())
        } else {
            Err(Error::Time)
        }
    }
}

/// Checks a calendar date and a time of day. Second 60, a positive leap
/// second, is allowed when `leap` is set.
fn check_date(
    year: u32,
    month: u32,
    day: u32,
    hour: u32,
    minute: u32,
    second: u32,
    leap: bool,
) -> Result<(), Error> {
    let leap_year =
        year.is_multiple_of(4) && (!year.is_multiple_of(100) || year.is_multiple_of(400));
    let days = match month {
        1 | 3 | 5 | 7 | 8 | 10 | 12 => 31,
        4 | 6 | 9 | 11 => 30,
        2 if leap_year => 29,
        2 => 28,
        _ => return Err(Error::Time),
    };
    if day == 0 || day > days || hour > 23 || minute > 59 || second > if leap { 60 } else { 59 } {
        return Err(Error::Time);
    }
    Ok(())
}

/// Checks UTCTime text (X.680 47): `YYMMDDhhmm[ss]` and then `Z` or an
/// offset. DER needs the seconds and `Z` (X.690 11.8). Two-digit years 50
/// to 99 are taken as 19xx and the rest as 20xx, as RFC 5280 does, which
/// only matters for whether 00 is a leap year.
pub fn check_utc_time(b: &[u8], rules: Rules) -> Result<(), Error> {
    if b.len() > MAX_TIME_LEN {
        return Err(Error::Time);
    }
    let mut t = Text { b, i: 0 };
    let yy = t.two()?;
    let (month, day, hour, minute) = (t.two()?, t.two()?, t.two()?, t.two()?);
    let second = if t.digit() {
        t.two()?
    } else if rules == Rules::Der {
        return Err(Error::Time);
    } else {
        0
    };
    let year = if yy >= 50 { 1900 + yy } else { 2000 + yy };
    check_date(year, month, day, hour, minute, second, false)?;
    t.zone(true, rules)
}

/// Checks GeneralizedTime text (X.680 46): `YYYYMMDDhh[mm[ss]]`, an
/// optional fraction after `.` or `,`, and `Z`, an offset or nothing. DER
/// needs the minutes, the seconds and `Z`, and a fraction, if any, after
/// `.` with no trailing zero (X.690 11.7). The seconds may be 60, a leap
/// second, as ISO 8601 allows.
pub fn check_generalized_time(b: &[u8], rules: Rules) -> Result<(), Error> {
    if b.len() > MAX_TIME_LEN {
        return Err(Error::Time);
    }
    let mut t = Text { b, i: 0 };
    let year = t.two()? * 100 + t.two()?;
    let (month, day, hour) = (t.two()?, t.two()?, t.two()?);
    let (mut minute, mut second, mut parts) = (0, 0, 1);
    if t.digit() {
        minute = t.two()?;
        parts = 2;
        if t.digit() {
            second = t.two()?;
            parts = 3;
        }
    }
    if rules == Rules::Der && parts < 3 {
        return Err(Error::Time);
    }
    if let Some(sep @ (b'.' | b',')) = t.peek() {
        if rules == Rules::Der && sep == b',' {
            return Err(Error::Time);
        }
        t.i += 1;
        let start = t.i;
        while t.digit() {
            t.i += 1;
        }
        if t.i == start || (rules == Rules::Der && b[t.i - 1] == b'0') {
            return Err(Error::Time);
        }
    }
    check_date(year, month, day, hour, minute, second, true)?;
    t.zone(false, rules)
}

/// How a constructed value's children are ordered when it closes.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Order {
    AsWritten,
    Tags,
    Encodings,
}

/// Builds DER, which is also BER. Values are written in order; constructed
/// values take a closure that writes their children. A value that cannot
/// be written (a string with characters its type does not allow, too much
/// nesting, too many bytes) is not written, and [`Writer::finish`] returns
/// the first such error.
///
/// The closure a constructed value takes gets a writer of its own, so
/// whatever it does to that writer (even replacing it) cannot change what
/// was written before.
#[derive(Debug)]
pub struct Writer {
    out: Vec<u8>,
    /// How deep the next element written sits.
    depth: usize,
    error: Option<Error>,
    /// The most bytes `out` may hold: [`MAX_INPUT`] for a writer of its
    /// own, and what is left of its parent's room for a closure's writer.
    room: usize,
}

impl Default for Writer {
    fn default() -> Writer {
        Writer {
            out: Vec::new(),
            depth: 0,
            error: None,
            room: MAX_INPUT,
        }
    }
}

impl Writer {
    /// An empty writer.
    pub fn new() -> Writer {
        Writer::default()
    }

    /// The bytes written, or the first error.
    pub fn finish(self) -> Result<Vec<u8>, Error> {
        match self.error {
            Some(e) => Err(e),
            None => Ok(self.out),
        }
    }

    /// The first error so far, if any. After one, nothing more is written.
    pub fn error(&self) -> Option<Error> {
        self.error
    }

    /// How many bytes have been written.
    pub fn len(&self) -> usize {
        self.out.len()
    }

    /// Whether nothing has been written.
    pub fn is_empty(&self) -> bool {
        self.out.is_empty()
    }

    fn fail(&mut self, e: Error) {
        if self.error.is_none() {
            self.error = Some(e);
        }
    }

    /// Writes one element with a definite length.
    fn put(&mut self, tag: Tag, contents: &[u8]) {
        if self.error.is_some() {
            return;
        }
        if contents.len() > MAX_INPUT {
            return self.fail(Error::TooLong);
        }
        let mut head = Vec::with_capacity(11);
        tag.encode(&mut head);
        encode_length(contents.len(), &mut head);
        if head.len() + contents.len() > self.left() {
            return self.fail(Error::TooLong);
        }
        self.out.extend_from_slice(&head);
        self.out.extend_from_slice(contents);
    }

    /// How many more bytes `out` may take.
    fn left(&self) -> usize {
        self.room.min(MAX_INPUT).saturating_sub(self.out.len())
    }

    /// Runs `f` on a writer of its own whose elements sit at `depth`, and
    /// returns what it wrote. If `f` put another writer in its place, one
    /// made for another depth, what that writer holds is read again at
    /// `depth`, so nothing nests deeper than a reader opens.
    fn run(&self, depth: usize, f: impl FnOnce(&mut Writer)) -> Result<Vec<u8>, Error> {
        let mut child = Writer {
            out: Vec::new(),
            depth,
            error: None,
            room: self.left(),
        };
        f(&mut child);
        if let Some(e) = child.error {
            return Err(e);
        }
        if child.depth != depth {
            for e in (Reader {
                rest: &child.out,
                rules: Rules::Der,
                depth,
            }) {
                check_der(&e?)?;
            }
        }
        Ok(child.out)
    }

    /// The contents of a constructed value whose children `f` writes, in
    /// `order`, or `None` after an error.
    fn nest(&mut self, order: Order, f: impl FnOnce(&mut Writer)) -> Option<Vec<u8>> {
        if self.error.is_some() {
            return None;
        }
        if self.depth >= MAX_DEPTH {
            self.fail(Error::TooDeep);
            return None;
        }
        let contents = match self.run(self.depth + 1, f) {
            Ok(c) => c,
            Err(e) => {
                self.fail(e);
                return None;
            }
        };
        let contents = match order {
            Order::AsWritten => contents,
            Order::Tags | Order::Encodings => match sorted(&contents, order) {
                Ok(c) => c,
                Err(e) => {
                    self.fail(e);
                    return None;
                }
            },
        };
        Some(contents)
    }

    fn nest_put(&mut self, tag: Tag, order: Order, f: impl FnOnce(&mut Writer)) {
        if let Some(contents) = self.nest(order, f) {
            self.put(tag.as_constructed(), &contents);
        }
    }

    /// Writes a BOOLEAN.
    pub fn boolean(&mut self, v: bool) {
        self.put(Tag::BOOLEAN, &[if v { 0xff } else { 0x00 }]);
    }

    /// Writes a NULL.
    pub fn null(&mut self) {
        self.put(Tag::NULL, &[]);
    }

    /// Writes an INTEGER.
    pub fn integer_i64(&mut self, v: i64) {
        self.integer_bytes(&v.to_be_bytes());
    }

    /// Writes an INTEGER.
    pub fn integer_u64(&mut self, v: u64) {
        self.integer_unsigned(&v.to_be_bytes());
    }

    /// Writes an INTEGER.
    pub fn integer_i128(&mut self, v: i128) {
        self.integer_bytes(&v.to_be_bytes());
    }

    /// Writes an INTEGER.
    pub fn integer_u128(&mut self, v: u128) {
        self.integer_unsigned(&v.to_be_bytes());
    }

    /// Writes an INTEGER from two's-complement bytes, most significant
    /// first, of any length. Redundant leading bytes are dropped, and no
    /// bytes at all is zero.
    pub fn integer_bytes(&mut self, b: &[u8]) {
        self.put(Tag::INTEGER, minimal_twos(b));
    }

    /// Writes a non-negative INTEGER from its magnitude's bytes, most
    /// significant first, as an RSA modulus is held.
    pub fn integer_unsigned(&mut self, magnitude: &[u8]) {
        let skip = magnitude.iter().take_while(|&&b| b == 0).count();
        let m = &magnitude[skip..];
        if self.error.is_some() {
            return;
        }
        if m.len() >= MAX_INPUT {
            return self.fail(Error::TooLong);
        }
        if m.first().is_none_or(|&b| b & 0x80 != 0) {
            let mut c = Vec::with_capacity(m.len() + 1);
            c.push(0);
            c.extend_from_slice(m);
            self.put(Tag::INTEGER, &c);
        } else {
            self.put(Tag::INTEGER, m);
        }
    }

    /// Writes an ENUMERATED.
    pub fn enumerated(&mut self, v: i64) {
        self.put(Tag::ENUMERATED, minimal_twos(&v.to_be_bytes()));
    }

    /// Writes a BIT STRING of `bytes`, less `unused` bits at the end. The
    /// unused bits are written as zeros, as DER requires.
    pub fn bit_string(&mut self, bytes: &[u8], unused: u8) {
        if unused > 7 || (bytes.is_empty() && unused != 0) {
            return self.fail(Error::BitString);
        }
        if bytes.len() >= MAX_INPUT {
            return self.fail(Error::TooLong);
        }
        let mut c = Vec::with_capacity(bytes.len() + 1);
        c.push(unused);
        c.extend_from_slice(bytes);
        if let Some(last) = c.last_mut().filter(|_| !bytes.is_empty()) {
            *last &= 0xffu8 << unused;
        }
        self.put(Tag::BIT_STRING, &c);
    }

    /// Writes a [`BitString`], as read or built with [`BitString::new`].
    pub fn bit_string_value(&mut self, b: &BitString<'_>) {
        self.bit_string(b.bytes(), b.unused());
    }

    /// Writes an OCTET STRING.
    pub fn octet_string(&mut self, bytes: &[u8]) {
        self.put(Tag::OCTET_STRING, bytes);
    }

    /// Writes an OBJECT IDENTIFIER.
    pub fn oid(&mut self, oid: &Oid) {
        self.put(Tag::OID, &oid.bytes);
    }

    /// Writes `s` as a string of type `kind`. A character the type does
    /// not allow, or a type this module does not encode, is an error.
    pub fn text(&mut self, kind: StringKind, s: &str) {
        match kind.encode(s) {
            Ok(b) => self.put(kind.tag(), &b),
            Err(e) => self.fail(e),
        }
    }

    /// Writes `b` as a string of type `kind`, after checking its
    /// characters. This writes the types [`Writer::text`] cannot.
    pub fn string_bytes(&mut self, kind: StringKind, b: &[u8]) {
        match kind.check(b) {
            Ok(()) => self.put(kind.tag(), b),
            Err(e) => self.fail(e),
        }
    }

    /// Writes a UTCTime, given as text in the form DER allows:
    /// `YYMMDDhhmmssZ`.
    pub fn utc_time(&mut self, text: &str) {
        match check_utc_time(text.as_bytes(), Rules::Der) {
            Ok(()) => self.put(Tag::UTC_TIME, text.as_bytes()),
            Err(e) => self.fail(e),
        }
    }

    /// Writes a GeneralizedTime, given as text in the form DER allows:
    /// `YYYYMMDDhhmmss[.f]Z`.
    pub fn generalized_time(&mut self, text: &str) {
        match check_generalized_time(text.as_bytes(), Rules::Der) {
            Ok(()) => self.put(Tag::GENERALIZED_TIME, text.as_bytes()),
            Err(e) => self.fail(e),
        }
    }

    /// Writes a primitive element with a non-universal tag and the given
    /// contents, in primitive form whatever `tag.constructed` says.
    /// Universal tags are refused with [`Error::Tag`]; their methods check
    /// the contents.
    pub fn primitive(&mut self, tag: Tag, contents: &[u8]) {
        if tag.class == Class::Universal {
            return self.fail(Error::Tag);
        }
        self.put(
            Tag {
                constructed: false,
                ..tag
            },
            contents,
        );
    }

    /// Writes a constructed element with a non-universal tag, whose
    /// children `f` writes. Universal tags are refused with
    /// [`Error::Tag`]; use [`Writer::sequence`] or [`Writer::set`].
    pub fn constructed(&mut self, tag: Tag, f: impl FnOnce(&mut Writer)) {
        if tag.class == Class::Universal {
            return self.fail(Error::Tag);
        }
        self.nest_put(tag, Order::AsWritten, f);
    }

    /// Writes an explicitly tagged `[number]` around the one element `f`
    /// writes (X.690 8.14.3). If `f` writes none or more than one, the
    /// error is [`Error::Implicit`].
    pub fn explicit(&mut self, number: u32, f: impl FnOnce(&mut Writer)) {
        let tag = Tag::context(number);
        if let Some(contents) = self.nest(Order::AsWritten, f) {
            let mut r = Reader::new(&contents, Rules::Der);
            match (r.read(), r.is_empty()) {
                (Ok(_), true) => self.put(tag.as_constructed(), &contents),
                _ => self.fail(Error::Implicit),
            }
        }
    }

    /// Writes a SEQUENCE (or SEQUENCE OF) whose children `f` writes, in
    /// order.
    pub fn sequence(&mut self, f: impl FnOnce(&mut Writer)) {
        self.nest_put(Tag::SEQUENCE, Order::AsWritten, f);
    }

    /// Writes a SET whose children `f` writes. They are put in tag order,
    /// as DER requires, and two with the same tag are an error.
    pub fn set(&mut self, f: impl FnOnce(&mut Writer)) {
        self.nest_put(Tag::SET, Order::Tags, f);
    }

    /// Writes a SET OF whose children `f` writes. They are put in the order
    /// of their encodings, as DER requires.
    pub fn set_of(&mut self, f: impl FnOnce(&mut Writer)) {
        self.nest_put(Tag::SET, Order::Encodings, f);
    }

    /// Writes one element already encoded in DER, such as the
    /// TBSCertificate a world keeps from a certificate to sign again. It is
    /// read under DER first, down to every child, and refused unless it is
    /// exactly one element. Universal types this module reads are checked
    /// as by [`validate_der`]; other values are copied as they are.
    pub fn encoded(&mut self, der: &[u8]) {
        if self.error.is_some() {
            return;
        }
        match validate_der(der, self.depth, self.left()) {
            Ok(()) => self.out.extend_from_slice(der),
            Err(e) => self.fail(e),
        }
    }

    /// Writes the one element `f` writes with `tag`'s class and number in
    /// place of its own, keeping its form: an IMPLICIT tag. `tag` may not
    /// be universal.
    pub fn implicit(&mut self, tag: Tag, f: impl FnOnce(&mut Writer)) {
        if self.error.is_some() {
            return;
        }
        if tag.class == Class::Universal {
            return self.fail(Error::Tag);
        }
        let written = match self.run(self.depth, f) {
            Ok(w) => w,
            Err(e) => return self.fail(e),
        };
        let mut r = Reader::new(&written, Rules::Der);
        match (r.read(), r.is_empty()) {
            (Ok(e), true) => self.put(
                Tag {
                    constructed: e.tag.constructed,
                    ..tag
                },
                e.contents,
            ),
            _ => self.fail(Error::Implicit),
        }
    }
}

/// Checks exactly one DER element without allocating or moving a caller's
/// cursor. Checks every child and each universal type this module reads,
/// including SET or SET OF ordering. Other primitive contents stay opaque.
///
/// `depth` is the element's starting depth: 0 at the top level. A primitive
/// may sit at [`MAX_DEPTH`]; a constructed value must sit below it. A starting
/// depth above that limit is [`Error::TooDeep`], checked before the input.
///
/// `room` is the available byte budget, including the element's header,
/// capped at [`MAX_INPUT`]. Framing, trailing bytes and value errors are
/// checked before this budget, as in [`Writer::encoded`]. Ancestor headers
/// are not counted; use [`validate_der_wrapped`] to account for wrappers.
///
/// ```
/// use fictionet::stdlib::protocols::asn1::{validate_der, Error, MAX_DEPTH, MAX_INPUT};
/// assert_eq!(validate_der(&[5, 0], MAX_DEPTH, MAX_INPUT), Ok(()));
/// assert_eq!(validate_der(&[0x30, 0], MAX_DEPTH, MAX_INPUT), Err(Error::TooDeep));
/// assert_eq!(validate_der(&[5, 0], 0, 1), Err(Error::TooLong));
/// assert_eq!(validate_der(&[5, 0, 5, 0], 0, MAX_INPUT), Err(Error::Trailing));
/// ```
pub fn validate_der(der: &[u8], depth: usize, room: usize) -> Result<(), Error> {
    if depth > MAX_DEPTH {
        return Err(Error::TooDeep);
    }
    let mut r = Reader {
        rest: der,
        rules: Rules::Der,
        depth,
    };
    let e = r.read()?;
    r.finish()?;
    check_der(&e)?;
    if der.len() > room.min(MAX_INPUT) {
        return Err(Error::TooLong);
    }
    Ok(())
}

/// Checks one DER element as if enclosed in `wrappers` constructed values,
/// each with a one-byte tag, without allocating or writing those wrappers.
/// This matches nested [`Writer::sequence`] or [`Writer::explicit`] calls
/// with tag numbers below 31, containing only the element.
///
/// The element starts at depth `wrappers`. After [`validate_der`] succeeds,
/// every virtual tag and DER length header counts against [`MAX_INPUT`].
/// More than [`MAX_DEPTH`] wrappers is [`Error::TooDeep`], even for empty or
/// malformed input. The input slice and any caller's cursor stay unchanged.
///
/// ```
/// use fictionet::stdlib::protocols::asn1::{validate_der_wrapped, Error, MAX_DEPTH};
/// assert_eq!(validate_der_wrapped(&[5, 0], 8), Ok(()));
/// assert_eq!(validate_der_wrapped(&[0x30, 0], MAX_DEPTH), Err(Error::TooDeep));
/// ```
pub fn validate_der_wrapped(der: &[u8], wrappers: usize) -> Result<(), Error> {
    validate_der(der, wrappers, MAX_INPUT)?;
    let mut len = der.len();
    for _ in 0..wrappers {
        let length_octets = if len < 0x80 {
            1
        } else {
            1 + (usize::BITS - len.leading_zeros()).div_ceil(8) as usize
        };
        // Each iteration starts with len <= MAX_INPUT.
        len += 1 + length_octets;
        if len > MAX_INPUT {
            return Err(Error::TooLong);
        }
    }
    Ok(())
}

fn check_oid(b: &[u8]) -> Result<(), Error> {
    if b.is_empty() || b.len() > MAX_OID_LEN || b[b.len() - 1] & 0x80 != 0 {
        return Err(Error::Oid);
    }
    let mut rest = b;
    while !rest.is_empty() {
        let prefix = ber::read_base128(rest, u128::MAX)
            .map_err(|_| Error::Oid)?
            .ok_or(Error::Oid)?;
        rest = &rest[prefix.len..];
    }
    Ok(())
}

/// Checks a DER element as the readers would: each universal type this
/// module reads, with its content checks, and every constructed element's children.
/// Recursion is bounded by [`Element::reader`]'s depth check.
fn check_der(e: &Element<'_>) -> Result<(), Error> {
    let t = e.tag;
    if t.class == Class::Universal {
        match t.number {
            1 => e.boolean().map(drop)?,
            2 | 10 => e.integer().map(drop)?,
            3 => e.bit_string().map(drop)?,
            4 => e.octet_string().map(drop)?,
            5 => e.null()?,
            6 => check_oid(e.primitive()?)?,
            23 => check_utc_time(&e.string_bytes(StringKind::Visible)?, e.rules)?,
            24 => check_generalized_time(&e.string_bytes(StringKind::Visible)?, e.rules)?,
            16 | 17 if !t.constructed => return Err(Error::Primitive),
            17 if e.set_reader().is_err() => e.set_of_reader().map(drop)?,
            n => {
                if let Some(kind) = StringKind::from_tag(Tag::universal(n)) {
                    e.string_bytes(kind).map(drop)?;
                }
            }
        }
    }
    if t.constructed {
        for child in e.reader()? {
            check_der(&child?)?;
        }
    }
    Ok(())
}

/// Two's-complement bytes without redundant leading bytes. No bytes at
/// all is zero.
#[inline]
pub fn minimal_twos(b: &[u8]) -> &[u8] {
    let mut b = b;
    while let [first, second, ..] = b {
        if (*first == 0 && second & 0x80 == 0) || (*first == 0xff && second & 0x80 != 0) {
            b = &b[1..];
        } else {
            break;
        }
    }
    if b.is_empty() { &[0] } else { b }
}

/// A set's children, as the writer wrote them, put in DER order.
fn sorted(contents: &[u8], order: Order) -> Result<Vec<u8>, Error> {
    let mut items = Reader::new(contents, Rules::Der).collect::<Result<Vec<_>, _>>()?;
    if order == Order::Encodings {
        items.sort_by(|a, b| padded_cmp(a.raw, b.raw));
    } else {
        items.sort_by_key(|e| (e.tag.class, e.tag.number));
        if items.windows(2).any(|w| w[0].tag.same_type(w[1].tag)) {
            return Err(Error::SetOrder);
        }
    }
    Ok(items.iter().flat_map(|e| e.raw.iter().copied()).collect())
}

/// Checks shared by this module's tests and its fuzz target.
#[cfg(any(test, fuzzing))]
#[doc(hidden)]
pub mod harness {
    use super::{
        Class, Element, Elements, Error, Frame, MAX_INPUT, Oid, Reader, Rules, StringKind, Tag,
        Writer, check_generalized_time, check_utc_time, element_len,
    };
    use fictionet::stdlib::codec::{Stream, Wire};
    use fictionet::stdlib::test_support::{assert_write, chunks, decode_all, decode_chunks};

    /// ASN.1 string kinds.
    const ALL_KINDS: [StringKind; 11] = [
        StringKind::Utf8,
        StringKind::Numeric,
        StringKind::Printable,
        StringKind::Teletex,
        StringKind::Videotex,
        StringKind::Ia5,
        StringKind::Graphic,
        StringKind::Visible,
        StringKind::General,
        StringKind::Universal,
        StringKind::Bmp,
    ];

    fn children(e: Element<'_>) -> Option<Vec<Element<'_>>> {
        e.reader().ok()?.collect::<Result<Vec<_>, _>>().ok()
    }

    fn copy_all(kids: Vec<Element<'_>>, w: &mut Writer) -> Option<()> {
        kids.into_iter().try_for_each(|k| copy(k, w))
    }

    /// Copies values supported by the DER writer.
    pub fn copy(e: Element<'_>, w: &mut Writer) -> Option<()> {
        let t = e.tag();
        let mut ok = Some(());
        if t.class != Class::Universal {
            if t.constructed {
                let kids = children(e)?;
                w.constructed(t, |w| ok = copy_all(kids, w));
            } else {
                w.primitive(t, e.contents());
            }
            return ok;
        }
        match t.number {
            1 => w.boolean(e.boolean().ok()?),
            2 => w.integer_bytes(e.integer().ok()?.as_bytes()),
            3 => w.bit_string_value(&e.bit_string().ok()?),
            4 => w.octet_string(&e.octet_string().ok()?),
            5 => {
                e.null().ok()?;
                w.null();
            }
            6 => w.oid(&e.oid().ok()?),
            10 => w.enumerated(e.integer().ok()?.to_i64()?),
            16 => {
                let kids = children(e)?;
                w.sequence(|w| ok = copy_all(kids, w));
            }
            17 => {
                let kids = children(e)?;
                let mut tags: Vec<_> = kids
                    .iter()
                    .map(|k| (k.tag().class, k.tag().number))
                    .collect();
                tags.sort();
                let distinct = tags.windows(2).all(|p| p[0] != p[1]);
                if distinct && e.set_reader().is_ok() {
                    w.set(|w| ok = copy_all(kids, w));
                } else if e.set_of_reader().is_ok() {
                    w.set_of(|w| ok = copy_all(kids, w));
                } else {
                    return None;
                }
            }
            23 => {
                let s = e.utc_time().ok()?;
                check_utc_time(s.as_bytes(), Rules::Der).ok()?;
                w.utc_time(&s);
            }
            24 => {
                let s = e.generalized_time().ok()?;
                check_generalized_time(s.as_bytes(), Rules::Der).ok()?;
                w.generalized_time(&s);
            }
            n => {
                let kind = StringKind::from_tag(Tag::universal(n))?;
                w.string_bytes(kind, &e.string_bytes(kind).ok()?);
            }
        }
        ok
    }

    /// Checks value readers on an element and its children.
    pub fn walk(e: Element<'_>) {
        let _ = e.boolean();
        if let Ok(i) = e.integer() {
            let _ = (
                i.to_i64(),
                i.to_u64(),
                i.to_i128(),
                i.to_u128(),
                i.unsigned_bytes(),
            );
        }
        let _ = e.null();
        if let Ok(o) = e.oid() {
            let back = Oid::from_arcs(&o.arcs()).unwrap();
            assert_eq!(back, o);
            assert_eq!(o.to_string().parse::<Oid>(), Ok(o));
        }
        let _ = e.octet_string();
        if let Ok(b) = e.bit_string() {
            let _ = b.bit(b.len().saturating_sub(1));
            for i in 0..b.len().min(64) {
                assert!(b.bit(i).is_some());
            }
        }
        for kind in ALL_KINDS {
            let _ = e.string_bytes(kind);
            if let Ok(s) = e.text(kind) {
                assert_eq!(
                    kind.encode(&s).ok().as_deref(),
                    e.string_bytes(kind).ok().as_deref()
                );
                let mut writer = Writer::new();
                writer.text(kind, &s);
                let bytes = writer.finish().expect("decoded text re-encodes");
                let mut reader = Reader::new(&bytes, Rules::Der);
                assert_eq!(
                    reader.read().unwrap().string_bytes(kind).ok().as_deref(),
                    e.string_bytes(kind).ok().as_deref()
                );
            }
        }
        let _ = (
            e.utc_time(),
            e.generalized_time(),
            e.set_reader().is_ok(),
            e.set_of_reader().is_ok(),
        );
        if let Ok(r) = e.reader() {
            for child in r {
                match child {
                    Ok(c) => walk(c),
                    Err(_) => break,
                }
            }
        }
    }

    /// Checks BER and DER framing and writer round trips.
    pub fn check(data: &[u8]) {
        for rules in [Rules::Ber, Rules::Der] {
            assert_eq!(
                decode_chunks(
                    &mut Stream::new(Elements::new(rules)),
                    chunks(data, &[1, 7, 64]),
                    |s| assert!(s.allocated() <= 2 * MAX_INPUT)
                ),
                decode_all(|| Elements::new(rules), data)
            );
        }
        if let Ok(value) = Frame::parse(data) {
            assert_write(&value).unwrap();
        }
        // DER is BER: what DER frames, BER frames the same.
        if let Ok(Some(n)) = element_len(data, Rules::Der) {
            assert_eq!(element_len(data, Rules::Ber), Ok(Some(n)));
        }
        for rules in [Rules::Ber, Rules::Der] {
            for e in Reader::new(data, rules) {
                let Ok(e) = e else { break };
                walk(e);
                // What `Writer::encoded` takes, it writes as is, and DER reads.
                let mut w = Writer::new();
                w.encoded(e.raw());
                if let Ok(out) = w.finish() {
                    assert_eq!(out, e.raw());
                    let mut r = Reader::new(&out, Rules::Der);
                    walk(r.read().unwrap());
                    assert!(r.is_empty());
                }
                let mut w = Writer::new();
                if copy(e, &mut w).is_none() {
                    continue;
                }
                let out = match w.finish() {
                    Ok(out) => out,
                    Err(err) => {
                        assert_eq!(err, Error::TooLong);
                        continue;
                    }
                };
                if rules == Rules::Der {
                    assert_eq!(out, e.raw(), "DER copy differs");
                }
                // What a writer writes reads under DER, and copies the same.
                let mut r = Reader::new(&out, Rules::Der);
                let back = r.read().unwrap();
                assert!(r.is_empty());
                let mut w2 = Writer::new();
                copy(back, &mut w2).unwrap();
                assert_eq!(w2.finish().unwrap(), out);
                // And `Writer::encoded` takes it back unchanged.
                let mut w3 = Writer::new();
                w3.encoded(&out);
                assert_eq!(w3.finish().unwrap(), out);
            }
        }
    }
}

