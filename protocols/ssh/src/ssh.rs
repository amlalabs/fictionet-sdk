//! SSH identification, banners, and transport messages.
//!
//! Includes DISCONNECT, IGNORE,
//! UNIMPLEMENTED, DEBUG, `SERVICE_REQUEST`, `SERVICE_ACCEPT`, KEXINIT and NEWKEYS.
//! RFC 4253 sections 4 through 7, 10 and 11; its field encodings are the
//! SSH architecture data types of RFC 4251 section 5.
//!
//! A message is read from a byte slice at an offset: fixed fields are
//! `fictionet-pz` structs, and each string is a uint32 length and a span
//! of content checked in one pass. Spans count from the start of the
//! input; readers retain no payload, so the caller keeps the input if it
//! needs those bytes. A message is written into a byte slice at an offset,
//! its spans read from the input they count in, after the same content
//! checks as reading. Cookies are supplied by the caller, which is
//! responsible for randomness.

use fictionet_codec::emit::{PutBytes, room};
use fictionet_codec::parse::{Bytewise, Span, byte_at};
use fictionet_codec::view::{Name, Place, View};
use fictionet_codec::{Emit, Fed, Flaw, Parse};
use fictionet_codec::{SM, Source};
use fictionet_core::Time;
use fictionet_pz::network_endian::{U32, U64};
use fictionet_pz::{FromBytes, Immutable, IntoBytes, KnownLayout, Unaligned};

pub mod authentication;
pub mod exchange;

/// Default TCP port for SSH.
pub const PORT: u16 = 22;
/// Maximum identification line length in bytes, including its terminator.
pub const MAX_VERSION_LINE: usize = 255;
/// Maximum banner line length in bytes.
pub const MAX_BANNER_LINE: usize = 1024;
/// Maximum number of banner lines accepted during version exchange.
pub const MAX_BANNER_LINES: usize = 1024;
/// Minimum packet alignment in bytes.
pub const BLOCK: usize = 8;
/// Minimum number of padding bytes in a binary packet.
pub const MIN_PADDING: u8 = 4;
/// Maximum supported unencrypted packet length in bytes.
pub const MAX_PACKET: usize = 35000;
/// Maximum packet length field value, excluding that field itself.
pub const MAX_PACKET_LENGTH: u32 = (MAX_PACKET - 4) as u32;
/// Maximum supported payload length in bytes.
pub const MAX_PAYLOAD: usize = 32768;
/// Minimum unencrypted packet length in bytes.
pub const MIN_PACKET: usize = 16;
/// Maximum byte length of one protocol name.
pub const MAX_NAME: usize = 64;
/// Maximum byte length of a name list in key exchange.
pub const MAX_NAME_LIST: usize = MAX_PAYLOAD - KEXINIT_FIXED;
/// Maximum byte length of diagnostic text in a packet.
pub const MAX_TEXT: usize = MAX_PAYLOAD - DEBUG_FIXED;
const KEXINIT_FIXED: usize = 1 + 16 + 10 * 4 + 1 + 4;
const DEBUG_FIXED: usize = 1 + 1 + 4 + 4;
const DISCONNECT_FIXED: usize = 1 + 4 + 4 + 4;
/// Maximum byte length of an ignore message's data field.
pub const MAX_DATA: usize = MAX_PAYLOAD - 5;

/// SSH transport message numbers.
pub mod msg {
    /// Ends the connection with a reason.
    pub const DISCONNECT: u8 = 1;
    /// Carries bytes the receiver discards.
    pub const IGNORE: u8 = 2;
    /// Rejects an unrecognized message by sequence number.
    pub const UNIMPLEMENTED: u8 = 3;
    /// Carries diagnostic text.
    pub const DEBUG: u8 = 4;
    /// Requests a named service.
    pub const SERVICE_REQUEST: u8 = 5;
    /// Accepts the requested service.
    pub const SERVICE_ACCEPT: u8 = 6;
    /// Starts algorithm negotiation.
    pub const KEXINIT: u8 = 20;
    /// Signals that subsequent packets use the new keys.
    pub const NEWKEYS: u8 = 21;
}

/// Failures reading or writing SSH wire structures.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Error {
    /// A field could not be parsed or emitted: `Flaw::Cut` when the input
    /// ends inside a message, `Flaw::Tag` for a message number with no
    /// message.
    Shape(Flaw),
    /// The output has no room for the message.
    Room,
    /// A packet or field has an invalid length.
    Length,
    /// The packet padding is invalid.
    Padding,
    /// An identification line has an invalid version or software string.
    Version,
    /// A line contains an invalid character or line ending.
    Line,
    /// A string contains invalid UTF-8.
    Utf8,
    /// A protocol name, name list, or language tag is invalid.
    Name,
    /// A multiple-precision integer has an invalid encoding or value.
    Mpint,
    /// A reserved field to be written has a value other than the one a
    /// sender must write, or a code to be written is one reserved for
    /// assignment.
    Reserved,
}

impl From<Flaw> for Error {
    fn from(flaw: Flaw) -> Self {
        Self::Shape(flaw)
    }
}

impl core::fmt::Display for Error {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.write_str(match self {
            Self::Shape(_) => "incomplete or malformed SSH field",
            Self::Room => "no room for the SSH message",
            Self::Length => "SSH length outside its limit",
            Self::Padding => "invalid SSH padding",
            Self::Version => "invalid SSH identification",
            Self::Line => "invalid SSH line",
            Self::Utf8 => "invalid UTF-8",
            Self::Name => "invalid SSH name",
            Self::Mpint => "nonminimal SSH integer",
            Self::Reserved => "nonzero reserved field",
        })
    }
}

impl core::error::Error for Error {}

/// The error for input that ends inside a message.
const CUT: Error = Error::Shape(Flaw::Cut);

// Readers take the whole input and the offset to read at, and give the
// value and the offset after it. Spans count from the start of the input.

/// The octets `span` covers in `source`.
///
/// # Errors
///
/// `Shape(Span)` when `span` is reversed or runs past `source`.
#[inline]
pub const fn part(source: &[u8], span: Span) -> Result<&[u8], Error> {
    if (span.start > span.end) | (span.end > source.len()) {
        return Err(Error::Shape(Flaw::Span));
    }
    let (head, _) = source.split_at(span.end);
    let (_, data) = head.split_at(span.start);
    Ok(data)
}

/// Whether `a` and `b` hold the same octets.
#[must_use]
pub const fn same(a: &[u8], b: &[u8]) -> bool {
    let mut equal = a.len() == b.len();
    let mut at = 0usize;
    while equal & (at < a.len()) {
        equal = a[at] == b[at];
        at += 1;
    }
    equal
}

/// The octet at `at`, and the offset after it.
///
/// # Errors
///
/// `Shape(Cut)` when `source` ends before it.
#[inline]
pub const fn byte(source: &[u8], at: usize) -> Result<(u8, usize), Error> {
    if at >= source.len() {
        return Err(CUT);
    }
    Ok((source[at], at + 1))
}

/// `at`, when it is the end of `source`: a message or blob whose format
/// lists every field takes the whole of it.
///
/// # Errors
///
/// `Shape(Spare)` when octets follow `at`.
#[inline]
pub const fn whole(source: &[u8], at: usize) -> Result<usize, Error> {
    if at < source.len() {
        return Err(Error::Shape(Flaw::Spare));
    }
    Ok(at)
}

/// A `fictionet-pz` struct at `at`, and the offset after it.
///
/// # Errors
///
/// `Shape(Cut)` when `source` ends inside it.
#[inline]
pub fn fixed<T: FromBytes>(source: &[u8], at: usize) -> Result<(T, usize), Error> {
    if at > source.len() {
        return Err(CUT);
    }
    let (_, tail) = source.split_at(at);
    match T::read_from_prefix(tail) {
        Ok((value, _)) => Ok((value, at + T::SIZE)),
        Err(_) => Err(CUT),
    }
}

/// A uint32 (RFC 4251 section 5) at `at`, and the offset after it.
///
/// # Errors
///
/// `Shape(Cut)` when `source` ends inside it.
#[inline]
pub fn uint32(source: &[u8], at: usize) -> Result<(u32, usize), Error> {
    let (value, at) = fixed::<Uint32>(source, at)?;
    Ok((value.value.get(), at))
}

/// The rest of `source` from `at`, as a field that runs to the end of the
/// message, and the end.
#[inline]
#[must_use]
pub const fn to_end(source: &[u8], at: usize) -> (Span, usize) {
    (
        Span {
            start: at,
            end: source.len(),
        },
        source.len(),
    )
}

/// A string (RFC 4251 section 5) at `at`: a uint32 length, then that many
/// octets. The content's span and the offset after it.
///
/// # Errors
///
/// `Length` when the length is over `limit`; `Shape(Cut)` when `source`
/// ends inside the string.
#[inline]
pub fn string(source: &[u8], at: usize, limit: usize) -> Result<(Span, usize), Error> {
    let (length, at) = uint32(source, at)?;
    let length = length as usize;
    if length > limit {
        return Err(Error::Length);
    }
    if source.len() - at < length {
        return Err(CUT);
    }
    let end = at + length;
    Ok((Span { start: at, end }, end))
}

/// Whether a name or tag list holds one item or a comma-separated list.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Items {
    One,
    List,
}

/// The content rules of a string field (RFC 4251 sections 5 and 6).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Content {
    /// Any octets.
    Binary,
    /// UTF-8 text.
    Utf8,
    /// One algorithm or service name.
    Name,
    /// A name-list: comma-separated names, possibly none.
    Names,
    /// One language tag (RFC 3066), or none.
    Language,
    /// Comma-separated language tags, possibly none.
    Languages,
    /// A minimal two's-complement mpint.
    Mpint,
}

impl Content {
    /// The longest content of this kind: 64 octets for a name (RFC 4251
    /// section 6: "MUST NOT be longer than 64 characters"), and a payload
    /// for the rest, whose message bounds them all.
    #[must_use]
    pub const fn limit(self) -> usize {
        match self {
            Self::Name => MAX_NAME,
            Self::Binary
            | Self::Utf8
            | Self::Names
            | Self::Language
            | Self::Languages
            | Self::Mpint => MAX_PAYLOAD,
        }
    }

    /// Checks `data` against the rules of this kind.
    ///
    /// # Errors
    ///
    /// `Utf8`, `Name` or `Mpint` for content that breaks the rules.
    #[inline]
    pub const fn check(self, data: &[u8]) -> Result<(), Error> {
        match self {
            Self::Binary => Ok(()),
            Self::Utf8 => check_utf8(data),
            Self::Name => check_names(data, Items::One),
            Self::Names => check_names(data, Items::List),
            Self::Language => check_tags(data, Items::One),
            Self::Languages => check_tags(data, Items::List),
            Self::Mpint => check_mpint(data),
        }
    }
}

/// A string field of kind `content` at `at`: the content's span and the
/// offset after it.
///
/// # Errors
///
/// As [`string`] with the kind's limit, then as [`Content::check`].
#[inline]
pub fn field(source: &[u8], at: usize, content: Content) -> Result<(Span, usize), Error> {
    let (span, at) = string(source, at, content.limit())?;
    content.check(part(source, span)?)?;
    Ok((span, at))
}

/// Whether `data` has eight octets from `at` and they are all ASCII; `at`
/// is less than the length of `data`.
const fn ascii8(data: &[u8], at: usize) -> bool {
    if data.len() - at < 8 {
        return false;
    }
    let word = u64::from_le_bytes([
        data[at],
        data[at + 1],
        data[at + 2],
        data[at + 3],
        data[at + 4],
        data[at + 5],
        data[at + 6],
        data[at + 7],
    ]);
    word & 0x8080_8080_8080_8080 == 0
}

/// What UTF-8 text read so far still needs: `left` continuation octets, the
/// next of them in `low..=high`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Utf8State {
    /// Continuation octets still due.
    left: u8,
    /// The least the next continuation octet may be.
    low: u8,
    /// The greatest the next continuation octet may be.
    high: u8,
}

/// Text read so far ends with a whole character.
const UTF8_WHOLE: Utf8State = Utf8State {
    left: 0,
    low: 0x80,
    high: 0xbf,
};

/// What a character starting with `octet`, at least `0x80`, needs after it
/// (RFC 3629 section 4): no overlong forms, surrogates or values past
/// U+10FFFF.
const fn utf8_lead(octet: u8) -> Result<Utf8State, Error> {
    if octet < 0xc2 {
        return Err(Error::Utf8);
    }
    if octet <= 0xdf {
        return Ok(utf8_due(1, 0x80, 0xbf));
    }
    if octet == 0xe0 {
        return Ok(utf8_due(2, 0xa0, 0xbf));
    }
    if octet == 0xed {
        return Ok(utf8_due(2, 0x80, 0x9f));
    }
    if octet <= 0xef {
        return Ok(utf8_due(2, 0x80, 0xbf));
    }
    if octet == 0xf0 {
        return Ok(utf8_due(3, 0x90, 0xbf));
    }
    if octet <= 0xf3 {
        return Ok(utf8_due(3, 0x80, 0xbf));
    }
    if octet == 0xf4 {
        return Ok(utf8_due(3, 0x80, 0x8f));
    }
    Err(Error::Utf8)
}

/// `left` continuation octets due, the next in `low..=high`.
const fn utf8_due(left: u8, low: u8, high: u8) -> Utf8State {
    Utf8State { left, low, high }
}

/// The text read so far, then `octet`.
const fn utf8_octet(state: Utf8State, octet: u8) -> Result<Utf8State, Error> {
    if state.left > 0 {
        if (octet < state.low) | (octet > state.high) {
            return Err(Error::Utf8);
        }
        return Ok(Utf8State {
            left: state.left - 1,
            low: 0x80,
            high: 0xbf,
        });
    }
    if octet < 0x80 {
        return Ok(state);
    }
    utf8_lead(octet)
}

/// UTF-8 (RFC 3629 section 4): no overlong forms, surrogates or values
/// past U+10FFFF, and no character cut at the end.
///
/// # Errors
///
/// `Utf8` for anything else.
pub const fn check_utf8(data: &[u8]) -> Result<(), Error> {
    let mut state = UTF8_WHOLE;
    let mut at = 0usize;
    while at < data.len() {
        let whole = state.left == 0;
        let ascii = if whole { ascii8(data, at) } else { false };
        if ascii {
            // Eight ASCII octets at once: each is a whole character.
            at += 8;
        } else {
            state = match utf8_octet(state, data[at]) {
                Ok(next) => next,
                Err(error) => return Err(error),
            };
            at += 1;
        }
    }
    if state.left > 0 {
        return Err(Error::Utf8);
    }
    Ok(())
}

/// Where a name is being read: before its at-sign, or in the domain after
/// it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Part {
    /// Before the at-sign, or a name with none.
    Local,
    /// After the at-sign.
    Domain,
}

/// A name read so far.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct NameState {
    /// Octets of the name read so far.
    name_len: usize,
    /// The part the next octet belongs to.
    part: Part,
    /// Octets of the domain label read so far.
    label_len: usize,
    /// The last octet of the name read so far, or 0 before the first.
    last: u8,
}

/// Nothing of a name read yet.
const NAME_START: NameState = NameState {
    name_len: 0,
    part: Part::Local,
    label_len: 0,
    last: 0,
};

/// Whether `octet` is an ASCII letter or digit.
const fn alphanumeric(octet: u8) -> bool {
    let letter = ((octet | 0x20) >= b'a') & ((octet | 0x20) <= b'z');
    let digit = (octet >= b'0') & (octet <= b'9');
    letter | digit
}

/// Whether the name read so far is whole: not empty, and when it has an
/// at-sign, a domain that ends in a label, or in the dot of an absolute name
/// after one.
const fn name_whole(state: NameState) -> bool {
    let part = state.part;
    let local = matches!(part, Part::Local);
    let label_end = (state.label_len > 0) & alphanumeric(state.last);
    let dot_end = (state.label_len == 0) & (state.last == b'.');
    (state.name_len > 0) & (local | label_end | dot_end)
}

/// The name read so far, then `octet`, an octet other than a comma: printable
/// US-ASCII, at most 64 octets, and after the at-sign a fully qualified
/// domain name (RFC 1034 section 3.5 labels; RFC 1123 section 2.1 allows a
/// digit first).
const fn name_octet(state: NameState, octet: u8) -> Result<NameState, Error> {
    if (octet < 0x21) | (octet > 0x7e) | (state.name_len >= MAX_NAME) {
        return Err(Error::Name);
    }
    let part = state.part;
    let mut next = NameState {
        name_len: state.name_len + 1,
        part,
        label_len: 0,
        last: octet,
    };
    match part {
        Part::Local => {
            if octet == b'@' {
                next.part = Part::Domain;
            }
        }
        Part::Domain => {
            if octet == b'.' {
                if (state.label_len == 0) | !alphanumeric(state.last) {
                    return Err(Error::Name);
                }
            } else {
                let hyphen = (octet == b'-') & (state.label_len > 0);
                if !(alphanumeric(octet) | hyphen) {
                    return Err(Error::Name);
                }
                next.label_len = state.label_len + 1;
            }
        }
    }
    Ok(next)
}

/// Algorithm and service names (RFC 4251 section 6): non-empty printable
/// US-ASCII other than comma, at most 64 octets, and at most one `@`,
/// followed by a fully qualified domain name; the part before it is not
/// specified. A list separates names with commas and may be empty.
const fn check_names(data: &[u8], items: Items) -> Result<(), Error> {
    let list = matches!(items, Items::List);
    let mut state = NAME_START;
    let mut at = 0usize;
    while at < data.len() {
        let octet = data[at];
        if octet == b',' {
            if !list | !name_whole(state) {
                return Err(Error::Name);
            }
            state = NAME_START;
        } else {
            state = match name_octet(state, octet) {
                Ok(next) => next,
                Err(error) => return Err(error),
            };
        }
        at += 1;
    }
    // An empty list has no names; anything else ends with a whole name.
    if !(list & data.is_empty()) & !name_whole(state) {
        return Err(Error::Name);
    }
    Ok(())
}

/// Language tags (RFC 3066 section 2.1): subtags of one to eight
/// characters joined by `-`, the first alphabetic and the rest
/// alphanumeric. A list separates tags with commas; both may be empty.
const fn check_tags(data: &[u8], items: Items) -> Result<(), Error> {
    let list = matches!(items, Items::List);
    let mut part_len = 0usize;
    let mut subtag = false;
    let mut at = 0usize;
    while at < data.len() {
        let octet = data[at];
        if octet == b',' {
            if !list | (part_len == 0) {
                return Err(Error::Name);
            }
            part_len = 0;
            subtag = false;
        } else if octet == b'-' {
            if part_len == 0 {
                return Err(Error::Name);
            }
            part_len = 0;
            subtag = true;
        } else {
            let letter = ((octet | 0x20) >= b'a') & ((octet | 0x20) <= b'z');
            let digit = (octet >= b'0') & (octet <= b'9');
            if !(letter | (subtag & digit)) {
                return Err(Error::Name);
            }
            part_len += 1;
            if part_len > 8 {
                return Err(Error::Name);
            }
        }
        at += 1;
    }
    if !data.is_empty() & (part_len == 0) {
        return Err(Error::Name);
    }
    Ok(())
}

/// A minimal two's-complement mpint (RFC 4251 section 5): zero has no
/// content, and no leading `0x00` or `0xff` octet is redundant.
const fn check_mpint(data: &[u8]) -> Result<(), Error> {
    if data.len() >= 2 {
        let first = data[0];
        let second = data[1];
        if ((first == 0) & (second < 0x80)) | ((first == 0xff) & (second >= 0x80)) {
            return Err(Error::Mpint);
        }
    } else if data.len() == 1 && data[0] == 0 {
        return Err(Error::Mpint);
    }
    Ok(())
}

/// A minimal mpint with a first octet below `0x80`: positive, or zero
/// written as `0x00` before a high octet.
///
/// # Errors
///
/// `Mpint` for anything else.
pub const fn check_positive(data: &[u8]) -> Result<(), Error> {
    if let Err(error) = check_mpint(data) {
        return Err(error);
    }
    if data.is_empty() || data[0] >= 0x80 {
        return Err(Error::Mpint);
    }
    Ok(())
}

/// Copies `data` into `out` at `at`; the offset after it.
///
/// # Errors
///
/// `Room` when `out` has fewer than `data.len()` octets from `at`.
#[inline]
pub fn put(out: &mut [u8], at: usize, data: &[u8]) -> Result<usize, Error> {
    if at > out.len() {
        return Err(Error::Room);
    }
    if out.len() - at < data.len() {
        return Err(Error::Room);
    }
    let end = at + data.len();
    out[at..end].copy_from_slice(data);
    Ok(end)
}

/// Writes one octet at `at`; the offset after it.
///
/// # Errors
///
/// `Room` when `at` is past the end of `out`.
#[inline]
pub fn put_byte(out: &mut [u8], at: usize, value: u8) -> Result<usize, Error> {
    put(out, at, &[value])
}

/// Writes a uint32 at `at`; the offset after it.
///
/// # Errors
///
/// `Room` as [`put`].
#[inline]
pub fn put_uint32(out: &mut [u8], at: usize, value: u32) -> Result<usize, Error> {
    put(out, at, &value.to_be_bytes())
}

/// Writes `data` as a string field of kind `content` at `at`: its length
/// as a uint32, then the octets. The offset after it.
///
/// # Errors
///
/// `Length` when `data` is longer than the kind's limit, the errors of
/// [`Content::check`], and `Room` as [`put`].
#[inline]
pub fn put_string(
    out: &mut [u8],
    at: usize,
    data: &[u8],
    content: Content,
) -> Result<usize, Error> {
    if data.len() > content.limit() {
        return Err(Error::Length);
    }
    content.check(data)?;
    let at = put_uint32(out, at, data.len() as u32)?;
    put(out, at, data)
}

/// Writes the string field of kind `content` whose content `span` covers
/// in `input`; the offset after it.
///
/// # Errors
///
/// `Shape(Span)` for a span outside `input`, and the errors of
/// [`put_string`].
#[inline]
pub fn put_field(
    input: &[u8],
    span: Span,
    out: &mut [u8],
    at: usize,
    content: Content,
) -> Result<usize, Error> {
    put_string(out, at, part(input, span)?, content)
}

/// Wire boolean retaining its original byte.
///
/// SSH booleans accept every nonzero byte as true; keeping the byte keeps
/// its original representation. One octet is read with [`byte`], and written
/// as 0 or 1 (RFC 4251 section 5: "applications MUST NOT store values other
/// than 0 and 1").
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Boolean {
    /// Zero is false and any nonzero value is true.
    pub value: u8,
}

impl Boolean {
    /// Whether the byte is nonzero.
    #[must_use]
    pub const fn is_true(self) -> bool {
        self.value != 0
    }

    /// Reads the boolean at `at`, and the offset after it.
    ///
    /// # Errors
    ///
    /// `Shape(Cut)` when `source` ends before it.
    #[inline]
    pub const fn parse(source: &[u8], at: usize) -> Result<(Self, usize), Error> {
        match byte(source, at) {
            Ok((value, at)) => Ok((Self { value }, at)),
            Err(error) => Err(error),
        }
    }

    /// Writes the boolean at `at`, 1 for true and 0 for false; the offset
    /// after it.
    ///
    /// # Errors
    ///
    /// `Room` when `at` is past the end of `out`.
    #[inline]
    pub fn write(self, out: &mut [u8], at: usize) -> Result<usize, Error> {
        put_byte(out, at, u8::from(self.is_true()))
    }
}

/// Four-byte unsigned SSH integer.
#[derive(
    FromBytes, IntoBytes, KnownLayout, Immutable, Unaligned, Clone, Copy, Debug, PartialEq, Eq,
)]
#[repr(C)]
pub struct Uint32 {
    /// The integer, in network order.
    pub value: U32,
}

/// Eight-byte unsigned SSH integer.
#[derive(
    FromBytes, IntoBytes, KnownLayout, Immutable, Unaligned, Clone, Copy, Debug, PartialEq, Eq,
)]
#[repr(C)]
pub struct Uint64 {
    /// The integer, in network order.
    pub value: U64,
}

/// Reason code carried by a disconnect message.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DisconnectReason {
    /// The remote host is denied access.
    HostNotAllowedToConnect,
    /// The peer violated the protocol.
    ProtocolError,
    /// Key exchange failed.
    KeyExchangeFailed,
    /// Message authentication failed.
    MacError,
    /// Decompression failed.
    CompressionError,
    /// The requested service is unavailable.
    ServiceNotAvailable,
    /// The protocol version is unsupported.
    ProtocolVersionNotSupported,
    /// The server host key could not be verified.
    HostKeyNotVerifiable,
    /// The connection was lost.
    ConnectionLost,
    /// The application closed the connection.
    ByApplication,
    /// The server cannot accept another connection.
    TooManyConnections,
    /// The user canceled authentication.
    AuthCancelledByUser,
    /// No authentication method remains available.
    NoMoreAuthMethodsAvailable,
    /// The server rejects the supplied user name.
    IllegalUserName,
    /// Any other code, kept as sent.
    Other(u32),
}

impl DisconnectReason {
    /// The reason a code names (RFC 4253 section 11.1).
    #[must_use]
    pub const fn of(code: u32) -> Self {
        match code {
            1 => Self::HostNotAllowedToConnect,
            2 => Self::ProtocolError,
            3 => Self::KeyExchangeFailed,
            5 => Self::MacError,
            6 => Self::CompressionError,
            7 => Self::ServiceNotAvailable,
            8 => Self::ProtocolVersionNotSupported,
            9 => Self::HostKeyNotVerifiable,
            10 => Self::ConnectionLost,
            11 => Self::ByApplication,
            12 => Self::TooManyConnections,
            13 => Self::AuthCancelledByUser,
            14 => Self::NoMoreAuthMethodsAvailable,
            15 => Self::IllegalUserName,
            _ => Self::Other(code),
        }
    }

    /// The code on the wire.
    #[must_use]
    pub const fn code(self) -> u32 {
        match self {
            Self::HostNotAllowedToConnect => 1,
            Self::ProtocolError => 2,
            Self::KeyExchangeFailed => 3,
            Self::MacError => 5,
            Self::CompressionError => 6,
            Self::ServiceNotAvailable => 7,
            Self::ProtocolVersionNotSupported => 8,
            Self::HostKeyNotVerifiable => 9,
            Self::ConnectionLost => 10,
            Self::ByApplication => 11,
            Self::TooManyConnections => 12,
            Self::AuthCancelledByUser => 13,
            Self::NoMoreAuthMethodsAvailable => 14,
            Self::IllegalUserName => 15,
            Self::Other(code) => code,
        }
    }

    /// Whether a sender may use the code (RFC 4253 section 11.1): one of the
    /// table, 1 to 15, or one for private use, from `0xFE00_0000`. The codes
    /// between are reserved for assignment by IETF consensus.
    #[must_use]
    pub const fn sendable(self) -> bool {
        let code = self.code();
        ((code >= 1) & (code <= 15)) | (code >= 0xFE00_0000)
    }
}

/// `Ok` when `size` is at most the largest payload.
///
/// # Errors
///
/// `Length` when it is larger.
pub const fn fits(size: usize) -> Result<(), Error> {
    if size <= MAX_PAYLOAD {
        Ok(())
    } else {
        Err(Error::Length)
    }
}

/// Opaque body of an unrecognized message: the rest of the payload.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Unknown {
    /// Remaining bytes after the message tag.
    pub data: Span,
}

impl Unknown {
    /// Reads the body: the rest of `source` from `at`.
    ///
    /// # Errors
    ///
    /// `Length` when the body and its number are longer than a payload.
    pub const fn parse(source: &[u8], at: usize) -> Result<(Self, usize), Error> {
        let (data, end) = to_end(source, at);
        let value = Self { data };
        match value.fits() {
            Ok(()) => Ok((value, end)),
            Err(error) => Err(error),
        }
    }

    const fn fits(self) -> Result<(), Error> {
        fits(self.data.len().saturating_add(1))
    }

    /// Writes the body at `at`, its span read from `input`; the offset
    /// after it.
    ///
    /// # Errors
    ///
    /// As [`Self::parse`], `Shape(Span)`, and `Room`.
    pub fn write(self, input: &[u8], out: &mut [u8], at: usize) -> Result<usize, Error> {
        self.fits()?;
        put(out, at, part(input, self.data)?)
    }
}

/// Ends the connection with a reason and diagnostic text.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Disconnect {
    /// Protocol disconnect reason code.
    pub reason: DisconnectReason,
    /// Human-readable diagnostic text.
    pub description: Span,
    /// Language tag for the description.
    pub language: Span,
}

impl Disconnect {
    /// Reads the body at `at`, after the message number.
    ///
    /// # Errors
    ///
    /// The errors of each field, and `Length` when the message is longer
    /// than a payload.
    #[inline]
    pub fn parse(source: &[u8], at: usize) -> Result<(Self, usize), Error> {
        let (code, at) = uint32(source, at)?;
        let (description, at) = field(source, at, Content::Utf8)?;
        let (language, at) = field(source, at, Content::Language)?;
        let value = Self {
            reason: DisconnectReason::of(code),
            description,
            language,
        };
        value.fits()?;
        Ok((value, at))
    }

    const fn fits(self) -> Result<(), Error> {
        fits(
            DISCONNECT_FIXED
                .saturating_add(self.description.len())
                .saturating_add(self.language.len()),
        )
    }

    /// Writes the body at `at`, its spans read from `input`; the offset
    /// after it.
    ///
    /// # Errors
    ///
    /// The errors of [`Self::parse`], `Reserved` for a reason a sender may
    /// not use ([`DisconnectReason::sendable`]), `Shape(Span)`, and `Room`.
    pub fn write(self, input: &[u8], out: &mut [u8], at: usize) -> Result<usize, Error> {
        self.fits()?;
        if !self.reason.sendable() {
            return Err(Error::Reserved);
        }
        let at = put_uint32(out, at, self.reason.code())?;
        let at = put_field(input, self.description, out, at, Content::Utf8)?;
        put_field(input, self.language, out, at, Content::Language)
    }
}

/// Message carrying bytes that the receiver discards.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Ignore {
    /// Opaque bytes to ignore.
    pub data: Span,
}

impl Ignore {
    /// Reads the body at `at`, after the message number.
    ///
    /// # Errors
    ///
    /// The errors of the string, and `Length` past [`MAX_DATA`].
    #[inline]
    pub fn parse(source: &[u8], at: usize) -> Result<(Self, usize), Error> {
        let (data, at) = field(source, at, Content::Binary)?;
        let value = Self { data };
        value.fits()?;
        Ok((value, at))
    }

    const fn fits(self) -> Result<(), Error> {
        if self.data.len() <= MAX_DATA {
            Ok(())
        } else {
            Err(Error::Length)
        }
    }

    /// Writes the body at `at`, its span read from `input`; the offset
    /// after it.
    ///
    /// # Errors
    ///
    /// The errors of [`Self::parse`], `Shape(Span)`, and `Room`.
    pub fn write(self, input: &[u8], out: &mut [u8], at: usize) -> Result<usize, Error> {
        self.fits()?;
        put_field(input, self.data, out, at, Content::Binary)
    }
}

/// Response to an unrecognized SSH message.
#[derive(
    FromBytes, IntoBytes, KnownLayout, Immutable, Unaligned, Clone, Copy, Debug, PartialEq, Eq,
)]
#[repr(C)]
pub struct Unimplemented {
    /// Sequence number of the unrecognized packet.
    pub sequence: U32,
}

/// Diagnostic message from the peer.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Debug {
    /// Whether the recipient should display the message.
    pub always_display: Boolean,
    /// Diagnostic text.
    pub message: Span,
    /// Language tag for the message.
    pub language: Span,
}

impl Debug {
    /// Reads the body at `at`, after the message number.
    ///
    /// # Errors
    ///
    /// The errors of each field, and `Length` when the message is longer
    /// than a payload.
    #[inline]
    pub fn parse(source: &[u8], at: usize) -> Result<(Self, usize), Error> {
        let (always_display, at) = Boolean::parse(source, at)?;
        let (message, at) = field(source, at, Content::Utf8)?;
        let (language, at) = field(source, at, Content::Language)?;
        let value = Self {
            always_display,
            message,
            language,
        };
        value.fits()?;
        Ok((value, at))
    }

    const fn fits(self) -> Result<(), Error> {
        fits(
            DEBUG_FIXED
                .saturating_add(self.message.len())
                .saturating_add(self.language.len()),
        )
    }

    /// Writes the body at `at`, its spans read from `input`; the offset
    /// after it.
    ///
    /// # Errors
    ///
    /// The errors of [`Self::parse`], `Shape(Span)`, and `Room`.
    pub fn write(self, input: &[u8], out: &mut [u8], at: usize) -> Result<usize, Error> {
        self.fits()?;
        let at = self.always_display.write(out, at)?;
        let at = put_field(input, self.message, out, at, Content::Utf8)?;
        put_field(input, self.language, out, at, Content::Language)
    }
}

/// Requests that the peer start a named service, or confirms that it can.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Service {
    /// SSH service name.
    pub name: Span,
}

impl Service {
    /// Reads the body at `at`, after the message number.
    ///
    /// # Errors
    ///
    /// The errors of a [`Content::Name`] field.
    #[inline]
    pub fn parse(source: &[u8], at: usize) -> Result<(Self, usize), Error> {
        let (name, at) = field(source, at, Content::Name)?;
        Ok((Self { name }, at))
    }

    /// Writes the body at `at`, its span read from `input`; the offset
    /// after it.
    ///
    /// # Errors
    ///
    /// The errors of [`Self::parse`], `Shape(Span)`, and `Room`.
    pub fn write(self, input: &[u8], out: &mut [u8], at: usize) -> Result<usize, Error> {
        put_field(input, self.name, out, at, Content::Name)
    }
}

/// Requests that the peer start a named service.
pub type ServiceRequest = Service;
/// Confirms that the requested service can start.
pub type ServiceAccept = Service;

/// Preferences used to negotiate algorithms for a key exchange.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct KexInit {
    /// Random cookie.
    pub cookie: [u8; 16],
    /// Key exchange algorithms in preference order.
    pub kex_algorithms: Span,
    /// Server host-key algorithms in preference order.
    pub server_host_key_algorithms: Span,
    /// Client-to-server ciphers.
    pub encryption_client_to_server: Span,
    /// Server-to-client ciphers.
    pub encryption_server_to_client: Span,
    /// Client-to-server MAC algorithms.
    pub mac_client_to_server: Span,
    /// Server-to-client MAC algorithms.
    pub mac_server_to_client: Span,
    /// Client-to-server compression algorithms.
    pub compression_client_to_server: Span,
    /// Server-to-client compression algorithms.
    pub compression_server_to_client: Span,
    /// Client-to-server language preferences.
    pub languages_client_to_server: Span,
    /// Server-to-client language preferences.
    pub languages_server_to_client: Span,
    /// Whether the sender followed with a guessed first key exchange packet.
    pub first_kex_packet_follows: Boolean,
    /// Reserved word: read whatever the sender wrote, written only as zero
    /// (RFC 4253 section 7.1: "0 (reserved for future extension)").
    pub reserved: u32,
}

/// The 16 random octets that start a KEXINIT.
#[derive(
    FromBytes, IntoBytes, KnownLayout, Immutable, Unaligned, Clone, Copy, Debug, PartialEq, Eq,
)]
#[repr(C)]
pub struct Cookie {
    /// The octets.
    pub octets: [u8; 16],
}

/// An algorithm name-list of KEXINIT: names, and at least one.
fn algorithms(source: &[u8], at: usize) -> Result<(Span, usize), Error> {
    let (names, at) = field(source, at, Content::Names)?;
    if names.is_empty() {
        return Err(Error::Name);
    }
    Ok((names, at))
}

fn put_algorithms(input: &[u8], names: Span, out: &mut [u8], at: usize) -> Result<usize, Error> {
    if names.is_empty() {
        return Err(Error::Name);
    }
    put_field(input, names, out, at, Content::Names)
}

impl KexInit {
    /// Reads the body at `at`, after the message number.
    ///
    /// # Errors
    ///
    /// The errors of each field, `Name` for an empty algorithm list, and
    /// `Length` when the message is longer than a payload.
    #[inline]
    pub fn parse(source: &[u8], at: usize) -> Result<(Self, usize), Error> {
        let (cookie, at) = fixed::<Cookie>(source, at)?;
        let (kex_algorithms, at) = algorithms(source, at)?;
        let (server_host_key_algorithms, at) = algorithms(source, at)?;
        let (encryption_client_to_server, at) = algorithms(source, at)?;
        let (encryption_server_to_client, at) = algorithms(source, at)?;
        let (mac_client_to_server, at) = algorithms(source, at)?;
        let (mac_server_to_client, at) = algorithms(source, at)?;
        let (compression_client_to_server, at) = algorithms(source, at)?;
        let (compression_server_to_client, at) = algorithms(source, at)?;
        let (languages_client_to_server, at) = field(source, at, Content::Languages)?;
        let (languages_server_to_client, at) = field(source, at, Content::Languages)?;
        let (first_kex_packet_follows, at) = Boolean::parse(source, at)?;
        let (reserved, at) = uint32(source, at)?;
        let value = Self {
            cookie: cookie.octets,
            kex_algorithms,
            server_host_key_algorithms,
            encryption_client_to_server,
            encryption_server_to_client,
            mac_client_to_server,
            mac_server_to_client,
            compression_client_to_server,
            compression_server_to_client,
            languages_client_to_server,
            languages_server_to_client,
            first_kex_packet_follows,
            reserved,
        };
        value.fits()?;
        Ok((value, at))
    }

    const fn fits(self) -> Result<(), Error> {
        fits(
            KEXINIT_FIXED
                .saturating_add(self.kex_algorithms.len())
                .saturating_add(self.server_host_key_algorithms.len())
                .saturating_add(self.encryption_client_to_server.len())
                .saturating_add(self.encryption_server_to_client.len())
                .saturating_add(self.mac_client_to_server.len())
                .saturating_add(self.mac_server_to_client.len())
                .saturating_add(self.compression_client_to_server.len())
                .saturating_add(self.compression_server_to_client.len())
                .saturating_add(self.languages_client_to_server.len())
                .saturating_add(self.languages_server_to_client.len()),
        )
    }

    /// Writes the body at `at`, its spans read from `input`; the offset
    /// after it.
    ///
    /// # Errors
    ///
    /// The errors of [`Self::parse`], `Reserved` for a nonzero reserved
    /// word, `Shape(Span)`, and `Room`.
    pub fn write(self, input: &[u8], out: &mut [u8], at: usize) -> Result<usize, Error> {
        self.fits()?;
        if self.reserved != 0 {
            return Err(Error::Reserved);
        }
        let at = put(out, at, &self.cookie)?;
        let at = put_algorithms(input, self.kex_algorithms, out, at)?;
        let at = put_algorithms(input, self.server_host_key_algorithms, out, at)?;
        let at = put_algorithms(input, self.encryption_client_to_server, out, at)?;
        let at = put_algorithms(input, self.encryption_server_to_client, out, at)?;
        let at = put_algorithms(input, self.mac_client_to_server, out, at)?;
        let at = put_algorithms(input, self.mac_server_to_client, out, at)?;
        let at = put_algorithms(input, self.compression_client_to_server, out, at)?;
        let at = put_algorithms(input, self.compression_server_to_client, out, at)?;
        let languages = Content::Languages;
        let at = put_field(input, self.languages_client_to_server, out, at, languages)?;
        let at = put_field(input, self.languages_server_to_client, out, at, languages)?;
        let at = self.first_kex_packet_follows.write(out, at)?;
        put_uint32(out, at, 0)
    }
}

/// Transport messages identified by their first octet.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Message {
    /// Ends the connection with a reason.
    Disconnect(Disconnect),
    /// Carries opaque bytes for the receiver to ignore.
    Ignore(Ignore),
    /// Indicates that the receiver did not implement a message.
    Unimplemented(Unimplemented),
    /// Carries diagnostic text.
    Debug(Debug),
    /// Requests a named service.
    ServiceRequest(ServiceRequest),
    /// Accepts a named service.
    ServiceAccept(ServiceAccept),
    /// Starts algorithm negotiation.
    KexInit(KexInit),
    /// Signals the switch to the negotiated keys.
    NewKeys,
    /// Any other message number, with the rest of the payload.
    Other(u8, Unknown),
}

/// Whether `number` has a meaning that RFC 4253 section 12, RFC 4252
/// section 6 and RFC 4254 section 9 fix whatever method is in progress: the
/// messages of [`Message`], and the generic user authentication, connection
/// and channel messages.
const fn fixed_number(number: u8) -> bool {
    matches!(number, 1..=6 | 20 | 21 | 50..=53 | 80..=82 | 90..=100)
}

impl Message {
    /// Reads the message that makes up a payload; the message and the
    /// offset after it, the end of the payload. Its spans count from the
    /// start of `source`.
    ///
    /// # Errors
    ///
    /// `Shape(Cut)` for an empty payload, the errors of the message's body,
    /// and `Shape(Spare)` when octets follow a message of fixed format (RFC
    /// 4253 sections 7.1, 10 and 11 list every field of these messages).
    #[inline]
    pub fn parse(source: &[u8]) -> Result<(Self, usize), Error> {
        let (message, at) = Self::read(source)?;
        let at = whole(source, at)?;
        Ok((message, at))
    }

    /// Reads the message at the start of `source`; the message and the
    /// offset after it.
    fn read(source: &[u8]) -> Result<(Self, usize), Error> {
        let (number, at) = byte(source, 0)?;
        match number {
            1 => {
                let (body, at) = Disconnect::parse(source, at)?;
                Ok((Self::Disconnect(body), at))
            }
            2 => {
                let (body, at) = Ignore::parse(source, at)?;
                Ok((Self::Ignore(body), at))
            }
            3 => {
                let (body, at) = fixed::<Unimplemented>(source, at)?;
                Ok((Self::Unimplemented(body), at))
            }
            4 => {
                let (body, at) = Debug::parse(source, at)?;
                Ok((Self::Debug(body), at))
            }
            5 => {
                let (body, at) = Service::parse(source, at)?;
                Ok((Self::ServiceRequest(body), at))
            }
            6 => {
                let (body, at) = Service::parse(source, at)?;
                Ok((Self::ServiceAccept(body), at))
            }
            20 => {
                let (body, at) = KexInit::parse(source, at)?;
                Ok((Self::KexInit(body), at))
            }
            21 => Ok((Self::NewKeys, at)),
            _ => {
                let (body, at) = Unknown::parse(source, at)?;
                Ok((Self::Other(number, body), at))
            }
        }
    }

    /// The message number.
    #[must_use]
    pub const fn number(self) -> u8 {
        match self {
            Self::Disconnect(_) => msg::DISCONNECT,
            Self::Ignore(_) => msg::IGNORE,
            Self::Unimplemented(_) => msg::UNIMPLEMENTED,
            Self::Debug(_) => msg::DEBUG,
            Self::ServiceRequest(_) => msg::SERVICE_REQUEST,
            Self::ServiceAccept(_) => msg::SERVICE_ACCEPT,
            Self::KexInit(_) => msg::KEXINIT,
            Self::NewKeys => msg::NEWKEYS,
            Self::Other(number, _) => number,
        }
    }

    /// Writes the message, its number first, at `at`, its spans read from
    /// `input`; the offset after it.
    ///
    /// # Errors
    ///
    /// The errors of the body's `write`, and `Shape(Tag)` for an `Other`
    /// whose number is 0 (RFC 4251 section 7: "SSH packets have message
    /// numbers in the range 1 to 255") or has a meaning the RFCs fix in
    /// every context (RFC 4253 section 12, RFC 4252 section 6, RFC 4254
    /// section 9), which its octets would not follow.
    pub fn write(self, input: &[u8], out: &mut [u8], at: usize) -> Result<usize, Error> {
        let number = self.number();
        if matches!(self, Self::Other(..)) & (fixed_number(number) | (number == 0)) {
            return Err(Error::Shape(Flaw::Tag));
        }
        let at = put_byte(out, at, number)?;
        match self {
            Self::Disconnect(body) => body.write(input, out, at),
            Self::Ignore(body) => body.write(input, out, at),
            Self::Unimplemented(body) => put(out, at, &body.pz_write()),
            Self::Debug(body) => body.write(input, out, at),
            Self::ServiceRequest(body) | Self::ServiceAccept(body) => body.write(input, out, at),
            Self::KexInit(body) => body.write(input, out, at),
            Self::NewKeys => Ok(at),
            Self::Other(_, body) => body.write(input, out, at),
        }
    }
}

/// The spans making up the identification line.
#[derive(Clone, Copy, Debug, Eq)]
pub struct Identification {
    /// Version of the SSH protocol.
    pub protocol: Span,
    /// The peer's software version string.
    pub software: Span,
    /// Optional trailing text, excluding its leading space.
    pub comments: Option<Span>,
}

/// Field by field, with the optional comments compared by `match`: the
/// derived comparison calls `==` on `Option`, which Aeneas cannot translate.
impl PartialEq for Identification {
    fn eq(&self, other: &Self) -> bool {
        if self.protocol != other.protocol {
            return false;
        }
        if self.software != other.software {
            return false;
        }
        let theirs = other.comments;
        match self.comments {
            Some(mine) => match theirs {
                Some(theirs) => mine == theirs,
                None => false,
            },
            None => theirs.is_none(),
        }
    }
}

/// One line preceding the SSH binary packet stream.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Line {
    /// Server banner bytes excluding the line terminator.
    Banner(Span),
    /// Protocol identification with its field spans.
    Version(Identification),
}

/// One line. Reset explicitly for another; version exchange policy belongs
/// to the caller. LF alone is accepted for compatibility with old peers.
pub struct Lines {
    used: usize,
    identification: bool,
    protocol: Span,
    software: Span,
    comments: Option<Span>,
    protocol_matches: u8,
    carriage: bool,
    done: bool,
    out: Option<Result<Fed<Line>, Error>>,
}

/// Whether `bytes` is a protoversion or softwareversion: one or more
/// printable US-ASCII characters other than '-' (RFC 4253 section 4.2).
fn version_part(bytes: &[u8]) -> bool {
    if bytes.is_empty() {
        return false;
    }
    let mut at = 0usize;
    while let Some(byte) = bytes.get(at) {
        if !crate::ident::version_character(*byte) {
            return false;
        }
        at = at.saturating_add(1);
    }
    true
}

/// Whether `bytes` holds no NUL, CR or LF.
fn line_text(bytes: &[u8]) -> bool {
    let mut at = 0usize;
    while let Some(byte) = bytes.get(at) {
        let byte = *byte;
        if (byte == 0) | (byte == b'\r') | (byte == b'\n') {
            return false;
        }
        at = at.saturating_add(1);
    }
    true
}

/// Whether `bytes` holds `byte` at `at`.
fn byte_is(bytes: &[u8], at: usize, byte: u8) -> bool {
    match byte_at(bytes, at) {
        Some(have) => have == byte,
        None => false,
    }
}

impl Default for Lines {
    fn default() -> Self {
        Self::new()
    }
}

impl Lines {
    /// Starts an incremental reader for one line.
    #[must_use]
    pub const fn new() -> Self {
        Self {
            used: 0,
            identification: true,
            protocol: Span::EMPTY,
            software: Span::EMPTY,
            comments: None,
            protocol_matches: 3,
            carriage: false,
            done: false,
            out: None,
        }
    }

    /// Creates an emitter for a banner or identification line.
    ///
    /// # Errors
    ///
    /// Returns an error if a span falls outside `input`, a field is invalid,
    /// or the line exceeds its length limit.
    pub fn emitter<'a>(value: &Line, input: &'a [u8]) -> Result<PutLine<'a>, Error> {
        let (protocol, software, comments, prefix_len, separator_len, space_len, skip) = match value
        {
            Line::Banner(span) => {
                let text = span.of(input).ok_or(Flaw::Short)?;
                if crate::ident::starts_ssh(text, 0, text.len())
                    || text.len().saturating_add(1) > MAX_BANNER_LINE
                    || !line_text(text)
                {
                    return Err(Error::Line);
                }
                let skip = usize::from(text.len().saturating_add(2) > MAX_BANNER_LINE);
                (*span, Span::EMPTY, Span::EMPTY, 0, 0, 0, skip)
            }
            Line::Version(id) => {
                let proto = id.protocol.of(input).ok_or(Flaw::Short)?;
                let software = id.software.of(input).ok_or(Flaw::Short)?;
                if !(crate::ident::is_two(proto, 0, proto.len())
                    || crate::ident::is_one_99(proto, 0, proto.len()))
                    || !version_part(software)
                {
                    return Err(Error::Version);
                }
                let (span, space_len) = Self::comment_span(id.comments);
                let comments = span.of(input).ok_or(Flaw::Short)?;
                if !line_text(comments) {
                    return Err(Error::Version);
                }
                let size = 4usize
                    .saturating_add(proto.len())
                    .saturating_add(1)
                    .saturating_add(software.len())
                    .saturating_add(space_len)
                    .saturating_add(comments.len())
                    .saturating_add(2);
                if size.saturating_sub(1) > MAX_VERSION_LINE {
                    return Err(Error::Length);
                }
                let skip = usize::from(size > MAX_VERSION_LINE);
                (id.protocol, id.software, span, 4, 1, space_len, skip)
            }
        };
        Ok(PutLine {
            input,
            protocol,
            software,
            comments,
            prefix_len,
            separator_len,
            space_len,
            skip,
            at: 0,
            offset: 0,
        })
    }
}

impl Lines {
    const fn comment_span(comments: Option<Span>) -> (Span, usize) {
        match comments {
            Some(span) => (span, 1usize),
            None => (Span::EMPTY, 0usize),
        }
    }

    const fn check_length(&self, at: usize) -> Result<(), Error> {
        if self.used > MAX_BANNER_LINE
            || (at >= 4 && self.identification && self.used > MAX_VERSION_LINE)
        {
            return Err(Error::Length);
        }
        Ok(())
    }

    fn finish_line(&mut self, at: usize) -> Result<(), Error> {
        let end = at
            .checked_sub(usize::from(self.carriage))
            .ok_or(Error::Line)?;
        let value = if self.identification && at >= 4 {
            if self.protocol.is_empty() || self.software.start >= end {
                return Err(Error::Version);
            }
            let software_end = match self.comments {
                Some(span) => span.start.saturating_sub(1),
                None => end,
            };
            if software_end <= self.software.start {
                return Err(Error::Version);
            }
            Line::Version(Identification {
                protocol: self.protocol,
                software: Span {
                    start: self.software.start,
                    end: software_end,
                },
                comments: self.comments.map(|span| Span {
                    start: span.start,
                    end,
                }),
            })
        } else {
            Line::Banner(Span { start: 0, end })
        };
        self.done = true;
        self.out = Some(Ok(Fed::Last(value)));
        Ok(())
    }

    fn advance_byte(&mut self, byte: u8) -> Result<(), Error> {
        let at = self.used;
        self.used = self.used.checked_add(1).ok_or(Error::Length)?;
        self.check_length(at)?;
        if byte == b'\n' {
            return self.finish_line(at);
        }
        if self.carriage || byte == 0 {
            return Err(Error::Line);
        }
        if byte == b'\r' {
            self.identification &= at >= 4;
            self.carriage = true;
            return Ok(());
        }
        if at < 4 {
            self.identification &= byte_is(b"SSH-", at, byte);
        } else if self.identification {
            if self.protocol.is_empty() {
                let offset = at.checked_sub(4).ok_or(Error::Version)?;
                if byte == b'-' {
                    let matched = (self.protocol_matches & 1 != 0 && offset == 3)
                        || (self.protocol_matches & 2 != 0 && offset == 4);
                    if !matched {
                        return Err(Error::Version);
                    }
                    self.protocol = Span { start: 4, end: at };
                    self.software.start = self.used;
                } else {
                    if !byte_is(b"2.0", offset, byte) {
                        self.protocol_matches &= !1;
                    }
                    if !byte_is(b"1.99", offset, byte) {
                        self.protocol_matches &= !2;
                    }
                    if self.protocol_matches == 0 {
                        return Err(Error::Version);
                    }
                }
            } else if self.comments.is_none() {
                if byte == b' ' {
                    if at == self.software.start {
                        return Err(Error::Version);
                    }
                    self.comments = Some(Span {
                        start: self.used,
                        end: self.used,
                    });
                } else if !crate::ident::version_character(byte) {
                    return Err(Error::Version);
                }
            }
        }
        Ok(())
    }
}
impl Bytewise for Lines {
    fn full(&self) -> bool {
        self.done || self.out.is_some()
    }

    fn byte(&mut self, byte: u8) {
        if self.full() {
            return;
        }
        if let Err(error) = self.advance_byte(byte) {
            self.done = true;
            self.out = Some(Err(error));
        }
    }
}
impl SM<u8> for Lines {
    fn step<I: Source<u8>>(&mut self, now: Time, inputs: &mut I) -> Option<Time> {
        fictionet_codec::parse::pull(self, now, inputs)
    }
}
impl Source<Result<Fed<Line>, Error>> for Lines {
    fn next(&mut self) -> Option<Result<Fed<Line>, Error>> {
        self.out.take()
    }
}
impl Parse for Lines {
    type Out = Line;
    type Error = Error;
    fn end(&mut self) -> Result<(), Error> {
        if self.done || self.used == 0 {
            Ok(())
        } else {
            Err(Flaw::Cut.into())
        }
    }
    fn reset(&mut self) {
        *self = Self::new();
    }
    fn show<V: View>(&self, found: &Line, place: Place<'_>, view: &mut V) {
        view.open(Name::Is("SSH line"), place.at);
        match found {
            Line::Banner(span) => {
                let at = span_at(place.at.start.saturating_add(span.start), span.len());
                view.field(Name::Is("banner"), at, place.bytes(at));
                view.close();
            }
            Line::Version(id) => {
                let protocol = span_at(
                    place.at.start.saturating_add(id.protocol.start),
                    id.protocol.len(),
                );
                let software = span_at(
                    place.at.start.saturating_add(id.software.start),
                    id.software.len(),
                );
                view.field(Name::Is("protocol"), protocol, place.bytes(protocol));
                view.field(Name::Is("software"), software, place.bytes(software));
                show_line_comments(id.comments, place, view);
                view.close();
            }
        }
    }
}

/// The span of `size` bytes from position `at`.
const fn span_at(at: usize, size: usize) -> Span {
    Span {
        start: at,
        end: at.saturating_add(size),
    }
}

fn show_line_comments<V: View>(comments: Option<Span>, place: Place<'_>, view: &mut V) {
    if let Some(span) = comments {
        let at = span_at(place.at.start.saturating_add(span.start), span.len());
        view.field(Name::Is("comments"), at, place.bytes(at));
    }
}

/// Incremental emitter for a banner or identification line.
pub struct PutLine<'a> {
    input: &'a [u8],
    protocol: Span,
    software: Span,
    comments: Span,
    prefix_len: usize,
    separator_len: usize,
    space_len: usize,
    skip: usize,
    at: usize,
    offset: usize,
}

impl Emit for PutLine<'_> {
    fn emit(&mut self, out: &mut [u8]) -> (usize, bool) {
        let mut used = 0usize;
        let mut stopped = false;
        while self.at < 7 && !stopped {
            let (span, literal) = match self.at {
                0 => (
                    Span {
                        start: 0,
                        end: self.prefix_len,
                    },
                    true,
                ),
                1 => (self.protocol, false),
                2 => (
                    Span {
                        start: 4,
                        end: 4usize.saturating_add(self.separator_len),
                    },
                    true,
                ),
                3 => (self.software, false),
                4 => (
                    Span {
                        start: 5,
                        end: 5usize.saturating_add(self.space_len),
                    },
                    true,
                ),
                5 => (self.comments, false),
                _ => (
                    Span {
                        start: 6usize.saturating_add(self.skip),
                        end: 8,
                    },
                    true,
                ),
            };
            let remaining = Span {
                start: span.start.saturating_add(self.offset),
                end: span.end,
            };
            let (count, done) = if literal {
                match remaining.of(b"SSH-- \r\n") {
                    Some(bytes) => PutBytes::new(bytes).emit(room(out, used)),
                    None => (0, true),
                }
            } else {
                match remaining.of(self.input) {
                    Some(bytes) => PutBytes::new(bytes).emit(room(out, used)),
                    None => (0, true),
                }
            };
            used = used.saturating_add(count);
            if done {
                self.at = self.at.saturating_add(1);
                self.offset = 0;
            } else {
                self.offset = self.offset.saturating_add(count);
                stopped = true;
            }
        }
        (used, self.at >= 7)
    }
}

#[cfg(test)]
pub(crate) mod tests {
    use super::*;
    use crate::drive::{self, Kept, Tree, read};
    use fictionet_core::Piece;
    use std::vec::Vec;

    /// `bytes` as an SSH string: its length as a uint32, then the bytes.
    pub fn string(bytes: &[u8]) -> Vec<u8> {
        let mut wire = (u32::try_from(bytes.len()).expect("test string length fits u32"))
            .to_be_bytes()
            .to_vec();
        wire.extend_from_slice(bytes);
        wire
    }

    /// Appends `gap` zero octets and then `content` to `source`; the span of
    /// `content`. Sources are laid out as the wire is, so a message read
    /// back from its writing equals the message.
    pub fn field(source: &mut Vec<u8>, gap: usize, content: &[u8]) -> Span {
        source.resize(source.len() + gap, 0);
        let start = source.len();
        source.extend_from_slice(content);
        Span {
            start,
            end: source.len(),
        }
    }

    /// The octets a `write` writes, into a buffer of exactly their size;
    /// one octet less is `Room`.
    pub fn written(write: impl Fn(&mut [u8], usize) -> Result<usize, Error>) -> Vec<u8> {
        let mut out = vec![0; 2 * MAX_PAYLOAD];
        let end = write(&mut out, 0).expect("the test message is written");
        out.truncate(end);
        let mut exact = vec![0; end];
        assert_eq!(write(&mut exact, 0), Ok(end));
        assert_eq!(exact, out);
        if let Some(short) = end.checked_sub(1) {
            assert_eq!(write(&mut vec![0; short], 0), Err(Error::Room));
        }
        out
    }

    /// Reading `wire` gives `value` and ends at its end. A bounded message
    /// (one whose format lists every field) is refused at every cut, and
    /// refused when octets follow it.
    pub fn reads_back<T: PartialEq + core::fmt::Debug>(
        parse: impl Fn(&[u8]) -> Result<(T, usize), Error>,
        wire: &[u8],
        value: &T,
        bounded: bool,
    ) {
        let (found, end) = parse(wire).expect("the written message reads back");
        assert_eq!(&found, value);
        assert_eq!(end, wire.len());
        if bounded {
            for cut in 0..wire.len() {
                assert!(parse(&wire[..cut]).is_err(), "a cut message is refused");
            }
            let mut twice = wire.to_vec();
            twice.extend_from_slice(wire);
            assert_eq!(
                parse(&twice),
                Err(Error::Shape(Flaw::Spare)),
                "octets after a message whose format lists every field are refused"
            );
        }
    }

    fn messages() -> Vec<(Message, Vec<u8>)> {
        let mut all = Vec::new();
        for (text, language) in [("", ""), ("ready", "en"), ("π🙂", "zh-Hant")] {
            let mut source = Vec::new();
            let description = field(&mut source, 9, text.as_bytes());
            let language = field(&mut source, 4, language.as_bytes());
            all.push((
                Message::Disconnect(Disconnect {
                    reason: DisconnectReason::ByApplication,
                    description,
                    language,
                }),
                source,
            ));
        }
        for content in [&b""[..], &b"arbitrary\0data"[..], &[0xff, 0x80, 0][..]] {
            let mut source = Vec::new();
            let data = field(&mut source, 5, content);
            all.push((Message::Ignore(Ignore { data }), source));
        }
        for sequence in [0, 27, u32::MAX] {
            let body = Unimplemented {
                sequence: U32::new(sequence),
            };
            all.push((Message::Unimplemented(body), Vec::new()));
        }
        for (flag, text, tag) in [(0, "", ""), (1, "trace", "en-US"), (1, "λ🙂", "x-private")] {
            let mut source = Vec::new();
            let message = field(&mut source, 6, text.as_bytes());
            let language = field(&mut source, 4, tag.as_bytes());
            all.push((
                Message::Debug(Debug {
                    always_display: Boolean { value: flag },
                    message,
                    language,
                }),
                source,
            ));
        }
        for name in ["ssh-userauth", "ssh-connection", "service@example.com"] {
            let mut source = Vec::new();
            let name = field(&mut source, 5, name.as_bytes());
            all.push((Message::ServiceRequest(Service { name }), source.clone()));
            all.push((Message::ServiceAccept(Service { name }), source));
        }
        add_kex_messages(&mut all);
        all.push((Message::NewKeys, Vec::new()));
        for number in [7, 30, 255] {
            let mut source = Vec::new();
            let data = field(&mut source, 1, b"opaque");
            all.push((Message::Other(number, Unknown { data }), source));
        }
        all
    }

    fn add_kex_messages(all: &mut Vec<(Message, Vec<u8>)>) {
        for (cookie, names, languages, follows) in [
            ([0; 16], "none", "", 0),
            ([0xa5; 16], "first,second@example.com", "en-US,fr", 1),
            ([0xff; 16], "a", "x-private", 0),
        ] {
            let mut source = vec![0; 17];
            let mut list = || field(&mut source, 4, names.as_bytes());
            let lists = [
                list(),
                list(),
                list(),
                list(),
                list(),
                list(),
                list(),
                list(),
            ];
            let languages_client_to_server = field(&mut source, 4, languages.as_bytes());
            let languages_server_to_client = field(&mut source, 4, languages.as_bytes());
            all.push((
                Message::KexInit(KexInit {
                    cookie,
                    kex_algorithms: lists[0],
                    server_host_key_algorithms: lists[1],
                    encryption_client_to_server: lists[2],
                    encryption_server_to_client: lists[3],
                    mac_client_to_server: lists[4],
                    mac_server_to_client: lists[5],
                    compression_client_to_server: lists[6],
                    compression_server_to_client: lists[7],
                    languages_client_to_server,
                    languages_server_to_client,
                    first_kex_packet_follows: Boolean { value: follows },
                    reserved: 0,
                }),
                source,
            ));
        }
    }

    #[test]
    fn transport_messages_agree_with_independent_ssh_encodings() -> Result<(), Error> {
        use ssh_packet::binrw::{BinRead, BinWrite};
        use ssh_packet::trans;
        use std::io::Cursor;
        macro_rules! agreement {
            ($ty:ty, $wire:expr, $message:expr) => {{
                let mut input = Cursor::new(&$wire);
                let other = <$ty>::read_be(&mut input).map_err(|_| Flaw::Tag)?;
                assert_eq!(
                    usize::try_from(input.position()).expect("test offset fits usize"),
                    $wire.len(),
                    "independent decoding consumes the message"
                );
                let mut output = Cursor::new(Vec::new());
                other.write_be(&mut output).map_err(|_| Flaw::Tag)?;
                let output = output.into_inner();
                assert_eq!(
                    Message::parse(&output)?,
                    ($message, output.len()),
                    "independent encoding preserves application values"
                );
            }};
        }
        for (message, source) in messages() {
            let wire = written(|out, at| message.write(&source, out, at));
            match message {
                Message::Disconnect(_) => agreement!(trans::Disconnect<'_>, wire, message),
                Message::Ignore(_) => agreement!(trans::Ignore<'_>, wire, message),
                Message::Unimplemented(_) => agreement!(trans::Unimplemented, wire, message),
                Message::Debug(_) => agreement!(trans::Debug<'_>, wire, message),
                Message::ServiceRequest(_) => agreement!(trans::ServiceRequest<'_>, wire, message),
                Message::ServiceAccept(_) => agreement!(trans::ServiceAccept<'_>, wire, message),
                Message::KexInit(_) => agreement!(trans::KexInit<'_>, wire, message),
                Message::NewKeys => agreement!(trans::NewKeys, wire, message),
                Message::Other(_, _) => {}
            }
        }
        Ok(())
    }

    /// RFC 4253 sections 7.1, 10 and 11 list every field of the transport
    /// messages: a payload is the message, every cut of it is refused, and
    /// so are octets after it.
    #[test]
    fn messages_read_back_and_fixed_ones_refuse_cuts_and_spare_octets() {
        for (message, source) in messages() {
            let wire = written(|out, at| message.write(&source, out, at));
            let bounded = !matches!(message, Message::Other(..));
            reads_back(Message::parse, &wire, &message, bounded);
        }
        assert_eq!(Message::parse(&[21, 0]), Err(Error::Shape(Flaw::Spare)));
        assert_eq!(
            Message::parse(&[2, 0, 0, 0, 0, 0xff]),
            Err(Error::Shape(Flaw::Spare))
        );
    }

    /// RFC 4253 section 12, RFC 4252 section 6 and RFC 4254 section 9 fix
    /// what these numbers mean in every context.
    #[test]
    fn other_refuses_a_number_that_names_a_message() {
        let fixed = [0, 1, 2, 3, 4, 5, 6, 20, 21, 50, 51, 52, 53, 80, 81, 82];
        for number in fixed.into_iter().chain(90..=100) {
            let message = Message::Other(number, Unknown { data: Span::EMPTY });
            assert_eq!(
                message.write(&[], &mut [0; 8], 0),
                Err(Error::Shape(Flaw::Tag))
            );
        }
    }

    fn invalid_field(content: Content, data: &[u8], error: Error) {
        let wire = string(data);
        assert_eq!(
            super::field(&wire, 0, content),
            Err(error),
            "invalid content is refused"
        );
        assert_eq!(
            put_string(&mut vec![0; wire.len()], 0, data, content),
            Err(error),
            "invalid content is not written"
        );
    }

    /// RFC 4251 section 6: an extension name is "name@domainname"; "The
    /// format of the part preceding the at-sign is not specified", and "The
    /// part following the at-sign MUST be a valid, fully qualified domain
    /// name [RFC1034]": labels of letters, digits and hyphens that start and
    /// end with a letter or digit (RFC 1123 section 2.1 allows a digit
    /// first), and an absolute name may end with a dot.
    #[test]
    fn names_are_printable_nonempty_and_have_one_complete_extension_domain() {
        for data in [
            &b""[..],
            b"two names",
            b"a,b",
            b"a@",
            b"a@b@c",
            b"a@.",
            b"a@.b",
            b"a@b..",
            b"a@b..c",
            b"a@-b",
            b"a@b-",
            b"a@b-.c",
            b"a@b_c",
            b"\x7f",
            b"\xff",
        ] {
            invalid_field(Content::Name, data, Error::Name);
        }
        invalid_field(Content::Name, &[b'a'; MAX_NAME + 1], Error::Length);
        for data in [
            &b",a"[..],
            b"a,",
            b"a,,b",
            b"a,\0",
            b"a,b@",
            b"a,b@c@d",
            b"a,b@-c",
        ] {
            invalid_field(Content::Names, data, Error::Name);
        }
        invalid_field(Content::Names, &[b'a'; MAX_NAME + 1], Error::Name);
        for data in [
            &b""[..],
            b"a",
            b"a,b",
            b"a@b.example,c",
            b"a,@b",
            b"@domain",
            b"a@b.",
            b"a@3com.example",
            b"a@b-c.d1",
            &[b'a'; MAX_NAME],
        ] {
            assert_eq!(Content::Names.check(data), Ok(()));
        }
        for data in [&b"@domain"[..], b"a@b.", b"x@3com.example", b"a@b-c.d1"] {
            assert_eq!(Content::Name.check(data), Ok(()));
        }
    }

    /// A write past the end of `out` is refused, not a panic.
    #[test]
    fn put_past_the_end_is_refused() {
        assert_eq!(put(&mut [0; 2], 3, &[]), Err(Error::Room));
        assert_eq!(put(&mut [0; 2], 2, &[1]), Err(Error::Room));
        assert_eq!(put(&mut [0; 2], 2, &[]), Ok(2));
    }

    /// RFC 4251 section 5: "applications MUST NOT store values other than 0
    /// and 1"; every nonzero byte reads as true and is written as 1.
    #[test]
    fn booleans_are_written_as_zero_or_one() {
        for (value, wire) in [(0, 0), (1, 1), (2, 1), (0xff, 1)] {
            let mut out = [7u8; 1];
            assert_eq!(Boolean { value }.write(&mut out, 0), Ok(1));
            assert_eq!(out, [wire]);
        }
    }

    /// RFC 4253 section 11.1: a sender uses a reason code of the table or
    /// one for private use; the codes between are for IETF assignment.
    #[test]
    fn disconnect_writes_only_sendable_reasons() {
        for (code, sendable) in [
            (0, false),
            (1, true),
            (4, true),
            (15, true),
            (16, false),
            (0xfdff_ffff, false),
            (0xfe00_0000, true),
            (u32::MAX, true),
        ] {
            let message = Message::Disconnect(Disconnect {
                reason: DisconnectReason::of(code),
                description: Span::EMPTY,
                language: Span::EMPTY,
            });
            let written = message.write(&[], &mut [0; 16], 0);
            assert_eq!(written.is_ok(), sendable, "{code}");
            if !sendable {
                assert_eq!(written, Err(Error::Reserved));
            }
        }
    }

    #[test]
    fn language_tags_follow_the_referenced_language_tag_grammar() {
        for data in [
            &b"en,fr"[..],
            b"1a",
            b"en_Us",
            b"-en",
            b"en-",
            b"en--US",
            b"abcdefghi",
            b"en-123456789",
        ] {
            invalid_field(Content::Language, data, Error::Name);
        }
        for data in [&b",en"[..], b"en,", b"en,,fr", b"en,1"] {
            invalid_field(Content::Languages, data, Error::Name);
        }
        for data in [
            &b""[..],
            b"en",
            b"en-US",
            b"x-private",
            b"zh-Hant",
            b"i-1a2b3c4d",
        ] {
            assert_eq!(Content::Language.check(data), Ok(()));
        }
    }

    #[test]
    fn utf8_refuses_overlong_surrogate_out_of_range_and_incomplete_sequences() {
        for data in [
            &b"\xc0\x80"[..],
            b"\x80",
            b"\xed\xa0\x80",
            b"\xf4\x90\x80\x80",
            b"\xf5\x80\x80\x80",
            b"\xe2\x82",
            b"\xe0\x80\x80",
            b"text\x80",
            b"\xc3",
        ] {
            invalid_field(Content::Utf8, data, Error::Utf8);
        }
    }

    #[test]
    fn utf8_agrees_with_the_standard_library() {
        let mut data = [0u8; 4];
        for a in 0..=255u8 {
            for b in [0, 0x7f, 0x80, 0x8f, 0x90, 0x9f, 0xa0, 0xbf, 0xc0, 0xff] {
                for c in [0x80, 0xbf, 0x41] {
                    data[0] = a;
                    data[1] = b;
                    data[2] = c;
                    for len in 1..=3 {
                        let slice = &data[..len];
                        assert_eq!(
                            check_utf8(slice).is_ok(),
                            core::str::from_utf8(slice).is_ok(),
                            "{slice:x?}"
                        );
                    }
                    for d in [0x80, 0xbf, 0x41] {
                        data[3] = d;
                        assert_eq!(
                            check_utf8(&data).is_ok(),
                            core::str::from_utf8(&data).is_ok(),
                            "{data:x?}"
                        );
                    }
                }
            }
        }
    }

    #[test]
    fn utf8_runs_of_ascii_agree_with_the_standard_library() {
        let text = "ascii run of eight or more, caf\u{e9} \u{2603} \u{1f600} then ascii again";
        for start in 0..text.len() {
            for end in start..=text.len() {
                let slice = &text.as_bytes()[start..end];
                assert_eq!(
                    check_utf8(slice).is_ok(),
                    core::str::from_utf8(slice).is_ok(),
                    "{slice:x?}"
                );
            }
        }
        for bad in 0..24 {
            for byte in [0x80, 0xc3, 0xff] {
                let mut data = [b'a'; 24];
                data[bad] = byte;
                assert_eq!(
                    check_utf8(&data).is_ok(),
                    core::str::from_utf8(&data).is_ok(),
                    "{data:x?}"
                );
            }
        }
    }

    #[test]
    fn mpints_are_minimal_twos_complement_and_zero_has_no_content() {
        for data in [&b"\0"[..], b"\0\x7f", b"\xff\x80", b"\0\0", b"\xff\xff"] {
            invalid_field(Content::Mpint, data, Error::Mpint);
        }
        for data in [
            &b""[..],
            b"\x01",
            b"\x7f",
            b"\0\x80",
            b"\xff",
            b"\xff\x7f",
            b"\x80",
        ] {
            assert_eq!(Content::Mpint.check(data), Ok(()));
        }
    }

    #[test]
    fn a_string_length_past_its_limit_is_refused_before_the_content() {
        let mut wire = (u32::try_from(MAX_NAME + 1).expect("fits"))
            .to_be_bytes()
            .to_vec();
        wire.push(b'a');
        assert_eq!(super::field(&wire, 0, Content::Name), Err(Error::Length));
        assert_eq!(
            super::field(&wire[..3], 0, Content::Name),
            Err(Error::Shape(Flaw::Cut))
        );
        assert_eq!(
            super::string(&u32::MAX.to_be_bytes(), 0, MAX_PAYLOAD),
            Err(Error::Length)
        );
    }

    #[test]
    fn key_exchange_requires_algorithms_and_sends_a_zero_reserved_word() {
        for (message, source) in messages() {
            let Message::KexInit(mut value) = message else {
                continue;
            };
            let mut wire = written(|out, at| message.write(&source, out, at));
            if let Some(last) = wire.last_mut() {
                *last = 1;
            }
            assert!(matches!(
                Message::parse(&wire),
                Ok((Message::KexInit(KexInit { reserved: 1, .. }), _))
            ));
            value.reserved = 1;
            assert_eq!(
                value.write(&source, &mut [0; 1024], 0),
                Err(Error::Reserved)
            );
            value.reserved = 0;
            for list in [
                &mut value.kex_algorithms,
                &mut value.server_host_key_algorithms,
                &mut value.encryption_client_to_server,
                &mut value.encryption_server_to_client,
                &mut value.mac_client_to_server,
                &mut value.mac_server_to_client,
                &mut value.compression_client_to_server,
                &mut value.compression_server_to_client,
            ] {
                *list = Span::EMPTY;
            }
            assert_eq!(value.write(&source, &mut [0; 1024], 0), Err(Error::Name));
            let mut empty = vec![msg::KEXINIT];
            empty.extend_from_slice(&value.cookie);
            empty.extend_from_slice(&0u32.to_be_bytes());
            assert_eq!(Message::parse(&empty), Err(Error::Name));
        }
    }

    #[test]
    fn debug_payload_limit_counts_both_strings() {
        let source = vec![b'a'; MAX_TEXT];
        for extra in [0, 1] {
            let value = Message::Debug(Debug {
                always_display: Boolean { value: 0 },
                message: Span {
                    start: 0,
                    end: source.len(),
                },
                language: Span {
                    start: 0,
                    end: extra,
                },
            });
            let fits = value.write(&source, &mut vec![0; 2 * MAX_PAYLOAD], 0);
            assert_eq!(fits.is_ok(), extra == 0);
            let mut wire = vec![msg::DEBUG, 0];
            wire.extend_from_slice(&string(&source));
            wire.extend_from_slice(&string(&source[..extra]));
            assert_eq!(Message::parse(&wire).is_ok(), extra == 0);
        }
    }

    #[test]
    fn lines_preserve_positions_without_retaining_text() -> Result<(), Error> {
        for wire in [
            &b"SSH-2.0-example comment\r\n"[..],
            b"SSH-1.99-example\n",
            b"SSH-2.0-example \n",
            b"welcome\r\n",
            b"\n",
            b"SSH\n",
        ] {
            let whole = drive::same_however_cut(Lines::new, wire)?;
            let value = (*whole.first().ok_or(Flaw::Cut)?).found();
            let emitted = drive::emit_in(Lines::emitter(&value, wire)?, 1);
            let round = read(Lines::new(), &emitted)?;
            match (value, round) {
                (Line::Banner(a), Line::Banner(b)) => assert_eq!(a.of(wire), b.of(&emitted)),
                (Line::Version(a), Line::Version(b)) => {
                    assert_eq!(a.protocol.of(wire), b.protocol.of(&emitted));
                    assert_eq!(a.software.of(wire), b.software.of(&emitted));
                    assert_eq!(
                        a.comments.and_then(|span| span.of(wire)),
                        b.comments.and_then(|span| span.of(&emitted))
                    );
                }
                _ => panic!("emission preserves the line kind"),
            }
            for cut in 0..wire.len() {
                let (first, second) = wire.split_at(cut);
                let mut parser = Lines::new();
                parser.step(Time(0), &mut Piece::new(first));
                parser.step(Time(0), &mut Piece::new(second));
                let found = parser.next().ok_or(Flaw::Cut)??.found();
                let mut tree = Tree::default();
                parser.show(
                    &found,
                    Place {
                        input: wire,
                        fed: 0,
                        at: Span {
                            start: 0,
                            end: wire.len(),
                        },
                    },
                    &mut tree,
                );
                tree.closed();
                assert!(
                    tree.leaves
                        .iter()
                        .all(|leaf| !matches!(leaf.value, Kept::Missing))
                );
            }
        }
        Ok(())
    }

    #[test]
    fn line_grammar_limits_and_incomplete_input_are_checked() {
        for wire in [
            &b"SSH-2.0-\r\n"[..],
            b"SSH-3.0-example\r\n",
            b"SSH-2.0-soft-ware\r\n",
            b"SSH-2.0-\xff\r\n",
            b"SSH-2.0-a\0b\r\n",
            b"SSH-2.0-a\rb\n",
            b"SSH-2.0-a\r",
            b"banner\0\n",
            b"banner\rb\n",
        ] {
            assert!(read(Lines::new(), wire).is_err());
        }
        for limit in [MAX_VERSION_LINE, MAX_BANNER_LINE] {
            for extra in [0usize, 1] {
                let mut wire = if limit == MAX_VERSION_LINE {
                    b"SSH-2.0-".to_vec()
                } else {
                    b"banner".to_vec()
                };
                wire.resize(limit.saturating_sub(2).saturating_add(extra), b'a');
                wire.extend_from_slice(b"\r\n");
                assert_eq!(read(Lines::new(), &wire).is_ok(), extra == 0);
            }
        }
    }
}
