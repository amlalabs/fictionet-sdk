//! application/x-www-form-urlencoded: reading and writing the name and
//! value pairs of HTML form bodies and URL query strings, with no I/O.
//!
//! When a browser submits a form with the POST method, the body is a list
//! of pairs such as `user=alice&note=hi+there%21`. The query string of a
//! URL, the part after `?`, uses the same format. Pairs are split by `&`,
//! each name is split from its value by the first `=`, a `+` stands for a
//! space, and `%` with two hex digits stands for any byte. This module
//! follows the urlencoded section of the WHATWG URL Standard, which is
//! what browsers do, byte for byte:
//!
//! - [`Form::parse`] reads a whole form that fits the canonical output cap.
//! - [`Stream<Fields>`](fictionet::stdlib::codec::Stream) reads a body that arrives in
//!   pieces, and hands out each field as soon as its `&` arrives.
//! - [`Form`] writes complete forms through [`Wire::write`].
//! - [`PercentEncoded`] and [`percent_decode`] encode and decode one
//!   string with any of the percent-encode sets the standard defines
//!   ([`EncodeSet`]), for building URLs as well as forms.
//!
//! Nothing here reads a socket. A world that plays a web server takes the
//! body of a request, or its query with [`query_of`], and reads the pairs
//! with [`Form::parse`]. What the pairs mean is up to world code.
//!
//! The parser accepts any bytes, as browsers do: a stray `%` stays as it
//! is, and bytes that are not UTF-8 become U+FFFD. The only errors are
//! the size limits [`MAX_INPUT`] and [`MAX_PAIRS`]. [`Form::parse`] also
//! refuses input whose canonical encoding exceeds [`MAX_INPUT`].
//! [`Fields`] accepts expanding forms within the input and pair limits.
//!
//! ```
//! use fictionet::stdlib::codec::Wire;
//! use fictionet::stdlib::protocols::urlencoded_form::{Form, PercentEncoded, EncodeSet};
//!
//! let pairs = Form::parse(b"user=alice&note=hi+there%21&&flag").unwrap().pairs;
//! assert_eq!(
//!     pairs,
//!     vec![
//!         ("user".to_string(), "alice".to_string()),
//!         ("note".to_string(), "hi there!".to_string()),
//!         ("flag".to_string(), String::new()),
//!     ]
//! );
//! // Writing them back gives the form a browser would send.
//! assert_eq!(Form::from_pairs(&pairs).unwrap().to_bytes().unwrap(), b"user=alice&note=hi+there%21&flag=");
//! // One path segment for a URL.
//! assert_eq!(PercentEncoded::new(b"a b/c", EncodeSet::Path, false).unwrap().to_bytes().unwrap(), b"a%20b/c");
//! ```

extern crate alloc;

use alloc::{string::String, vec::Vec};
use fictionet::stdlib::codec::ascii::{self, hex_upper};
use fictionet::stdlib::codec::{Decode, Step, Wire};

/// The most bytes [`Form::parse`] and [`Fields`] read, and the most
/// [`Form`] writes. The same cap applies to the input and output of
/// [`PercentEncoded`] and the input of [`percent_decode`] and
/// [`decode_component`].
pub const MAX_INPUT: usize = 1 << 20;
/// The most pairs one form may hold. Empty pieces between two `&` are not
/// pairs and do not count.
pub const MAX_PAIRS: usize = 10_000;

/// Why a form, a field or a percent-encoded component was not read or
/// written.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Error {
    /// The input, or the output being written, is longer than
    /// [`MAX_INPUT`] bytes.
    TooLong,
    /// The form holds more than [`MAX_PAIRS`] pairs.
    TooManyPairs,
    /// An encoded component contains bytes outside ASCII.
    NonAscii,
    /// The value cannot be written without changing it.
    Unwritable,
    /// An exact field parse found no field.
    Empty,
    /// An exact field parse contained a separator.
    Trailing,
}

fictionet::error_display!(Error, f, {
    Error::TooLong => write!(f, "form is longer than {MAX_INPUT} bytes"),
    Error::Unwritable => f.write_str("value cannot be written without changing it"),
    Error::TooManyPairs => write!(f, "form has more than {MAX_PAIRS} pairs"),
    Error::NonAscii => f.write_str("encoded component contains non-ASCII bytes"),
    Error::Empty => f.write_str("no form field"),
    Error::Trailing => f.write_str("separator in an exact form field"),
});

fn parse(input: &[u8]) -> Result<Vec<(String, String)>, Error> {
    if input.len() > MAX_INPUT {
        return Err(Error::TooLong);
    }
    let mut out = Vec::new();
    for piece in input.split(|&b| b == b'&') {
        if piece.is_empty() {
            continue;
        }
        if out.len() >= MAX_PAIRS {
            return Err(Error::TooManyPairs);
        }
        out.push(split_pair(piece));
    }
    Ok(out)
}

/// The name and value of one non-empty piece between `&`, decoded.
fn split_pair(piece: &[u8]) -> (String, String) {
    match piece.iter().position(|&b| b == b'=') {
        Some(i) => (decode_text(&piece[..i]), decode_text(&piece[i + 1..])),
        None => (decode_text(piece), String::new()),
    }
}

/// Decodes one name or value of a form: each `+` becomes a space, then
/// each `%` and two hex digits becomes that byte, then the bytes are read
/// as UTF-8, with U+FFFD for any that are not. A byte order mark is kept.
///
/// It fails when `bytes` is longer than [`MAX_INPUT`]. The output can be
/// up to three times as long as the input, since each byte that is not
/// UTF-8 becomes U+FFFD, three bytes long.
pub fn decode_component(bytes: &[u8]) -> Result<String, Error> {
    if bytes.len() > MAX_INPUT {
        return Err(Error::TooLong);
    }
    Ok(decode_text(bytes))
}

/// [`decode_component`] for input already within [`MAX_INPUT`].
fn decode_text(bytes: &[u8]) -> String {
    let mut out = Vec::with_capacity(bytes.len());
    ascii::percent_decode_into(bytes, true, &mut out, usize::MAX);
    match String::from_utf8(out) {
        Ok(s) => s,
        Err(e) => String::from_utf8_lossy(e.as_bytes()).into_owned(),
    }
}

/// Decodes `%` and two hex digits into that byte, as the WHATWG percent
/// decoder does. A `%` that is not followed by two hex digits stays as it
/// is. A `+` stays a `+`; use [`decode_component`] for form names and
/// values.
pub fn percent_decode(bytes: &[u8]) -> Result<Vec<u8>, Error> {
    if bytes.len() > MAX_INPUT {
        return Err(Error::TooLong);
    }
    let mut out = Vec::with_capacity(bytes.len());
    ascii::percent_decode_into(bytes, false, &mut out, usize::MAX);
    Ok(out)
}

/// The percent-encode sets of the WHATWG URL Standard. Each names the
/// bytes that must be written as `%` and two hex digits in one part of a
/// URL. Every set holds the C0 controls (0x00 to 0x1F) and every byte
/// above 0x7E, so UTF-8 text outside ASCII is always encoded. The path
/// set holds the query set but not the special-query set. From
/// [`EncodeSet::Userinfo`] on, each set holds the one before it.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum EncodeSet {
    /// The C0 controls and bytes above 0x7E, and nothing else. Used for
    /// the host and path of URLs that are not special, such as `data:`.
    C0Control,
    /// The C0 control set and space, `"`, `<`, `>` and `` ` ``. Used for
    /// the fragment, after `#`.
    Fragment,
    /// The C0 control set and space, `"`, `#`, `<` and `>`. Used for the
    /// query of URLs that are not special. It does not hold `` ` ``.
    Query,
    /// The query set and `'`. Used for the query of special URLs, such as
    /// `http:` and `https:`.
    SpecialQuery,
    /// The query set and `?`, `^`, `` ` ``, `{` and `}`. Used for path
    /// segments. It does not hold `'`.
    Path,
    /// The path set and `/`, `:`, `;`, `=`, `@`, `[`, `\`, `]` and `|`.
    /// Used for the username and password.
    Userinfo,
    /// The userinfo set and `$`, `%`, `&`, `+` and `,`. On UTF-8 text it
    /// gives the same output as JavaScript's `encodeURIComponent`.
    Component,
    /// The component set and `!`, `'`, `(`, `)` and `~`. Used by the
    /// urlencoded serializer: only ASCII letters, digits, `*`, `-`, `.`
    /// and `_` are left as they are.
    Form,
}

impl EncodeSet {
    /// Every set, smallest first.
    pub const ALL: [EncodeSet; 8] = [
        EncodeSet::C0Control,
        EncodeSet::Fragment,
        EncodeSet::Query,
        EncodeSet::SpecialQuery,
        EncodeSet::Path,
        EncodeSet::Userinfo,
        EncodeSet::Component,
        EncodeSet::Form,
    ];

    /// Whether this set holds `b`, so that `b` is written as `%` and two
    /// hex digits.
    pub fn contains(self, b: u8) -> bool {
        if !(0x20..=0x7e).contains(&b) {
            return true;
        }
        match self {
            EncodeSet::C0Control => false,
            EncodeSet::Fragment => matches!(b, b' ' | b'"' | b'<' | b'>' | b'`'),
            EncodeSet::Query => matches!(b, b' ' | b'"' | b'#' | b'<' | b'>'),
            EncodeSet::SpecialQuery => b == b'\'' || EncodeSet::Query.contains(b),
            EncodeSet::Path => {
                matches!(b, b'?' | b'^' | b'`' | b'{' | b'}') || EncodeSet::Query.contains(b)
            }
            EncodeSet::Userinfo => {
                matches!(
                    b,
                    b'/' | b':' | b';' | b'=' | b'@' | b'[' | b'\\' | b']' | b'|'
                ) || EncodeSet::Path.contains(b)
            }
            EncodeSet::Component => {
                matches!(b, b'$' | b'%' | b'&' | b'+' | b',') || EncodeSet::Userinfo.contains(b)
            }
            EncodeSet::Form => {
                matches!(b, b'!' | b'\'' | b'(' | b')' | b'~') || EncodeSet::Component.contains(b)
            }
        }
    }
}

fn percent_encode(bytes: &[u8], set: EncodeSet, space_as_plus: bool) -> Result<String, Error> {
    if bytes.len() > MAX_INPUT {
        return Err(Error::TooLong);
    }
    let len = encoded_len(bytes, set, space_as_plus);
    if len > MAX_INPUT {
        return Err(Error::TooLong);
    }
    let mut out = String::with_capacity(len);
    encode_into(bytes, set, space_as_plus, &mut out);
    Ok(out)
}

/// How long [`encode_into`] makes `bytes`. It never overflows, since each
/// byte adds at most 3 and slices are far shorter than `usize::MAX / 3`.
fn encoded_len(bytes: &[u8], set: EncodeSet, space_as_plus: bool) -> usize {
    bytes.iter().fold(0usize, |n, &b| {
        n.saturating_add(if (space_as_plus && b == b' ') || !set.contains(b) {
            1
        } else {
            3
        })
    })
}

/// Appends `bytes` to `out`, percent-encoded with `set`.
fn encode_into(bytes: &[u8], set: EncodeSet, space_as_plus: bool, out: &mut String) {
    for &b in bytes {
        if space_as_plus && b == b' ' {
            out.push('+');
        } else if set.contains(b) {
            out.push('%');
            out.push(char::from(hex_upper(b >> 4)));
            out.push(char::from(hex_upper(b)));
        } else {
            // Not in any set, so ASCII.
            out.push(char::from(b));
        }
    }
}

fn canonical_len<N: AsRef<str>, V: AsRef<str>>(pairs: &[(N, V)]) -> Result<usize, Error> {
    if pairs.len() > MAX_PAIRS {
        return Err(Error::TooManyPairs);
    }
    let mut len = 0usize;
    for (i, (n, v)) in pairs.iter().enumerate() {
        let (n, v) = (n.as_ref().as_bytes(), v.as_ref().as_bytes());
        let piece = encoded_len(n, EncodeSet::Form, true)
            .saturating_add(encoded_len(v, EncodeSet::Form, true))
            .saturating_add(1);
        len = len.saturating_add(piece).saturating_add(usize::from(i > 0));
        if len > MAX_INPUT {
            return Err(Error::TooLong);
        }
    }
    Ok(len)
}

fn serialize(pairs: &[(String, String)]) -> Result<String, Error> {
    let len = canonical_len(pairs)?;
    let mut out = String::with_capacity(len);
    for (i, (n, v)) in pairs.iter().enumerate() {
        if i > 0 {
            out.push('&');
        }
        encode_into(n.as_bytes(), EncodeSet::Form, true, &mut out);
        out.push('=');
        encode_into(v.as_bytes(), EncodeSet::Form, true, &mut out);
    }
    Ok(out)
}

/// A complete form with decoded pairs in their original order.
/// Duplicate names and empty names or values are kept.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Form {
    /// The decoded name and value pairs.
    pub pairs: Vec<(String, String)>,
}

impl Form {
    /// Copies pairs into a form. Refuses more than [`MAX_PAIRS`] pairs or
    /// text whose canonical form exceeds [`MAX_INPUT`]. Each string is read once.
    pub fn from_pairs<N: AsRef<str>, V: AsRef<str>>(pairs: &[(N, V)]) -> Result<Self, Error> {
        if pairs.len() > MAX_PAIRS {
            return Err(Error::TooManyPairs);
        }
        // Borrow each string once so a changing AsRef cannot bypass the cap.
        let pairs: Vec<(&str, &str)> = pairs
            .iter()
            .map(|(n, v)| (n.as_ref(), v.as_ref()))
            .collect();
        canonical_len(&pairs)?;
        Ok(Self {
            pairs: pairs
                .into_iter()
                .map(|(n, v)| (n.into(), v.into()))
                .collect(),
        })
    }
}

impl Wire for Form {
    type ParseError = Error;
    type WriteError = Error;

    /// Reads one whole form. Stray percent signs are literal and invalid
    /// UTF-8 becomes U+FFFD. Refuses size or pair count excess, including
    /// forms whose canonical encoding would exceed [`MAX_INPUT`].
    /// Empty `&` pieces are skipped. A piece without `=` has an empty
    /// value. Duplicate names retain their order. Pass query bytes without
    /// the leading `?`; [`query_of`] extracts them from a request target.
    /// Use [`Fields`] to accept expanding input within its input cap.
    fn parse(input: &[u8]) -> Result<Self, Error> {
        let pairs = parse(input)?;
        canonical_len(&pairs)?;
        Ok(Self { pairs })
    }

    /// Appends canonical form bytes with `=` for every pair and `&` between
    /// pairs. Uses [`EncodeSet::Form`], uppercase hex escapes, and `+` for
    /// spaces. Refuses excessive size or pair count before changing `out`.
    fn write(&self, out: &mut Vec<u8>) -> Result<(), Error> {
        out.extend_from_slice(serialize(&self.pairs)?.as_bytes());
        Ok(())
    }
}

/// One percent-encoded URL component in its encoded form.
/// The chosen encode set is applied during construction. Parsing preserves
/// the encoded text, including literal percent signs and plus signs.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PercentEncoded {
    /// Encoded ASCII text, bounded by [`MAX_INPUT`] on read and write.
    pub text: String,
}

impl PercentEncoded {
    /// Builds a component with each byte in `set` encoded as `%` and two
    /// uppercase hex digits. A space becomes `+` when `space_as_plus` is
    /// set. Pass text as UTF-8 bytes. The result is ASCII. Refuses input or
    /// encoded output beyond [`MAX_INPUT`].
    pub fn new(bytes: &[u8], set: EncodeSet, space_as_plus: bool) -> Result<Self, Error> {
        Ok(Self {
            text: percent_encode(bytes, set, space_as_plus)?,
        })
    }
}

impl Wire for PercentEncoded {
    type ParseError = Error;
    type WriteError = Error;

    /// Keeps one encoded component. Refuses non-ASCII bytes and input over
    /// [`MAX_INPUT`]. Percent sequences are not decoded or normalized.
    fn parse(input: &[u8]) -> Result<Self, Error> {
        if input.len() > MAX_INPUT {
            return Err(Error::TooLong);
        }
        if !input.is_ascii() {
            return Err(Error::NonAscii);
        }
        Ok(Self {
            text: input.iter().copied().map(char::from).collect(),
        })
    }

    /// Appends encoded text unchanged. Refuses non-ASCII text and values
    /// beyond [`MAX_INPUT`] before changing `out`.
    fn write(&self, out: &mut Vec<u8>) -> Result<(), Error> {
        if self.text.len() > MAX_INPUT {
            return Err(Error::TooLong);
        }
        if !self.text.is_ascii() {
            return Err(Error::Unwritable);
        }
        out.extend_from_slice(self.text.as_bytes());
        Ok(())
    }
}

/// The value of the first pair named `name`, if there is one.
pub fn first<'a>(pairs: &'a [(String, String)], name: &str) -> Option<&'a str> {
    pairs
        .iter()
        .find(|(n, _)| n == name)
        .map(|(_, v)| v.as_str())
}

/// The values of every pair named `name`, in order. Forms repeat a name
/// for checkboxes and multiple selects.
pub fn values<'a>(
    pairs: &'a [(String, String)],
    name: &'a str,
) -> impl Iterator<Item = &'a str> + 'a {
    pairs
        .iter()
        .filter(move |(n, _)| n == name)
        .map(|(_, v)| v.as_str())
}

/// The query of a request target or URL: the bytes after the first `?`,
/// up to any `#`. It is empty when there is no `?`.
pub fn query_of(target: &[u8]) -> &[u8] {
    let target = match target.iter().position(|&b| b == b'#') {
        Some(i) => &target[..i],
        None => target,
    };
    match target.iter().position(|&b| b == b'?') {
        Some(i) => &target[i + 1..],
        None => &[],
    }
}

/// One form field, with its decoded name and value.
///
/// The wire form contains exactly one nonempty field, without `&`.
/// Parsing also checks that its canonical encoding fits [`MAX_INPUT`].
/// [`Fields`] accepts fields whose canonical encoding is larger.
/// [`Form::parse`] refuses them.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Field(
    /// The decoded name and value.
    pub (String, String),
);

impl Wire for Field {
    type ParseError = Error;
    type WriteError = Error;

    /// Reads exactly one nonempty field. Refuses `&`, empty input, or
    /// input whose raw or canonical size exceeds [`MAX_INPUT`].
    fn parse(input: &[u8]) -> Result<Self, Error> {
        if input.len() > MAX_INPUT {
            return Err(Error::TooLong);
        }
        if input.is_empty() {
            return Err(Error::Empty);
        }
        if input.contains(&b'&') {
            return Err(Error::Trailing);
        }
        let pair = split_pair(input);
        canonical_len(core::slice::from_ref(&pair))?;
        Ok(Self(pair))
    }

    /// Appends one canonical field. Refuses encoded output beyond
    /// [`MAX_INPUT`] and leaves `out` unchanged on error.
    fn write(&self, out: &mut Vec<u8>) -> Result<(), Error> {
        out.extend_from_slice(serialize(core::slice::from_ref(&self.0))?.as_bytes());
        Ok(())
    }
}

/// Reads fields separated by `&` without holding input bytes.
///
/// Empty pieces are skipped. EOF completes the last nonempty field.
/// Stray percent signs stay literal. Invalid UTF-8 becomes U+FFFD.
/// Limits apply to the entire input form, as in [`Form::parse`]. Writing a field
/// also checks that its canonical encoding fits [`MAX_INPUT`].
/// Capacity is [`MAX_INPUT`] plus one byte to detect overflow.
/// Only [`Error::TooLong`] and [`Error::TooManyPairs`] occur from the
/// stream, and end it.
/// Drive it with [`Stream<Fields>`](fictionet::stdlib::codec::Stream).
///
/// ```
/// use fictionet::stdlib::{codec::{Stream, finish, pump}, protocols::urlencoded_form::{Field, Fields}};
///
/// let mut stream = Stream::new(Fields::new());
/// let mut fields = Vec::new();
/// pump(&mut stream, b"name=Alice+", |field| fields.push(field))?;
/// pump(&mut stream, b"Smith&flag", |field| fields.push(field))?;
/// finish(&mut stream, |field| fields.push(field))?;
/// assert_eq!(fields, vec![
///     Field(("name".into(), "Alice Smith".into())),
///     Field(("flag".into(), String::new())),
/// ]);
/// # Ok::<(), fictionet::stdlib::codec::Fail<fictionet::stdlib::protocols::urlencoded_form::Error>>(())
/// ```
#[derive(Clone, Debug, Default)]
pub struct Fields {
    scan: usize,
    consumed: usize,
    pairs: usize,
}

impl Fields {
    /// Starts a form bounded by [`MAX_INPUT`] and [`MAX_PAIRS`].
    pub fn new() -> Self {
        Self::default()
    }
}

impl Decode for Fields {
    type Item = Field;
    type Error = Error;
    const NAME: &'static str = "URL-encoded form";

    fn capacity(&self) -> usize {
        MAX_INPUT.saturating_add(1)
    }

    fn decode(&mut self, input: &[u8], eof: bool) -> Result<Step<Field>, Error> {
        let room = MAX_INPUT.saturating_sub(self.consumed);
        let visible = input
            .get(..input.len().min(room.saturating_add(1)))
            .unwrap_or_default();
        let end = visible
            .get(self.scan..)
            .and_then(|r| r.iter().position(|b| *b == b'&'))
            .map(|n| self.scan.saturating_add(n));
        let (end, used) = match end {
            Some(end) if end < room => (end, end.saturating_add(1)),
            _ if visible.len() > room => return Err(Error::TooLong),
            None if eof && !visible.is_empty() => (visible.len(), visible.len()),
            _ => {
                self.scan = visible.len();
                return Ok(Step::Need);
            }
        };
        if end > 0 && self.pairs >= MAX_PAIRS {
            return Err(Error::TooManyPairs);
        }
        let field = if end == 0 {
            None
        } else {
            Some(Field(split_pair(visible.get(..end).unwrap_or_default())))
        };
        self.scan = 0;
        self.consumed = self.consumed.saturating_add(used);
        Ok(match field {
            Some(field) => {
                self.pairs = self.pairs.saturating_add(1);
                Step::Item(field, used)
            }
            None => Step::Skip(used),
        })
    }
}

