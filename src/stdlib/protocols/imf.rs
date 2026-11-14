//! Internet Message Format headers: fields, addresses, dates, message IDs
//! and encoded words, with no I/O.
//!
//! `Header` reads and writes complete header sections through `Wire`, and
//! `Head` decodes a header from a stream. This module does not decode mail
//! bodies or provide an SMTP session, mail server layer, or live transport.
//!
//! Mail messages start with a header: lines of `Name: value`, then a blank
//! line, then the body. HTTP borrows the same layout for its own headers.
//! This module reads and writes that header. It follows RFC 5322 (the
//! message format), RFC 2047 (encoded words, such as
//! `=?utf-8?q?Caf=C3=A9?=`, which carry non-ASCII text in old mail) and
//! RFC 6532 (UTF-8 written directly in header fields).
//!
//! Nothing here reads a socket. A world that plays a mail server takes the
//! bytes of a message from its SMTP session and hands them to
//! [`split_message`], or uses [`Stream<Head>`](fictionet::stdlib::codec::Stream). It gets back a
//! [`Header`] of [`Field`]s and the body bytes. The structured fields are
//! read on demand: [`parse_address_list`] for `From`, `To` and `Cc`,
//! [`DateTime::parse`] for `Date`, [`MessageId::parse`] and
//! [`parse_message_ids`] for `Message-ID`, `In-Reply-To` and `References`,
//! and [`decode_text`] for `Subject`. What the server does with the
//! message is up to world code. After the header item, the body stays
//! unread for `Stream::swap` into a bounded collector or multipart decoder.
//!
//! A header section is at most [`MAX_HEADER_BYTES`] long and holds
//! at most [`MAX_FIELDS`] fields. Comments nest at most
//! [`MAX_COMMENT_DEPTH`] deep. Every writer checks what it is given and
//! returns an [`Error`] rather than write something the readers here would
//! refuse.
//!
//! ```
//! use fictionet::stdlib::protocols::imf::{
//!     decode_text, parse_address_list, AddressList, Address, DateTime, Head, Header,
//! };
//! use fictionet::stdlib::codec::{Stream, Wire};
//!
//! let message = "From: John Doe <jdoe@machine.example>\r\n\
//!                Subject: =?utf-8?q?Caf=C3=A9?= hours\r\n\
//!                Date: Fri, 21 Nov 1997 09:55:06 -0600\r\n\
//!                \r\n\
//!                Is it open?\r\n";
//! let mut stream = Stream::new(Head::new());
//! assert_eq!(stream.push(message.as_bytes()), message.len());
//! let header = stream.next().unwrap().unwrap().unwrap();
//! assert_eq!(stream.next(), None);
//! assert_eq!(stream.unread(), b"Is it open?\r\n");
//!
//! let from = parse_address_list(header.get("from").unwrap()).unwrap();
//! let Address::Mailbox(sender) = &from[0] else { panic!("not a mailbox") };
//! assert_eq!(sender.name.as_deref(), Some("John Doe"));
//! assert_eq!(sender.local, "jdoe");
//! assert_eq!(sender.domain, "machine.example");
//!
//! assert_eq!(decode_text(header.get("Subject").unwrap()), "Café hours");
//! let date = DateTime::parse(header.get("Date").unwrap().as_bytes()).unwrap();
//! assert_eq!((date.year, date.month, date.day, date.zone), (1997, 11, 21, Some(-360)));
//!
//! // The reply's header.
//! let mut reply = Header::default();
//! reply.push("To", &String::from_utf8(AddressList(from).to_bytes().unwrap()).unwrap());
//! reply.push("Subject", "Re: Café hours");
//! let bytes = Wire::to_bytes(&reply).unwrap();
//! assert_eq!(bytes, "To: John Doe <jdoe@machine.example>\r\nSubject: Re: Café hours\r\n\r\n".as_bytes());
//! ```

use fictionet::stdlib::codec::base64::{self, Padding, encode as base64_encode};
use fictionet::stdlib::codec::civil::days_in_month;
use fictionet::stdlib::codec::{Decode, Step, Wire};

/// The longest header section, counting the blank line that ends it.
pub const MAX_HEADER_BYTES: usize = 64 * 1024;
/// The most fields one header section may hold.
pub const MAX_FIELDS: usize = 256;
/// The longest structured value the parsers here read: an address list,
/// a date or a list of message IDs.
pub const MAX_VALUE_BYTES: usize = MAX_HEADER_BYTES;
/// The most addresses one address list may hold. A group counts as one,
/// and so does each of its members.
pub const MAX_ADDRESSES: usize = 1024;
/// The most message IDs one list may hold.
pub const MAX_MESSAGE_IDS: usize = 1024;
/// How deep comments, such as `(a (b) c)`, may nest.
pub const MAX_COMMENT_DEPTH: usize = 32;
/// The line length the writer folds to when a field has room to fold.
/// RFC 5322 asks for lines of at most 78 characters.
pub const FOLD_AT: usize = 78;
/// The longest line the writer writes, not counting its CRLF. RFC 5322
/// allows no longer line. Readers also accept longer lines within the header limit.
pub const MAX_LINE_BYTES: usize = 998;
/// The longest encoded word [`EncodedText`] writes and [`decode_word`]
/// reads, as RFC 2047 requires.
pub const ENCODED_WORD_LEN: usize = 75;
/// The line length the writer folds to when a field holds an encoded word.
/// RFC 2047 asks for lines of at most 76 characters there.
pub const ENCODED_LINE_LEN: usize = 76;

/// Why bytes or text are not what a reader expected, or why a writer
/// cannot write what it was given.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Error {
    /// The value cannot be written without changing it.
    Unwritable,
    /// The header section, or a value, is longer than this module reads:
    /// [`MAX_HEADER_BYTES`] or [`MAX_VALUE_BYTES`].
    TooLarge,
    /// The header section holds more than [`MAX_FIELDS`] fields.
    TooManyFields,
    /// A line has no colon, a field name is empty or holds a character
    /// names may not hold, or the header starts with a folded line.
    FieldName,
    /// A field value holds a NUL, or a carriage return that does not end
    /// a line.
    FieldValue,
    /// A field value is not UTF-8.
    Utf8,
    /// Text is not an address list.
    Address,
    /// A list holds more than [`MAX_ADDRESSES`] addresses or
    /// [`MAX_MESSAGE_IDS`] message IDs.
    TooManyItems,
    /// Text is not a date and time.
    Date,
    /// Text is not a message ID.
    MessageId,
    /// The header's terminating blank line has not arrived.
    Truncated,
    /// Bytes follow the header's terminating blank line.
    Trailing,
}

impl std::fmt::Display for Error {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(match self {
            Error::Unwritable => "value cannot be written without changing it",
            Error::TooLarge => "header or value too large",
            Error::TooManyFields => "too many header fields",
            Error::FieldName => "bad or missing field name",
            Error::FieldValue => "bad character in a field value",
            Error::Utf8 => "field value is not UTF-8",
            Error::Address => "not a well-formed address list",
            Error::TooManyItems => "too many addresses or message IDs",
            Error::Date => "not a well-formed date and time",
            Error::MessageId => "not a well-formed message ID",
            Error::Truncated => "IMF header ended before its blank line",
            Error::Trailing => "bytes follow the IMF header",
        })
    }
}

impl std::error::Error for Error {}

/// One header field: its name and its value.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Field {
    /// The name, as written. Names compare without regard to case.
    pub name: String,
    /// The value, unfolded: each line break that folded it is taken out,
    /// and the white space that began the next line is kept. White space
    /// after the colon is left out.
    pub value: String,
}

impl Field {
    /// Whether this field has the name `name`, in any case.
    pub fn is(&self, name: &str) -> bool {
        self.name.eq_ignore_ascii_case(name)
    }
}

/// A header section: its fields, in order.
#[derive(Clone, Debug, Default, PartialEq, Eq, Hash)]
pub struct Header {
    /// The fields, in the order they came.
    pub fields: Vec<Field>,
}

impl Header {
    // Reads a bounded header prefix for split_message and Wire.
    fn prefix(b: &[u8]) -> Result<Option<(Header, usize)>, Error> {
        let window = &b[..b.len().min(MAX_HEADER_BYTES)];
        match find_end(window, 0) {
            Some((fields_end, end)) => Ok(Some((parse_fields(&b[..fields_end])?, end))),
            None if b.len() >= MAX_HEADER_BYTES => Err(Error::TooLarge),
            None => Ok(None),
        }
    }

    /// The value of the first field named `name`, in any case.
    pub fn get(&self, name: &str) -> Option<&str> {
        self.fields
            .iter()
            .find(|f| f.is(name))
            .map(|f| f.value.as_str())
    }

    /// The values of every field named `name`, in any case, in order.
    pub fn get_all<'a>(&'a self, name: &'a str) -> impl Iterator<Item = &'a str> + 'a {
        self.fields
            .iter()
            .filter(move |f| f.is(name))
            .map(|f| f.value.as_str())
    }

    /// Adds a field at the end.
    pub fn push(&mut self, name: &str, value: &str) {
        self.fields.push(Field {
            name: name.to_string(),
            value: value.to_string(),
        });
    }
}

impl Wire for Header {
    type ParseError = Error;
    type WriteError = Error;

    /// Reads one header through its blank line. Accepts CRLF or LF line
    /// endings and unfolds fields. Uses the same field syntax as [`Head`]
    /// and [`split_message`], including obsolete control text. Refuses trailing
    /// bytes, missing blank lines, invalid fields or UTF-8, and input beyond
    /// the field count or total size limits. A parsed header may be unwritable.
    fn parse(bytes: &[u8]) -> Result<Self, Error> {
        let (header, used) = Self::prefix(bytes)?.ok_or(Error::Truncated)?;
        if used != bytes.len() {
            return Err(Error::Trailing);
        }
        Ok(header)
    }

    /// Appends `Name: value` fields and a terminating blank line, using
    /// CRLF. Folds before whitespace toward [`FOLD_AT`], or
    /// [`ENCODED_LINE_LEN`] for encoded words. Never splits a quoted pair
    /// or makes a whitespace-only continuation line. Refuses invalid names,
    /// leading value whitespace, controls other than tab, more than
    /// [`MAX_FIELDS`] fields, lines over [`MAX_LINE_BYTES`], or output over
    /// [`MAX_HEADER_BYTES`]. Returns [`Error::Unwritable`] and leaves `out`
    /// unchanged on refusal.
    fn write(&self, out: &mut Vec<u8>) -> Result<(), Error> {
        if self.fields.len() > MAX_FIELDS {
            return Err(Error::Unwritable);
        }
        let mut size = 2usize;
        for f in &self.fields {
            size = size
                .saturating_add(f.name.len())
                .saturating_add(f.value.len())
                .saturating_add(4);
            if size > MAX_HEADER_BYTES
                || !valid_name(f.name.as_bytes())
                || f.value.starts_with([' ', '\t'])
                || f.value.contains(is_control)
            {
                return Err(Error::Unwritable);
            }
        }
        let mut bytes = Vec::new();
        for f in &self.fields {
            let start = bytes.len();
            // At most one CRLF per input byte, so staging stays bounded.
            fold(&mut bytes, &f.name, f.value.as_bytes());
            if bytes.len() > MAX_HEADER_BYTES - 2
                || bytes[start..]
                    .split(|&c| c == b'\n')
                    .any(|l| l.len() > MAX_LINE_BYTES + 1)
            {
                return Err(Error::Unwritable);
            }
        }
        bytes.extend_from_slice(b"\r\n");
        out.extend_from_slice(&bytes);
        Ok(())
    }
}

/// Reads one header item, then returns [`Step::End`] unconditionally.
///
/// The enclosing SMTP or MIME layer supplies EOF. A blank line ends the
/// header; all following bytes remain unread for [`fictionet::stdlib::codec::Stream::swap`]
/// into a body collector or a multipart decoder. No input bytes are retained.
/// Capacity is the header limit, including the terminating blank line.
///
/// At EOF, non-empty input below the limit without a blank line is the
/// whole header, as RFC 5322 allows. Empty input at EOF is a clean end with
/// no item. Reaching the limit without a blank line ends the stream with
/// [`Error::TooLarge`]. Field errors are error items, followed by End too.
///
/// ```
/// use fictionet::stdlib::{codec::{Collect, Stream, Wire, finish, pump}, protocols::imf::Head};
/// use core::convert::Infallible;
///
/// // The world chooses a body type and a total size limit.
/// const MAX_MAIL_BODY: usize = 16 * 1024 * 1024;
/// struct Body(Vec<u8>);
/// impl Wire for Body {
///     type ParseError = Infallible;
///     type WriteError = Infallible;
///     /// Copies bytes unchanged. The collector bounds their length. Refuses no bytes.
///     fn parse(bytes: &[u8]) -> Result<Self, Infallible> { Ok(Self(bytes.to_vec())) }
///     /// Appends bytes unchanged. Refuses no values.
///     fn write(&self, out: &mut Vec<u8>) -> Result<(), Infallible> {
///         out.extend_from_slice(&self.0);
///         Ok(())
///     }
/// }
/// let input = b"Subject: hi\r\n\r\nhello";
/// let mut stream = Stream::new(Head::new());
/// let accepted = pump(&mut stream, input, |header| {
///     assert_eq!(header.unwrap().get("Subject"), Some("hi"));
/// }).unwrap();
/// assert!(stream.is_done());
/// let mut body = stream.swap(Collect::<Body>::new(MAX_MAIL_BODY));
/// pump(&mut body, &input[accepted..], |_| unreachable!()).unwrap();
/// finish(&mut body, |Body(bytes)| assert_eq!(bytes, b"hello")).unwrap();
/// ```
#[derive(Clone, Debug)]
pub struct Head {
    header_limit: usize,
    scanned: usize,
    done: bool,
}

impl Head {
    /// Reads headers up to [`MAX_HEADER_BYTES`].
    pub fn new() -> Self {
        Self::with_limit(MAX_HEADER_BYTES)
    }

    /// Sets the header limit, including the blank line, clamped from 1
    /// through [`MAX_HEADER_BYTES`].
    pub fn with_limit(header_limit: usize) -> Self {
        Self {
            header_limit: header_limit.clamp(1, MAX_HEADER_BYTES),
            scanned: 0,
            done: false,
        }
    }

    /// The largest header, including its terminating blank line.
    pub fn header_limit(&self) -> usize {
        self.header_limit
    }
}

impl Default for Head {
    fn default() -> Self {
        Self::new()
    }
}

impl Decode for Head {
    type Item = Result<Header, Error>;
    type Error = Error;
    const NAME: &'static str = "IMF";

    fn capacity(&self) -> usize {
        self.header_limit
    }

    fn decode(&mut self, input: &[u8], eof: bool) -> Result<Step<Self::Item>, Error> {
        if self.done {
            return Ok(Step::End);
        }
        let window = input
            .get(..input.len().min(self.header_limit))
            .ok_or(Error::TooLarge)?;
        if let Some((fields_end, end)) = find_end(window, self.scanned) {
            let fields = window.get(..fields_end).ok_or(Error::TooLarge)?;
            self.done = true;
            return Ok(Step::Item(parse_fields(fields), end));
        }
        if window.len() == self.header_limit {
            return Err(Error::TooLarge);
        }
        if eof && !window.is_empty() {
            self.done = true;
            return Ok(Step::Item(parse_fields(window), window.len()));
        }
        self.scanned = window.len().saturating_sub(1);
        Ok(Step::Need)
    }
}

/// Splits a whole message into its header and its body. A message with no
/// blank line is all header, with an empty body, as RFC 5322 allows.
pub fn split_message(b: &[u8]) -> Result<(Header, &[u8]), Error> {
    match Header::prefix(b)? {
        Some((header, used)) => Ok((header, &b[used..])),
        None => Ok((parse_fields(b)?, &b[b.len()..])),
    }
}

/// Where the first blank line in `b` starts and ends, looking at lines
/// that start at `from` or later.
fn find_end(b: &[u8], from: usize) -> Option<(usize, usize)> {
    for i in from..b.len() {
        if i != 0 && b[i - 1] != b'\n' {
            continue;
        }
        match b[i] {
            b'\n' => return Some((i, i + 1)),
            b'\r' if b.get(i + 1) == Some(&b'\n') => return Some((i, i + 2)),
            _ => {}
        }
    }
    None
}

/// Reads the fields in `b`, which holds no blank line except, perhaps, a
/// lone carriage return at the end.
fn parse_fields(b: &[u8]) -> Result<Header, Error> {
    let mut fields = Vec::new();
    let mut current: Option<(&[u8], Vec<u8>)> = None;
    let mut rest = b;
    while !rest.is_empty() {
        let (line, next) = match rest.iter().position(|&c| c == b'\n') {
            Some(i) => (&rest[..i], &rest[i + 1..]),
            None => (rest, &rest[rest.len()..]),
        };
        rest = next;
        let line = line.strip_suffix(b"\r").unwrap_or(line);
        let Some(&first) = line.first() else { break };
        if first == b' ' || first == b'\t' {
            match current.as_mut() {
                Some((_, value)) => value.extend_from_slice(line),
                None => return Err(Error::FieldName),
            }
            continue;
        }
        if let Some((name, value)) = current.take() {
            fields.push(finish(name, value)?);
        }
        let colon = line
            .iter()
            .position(|&c| c == b':')
            .ok_or(Error::FieldName)?;
        // The obsolete syntax allows white space before the colon.
        let mut name = &line[..colon];
        while let [rest @ .., b' ' | b'\t'] = name {
            name = rest;
        }
        if !valid_name(name) {
            return Err(Error::FieldName);
        }
        if fields.len() >= MAX_FIELDS {
            return Err(Error::TooManyFields);
        }
        current = Some((name, line[colon + 1..].to_vec()));
    }
    if let Some((name, value)) = current {
        fields.push(finish(name, value)?);
    }
    Ok(Header { fields })
}

/// A field from its name and its unfolded value's bytes.
fn finish(name: &[u8], value: Vec<u8>) -> Result<Field, Error> {
    if value.iter().any(|&c| c == 0 || c == b'\r') {
        return Err(Error::FieldValue);
    }
    let start = value
        .iter()
        .position(|&c| c != b' ' && c != b'\t')
        .unwrap_or(value.len());
    let value = core::str::from_utf8(&value[start..])
        .map(str::to_owned)
        .map_err(|_| Error::Utf8)?;
    let name = core::str::from_utf8(name)
        .map(str::to_owned)
        .map_err(|_| Error::FieldName)?;
    Ok(Field { name, value })
}

/// Whether `name` is a field name: printable ASCII with no colon or space.
fn valid_name(name: &[u8]) -> bool {
    !name.is_empty() && name.iter().all(|&c| (33..=126).contains(&c) && c != b':')
}

/// Writes `name: value` and CRLF, folding before white space.
fn fold(out: &mut Vec<u8>, name: &str, v: &[u8]) {
    // RFC 2047 section 2: a line holding an encoded word is at most 76
    // characters long.
    let limit = if v.windows(2).any(|w| w == b"=?") {
        ENCODED_LINE_LEN
    } else {
        FOLD_AT
    };
    let is_ws = |c: u8| c == b' ' || c == b'\t';
    out.extend_from_slice(name.as_bytes());
    out.push(b':');
    // Fold right after the colon when the first word fits on a line of
    // its own but not after the name.
    let first = v.iter().position(|&c| is_ws(c)).unwrap_or(v.len());
    let mut used = name.len() + 2;
    if first > 0 && used + first > limit && first < limit {
        out.extend_from_slice(b"\r\n");
        used = 1;
    }
    out.push(b' ');
    let last_text = v.iter().rposition(|&c| !is_ws(c)).unwrap_or(0);
    let mut start = 0;
    loop {
        let rest = &v[start..];
        if used + rest.len() <= limit {
            out.extend_from_slice(rest);
            break;
        }
        // Fold before white space, where the line so far holds some text
        // and some text is left for the next line: RFC 5322 allows no
        // line of white space alone. White space after a backslash is the
        // second half of a quoted-pair, which a fold may not split.
        let (mut within, mut beyond) = (None, None);
        let (mut text, mut escaped) = (false, false);
        for (j, &c) in v.iter().enumerate().take(last_text).skip(start) {
            if is_ws(c) && text && !escaped {
                if used + (j - start) <= limit {
                    within = Some(j);
                } else {
                    beyond = Some(j);
                    break;
                }
            }
            text |= !is_ws(c);
            escaped = c == b'\\' && !escaped;
        }
        match within.or(beyond) {
            Some(j) => {
                out.extend_from_slice(&v[start..j]);
                out.extend_from_slice(b"\r\n");
                start = j;
                used = 0;
            }
            None => {
                out.extend_from_slice(rest);
                break;
            }
        }
    }
    out.extend_from_slice(b"\r\n");
}

/// One mailbox: an address, and the display name that may come with it.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Mailbox {
    /// The display name, with quoting taken off and encoded words decoded.
    /// `None` when the address came alone.
    pub name: Option<String>,
    /// The part before the `@`, with quoting taken off.
    pub local: String,
    /// The part after the `@`. A domain literal keeps its brackets, as in
    /// `[192.0.2.1]`.
    pub domain: String,
}

/// One entry of an address list: a mailbox, or a named group of them.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum Address {
    /// A single mailbox.
    Mailbox(Mailbox),
    /// A group, such as `Team: a@x.test, b@x.test;`. Its member list may
    /// be empty, as in `Undisclosed recipients:;`.
    Group {
        /// The group's display name.
        name: String,
        /// The mailboxes in the group.
        members: Vec<Mailbox>,
    },
}

impl Mailbox {
    fn render(&self) -> Result<String, Error> {
        // The text is at least as long as its parts.
        let parts = self
            .name
            .as_ref()
            .map_or(0, String::len)
            .saturating_add(self.local.len())
            .saturating_add(self.domain.len())
            .saturating_add(1);
        if parts > MAX_VALUE_BYTES {
            return Err(Error::TooLarge);
        }
        let mut out = String::new();
        if let Some(name) = &self.name {
            write_phrase(&mut out, name)?;
            out.push_str(" <");
        }
        write_local(&mut out, &self.local, Error::Address)?;
        out.push('@');
        write_domain(&mut out, &self.domain, Error::Address, true)?;
        if self.name.is_some() {
            out.push('>');
        }
        fits(out)
    }
}

impl Address {
    fn render(&self) -> Result<String, Error> {
        match self {
            Address::Mailbox(m) => m.render(),
            Address::Group { name, members } => {
                if self.weight() > MAX_ADDRESSES {
                    return Err(Error::TooManyItems);
                }
                if name.len() > MAX_VALUE_BYTES {
                    return Err(Error::TooLarge);
                }
                let mut out = String::new();
                write_phrase(&mut out, name)?;
                out.push(':');
                for (k, m) in members.iter().enumerate() {
                    if k > 0 {
                        out.push_str(", ");
                    }
                    out.push_str(&m.render()?);
                    if out.len() > MAX_VALUE_BYTES {
                        return Err(Error::TooLarge);
                    }
                }
                out.push(';');
                fits(out)
            }
        }
    }

    /// How many entries this counts as against [`MAX_ADDRESSES`].
    fn weight(&self) -> usize {
        match self {
            Address::Mailbox(_) => 1,
            Address::Group { members, .. } => members.len().saturating_add(1),
        }
    }
}

/// Reads an address list, such as the value of `From`, `To` or `Cc`.
/// Comments and folding white space may come between any two parts.
/// Empty entries (`a@x.test, , b@x.test`) are skipped, as RFC 5322's
/// obsolete syntax allows, and so is a source route inside angle brackets.
pub fn parse_address_list(s: &str) -> Result<Vec<Address>, Error> {
    if s.len() > MAX_VALUE_BYTES {
        return Err(Error::TooLarge);
    }
    let mut p = Parser::new(s).ok_or(Error::Address)?;
    let mut out = Vec::new();
    let mut count = 0;
    loop {
        while p.eat(',') {}
        if p.done() {
            break;
        }
        out.push(p.address(&mut count)?);
        if p.done() {
            break;
        }
        if !p.eat(',') {
            return Err(Error::Address);
        }
    }
    Ok(out)
}

fn render_address_list(list: &[Address]) -> Result<String, Error> {
    if list
        .iter()
        .map(Address::weight)
        .fold(0usize, usize::saturating_add)
        > MAX_ADDRESSES
    {
        return Err(Error::TooManyItems);
    }
    let mut out = String::new();
    for (k, a) in list.iter().enumerate() {
        if k > 0 {
            out.push_str(", ");
        }
        out.push_str(&a.render()?);
        if out.len() > MAX_VALUE_BYTES {
            return Err(Error::TooLarge);
        }
    }
    Ok(out)
}

/// A message ID, such as `<1234@local.machine.example>`, without its
/// angle brackets.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct MessageId {
    /// The part before the `@`, with any quoting taken off.
    pub left: String,
    /// The part after the `@`. A literal keeps its brackets.
    pub right: String,
}

impl MessageId {
    fn read(s: &str) -> Result<MessageId, Error> {
        match &read_message_ids(s, false)?[..] {
            [id] => Ok(id.clone()),
            _ => Err(Error::MessageId),
        }
    }

    fn render(&self) -> Result<String, Error> {
        if self
            .left
            .len()
            .saturating_add(self.right.len())
            .saturating_add(3)
            > MAX_VALUE_BYTES
        {
            return Err(Error::TooLarge);
        }
        if !is_dot_atom(&self.left) {
            return Err(Error::MessageId);
        }
        let mut out = format!("<{}@", self.left);
        write_domain(&mut out, &self.right, Error::MessageId, false)?;
        out.push('>');
        Ok(out)
    }
}

/// Reads a list of message IDs, such as the value of `References` or
/// `In-Reply-To`. An empty value gives an empty list. Old mail may put
/// phrases between the IDs, as in `In-Reply-To: Your message of "Mon, 1
/// Jan" <a@x.test>`. RFC 5322's obsolete syntax allows them, and they are
/// skipped.
pub fn parse_message_ids(s: &str) -> Result<Vec<MessageId>, Error> {
    read_message_ids(s, true)
}

/// Reads message IDs, skipping phrases between them when `phrases` is set.
fn read_message_ids(s: &str, phrases: bool) -> Result<Vec<MessageId>, Error> {
    if s.len() > MAX_VALUE_BYTES {
        return Err(Error::TooLarge);
    }
    let mut p = Parser::new(s).ok_or(Error::MessageId)?;
    let mut out = Vec::new();
    while !p.done() {
        if phrases {
            let words = p.words();
            if !words.is_empty() {
                // A phrase starts with a word, not a dot.
                p.phrase(words).ok_or(Error::MessageId)?;
                continue;
            }
        }
        if out.len() >= MAX_MESSAGE_IDS {
            return Err(Error::TooManyItems);
        }
        out.push(p.message_id().ok_or(Error::MessageId)?);
    }
    Ok(out)
}

fn render_message_ids(ids: &[MessageId]) -> Result<String, Error> {
    if ids.len() > MAX_MESSAGE_IDS {
        return Err(Error::TooManyItems);
    }
    let mut out = String::new();
    for (k, id) in ids.iter().enumerate() {
        if k > 0 {
            out.push(' ');
        }
        out.push_str(&id.render()?);
        if out.len() > MAX_VALUE_BYTES {
            return Err(Error::TooLarge);
        }
    }
    Ok(out)
}

/// A date and time from a `Date` field, in its parts.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct DateTime {
    /// The day of the week, if the field named one: 0 is Monday and 6 is
    /// Sunday. RFC 5322 requires it to be the date's own, and readers and
    /// writers both check it.
    pub weekday: Option<u8>,
    /// The year, from 1900 to 9999. Two-digit years from the obsolete
    /// syntax are read as 2000 to 2049 below 50, and 1950 to 1999 from 50
    /// up. Three-digit years have 1900 added.
    pub year: u16,
    /// The month, from 1 (January) to 12.
    pub month: u8,
    /// The day of the month, from 1.
    pub day: u8,
    /// The hour, from 0 to 23.
    pub hour: u8,
    /// The minute, from 0 to 59.
    pub minute: u8,
    /// The second, from 0 to 60 (a leap second). 0 when the field left
    /// seconds out.
    pub second: u8,
    /// The zone's offset from UTC in minutes, east positive: `-0600` is
    /// `Some(-360)`. Obsolete zone names (`GMT`, `EST` and so on) are read
    /// as their offsets. `None` is `-0000`, which RFC 5322 uses for a time
    /// in UTC whose local zone is unknown. Military letters are read as
    /// `None` too, as RFC 5322 section 4.3 asks.
    pub zone: Option<i16>,
}

const DAYS: [&str; 7] = ["Mon", "Tue", "Wed", "Thu", "Fri", "Sat", "Sun"];
const MONTHS: [&str; 12] = [
    "Jan", "Feb", "Mar", "Apr", "May", "Jun", "Jul", "Aug", "Sep", "Oct", "Nov", "Dec",
];
const ZONES: [(&str, i16); 10] = [
    ("UT", 0),
    ("GMT", 0),
    ("EST", -300),
    ("EDT", -240),
    ("CST", -360),
    ("CDT", -300),
    ("MST", -420),
    ("MDT", -360),
    ("PST", -480),
    ("PDT", -420),
];
/// The largest zone offset a `+hhmm` zone can write: 99 hours, 59 minutes.
const MAX_ZONE: i32 = 99 * 60 + 59;

impl DateTime {
    fn read(s: &str) -> Result<DateTime, Error> {
        if s.len() > MAX_VALUE_BYTES {
            return Err(Error::TooLarge);
        }
        let toks = lex(s).ok_or(Error::Date)?;
        read_date(&toks).ok_or(Error::Date)
    }

    fn render(&self) -> Result<String, Error> {
        if !self.valid() {
            return Err(Error::Unwritable);
        }
        let zone = i32::from(self.zone.unwrap_or(0));
        let mut out = String::new();
        if let Some(w) = self.weekday {
            out.push_str(DAYS[usize::from(w)]);
            out.push_str(", ");
        }
        let sign = if zone < 0 || self.zone.is_none() {
            '-'
        } else {
            '+'
        };
        out.push_str(&format!(
            "{} {} {:04} {:02}:{:02}:{:02} {sign}{:02}{:02}",
            self.day,
            MONTHS[usize::from(self.month - 1)],
            self.year,
            self.hour,
            self.minute,
            self.second,
            zone.abs() / 60,
            zone.abs() % 60,
        ));
        Ok(out)
    }
    fn valid(&self) -> bool {
        let zone = i32::from(self.zone.unwrap_or(0));
        (1900..=9999).contains(&self.year)
            && (1..=12).contains(&self.month)
            && self.day >= 1
            && self.day <= days_in_month(i64::from(self.year), self.month)
            && self.hour <= 23
            && self.minute <= 59
            && self.second <= 60
            && self
                .weekday
                .is_none_or(|w| w == weekday(self.year, self.month, self.day))
            && zone.abs() <= MAX_ZONE
    }
}

fn read_date(t: &[Lexed]) -> Option<DateTime> {
    let atom = |k: usize| match t.get(k).map(|l| &l.tok) {
        Some(Tok::Atom(a)) => Some(a.as_str()),
        _ => None,
    };
    let special =
        |k: usize, c: char| matches!(t.get(k).map(|l| &l.tok), Some(Tok::Special(x)) if *x == c);
    let mut i = 0;
    let weekday = if special(1, ',') {
        i = 2;
        let name = atom(0)?;
        Some(DAYS.iter().position(|d| d.eq_ignore_ascii_case(name))? as u8)
    } else {
        None
    };
    let day = digits(atom(i)?, 1, 2)? as u8;
    let name = atom(i + 1)?;
    let month = MONTHS.iter().position(|m| m.eq_ignore_ascii_case(name))? as u8 + 1;
    let y = atom(i + 2)?;
    // A year is four or more digits, or two or three in the obsolete
    // syntax. Zeros in front of a long year count for nothing.
    let year = match y.len() {
        0 | 1 => return None,
        2 | 3 => digits(y, 2, 3)?,
        _ if y.bytes().all(|c| c.is_ascii_digit()) => digits(y.trim_start_matches('0'), 0, 4)?,
        _ => return None,
    };
    let year = match y.len() {
        2 if year < 50 => year + 2000,
        2 => year + 1900,
        3 => year + 1900,
        _ => year,
    } as u16;
    let hour = digits(atom(i + 3)?, 2, 2)? as u8;
    if !special(i + 4, ':') {
        return None;
    }
    let minute = digits(atom(i + 5)?, 2, 2)? as u8;
    i += 6;
    let mut second = 0;
    if special(i, ':') {
        second = digits(atom(i + 1)?, 2, 2)? as u8;
        i += 2;
    }
    let zone = read_zone(atom(i)?)?;
    if i + 1 != t.len() {
        return None;
    }
    let date = DateTime {
        weekday,
        year,
        month,
        day,
        hour,
        minute,
        second,
        zone,
    };
    date.valid().then_some(date)
}

/// A zone: `Some` offset, or `Some(None)` for an unknown one.
fn read_zone(s: &str) -> Option<Option<i16>> {
    let b = s.as_bytes();
    if b.len() == 5 && (b[0] == b'+' || b[0] == b'-') {
        let n = digits(&s[1..], 4, 4)?;
        if n % 100 > 59 {
            return None;
        }
        let minutes = (n / 100 * 60 + n % 100) as i16;
        return Some(match b[0] {
            b'-' if minutes == 0 => None,
            b'-' => Some(-minutes),
            _ => Some(minutes),
        });
    }
    if let Some(&(_, z)) = ZONES.iter().find(|(name, _)| name.eq_ignore_ascii_case(s)) {
        return Some(Some(z));
    }
    match b {
        [c] if c.is_ascii_alphabetic() && !c.eq_ignore_ascii_case(&b'j') => Some(None),
        _ => None,
    }
}

/// The number written in `s`, if it is `min` to `max` ASCII digits. No
/// digits at all is 0.
fn digits(s: &str, min: usize, max: usize) -> Option<u32> {
    if s.len() < min || s.len() > max || !s.bytes().all(|c| c.is_ascii_digit()) {
        return None;
    }
    if s.is_empty() {
        return Some(0);
    }
    s.parse().ok()
}

/// The day of the week of a date, 0 for Monday to 6 for Sunday. The
/// month must be 1 to 12.
fn weekday(year: u16, month: u8, day: u8) -> u8 {
    // Sakamoto's method, which counts from Sunday.
    const T: [u32; 12] = [0, 3, 2, 5, 0, 3, 5, 1, 4, 6, 2, 4];
    let y = u32::from(year) - u32::from(month < 3);
    let from_sunday =
        (y + y / 4 - y / 100 + y / 400 + T[usize::from(month - 1)] + u32::from(day)) % 7;
    ((from_sunday + 6) % 7) as u8
}

/// Decodes one RFC 2047 encoded word, such as `=?utf-8?q?Caf=C3=A9?=`.
/// It reads the `B` (base64) and `Q` encodings, and the character sets
/// UTF-8, US-ASCII and ISO-8859-1, with any `*language` suffix ignored. It
/// returns `None` for anything else, for text that does not decode, and
/// for text that decodes to a NUL, carriage return or line feed, which no
/// header may hold. A word longer than [`ENCODED_WORD_LEN`] is not an
/// encoded word, as RFC 2047 says, and is `None` too.
pub fn decode_word(word: &str) -> Option<String> {
    if word.len() > ENCODED_WORD_LEN {
        return None;
    }
    let inner = word.strip_prefix("=?")?.strip_suffix("?=")?;
    let (charset, rest) = inner.split_once('?')?;
    let (encoding, text) = rest.split_once('?')?;
    if text.is_empty()
        || text
            .bytes()
            .any(|c| !(0x21..=0x7e).contains(&c) || c == b'?')
    {
        return None;
    }
    let bytes = match encoding {
        "B" | "b" => base64::decode(text.as_bytes(), Padding::Optional)?,
        "Q" | "q" => q_decode(text.as_bytes())?,
        _ => return None,
    };
    let charset = charset.split('*').next().unwrap_or("").to_ascii_lowercase();
    let decoded = match charset.as_str() {
        "utf-8" | "utf8" => String::from_utf8(bytes).ok()?,
        "us-ascii" | "ascii" if bytes.is_ascii() => String::from_utf8(bytes).ok()?,
        "iso-8859-1" | "iso_8859-1" | "latin1" => bytes.iter().map(|&c| char::from(c)).collect(),
        _ => return None,
    };
    if decoded.contains(['\0', '\r', '\n']) {
        return None;
    }
    Some(decoded)
}

/// Decodes the encoded words in unstructured text, such as a `Subject`.
/// Each word that stands alone between white space and decodes is
/// replaced by its text, and white space between two such words is left
/// out, as RFC 2047 says. Anything else stays as it is.
pub fn decode_text(s: &str) -> String {
    let mut out = String::with_capacity(s.len());
    let mut space = "";
    let mut after_word = false;
    let mut rest = s;
    while !rest.is_empty() {
        let ws = rest.len() - rest.trim_start_matches([' ', '\t']).len();
        if ws > 0 {
            space = &rest[..ws];
            rest = &rest[ws..];
            continue;
        }
        let n = rest.find([' ', '\t']).unwrap_or(rest.len());
        let token = &rest[..n];
        rest = &rest[n..];
        match decode_word(token) {
            Some(d) => {
                if !after_word {
                    out.push_str(space);
                }
                out.push_str(&d);
                after_word = true;
            }
            None => {
                out.push_str(space);
                out.push_str(token);
                after_word = false;
            }
        }
        space = "";
    }
    out.push_str(space);
    out
}

/// Text as RFC 2047 encoded words in UTF-8 and base64, split by spaces,
/// each at most [`ENCODED_WORD_LEN`] long. [`decode_text`] reads it back.
/// The caller checks the size and refuses NUL, carriage return, and line feed.
/// Empty text gives an empty string.
fn encoded_text(s: &str) -> String {
    const PREFIX: &str = "=?utf-8?b?";
    // Each 3 bytes become 4 characters, inside the prefix and "?=".
    const CHUNK: usize = (ENCODED_WORD_LEN - PREFIX.len() - 2) / 4 * 3;
    let mut out = String::new();
    let mut chunk = String::new();
    let flush = |chunk: &mut String, out: &mut String| {
        if chunk.is_empty() {
            return;
        }
        if !out.is_empty() {
            out.push(' ');
        }
        out.push_str(PREFIX);
        out.push_str(&base64_encode(chunk.as_bytes()));
        out.push_str("?=");
        chunk.clear();
    };
    for c in s.chars() {
        if chunk.len() + c.len_utf8() > CHUNK {
            flush(&mut chunk, &mut out);
        }
        chunk.push(c);
    }
    flush(&mut chunk, &mut out);
    out
}

/// An address list used by From, To, or Cc.
#[derive(Clone, Debug, Default, PartialEq, Eq, Hash)]
pub struct AddressList(
    /// Mailboxes and groups, in order.
    pub Vec<Address>,
);

/// A list of message IDs used by References or In-Reply-To.
#[derive(Clone, Debug, Default, PartialEq, Eq, Hash)]
pub struct MessageIds(
    /// Message IDs, in order.
    pub Vec<MessageId>,
);

/// Decoded unstructured text written as RFC 2047 UTF-8 base64 words.
#[derive(Clone, Debug, Default, PartialEq, Eq, Hash)]
pub struct EncodedText(
    /// Text to encode. NUL, carriage return, and line feed are refused.
    pub String,
);

impl Mailbox {
    fn read(text: &str) -> Result<Self, Error> {
        match &parse_address_list(text)?[..] {
            [Address::Mailbox(mailbox)] => Ok(mailbox.clone()),
            _ => Err(Error::Address),
        }
    }
}
impl Address {
    fn read(text: &str) -> Result<Self, Error> {
        match &parse_address_list(text)?[..] {
            [address] => Ok(address.clone()),
            _ => Err(Error::Address),
        }
    }
}
impl AddressList {
    fn read(text: &str) -> Result<Self, Error> {
        parse_address_list(text).map(Self)
    }
    fn render(&self) -> Result<String, Error> {
        render_address_list(&self.0)
    }
}
impl MessageIds {
    fn read(text: &str) -> Result<Self, Error> {
        parse_message_ids(text).map(Self)
    }
    fn render(&self) -> Result<String, Error> {
        render_message_ids(&self.0)
    }
}
impl EncodedText {
    fn read(text: &str) -> Result<Self, Error> {
        if text.contains(['\0', '\r', '\n']) {
            return Err(Error::FieldValue);
        }
        Ok(Self(decode_text(text)))
    }
    fn render(&self) -> Result<String, Error> {
        if self.0.len() > MAX_VALUE_BYTES || self.0.contains(['\0', '\r', '\n']) {
            return Err(Error::Unwritable);
        }
        fits(encoded_text(&self.0))
    }
}

// All structured text units use the same bounded, transactional writer.
// Readers retain obsolete syntax for inspecting old mail independently of writing.
macro_rules! text_wire {
    ($ty:ty, $parse:literal, $write:literal) => {
        impl Wire for $ty {
            type ParseError = Error;
            type WriteError = Error;

            #[doc = $parse]
            /// Parsed obsolete forms or values whose encoding expands may be unwritable.
            fn parse(bytes: &[u8]) -> Result<Self, Error> {
                if bytes.len() > MAX_VALUE_BYTES {
                    return Err(Error::TooLarge);
                }
                let text = std::str::from_utf8(bytes).map_err(|_| Error::Utf8)?;
                Self::read(text)
            }

            #[doc = $write]
            fn write(&self, out: &mut Vec<u8>) -> Result<(), Error> {
                let text = self.render().map_err(|_| Error::Unwritable)?;
                if text.len() > MAX_VALUE_BYTES {
                    return Err(Error::Unwritable);
                }
                out.extend_from_slice(text.as_bytes());
                Ok(())
            }
        }
    };
}

text_wire!(
    Mailbox,
    "Reads one mailbox, allowing comments, folds, and source routes. Refuses invalid UTF-8, lists or groups, oversized text. Obsolete local parts and literals are retained.",
    "Appends `Name <local@domain>`, or `local@domain` without a name, as UTF-8 text. Quotes names and local parts when needed; encodes controls in display names as RFC 2047 words. Refuses NUL, CR, or LF in names, controls other than tab in local parts or literals, invalid domains, and output over [`MAX_VALUE_BYTES`]. Returns [`Error::Unwritable`] and leaves `out` unchanged on refusal."
);
text_wire!(
    Address,
    "Reads one mailbox or named group. Refuses invalid UTF-8, extra addresses, too many members, oversized text. Obsolete local parts and literals are retained.",
    "Appends a mailbox or a `Name:member, member;` group. Uses the mailbox quoting rules. Refuses invalid names or mailboxes, more than [`MAX_ADDRESSES`] entries counting the group, and output over [`MAX_VALUE_BYTES`]. Returns [`Error::Unwritable`] and leaves `out` unchanged on refusal."
);
text_wire!(
    AddressList,
    "Reads an address list. Accepts comments, folds, empty entries, and source routes. Refuses invalid UTF-8, malformed addresses, excessive nesting or counts, and oversized text.",
    "Appends addresses separated by comma and space. Refuses invalid mailboxes or groups, more than [`MAX_ADDRESSES`] entries, and output over [`MAX_VALUE_BYTES`]. Returns [`Error::Unwritable`] and leaves `out` unchanged on refusal."
);
text_wire!(
    MessageId,
    "Reads one message ID with optional surrounding comments or whitespace. Refuses invalid UTF-8, extra IDs or phrases, malformed IDs and oversized text. Obsolete quoted left parts are retained.",
    "Appends one ID in angle brackets. Refuses a left part that is not dot-atom text, an invalid domain, whitespace or controls in a literal, and output over [`MAX_VALUE_BYTES`]. Returns [`Error::Unwritable`] and leaves `out` unchanged on refusal."
);
text_wire!(
    MessageIds,
    "Reads message IDs, allowing obsolete phrases between them. Refuses invalid UTF-8, malformed IDs, excessive counts and oversized text.",
    "Appends IDs separated by single spaces. Refuses invalid IDs, more than [`MAX_MESSAGE_IDS`] entries, and output over [`MAX_VALUE_BYTES`]. Returns [`Error::Unwritable`] and leaves `out` unchanged on refusal."
);
text_wire!(
    DateTime,
    "Reads a date with comments, folds, obsolete years, or named zones. Refuses invalid UTF-8, oversized text, impossible dates, incorrect weekdays, and out-of-range times or zones.",
    "Appends a date with optional weekday, a four-digit year, seconds, and numeric zone. Uses -0000 for an unknown zone. Refuses fields outside their documented ranges or an incorrect weekday. Returns [`Error::Unwritable`] and leaves `out` unchanged on refusal."
);
text_wire!(
    EncodedText,
    "Reads unstructured UTF-8 text and decodes recognized RFC 2047 words. Refuses invalid UTF-8, NUL, CR, LF, and input over [`MAX_VALUE_BYTES`].",
    "Appends UTF-8 base64 words of at most [`ENCODED_WORD_LEN`] bytes, separated by spaces. Empty text writes no bytes. Refuses NUL, CR, LF, and output over [`MAX_VALUE_BYTES`]. Returns [`Error::Unwritable`] and leaves `out` unchanged on refusal."
);

/// RFC 2047's Q encoding to bytes: `_` is a space and `=XX` a byte in hex.
fn q_decode(s: &[u8]) -> Option<Vec<u8>> {
    let mut out = Vec::with_capacity(s.len());
    let mut i = 0;
    while i < s.len() {
        match s[i] {
            b'_' => out.push(b' '),
            b'=' => {
                let hex = s.get(i + 1..i + 3)?;
                let hex = std::str::from_utf8(hex).ok()?;
                if !hex.bytes().all(|c| c.is_ascii_hexdigit()) {
                    return None;
                }
                out.push(u8::from_str_radix(hex, 16).ok()?);
                i += 2;
            }
            c => out.push(c),
        }
        i += 1;
    }
    Some(out)
}

/// A token of a structured field value.
#[derive(Clone, Debug, PartialEq, Eq)]
enum Tok {
    /// A run of atom characters.
    Atom(String),
    /// A quoted string's content, with quoting taken off.
    Quoted(String),
    /// A domain literal's content, without its brackets.
    Literal(String),
    /// One of `< > : ; @ , .`.
    Special(char),
}

/// A token, and whether white space or a comment came before it.
#[derive(Clone, Debug)]
struct Lexed {
    tok: Tok,
    space: bool,
}

/// Whether `c` may appear in an atom. RFC 6532 adds every non-ASCII
/// character.
fn is_atext(c: char) -> bool {
    c.is_ascii_alphanumeric() || "!#$%&'*+-/=?^_`{|}~".contains(c) || !c.is_ascii()
}

/// Takes a fold after a carriage return or line feed `c`: CRLF, or LF
/// alone, then white space. The white space stays in `chars`. It returns
/// `None` for any other line break.
fn unfold(c: char, chars: &mut std::iter::Peekable<std::str::Chars<'_>>) -> Option<()> {
    if c == '\r' && chars.next()? != '\n' {
        return None;
    }
    matches!(chars.peek(), Some(' ' | '\t')).then_some(())
}

/// Splits a structured value into tokens, dropping white space and
/// comments. Folds (a line break, then white space) are unfolded, also
/// inside quoted strings, comments and literals. It returns `None` for an
/// unclosed quote, comment or literal, a comment nested past
/// [`MAX_COMMENT_DEPTH`], a line break that is not a fold, or a character
/// that cannot appear.
fn lex(s: &str) -> Option<Vec<Lexed>> {
    let mut out = Vec::new();
    let mut chars = s.chars().peekable();
    let mut space = false;
    while let Some(c) = chars.next() {
        let tok = match c {
            ' ' | '\t' => {
                space = true;
                continue;
            }
            '\r' | '\n' => {
                unfold(c, &mut chars)?;
                continue;
            }
            '(' => {
                let mut depth = 1;
                while depth > 0 {
                    match chars.next()? {
                        '\\' => match chars.next()? {
                            '\0' | '\r' | '\n' => return None,
                            _ => {}
                        },
                        '\0' => return None,
                        c @ ('\r' | '\n') => unfold(c, &mut chars)?,
                        '(' => {
                            depth += 1;
                            if depth > MAX_COMMENT_DEPTH {
                                return None;
                            }
                        }
                        ')' => depth -= 1,
                        _ => {}
                    }
                }
                space = true;
                continue;
            }
            '"' => {
                let mut q = String::new();
                loop {
                    match chars.next()? {
                        '"' => break,
                        '\\' => match chars.next()? {
                            '\0' | '\r' | '\n' => return None,
                            c => q.push(c),
                        },
                        '\0' => return None,
                        c @ ('\r' | '\n') => unfold(c, &mut chars)?,
                        c => q.push(c),
                    }
                }
                Tok::Quoted(q)
            }
            '[' => {
                let mut l = String::new();
                loop {
                    match chars.next()? {
                        ']' => break,
                        // The obsolete syntax allows quoted-pairs here.
                        '\\' => match chars.next()? {
                            '\0' | '\r' | '\n' => return None,
                            c => l.push(c),
                        },
                        '[' | '\0' => return None,
                        c @ ('\r' | '\n') => unfold(c, &mut chars)?,
                        c => l.push(c),
                    }
                }
                Tok::Literal(l)
            }
            '<' | '>' | ':' | ';' | '@' | ',' | '.' => Tok::Special(c),
            c if is_atext(c) => {
                let mut a = String::from(c);
                while let Some(&n) = chars.peek() {
                    if !is_atext(n) {
                        break;
                    }
                    a.push(n);
                    chars.next();
                }
                Tok::Atom(a)
            }
            _ => return None,
        };
        out.push(Lexed { tok, space });
        space = false;
    }
    Some(out)
}

/// Reads addresses and message IDs from tokens.
struct Parser {
    toks: Vec<Lexed>,
    i: usize,
}

impl Parser {
    fn new(s: &str) -> Option<Parser> {
        Some(Parser {
            toks: lex(s)?,
            i: 0,
        })
    }

    fn done(&self) -> bool {
        self.i >= self.toks.len()
    }

    fn peek(&self) -> Option<&Tok> {
        self.toks.get(self.i).map(|l| &l.tok)
    }

    fn next(&mut self) -> Option<Tok> {
        let t = self.toks.get(self.i)?.tok.clone();
        self.i += 1;
        Some(t)
    }

    fn eat(&mut self, c: char) -> bool {
        let found = self.peek() == Some(&Tok::Special(c));
        if found {
            self.i += 1;
        }
        found
    }

    /// Takes atoms, quoted strings and dots, and returns where they are.
    fn words(&mut self) -> std::ops::Range<usize> {
        let start = self.i;
        while matches!(
            self.peek(),
            Some(Tok::Atom(_) | Tok::Quoted(_) | Tok::Special('.'))
        ) {
            self.i += 1;
        }
        start..self.i
    }

    /// A display name from words: a word, then words and dots. Encoded
    /// words are decoded, and white space between two of them dropped.
    fn phrase(&self, words: std::ops::Range<usize>) -> Option<String> {
        let mut out = String::new();
        let mut after_word = false;
        for (k, l) in self.toks[words.clone()].iter().enumerate() {
            let (text, encoded) = match &l.tok {
                Tok::Atom(a) => match decode_word(a) {
                    Some(d) => (d, true),
                    None => (a.clone(), false),
                },
                Tok::Quoted(q) => (q.clone(), false),
                Tok::Special('.') if k > 0 => (".".to_string(), false),
                _ => return None,
            };
            if k > 0 && l.space && !(after_word && encoded) {
                out.push(' ');
            }
            out.push_str(&text);
            after_word = encoded;
        }
        if words.is_empty() { None } else { Some(out) }
    }

    /// A local part from words: words split by single dots.
    fn local_part(&self, words: std::ops::Range<usize>) -> Option<String> {
        if words.len().is_multiple_of(2) {
            return None;
        }
        let mut out = String::new();
        for (k, l) in self.toks[words].iter().enumerate() {
            match (&l.tok, k % 2) {
                (Tok::Atom(w) | Tok::Quoted(w), 0) => out.push_str(w),
                (Tok::Special('.'), 1) => out.push('.'),
                _ => return None,
            }
        }
        Some(out)
    }

    /// A domain: atoms split by dots, or a bracketed literal.
    fn domain(&mut self) -> Option<String> {
        match self.next()? {
            Tok::Literal(l) => Some(format!("[{l}]")),
            Tok::Atom(a) => {
                let mut d = a;
                while self.eat('.') {
                    let Tok::Atom(a) = self.next()? else {
                        return None;
                    };
                    d.push('.');
                    d.push_str(&a);
                }
                Some(d)
            }
            _ => None,
        }
    }

    /// A mailbox: `name <local@domain>`, `<local@domain>` or
    /// `local@domain`.
    fn mailbox(&mut self) -> Option<Mailbox> {
        let words = self.words();
        if self.eat('<') {
            let name = if words.is_empty() {
                None
            } else {
                Some(self.phrase(words)?)
            };
            if matches!(self.peek(), Some(Tok::Special(',' | '@'))) {
                // An obsolete source route, `@a.test,@b.test:`, is read
                // and dropped. RFC 5322 section 4.4: commas, then `@` and
                // a domain, then more domains, each after a comma.
                while self.eat(',') {}
                if !self.eat('@') {
                    return None;
                }
                self.domain()?;
                while self.eat(',') {
                    if self.eat('@') {
                        self.domain()?;
                    }
                }
                if !self.eat(':') {
                    return None;
                }
            }
            let local = self.words();
            if !self.eat('@') {
                return None;
            }
            let local = self.local_part(local)?;
            let domain = self.domain()?;
            if !self.eat('>') {
                return None;
            }
            Some(Mailbox {
                name,
                local,
                domain,
            })
        } else if self.eat('@') {
            let local = self.local_part(words)?;
            let domain = self.domain()?;
            Some(Mailbox {
                name: None,
                local,
                domain,
            })
        } else {
            None
        }
    }

    /// A mailbox or a group, counting each against [`MAX_ADDRESSES`].
    fn address(&mut self, count: &mut usize) -> Result<Address, Error> {
        let mut bump = || {
            *count += 1;
            if *count > MAX_ADDRESSES {
                Err(Error::TooManyItems)
            } else {
                Ok(())
            }
        };
        let start = self.i;
        let words = self.words();
        if !self.eat(':') {
            self.i = start;
            let m = self.mailbox().ok_or(Error::Address)?;
            bump()?;
            return Ok(Address::Mailbox(m));
        }
        let name = self.phrase(words).ok_or(Error::Address)?;
        bump()?;
        let mut members = Vec::new();
        loop {
            while self.eat(',') {}
            if self.eat(';') {
                break;
            }
            members.push(self.mailbox().ok_or(Error::Address)?);
            bump()?;
            if self.eat(';') {
                break;
            }
            if !self.eat(',') {
                return Err(Error::Address);
            }
        }
        Ok(Address::Group { name, members })
    }

    /// A message ID: `<left@right>`.
    fn message_id(&mut self) -> Option<MessageId> {
        if !self.eat('<') {
            return None;
        }
        let words = self.words();
        if !self.eat('@') {
            return None;
        }
        let left = self.local_part(words)?;
        let right = self.domain()?;
        if !self.eat('>') {
            return None;
        }
        Some(MessageId { left, right })
    }
}

/// `out`, if it fits in [`MAX_VALUE_BYTES`].
fn fits(out: String) -> Result<String, Error> {
    if out.len() > MAX_VALUE_BYTES {
        Err(Error::TooLarge)
    } else {
        Ok(out)
    }
}

/// Whether `s` is words of atom characters split by single dots.
fn is_dot_atom(s: &str) -> bool {
    !s.is_empty()
        && s.split('.')
            .all(|w| !w.is_empty() && w.chars().all(is_atext))
}

/// Writes a display name: as atoms when it is atom words split by single
/// spaces, and quoted otherwise. A name holding `=?` is quoted, so that a
/// reader does not take part of it for an encoded word. A name holding a
/// control character other than a tab, which only an encoded word may
/// carry, is written as encoded words. NUL, carriage return and line feed
/// cannot be carried at all.
fn write_phrase(out: &mut String, s: &str) -> Result<(), Error> {
    if s.contains(is_control) {
        if s.contains(['\0', '\r', '\n']) {
            return Err(Error::Address);
        }
        // The reader drops the spaces between encoded words.
        out.push_str(&encoded_text(s));
        return Ok(());
    }
    let atoms = !s.is_empty()
        && !s.contains("=?")
        && s.split(' ')
            .all(|w| !w.is_empty() && w.chars().all(is_atext));
    if atoms {
        out.push_str(s);
        Ok(())
    } else {
        write_quoted(out, s, Error::Address)
    }
}

fn write_local(out: &mut String, s: &str, err: Error) -> Result<(), Error> {
    if is_dot_atom(s) {
        out.push_str(s);
        Ok(())
    } else {
        write_quoted(out, s, err)
    }
}

/// Whether `c` is a control character other than a tab. Readers take
/// these as obsolete text, and writers refuse them.
fn is_control(c: char) -> bool {
    c.is_ascii_control() && c != '\t'
}

fn write_quoted(out: &mut String, s: &str, err: Error) -> Result<(), Error> {
    if s.contains(is_control) {
        return Err(err);
    }
    out.push('"');
    for c in s.chars() {
        if c == '"' || c == '\\' {
            out.push('\\');
        }
        out.push(c);
    }
    out.push('"');
    Ok(())
}

/// Writes a domain: dot-separated words, or a bracketed literal. With
/// `spaces` false, as in a message ID, the literal may hold no white space.
fn write_domain(out: &mut String, s: &str, err: Error, spaces: bool) -> Result<(), Error> {
    let literal = s.len() >= 2
        && s.starts_with('[')
        && s.ends_with(']')
        && s[1..s.len() - 1].chars().all(|c| match c {
            '[' | ']' | '\\' => false,
            ' ' | '\t' => spaces,
            c => !is_control(c),
        });
    if is_dot_atom(s) || literal {
        out.push_str(s);
        Ok(())
    } else {
        Err(err)
    }
}

/// Checks shared by this module's tests and its fuzz target.
#[cfg(any(test, fuzzing))]
#[doc(hidden)]
pub mod harness {
    use super::{
        Address, AddressList, DateTime, ENCODED_LINE_LEN, EncodedText, Error, FOLD_AT, Head,
        Header, MAX_FIELDS, MAX_HEADER_BYTES, MAX_LINE_BYTES, MAX_MESSAGE_IDS, MAX_VALUE_BYTES,
        Mailbox, MessageId, MessageIds, decode_text, encoded_text, find_end, fold,
        parse_address_list, parse_message_ids, render_address_list, render_message_ids,
        split_message,
    };
    use fictionet::stdlib::codec::{Fail, Stream, Wire};
    use fictionet::stdlib::test_support::{assert_write, chunks, decode_all, decode_chunks};

    fn is_control(c: char) -> bool {
        c.is_ascii_control() && c != '\t'
    }

    // Keep exact size checks to catch false refusals near output limits, even
    // when escaping or encoding expands otherwise valid input.
    // Count RFC 2047 wrappers, base64 quartets, and separators at UTF-8 boundaries.
    fn encoded_size(text: &str) -> usize {
        let mut size = 0usize;
        let mut chunk = 0usize;
        for c in text.chars() {
            if chunk + c.len_utf8() > 48 {
                size = size.saturating_add(12 + 4 * chunk.div_ceil(3));
                chunk = 0;
            }
            chunk += c.len_utf8();
        }
        size.saturating_add(if chunk == 0 {
            0
        } else {
            11 + 4 * chunk.div_ceil(3)
        })
    }

    fn atom(c: char) -> bool {
        c.is_ascii_alphanumeric() || "!#$%&'*+-/=?^_`{|}~".contains(c) || !c.is_ascii()
    }

    fn quoted_size(text: &str) -> usize {
        text.len()
            .saturating_add(2)
            .saturating_add(text.matches(['"', '\\']).count())
    }

    fn phrase_size(text: &str) -> usize {
        if text.contains(is_control) {
            encoded_size(text)
        } else if !text.is_empty()
            && !text.contains("=?")
            && text
                .split(' ')
                .all(|word| !word.is_empty() && word.chars().all(atom))
        {
            text.len()
        } else {
            quoted_size(text)
        }
    }

    fn mailbox_size(mailbox: &Mailbox) -> usize {
        let local = &mailbox.local;
        let local_size = if !local.is_empty()
            && local
                .split('.')
                .all(|word| !word.is_empty() && word.chars().all(atom))
        {
            local.len()
        } else {
            quoted_size(local)
        };
        local_size
            .saturating_add(1)
            .saturating_add(mailbox.domain.len())
            .saturating_add(
                mailbox
                    .name
                    .as_ref()
                    .map_or(0, |s| phrase_size(s).saturating_add(3)),
            )
    }

    fn address_list_size(list: &[Address]) -> usize {
        list.iter().fold(
            list.len().saturating_sub(1).saturating_mul(2),
            |n, address| {
                n.saturating_add(match address {
                    Address::Mailbox(mailbox) => mailbox_size(mailbox),
                    Address::Group { name, members } => members.iter().fold(
                        phrase_size(name)
                            .saturating_add(2)
                            .saturating_add(members.len().saturating_sub(1).saturating_mul(2)),
                        |n, mailbox| n.saturating_add(mailbox_size(mailbox)),
                    ),
                })
            },
        )
    }

    // Count fold positions and line lengths without producing wire bytes.
    fn folded_size(name: &str, value: &str) -> (usize, usize) {
        let v = value.as_bytes();
        let whitespace = |c: u8| matches!(c, b' ' | b'\t');
        let limit = if value.contains("=?") {
            ENCODED_LINE_LEN
        } else {
            FOLD_AT
        };
        let first = v.iter().position(|&c| whitespace(c)).unwrap_or(v.len());
        let mut used = name.len() + 2;
        let mut size = used.saturating_add(v.len()).saturating_add(2);
        let mut longest = 0;
        if first > 0 && used + first > limit && first < limit {
            longest = name.len() + 1;
            size = size.saturating_add(2);
            used = 1;
        }
        let last = v.iter().rposition(|&c| !whitespace(c)).unwrap_or(0);
        let mut breaks = Vec::new();
        let (mut text, mut escaped) = (false, false);
        for (i, &c) in v.iter().enumerate().take(last) {
            if whitespace(c) && text && !escaped {
                breaks.push(i);
            }
            text |= !whitespace(c);
            escaped = c == b'\\' && !escaped;
        }
        let mut breaks = breaks.into_iter().peekable();
        let mut start = 0;
        while used + v.len() - start > limit {
            let text_start = start
                + v[start..]
                    .iter()
                    .position(|&c| !whitespace(c))
                    .unwrap_or(v.len() - start);
            while breaks.peek().is_some_and(|&next| next <= text_start) {
                breaks.next();
            }
            let mut chosen = breaks.next();
            while breaks
                .peek()
                .is_some_and(|&next| used + next - start <= limit)
            {
                chosen = breaks.next();
            }
            let Some(next) = chosen else { break };
            longest = longest.max(used + next - start);
            size = size.saturating_add(2);
            start = next;
            used = 0;
        }
        (size, longest.max(used + v.len() - start))
    }

    fn check_header(header: &Header, line_limit: usize) {
        if let Ok(bytes) = assert_write(header) {
            for line in bytes.split(|&c| c == b'\n') {
                let line = line.strip_suffix(b"\r").unwrap_or(line);
                assert!(line.len() <= line_limit);
                assert!(line.is_empty() || line.iter().any(|c| !matches!(c, b' ' | b'\t')));
            }
        }
    }

    /// Checks header framing, allocation limits, unread bodies and field writers.
    pub fn check_message(data: &[u8]) {
        let unlimited = decode_chunks(
            &mut Stream::new(Head::new()),
            chunks(data, &[1, 7, 64]),
            |stream| {
                assert_eq!(stream.held(), 0);
                assert!(stream.allocated() <= 2 * MAX_HEADER_BYTES);
            },
        );
        let limited = decode_chunks(
            &mut Stream::new(Head::with_limit(64)),
            chunks(data, &[1, 7, 64]),
            |stream| {
                assert_eq!(stream.held(), 0);
                assert!(stream.allocated() <= 128);
            },
        );
        if find_end(data, 0).map_or(data.len() < 64, |(_, end)| end <= 64) {
            assert_eq!(limited, unlimited);
        } else {
            assert_eq!(limited, (vec![], Some(Fail::Protocol(Error::TooLarge))));
        }
        let mut body = Header::default().to_bytes().unwrap();
        body.extend_from_slice(data.get(..4096).unwrap_or(data));
        assert_eq!(
            decode_chunks(
                &mut Stream::new(Head::with_limit(64)),
                chunks(&body, &[1, 7, 64]),
                |stream| {
                    assert_eq!(stream.held(), 0);
                    assert!(stream.allocated() <= 128);
                }
            ),
            (vec![Ok(Header::default())], None)
        );
        if let Ok(value) = Header::parse(data) {
            let _ = assert_write(&value);
        }
        let (items, failure) = decode_all(Head::new, data);
        let (header, body) = match split_message(data) {
            Ok(parts) => parts,
            Err(error) => {
                assert!(items == [Err(error)] || failure == Some(Fail::Protocol(error)));
                return;
            }
        };
        assert_eq!(
            (items, failure),
            (
                if data.is_empty() {
                    vec![]
                } else {
                    vec![Ok(header.clone())]
                },
                None
            )
        );
        if !data.is_empty() {
            let mut stream = Stream::with_buffer(Head::new(), data.len());
            assert_eq!(stream.push(data), data.len());
            stream.end();
            assert_eq!(stream.next(), Some(Ok(Ok(header.clone()))));
            assert_eq!(stream.unread(), body);
        }
        check_header(&header, MAX_LINE_BYTES);
        if let Err(Error::Unwritable) = header.to_bytes() {
            let sizes: Vec<_> = header
                .fields
                .iter()
                .map(|f| folded_size(&f.name, &f.value))
                .collect();
            assert!(
                header.fields.iter().any(|f| f.value.contains(is_control))
                    || header.fields.len() > MAX_FIELDS
                    || sizes
                        .iter()
                        .fold(2usize, |n, (size, _)| n.saturating_add(*size))
                        > MAX_HEADER_BYTES
                    || sizes.iter().any(|(_, line)| *line > MAX_LINE_BYTES)
            );
            let mut rendered = Vec::new();
            for field in &header.fields {
                fold(&mut rendered, &field.name, field.value.as_bytes());
            }
            assert!(
                header
                    .fields
                    .iter()
                    .any(|field| field.value.contains(is_control))
                    || header.fields.len() > MAX_FIELDS
                    || rendered.len().saturating_add(2) > MAX_HEADER_BYTES
                    || rendered
                        .split(|&c| c == b'\n')
                        .any(|line| line.len() > MAX_LINE_BYTES + 1)
            );
        }
        for field in &header.fields {
            check_value(&field.value);
        }
    }

    /// Checks structured field codecs and independent writer size bounds.
    pub fn check_value(value: &str) {
        decode_text(value);
        let bytes = value.as_bytes();
        if let Ok(value) = Mailbox::parse(bytes) {
            let _ = assert_write(&value);
        }
        if let Ok(value) = Address::parse(bytes) {
            let _ = assert_write(&value);
        }
        if let Ok(value) = AddressList::parse(bytes) {
            let _ = assert_write(&value);
        }
        if let Ok(value) = DateTime::parse(bytes) {
            let _ = assert_write(&value);
        }
        if let Ok(value) = MessageId::parse(bytes) {
            let _ = assert_write(&value);
        }
        if let Ok(value) = MessageIds::parse(bytes) {
            let _ = assert_write(&value);
        }
        if let Ok(value) = EncodedText::parse(bytes) {
            let _ = assert_write(&value);
        }
        let encoded = EncodedText(value.into());
        let result = assert_write(&encoded);
        if !value.contains(['\0', '\r', '\n']) && encoded_size(value) <= MAX_VALUE_BYTES {
            assert!(result.is_ok(), "{value:?}");
        }
        if !value.contains(['\0', '\r', '\n']) && encoded_text(value).len() <= MAX_VALUE_BYTES {
            assert!(result.is_ok(), "{value:?}");
        }
        if let Ok(bytes) = result {
            let text = String::from_utf8(bytes).unwrap();
            assert_eq!(decode_text(&text), value);
            let mut header = Header::default();
            header.push("Subject", &text);
            check_header(&header, ENCODED_LINE_LEN);
        }
        if let Ok(list) = parse_address_list(value) {
            let list = AddressList(list);
            if let Err(Error::Unwritable) = assert_write(&list) {
                assert!(
                    value.contains(is_control)
                        || value.contains('\\')
                        || address_list_size(&list.0) > MAX_VALUE_BYTES,
                    "{value:?}"
                );
                assert!(
                    value.contains(is_control)
                        || value.contains('\\')
                        || render_address_list(&list.0) == Err(Error::TooLarge),
                    "{value:?}"
                );
            }
        }
        if let Ok(ids) = parse_message_ids(value) {
            let ids = MessageIds(ids);
            if let Err(Error::Unwritable) = assert_write(&ids) {
                let parts: Result<Vec<_>, _> = ids.0.iter().map(Wire::to_bytes).collect();
                assert!(
                    parts.is_err()
                        || ids.0.len() > MAX_MESSAGE_IDS
                        || parts
                            .unwrap()
                            .iter()
                            .fold(ids.0.len().saturating_sub(1), |n, b| n
                                .saturating_add(b.len()))
                            > MAX_VALUE_BYTES,
                    "{value:?}"
                );
                assert!(
                    ids.0.iter().any(|id| id.to_bytes().is_err())
                        || ids.0.len() > MAX_MESSAGE_IDS
                        || render_message_ids(&ids.0) == Err(Error::TooLarge),
                    "{value:?}"
                );
            }
        }
        let mut header = Header::default();
        header.push("Subject", value);
        check_header(&header, MAX_LINE_BYTES);
    }
}

