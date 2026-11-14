//! WHOIS: reading and writing queries and responses, with no I/O.
//!
//! `Query` and `Response` implement `Wire`. `Queries` decodes lines and
//! `CollectedResponses` collects a reply through EOF. There is no lookup
//! session, referral-following client, registry server layer, or live transport.
//!
//! WHOIS is how people and tools look up who holds a domain name, an IP
//! block or an AS number. A client connects to a server over TCP, on port
//! 43, and sends one line of text: the query, ended by CR LF. The server
//! answers with free text and closes the connection, and the close is the
//! only sign the answer is over. This module follows RFC 3912.
//!
//! RFC 3912 leaves query contents to the registry. Queries preserve that
//! text without interpreting flags. Answers are mostly lines of
//! `Key: value`, with comment lines, blank lines between objects, and
//! values that go on over more lines. A [`FieldReader`] reads that layout
//! into [`Field`]s, and [`Referral::from_field`] finds where a thin answer
//! says to ask next: IANA's `refer:`, a registry's
//! `Registrar WHOIS Server:`, and ARIN's `ReferralServer:`.
//!
//! A world that plays a WHOIS server pushes query lines into
//! [`Stream<Queries>`](fictionet::stdlib::codec::Stream), writes a [`Response`], and
//! closes the connection. Query lines accept CRLF and bare LF. A client
//! collects replies with [`Stream<CollectedResponses>`](fictionet::stdlib::codec::Stream) and
//! calls `end` at connection close. The resulting [`CollectedResponse`]
//! preserves the truncation flag. Names, owners, and referrals belong to
//! world code.
//!
//! A query line longer than [`MAX_QUERY`] is an error, and the
//! decoder skips it and goes on to the next line. A response is held to
//! [`MAX_RESPONSE`] bytes, and bytes past that are dropped. Writers return
//! an [`Error`] rather than write bytes a reader
//! would refuse or read back as something else.
//!
//! ```
//! use fictionet::stdlib::codec::{Stream, Wire, pump};
//! use fictionet::stdlib::protocols::whois::{CollectedResponses, Field, Query, Queries, ReferralKind, Response};
//!
//! // A client asks the RIPE database about an address, with two flags.
//! let query = Query::new("-B -T inetnum 193.0.0.1").unwrap();
//! assert_eq!(query.to_bytes().unwrap(), b"-B -T inetnum 193.0.0.1\r\n");
//!
//! // A registry reads a query for a name.
//! let mut decoder = Stream::new(Queries::new());
//! let bytes = b"example.com\r\n";
//! assert_eq!(decoder.push(bytes), bytes.len());
//! let got = decoder.next().unwrap().unwrap().unwrap();
//! assert_eq!(got.as_str(), "example.com");
//!
//! // It answers with two fields, then closes the connection.
//! let fields = [
//!     Field::new(0, "Domain Name", "EXAMPLE.COM"),
//!     Field::new(0, "Registrar WHOIS Server", "whois.registrar.example"),
//! ];
//! let response = Response::from_fields(&fields).unwrap();
//! assert_eq!(
//!     response.as_bytes(),
//!     b"Domain Name: EXAMPLE.COM\r\nRegistrar WHOIS Server: whois.registrar.example\r\n"
//! );
//!
//! // The client reads until the close, then finds where to ask next.
//! let mut reader = Stream::new(CollectedResponses::new());
//! pump(&mut reader, response.as_bytes(), |_| unreachable!()).unwrap();
//! reader.end();
//! let collected = reader.next().unwrap().unwrap();
//! assert!(!collected.truncated);
//! let response = collected.response;
//! assert_eq!(response.fields().unwrap(), fields);
//! let referral = response.referral().unwrap();
//! assert_eq!(referral.kind, ReferralKind::RegistrarWhoisServer);
//! assert_eq!(referral.host, "whois.registrar.example");
//! assert_eq!(referral.port, 43);
//! ```

use fictionet::stdlib::codec::{self, Decode, Step, Wire};
use std::borrow::Cow;

/// The TCP port WHOIS servers listen on.
pub const PORT: u16 = 43;
/// The longest query line, in bytes, not counting its CR LF.
pub const MAX_QUERY: usize = 1024;
/// The longest response retained by [`CollectedResponses`] or held by [`Response`].
pub const MAX_RESPONSE: usize = 1 << 20;
/// Input buffer capacity for [`CollectedResponses`], independent of its retained byte limit.
pub const RESPONSE_WINDOW: usize = 4096;
/// The most fields [`parse_fields`] reads and [`Response::from_fields`] writes.
pub const MAX_FIELDS: usize = 10_000;
/// The longest key, in bytes, a line may have to be read as a field.
pub const MAX_KEY: usize = 128;
/// The longest host name, in bytes, a referral may name.
pub const MAX_HOST: usize = 253;
/// How deep [`Response::from_fields`] indents the second and later lines of a
/// value.
pub const CONTINUATION_INDENT: &str = "        ";

/// Why a query line or a response could not be read or written.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Error {
    /// The query line was longer than [`MAX_QUERY`] bytes.
    QueryTooLong,
    /// The query line was not UTF-8.
    NotUtf8,
    /// The query line held a control character other than a tab, such as
    /// a CR on its own. The value is the character.
    Control(char),
    /// The query line was not terminated.
    Incomplete,
    /// Bytes followed the query line.
    Trailing,
    /// A key, value, block order, or referral would change when read back.
    /// Keys must be nonempty, at most [`MAX_KEY`] bytes, and have no colon,
    /// control character, outer whitespace, or leading `%`, `#`, `>` or `+`.
    /// Value lines must have no outer whitespace or controls other than tabs.
    /// An empty first value line cannot precede continuation lines. Blocks
    /// start at zero and advance by at most one. Referral hosts must follow
    /// [`Referral::to_field`]'s rules, and ports must be nonzero.
    Unwritable,
    /// More than [`MAX_FIELDS`] fields to write, or more than
    /// [`MAX_RESPONSE`] bytes in a response.
    ResponseTooLong,
    /// A response held more than [`MAX_FIELDS`] fields.
    TooManyFields,
}

fictionet::error_display!(Error, f, {
    Error::QueryTooLong => write!(f, "a query line longer than {MAX_QUERY} bytes"),
    Error::NotUtf8 => f.write_str("a query line that is not UTF-8"),
    Error::Control(c) => {
        write!(f, "control character {:#x} in a query line", u32::from(*c))
    }
    Error::Incomplete => f.write_str("incomplete WHOIS query"),
    Error::Trailing => f.write_str("bytes after WHOIS query"),
    Error::Unwritable => f.write_str("value cannot be written without changing it"),
    Error::ResponseTooLong => f.write_str("more than one WHOIS response may hold"),
    Error::TooManyFields => write!(f, "more than {MAX_FIELDS} fields"),
});

/// One query: the text of the line a client sends, without its CR LF. It
/// is at most [`MAX_QUERY`] bytes and holds no control characters but
/// tabs. It may be empty, which most servers answer with help text.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Query {
    text: String,
}

impl Query {
    /// A query with this text. It is an error if the text is longer than
    /// [`MAX_QUERY`] bytes or holds a control character other than a tab.
    pub fn new(text: &str) -> Result<Query, Error> {
        check_query(text)?;
        Ok(Query {
            text: text.to_string(),
        })
    }

    /// Reads a query line: the bytes before its line ending, with no CR
    /// or LF at the end.
    fn parse_line(line: &[u8]) -> Result<Query, Error> {
        if line.len() > MAX_QUERY {
            return Err(Error::QueryTooLong);
        }
        let text = std::str::from_utf8(line).map_err(|_| Error::NotUtf8)?;
        Query::new(text)
    }

    /// The query's text, as sent.
    pub fn as_str(&self) -> &str {
        &self.text
    }
}

fn check_query(text: &str) -> Result<(), Error> {
    if text.len() > MAX_QUERY {
        return Err(Error::QueryTooLong);
    }
    match text.chars().find(|&c| c.is_control() && c != '\t') {
        Some(c) => Err(Error::Control(c)),
        None => Ok(()),
    }
}

/// A server's answer: free text, at most [`MAX_RESPONSE`] bytes. Nothing
/// in it marks its end. The server closes the connection after it.
#[derive(Clone, Debug, PartialEq, Eq, Hash, Default)]
pub struct Response {
    bytes: Vec<u8>,
}

impl Response {
    /// A response of these bytes, sent as they are. It is an error if
    /// there are more than [`MAX_RESPONSE`].
    pub fn new(bytes: &[u8]) -> Result<Response, Error> {
        if bytes.len() > MAX_RESPONSE {
            return Err(Error::ResponseTooLong);
        }
        Ok(Response {
            bytes: bytes.to_vec(),
        })
    }

    /// Builds a response of `Key: value` lines ended by CRLF, with a blank
    /// line between blocks. Continuations use [`CONTINUATION_INDENT`];
    /// empty continuation lines use `+`. Refuses fields that would change
    /// when read back, unordered blocks, and limits above [`MAX_FIELDS`]
    /// or [`MAX_RESPONSE`]. Keys must be nonempty, at most [`MAX_KEY`]
    /// bytes, without colons, controls, or outer whitespace. They must not
    /// begin with `%`, `#`, `>`, or `+`. Value lines must have no outer
    /// whitespace or controls other than tabs. An empty first value line
    /// cannot precede continuation lines. Blocks start at zero and advance
    /// by at most one.
    pub fn from_fields(fields: &[Field]) -> Result<Response, Error> {
        if fields.len() > MAX_FIELDS {
            return Err(Error::ResponseTooLong);
        }
        let mut out = String::new();
        let mut block = 0usize;
        for (i, f) in fields.iter().enumerate() {
            let next_block = block.checked_add(1).ok_or(Error::Unwritable)?;
            if (i == 0 && f.block != 0) || (f.block != block && f.block != next_block) {
                return Err(Error::Unwritable);
            }
            check_key(&f.key)?;
            // Bound the work before splitting the value into lines.
            if f.value.len() > MAX_RESPONSE {
                return Err(Error::ResponseTooLong);
            }
            let mut lines = f.value.split('\n');
            let first = lines.next().unwrap_or("");
            if first.is_empty() && f.value.contains('\n') {
                return Err(Error::Unwritable);
            }
            // The exact bytes this field adds: a blank line before a new
            // block, the key line, and each further line.
            let mut need = f.key.len() + 3;
            if f.block != block {
                need += 2;
            }
            if !first.is_empty() {
                need += first.len() + 1;
            }
            for (i, line) in f.value.split('\n').enumerate() {
                if trim(line) != line || line.chars().any(|c| c.is_control() && c != '\t') {
                    return Err(Error::Unwritable);
                }
                if i > 0 {
                    let extra = if line.is_empty() {
                        3
                    } else {
                        CONTINUATION_INDENT.len() + line.len() + 2
                    };
                    need = need.checked_add(extra).ok_or(Error::ResponseTooLong)?;
                }
            }
            if out.len().saturating_add(need) > MAX_RESPONSE {
                return Err(Error::ResponseTooLong);
            }
            if f.block != block {
                out.push_str("\r\n");
                block = f.block;
            }
            out.push_str(&f.key);
            out.push(':');
            if !first.is_empty() {
                out.push(' ');
                out.push_str(first);
            }
            out.push_str("\r\n");
            for line in lines {
                if line.is_empty() {
                    out.push('+');
                } else {
                    out.push_str(CONTINUATION_INDENT);
                    out.push_str(line);
                }
                out.push_str("\r\n");
            }
        }
        Ok(Response {
            bytes: out.into_bytes(),
        })
    }

    /// The bytes a server sends before it closes the connection.
    pub fn as_bytes(&self) -> &[u8] {
        &self.bytes
    }

    /// The response as text. Bytes that are not UTF-8 become U+FFFD, since
    /// some servers still answer in Latin-1.
    pub fn text(&self) -> Cow<'_, str> {
        String::from_utf8_lossy(&self.bytes)
    }

    /// The fields of the response, read by [`parse_fields`].
    pub fn fields(&self) -> Result<Vec<Field>, Error> {
        parse_fields(&self.text())
    }

    /// The first referral in the response, if it has one. See
    /// [`Referral::from_field`].
    pub fn referral(&self) -> Option<Referral> {
        FieldReader::new(&self.text()).find_map(|f| Referral::from_field(&f))
    }
}

/// One `Key: value` field of a response.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Field {
    /// Which object the field is in, counting from 0. Objects are split by
    /// blank lines, as in the RIPE database's answers.
    pub block: usize,
    /// The text before the colon, without space at either end.
    pub key: String,
    /// The text after the colon, without space at either end. Each
    /// continuation line adds its own text, after a LF unless the value is
    /// still empty. So a key line with nothing after the colon takes its
    /// value from the lines after it.
    pub value: String,
}

impl Field {
    /// A field with this block, key and value.
    pub fn new(block: usize, key: &str, value: &str) -> Field {
        Field {
            block,
            key: key.to_string(),
            value: value.to_string(),
        }
    }

    /// Whether the key is `key`, ignoring ASCII case.
    pub fn key_is(&self, key: &str) -> bool {
        self.key.eq_ignore_ascii_case(key)
    }
}

/// Reads the `Key: value` layout most WHOIS servers answer with, one
/// field at a time. Lines end at LF, with a CR before it dropped.
///
/// - A line holding only spaces and tabs ends a field and, after one or
///   more fields, the block.
/// - A line that starts with `+`, or is indented deeper than the key line
///   of the field before it, goes on with that field's value. The RIPE
///   database writes values this way. Verisign indents every key by three
///   spaces, so a line indented as deep as the key is a new line.
/// - A line that starts with `%`, `#` or `>>>`, after its indent, is a
///   comment.
/// - A line is a field if the text before its first colon is a key: at
///   most [`MAX_KEY`] bytes, no control characters but tabs, and not
///   starting with `+`. The colon must be followed by a space, a tab or
///   the line's end, unless the key is an RPSL name (RFC 2622, section
///   2), such as `origin` in `origin:AS3333`, and the colon is not
///   followed by `//`, as in a URL.
/// - Any other line is free text and is skipped.
#[derive(Clone, Debug)]
pub struct FieldReader<'a> {
    lines: std::str::Split<'a, char>,
    block: usize,
    block_has_field: bool,
    /// The field being read, and how deep its key line was indented.
    pending: Option<(Field, usize)>,
}

impl<'a> FieldReader<'a> {
    /// A reader of the fields of `text`.
    pub fn new(text: &'a str) -> FieldReader<'a> {
        FieldReader {
            lines: text.split('\n'),
            block: 0,
            block_has_field: false,
            pending: None,
        }
    }
}

impl Iterator for FieldReader<'_> {
    type Item = Field;

    fn next(&mut self) -> Option<Field> {
        loop {
            let Some(raw) = self.lines.next() else {
                return self.pending.take().map(|(f, _)| f);
            };
            let line = raw.strip_suffix('\r').unwrap_or(raw);
            let indent = line.len() - line.trim_start_matches([' ', '\t']).len();
            let body = &line[indent..];
            if body.is_empty() {
                if self.block_has_field {
                    self.block = self.block.saturating_add(1);
                    self.block_has_field = false;
                }
                match self.pending.take() {
                    Some((f, _)) => return Some(f),
                    None => continue,
                }
            }
            if let Some((field, key_indent)) = &mut self.pending {
                let more = if let Some(rest) = line.strip_prefix('+') {
                    Some(trim(rest))
                } else if indent > *key_indent {
                    Some(trim(body))
                } else {
                    None
                };
                if let Some(more) = more {
                    if !field.value.is_empty() {
                        field.value.push('\n');
                    }
                    field.value.push_str(more);
                    continue;
                }
            }
            let finished = self.pending.take().map(|(f, _)| f);
            if !is_comment(body)
                && let Some((key, value)) = key_line(body)
            {
                let field = Field {
                    block: self.block,
                    key: key.to_string(),
                    value: value.to_string(),
                };
                self.pending = Some((field, indent));
                self.block_has_field = true;
            }
            if finished.is_some() {
                return finished;
            }
        }
    }
}

fn is_comment(body: &str) -> bool {
    body.starts_with('%') || body.starts_with('#') || body.starts_with(">>>")
}

/// The key and value of a line with its indent taken off, if it is a
/// field. The key is the text before the first colon.
fn key_line(body: &str) -> Option<(&str, &str)> {
    let colon = body.find(':')?;
    let key = trim(&body[..colon]);
    let rest = &body[colon + 1..];
    let ok = !key.is_empty()
        && key.len() <= MAX_KEY
        && !key.starts_with('+')
        && !key.chars().any(|c| c.is_control() && c != '\t');
    // A colon followed by a space, a tab or the end ends any key. Any
    // other colon ends only an RPSL name, and not before `//`, so a URL
    // at the start of a line stays free text.
    let delimited = rest.is_empty()
        || rest.starts_with([' ', '\t'])
        || (is_rpsl_name(key) && !rest.starts_with("//"));
    if !ok || !delimited {
        return None;
    }
    Some((key, trim(rest)))
}

/// Whether `s` is an RPSL name (RFC 2622, section 2): ASCII letters,
/// digits, `_` and `-`, starting with a letter and ending with a letter or
/// a digit.
fn is_rpsl_name(s: &str) -> bool {
    let b = s.as_bytes();
    matches!(b.first(), Some(c) if c.is_ascii_alphabetic())
        && matches!(b.last(), Some(c) if c.is_ascii_alphanumeric())
        && b.iter()
            .all(|&c| c.is_ascii_alphanumeric() || c == b'_' || c == b'-')
}

/// Takes spaces and tabs off both ends.
fn trim(s: &str) -> &str {
    s.trim_matches([' ', '\t'])
}

/// The fields of `text`, read by a [`FieldReader`]. It is an error if
/// there are more than [`MAX_FIELDS`].
pub fn parse_fields(text: &str) -> Result<Vec<Field>, Error> {
    let mut out = Vec::new();
    for f in FieldReader::new(text) {
        if out.len() >= MAX_FIELDS {
            return Err(Error::TooManyFields);
        }
        out.push(f);
    }
    Ok(out)
}

fn check_key(key: &str) -> Result<(), Error> {
    let ok = !key.is_empty()
        && key.len() <= MAX_KEY
        && trim(key) == key
        && !key.contains(':')
        && !key.chars().any(char::is_control)
        && !key.starts_with(['%', '#', '>', '+']);
    if ok { Ok(()) } else { Err(Error::Unwritable) }
}

/// Which field a referral came from.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum ReferralKind {
    /// `refer:`, as IANA answers, naming the registry to ask.
    Refer,
    /// `Registrar WHOIS Server:`, as a thin registry such as Verisign
    /// answers, naming the registrar to ask.
    RegistrarWhoisServer,
    /// `ReferralServer:`, as ARIN answers, naming another regional
    /// registry, usually as `whois://host`.
    ReferralServer,
}

impl ReferralKind {
    /// The key of the field this kind of referral is written as.
    pub fn key(self) -> &'static str {
        match self {
            ReferralKind::Refer => "refer",
            ReferralKind::RegistrarWhoisServer => "Registrar WHOIS Server",
            ReferralKind::ReferralServer => "ReferralServer",
        }
    }

    /// The kind of referral a field's key gives, ignoring ASCII case.
    pub fn from_key(key: &str) -> Option<ReferralKind> {
        [
            ReferralKind::Refer,
            ReferralKind::RegistrarWhoisServer,
            ReferralKind::ReferralServer,
        ]
        .into_iter()
        .find(|k| key.eq_ignore_ascii_case(k.key()))
    }
}

/// Where a response says to ask next.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Referral {
    /// The field it came from.
    pub kind: ReferralKind,
    /// The server's host name or address, in lowercase. An IPv6 address
    /// is held without its brackets.
    pub host: String,
    /// The server's port: [`PORT`] unless the referral names another.
    pub port: u16,
}

impl Referral {
    /// The referral in a field, if the field is one. The value may be a
    /// host, a host and port (`host:4343`), or either after `whois://`.
    /// An IPv6 address is written in brackets, as in `[2001:db8::1]:4343`,
    /// or bare with no port.
    /// A trailing `/` is dropped. Values with another scheme, such as
    /// ARIN's `rwhois://` or a web address, are not WHOIS referrals and
    /// give `None`. So does an empty value, which some registries send
    /// when there is no registrar server. A client that follows referrals
    /// should stop after a few, and when one names the server it just
    /// asked.
    pub fn from_field(field: &Field) -> Option<Referral> {
        let kind = ReferralKind::from_key(&field.key)?;
        let v = trim(&field.value);
        let v = match v.get(..8) {
            Some(s) if s.eq_ignore_ascii_case("whois://") => &v[8..],
            _ if v.contains("://") => return None,
            _ => v,
        };
        let v = v.strip_suffix('/').unwrap_or(v);
        let (host, port) = if let Some(rest) = v.strip_prefix('[') {
            // An IPv6 address in brackets (RFC 3986, section 3.2.2).
            let (h, after) = rest.split_once(']')?;
            if !h.contains(':') {
                return None;
            }
            match after {
                "" => (h, PORT),
                _ => (h, parse_port(after.strip_prefix(':')?)?),
            }
        } else if v.matches(':').count() > 1 {
            // An IPv6 address without brackets, which has no port.
            (v, PORT)
        } else {
            match v.split_once(':') {
                Some((h, p)) => (h, parse_port(p)?),
                None => (v, PORT),
            }
        };
        if host.len() > MAX_HOST {
            return None;
        }
        let host = host.to_ascii_lowercase();
        check_host(&host).ok()?;
        Some(Referral { kind, host, port })
    }

    /// The field that names this referral, in block `block`: the host, in
    /// brackets if it is an IPv6 address, or the host and port when the
    /// port is not [`PORT`], after `whois://`
    /// for [`ReferralKind::ReferralServer`] as ARIN writes it.
    /// [`Referral::from_field`] reads it back as the same referral.
    /// Refuses port zero, hosts above [`MAX_HOST`], and hosts that are not
    /// lowercase IPv6 addresses or ASCII names. Name labels
    /// must have 1 to 63 letters, digits, hyphens, or underscores, with
    /// no leading hyphen. A final dot is allowed.
    pub fn to_field(&self, block: usize) -> Result<Field, Error> {
        check_host(&self.host)?;
        if self.port == 0 {
            return Err(Error::Unwritable);
        }
        let mut value = String::new();
        if self.kind == ReferralKind::ReferralServer {
            value.push_str("whois://");
        }
        if self.host.contains(':') {
            value.push('[');
            value.push_str(&self.host);
            value.push(']');
        } else {
            value.push_str(&self.host);
        }
        if self.port != PORT {
            value.push(':');
            value.push_str(&self.port.to_string());
        }
        Ok(Field {
            block,
            key: self.kind.key().to_string(),
            value,
        })
    }
}

/// The first referral among `fields`, if there is one.
pub fn find_referral(fields: &[Field]) -> Option<Referral> {
    fields.iter().find_map(Referral::from_field)
}

/// A port of 1 to 65535, written in at most five digits.
fn parse_port(p: &str) -> Option<u16> {
    if p.is_empty() || p.len() > 5 || !p.bytes().all(|b| b.is_ascii_digit()) {
        return None;
    }
    p.parse::<u16>().ok().filter(|&n| n != 0)
}

fn check_host(host: &str) -> Result<(), Error> {
    if host.is_empty() || host.len() > MAX_HOST || host.bytes().any(|b| b.is_ascii_uppercase()) {
        return Err(Error::Unwritable);
    }
    if host.contains(':') {
        return match host.parse::<std::net::Ipv6Addr>() {
            Ok(_) => Ok(()),
            Err(_) => Err(Error::Unwritable),
        };
    }
    // Labels of 1 to 63 bytes (RFC 1035, section 2.3.4), and a dot at the
    // end for the root.
    let name = host.strip_suffix('.').unwrap_or(host);
    let ok = !host.starts_with('-')
        && name.split('.').all(|l| !l.is_empty() && l.len() <= 63)
        && host.bytes().all(|b| {
            b.is_ascii_lowercase() || b.is_ascii_digit() || matches!(b, b'.' | b'-' | b'_')
        });
    if ok { Ok(()) } else { Err(Error::Unwritable) }
}

impl Wire for Query {
    type ParseError = Error;
    type WriteError = Error;

    /// Reads one UTF-8 query with CRLF or bare LF. Refuses invalid UTF-8,
    /// control characters other than tabs, more than [`MAX_QUERY`] content
    /// bytes, incomplete input, and trailing bytes.
    fn parse(bytes: &[u8]) -> Result<Self, Self::ParseError> {
        let mut decoder = Queries::new();
        match decoder.decode(bytes, true).map_err(|_| Error::Incomplete)? {
            Step::Item(query, used) if used == bytes.len() => query,
            Step::Item(Err(e), _) => Err(e),
            Step::Item(_, _) => Err(Error::Trailing),
            _ => Err(Error::Incomplete),
        }
    }

    /// Appends a query with CRLF. Refuses text over [`MAX_QUERY`] bytes
    /// or control characters other than tabs. Leaves `out` unchanged on error.
    fn write(&self, out: &mut Vec<u8>) -> Result<(), Error> {
        check_query(&self.text)?;
        out.extend_from_slice(self.text.as_bytes());
        out.extend_from_slice(b"\r\n");
        Ok(())
    }
}

impl Wire for Response {
    type ParseError = Error;
    type WriteError = Error;

    /// Reads a complete response, refusing more than [`MAX_RESPONSE`]
    /// bytes. All byte values are accepted; no line terminator is stripped.
    fn parse(bytes: &[u8]) -> Result<Self, Error> {
        Self::new(bytes)
    }

    /// Appends response bytes unchanged, refusing an oversized response
    /// before changing `out`.
    fn write(&self, out: &mut Vec<u8>) -> Result<(), Error> {
        if self.bytes.len() > MAX_RESPONSE {
            return Err(Error::ResponseTooLong);
        }
        out.extend_from_slice(&self.bytes);
        Ok(())
    }
}

/// Reads one query per item with [`fictionet::stdlib::codec::Lines`].
///
/// CRLF and bare LF are accepted. Content is
/// bounded by [`MAX_QUERY`]. Bad and overlong lines are error items; an
/// unfinished line at EOF is a terminal [`codec::LineError::Unterminated`].
/// Persistent connections may send several query lines.
pub struct Queries {
    lines: codec::Lines,
}

impl core::fmt::Debug for Queries {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_struct("Queries").finish_non_exhaustive()
    }
}
impl Queries {
    /// Creates a reader with a capacity of [`MAX_QUERY`] plus two bytes.
    pub fn new() -> Self {
        Self {
            lines: codec::Lines::new(MAX_QUERY, codec::Ending::LfOrCrlf),
        }
    }
}
impl Default for Queries {
    fn default() -> Self {
        Self::new()
    }
}
impl Decode for Queries {
    type Item = Result<Query, Error>;
    type Error = codec::LineError;
    const NAME: &'static str = "WHOIS queries";

    fn capacity(&self) -> usize {
        self.lines.capacity()
    }

    fn decode(&mut self, input: &[u8], eof: bool) -> Result<Step<Self::Item>, Self::Error> {
        let step = self
            .lines
            .decode(input, eof)
            .unwrap_or_else(|never| match never {});
        Ok(match step {
            Step::Item(Ok(line), n) => Step::Item(Query::parse_line(&line), n),
            Step::Item(Err(codec::LineError::TooLong { .. }), n) => {
                Step::Item(Err(Error::QueryTooLong), n)
            }
            Step::Item(Err(e), _) => return Err(e),
            Step::Skip(n) => Step::Skip(n),
            Step::Need => Step::Need,
            Step::End => Step::End,
        })
    }
}

/// A response produced at EOF, including whether excess bytes were dropped.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CollectedResponse {
    /// The first bytes of the response, up to the collector's limit.
    pub response: Response,
    /// True only if at least one byte beyond the limit was received.
    pub truncated: bool,
}

/// Collects one response at EOF under a byte limit.
///
/// Free text has no line framing or terminator requirement. Excess bytes
/// are consumed without retaining them. The truncation flag is false
/// at exactly the limit.
/// Input capacity is [`RESPONSE_WINDOW`]; retained state is bounded by the byte limit.
#[derive(Clone, Debug)]
pub struct CollectedResponses {
    limit: usize,
    bytes: Vec<u8>,
    truncated: bool,
    taken: bool,
}

impl CollectedResponses {
    /// Creates a collector that keeps at most [`MAX_RESPONSE`] bytes.
    pub fn new() -> Self {
        Self::with_limit(MAX_RESPONSE)
    }

    /// Sets the retained byte limit, clamped to [`MAX_RESPONSE`].
    /// Zero keeps no bytes and still produces a response at EOF.
    pub fn with_limit(limit: usize) -> Self {
        Self {
            limit: limit.min(MAX_RESPONSE),
            bytes: Vec::new(),
            truncated: false,
            taken: false,
        }
    }

    /// The maximum number of retained response bytes.
    pub fn limit(&self) -> usize {
        self.limit
    }
}
impl Default for CollectedResponses {
    fn default() -> Self {
        Self::new()
    }
}
impl Decode for CollectedResponses {
    type Item = CollectedResponse;
    type Error = core::convert::Infallible;
    const NAME: &'static str = "WHOIS response";

    fn capacity(&self) -> usize {
        RESPONSE_WINDOW
    }
    fn held(&self) -> usize {
        self.bytes.len()
    }

    fn decode(&mut self, input: &[u8], eof: bool) -> Result<Step<Self::Item>, Self::Error> {
        if self.taken {
            return Ok(Step::End);
        }
        let n = input.len().min(self.limit.saturating_sub(self.bytes.len()));
        self.bytes
            .extend_from_slice(input.get(..n).unwrap_or_default());
        self.truncated |= n < input.len();
        if eof {
            self.taken = true;
            return Ok(Step::Item(
                CollectedResponse {
                    response: Response {
                        bytes: core::mem::take(&mut self.bytes),
                    },
                    truncated: self.truncated,
                },
                input.len(),
            ));
        }
        Ok(if input.is_empty() {
            Step::Need
        } else {
            Step::Skip(input.len())
        })
    }
}

