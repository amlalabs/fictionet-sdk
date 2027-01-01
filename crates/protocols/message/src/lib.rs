#![no_std]
//! Internet messages and MIME. Parse once with [`Message::parse`]. Keep
//! [`Message::raw`] for storage and signatures. Interpret fields on demand.
//! [`Draft`] writes new mail. It never uses a decoded string as a raw field.
//! Filenames are untrusted display text. Never use them as paths.

extern crate alloc;
mod address;
mod date;
mod encoding;
mod mime;
mod write;

pub use address::{Address, Mailbox, addresses, message_ids};
use alloc::{string::String, vec::Vec};
pub use date::Date;
pub use encoding::{Transfer, decode_words, encode_words};
pub use mime::Media;
pub use write::{Content, Draft, Part};

/// Bounds on a whole parse, including enclosed messages.
#[derive(Clone, Copy, Debug)]
pub struct Limits {
    /// Raw octets, 25 MiB by default.
    pub bytes: usize,
    /// Header octets across the tree, 256 KiB by default.
    pub headers: usize,
    /// Header line octets excluding CRLF, 8192 by default.
    pub line: usize,
    /// Entities including the root, 1024 by default.
    pub parts: usize,
    /// Levels below the root, 24 by default. Never more than 64.
    pub depth: usize,
}

impl Default for Limits {
    fn default() -> Self {
        Self {
            bytes: 25 * 1024 * 1024,
            headers: 256 * 1024,
            line: 8192,
            parts: 1024,
            depth: 24,
        }
    }
}

/// What prevented a parse or composition.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Error {
    /// The message, headers or tree exceeded a bound.
    Limit,
    /// A line is too long.
    Line,
    /// Invalid header name, value or composition.
    Header,
    /// Invalid mailbox or group.
    Address,
    /// Invalid date or time.
    Date,
    /// Invalid transfer encoding or body.
    Encoding,
    /// Invalid multipart delimiter or collision.
    Boundary,
}

impl core::fmt::Display for Error {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        write!(f, "{self:?}")
    }
}
impl core::error::Error for Error {}

/// A field including any continuation lines.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Field<'a> {
    /// Original lines including their terminators.
    pub raw: &'a [u8],
    /// Field name without trailing white space.
    pub name: &'a [u8],
    /// Bytes after the colon, excluding the final line ending.
    pub value: &'a [u8],
}

impl Field<'_> {
    /// Remove folds and trim outer ASCII whitespace. Invalid UTF-8 becomes U+FFFD.
    #[must_use]
    pub fn unfolded(&self) -> String {
        let mut bytes = Vec::new();
        for &b in self.value.trim_ascii() {
            if b != b'\r' && b != b'\n' {
                bytes.push(b);
            }
        }
        String::from_utf8_lossy(&bytes).into_owned()
    }
}

/// A message or MIME entity with byte-exact views of the original.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Message<'a> {
    /// All input octets, including any preamble and epilogue.
    pub raw: &'a [u8],
    /// Header section including the blank line when present.
    pub headers: &'a [u8],
    /// Fields in arrival order, with duplicates.
    pub fields: Vec<Field<'a>>,
    /// Original transfer-encoded body.
    pub body: &'a [u8],
    /// Content type, with the MIME default applied.
    pub media: Media,
    /// Content disposition with decoded parameters.
    pub disposition: Option<Media>,
    /// How the body was encoded.
    pub transfer: Transfer,
    /// Direct children or the single enclosed message of an identity encoding.
    pub parts: Vec<Self>,
}

fn line(bytes: &[u8]) -> (&[u8], usize) {
    let mut end = 0;
    while end < bytes.len() && bytes[end] != b'\n' {
        end += 1;
    }
    let next = end + usize::from(end < bytes.len());
    if end > 0 && bytes[end - 1] == b'\r' && next > end {
        end -= 1;
    }
    (&bytes[..end], next)
}

fn fields<'a>(raw: &'a [u8], limits: &mut Limits) -> Result<(Vec<Field<'a>>, usize), Error> {
    let mut out: Vec<Field<'a>> = Vec::new();
    let mut at = 0;
    let mut start = 0;
    let mut value = 0;
    while at < raw.len() {
        let (row, n) = line(&raw[at..]);
        if row.is_empty() {
            at += n;
            break;
        }
        if matches!(row[0], b' ' | b'\t') && !out.is_empty() {
            let Some(prev) = out.last_mut() else { break };
            prev.raw = &raw[start..at + n];
            prev.value = &raw[value..at + row.len()];
        } else {
            let Some(colon) = row.iter().position(|&b| b == b':') else {
                break;
            };
            let name = row[..colon].trim_ascii_end();
            if name.is_empty() || !name.is_ascii() {
                break;
            }
            start = at;
            value = at + colon + 1;
            out.push(Field {
                raw: &raw[at..at + n],
                name,
                value: &row[colon + 1..],
            });
        }
        if row.len() > limits.line {
            return Err(Error::Line);
        }
        at += n;
        if at > limits.headers {
            return Err(Error::Limit);
        }
    }
    limits.headers = limits.headers.checked_sub(at).ok_or(Error::Limit)?;
    Ok((out, at))
}

fn first<'a>(all: &[Field<'a>], name: &str) -> Option<Field<'a>> {
    for field in all {
        if field.name.eq_ignore_ascii_case(name.as_bytes()) {
            return Some(*field);
        }
    }
    None
}

impl<'a> Message<'a> {
    /// Read an entire stored message. Accept LF storage, obsolete fields
    /// and missing final boundaries. An invalid field starts the body.
    ///
    /// # Errors
    /// Returns a limit error if a bound is crossed.
    pub fn parse(raw: &'a [u8], mut limits: Limits) -> Result<Self, Error> {
        if raw.len() > limits.bytes {
            return Err(Error::Limit);
        }
        Self::entity(raw, &mut limits, 0, false)
    }

    /// First matching field, ignoring ASCII case.
    #[must_use]
    pub fn field(&self, name: &str) -> Option<Field<'a>> {
        first(&self.fields, name)
    }

    /// Decode transfer encoding without changing character set or line breaks.
    ///
    /// # Errors
    /// Unknown transfer encoding or malformed base64.
    pub fn decoded(&self) -> Result<Vec<u8>, Error> {
        self.transfer.decode(self.body)
    }

    /// Suggested filename. Treat as untrusted, even when marked inline.
    #[must_use]
    pub fn filename(&self) -> Option<&str> {
        if let Some(d) = &self.disposition
            && let Some(name) = d.parameter("filename")
        {
            return Some(name);
        }
        self.media.parameter("name")
    }

    fn entity(
        raw: &'a [u8],
        limits: &mut Limits,
        depth: usize,
        digest: bool,
    ) -> Result<Self, Error> {
        if depth > limits.depth.min(64) || limits.parts == 0 {
            return Err(Error::Limit);
        }
        limits.parts -= 1;
        let (fields, n) = fields(raw, limits)?;
        let (headers, body) = raw.split_at(n);
        let media = match first(&fields, "Content-Type") {
            Some(f) => Media::parse(&f.unfolded()),
            None if digest => Media::parse("message/rfc822"),
            None => Media::parse("text/plain; charset=us-ascii"),
        };
        let disposition =
            first(&fields, "Content-Disposition").map(|f| Media::parse(&f.unfolded()));
        let transfer = match first(&fields, "Content-Transfer-Encoding") {
            Some(f) => Transfer::parse(&address::clean(&f.unfolded(), true)),
            None => Transfer::SevenBit,
        };
        let mut parts = Vec::new();
        if media.kind.starts_with("multipart/") {
            if let Some(boundary) = media.parameter("boundary")
                && !boundary.is_empty()
            {
                parts = Self::multipart(
                    body,
                    boundary.as_bytes(),
                    limits,
                    depth + 1,
                    media.kind == "multipart/digest",
                )?;
            }
        } else if matches!(media.kind.as_str(), "message/rfc822" | "message/global")
            && matches!(
                transfer,
                Transfer::SevenBit | Transfer::EightBit | Transfer::Binary
            )
            && !body.is_empty()
        {
            parts.push(Self::entity(body, limits, depth + 1, false)?);
        }
        Ok(Self {
            raw,
            headers,
            fields,
            body,
            media,
            disposition,
            transfer,
            parts,
        })
    }

    fn multipart(
        body: &'a [u8],
        boundary: &[u8],
        limits: &mut Limits,
        depth: usize,
        digest: bool,
    ) -> Result<Vec<Self>, Error> {
        let mut parts = Vec::new();
        let mut start = None;
        let mut at = 0;
        while at < body.len() {
            let (row, n) = line(&body[at..]);
            if let Some(rest) = row.strip_prefix(b"--")
                && let Some(tail) = rest.strip_prefix(boundary)
            {
                let end = tail.trim_ascii_end();
                if end.is_empty() || end == b"--" {
                    if let Some(pos) = start {
                        let raw = &body[pos..at];
                        let raw = raw
                            .strip_suffix(b"\r\n")
                            .or_else(|| raw.strip_suffix(b"\n"))
                            .unwrap_or(raw);
                        parts.push(Self::entity(raw, limits, depth, digest)?);
                    }
                    if end == b"--" {
                        return Ok(parts);
                    }
                    start = Some(at + n);
                }
            }
            at += n;
        }
        if let Some(pos) = start {
            parts.push(Self::entity(&body[pos..], limits, depth, digest)?);
        }
        Ok(parts)
    }
}
