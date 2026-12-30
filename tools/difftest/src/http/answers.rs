//! The responses in what a server sent: a strict client's reader, written
//! from RFC 9112 4 to 7.

use super::passage::{self as rfc, Passage};
use super::reading::members;
use super::seen::{FIELD, Line, Seen};
use super::uri;

/// A final response with the interim ones before it.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Answer {
    /// The codes of the interim responses.
    pub interims: Vec<u16>,
    /// The code.
    pub status: u16,
    /// The server says that it closes, or HTTP/1.0 says it for it.
    pub closes: bool,
    /// What the server's application understood, if it was asked.
    pub seen: Option<Seen>,
    /// The content.
    pub content: Vec<u8>,
    /// How many octets the interim responses and this one take.
    pub length: usize,
}

/// Why there is no answer to read.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Bad {
    /// The output ends first.
    Short,
    /// The output ends after interim responses.
    Interim,
    /// The output breaks this passage.
    Wrong(Passage, String),
}

fn wrong<T>(passage: Passage, what: impl Into<String>) -> Result<T, Bad> {
    Err(Bad::Wrong(passage, what.into()))
}

struct Output<'a> {
    octets: &'a [u8],
    at: usize,
}

impl Output<'_> {
    fn take(&mut self, length: usize) -> Result<Vec<u8>, Bad> {
        let octets = self.octets[self.at..].get(..length).ok_or(Bad::Short)?;
        self.at += length;
        Ok(octets.to_vec())
    }

    fn line(&mut self) -> Result<Vec<u8>, Bad> {
        let rest = &self.octets[self.at..];
        let end = rest.windows(2).position(|two| two == b"\r\n");
        let line = self.take(end.ok_or(Bad::Short)?)?;
        self.at += 2;
        Ok(line)
    }

    fn fields(&mut self) -> Result<Vec<Line>, Bad> {
        let mut all = Vec::new();
        loop {
            let line = self.line()?;
            if line.is_empty() {
                return Ok(all);
            }
            let colon = line.iter().position(|b| *b == b':');
            let (name, value) = line.split_at(colon.unwrap_or(0));
            let control = |b: &u8| b.is_ascii_control() && *b != b'\t';
            if !uri::token(name) || value.iter().any(control) {
                return wrong(rfc::READING, format!("field line {}", line.escape_ascii()));
            }
            let value = super::reading::trimmed(&value[1..]);
            all.push((name.to_ascii_lowercase(), value.to_vec()));
        }
    }

    fn chunks(&mut self) -> Result<Vec<u8>, Bad> {
        let mut content = Vec::new();
        loop {
            let line = self.line()?;
            let size = std::str::from_utf8(&line)
                .ok()
                .and_then(|digits| usize::from_str_radix(digits, 16).ok());
            let Some(size) = size else {
                return wrong(rfc::READING, format!("chunk size {}", line.escape_ascii()));
            };
            if size == 0 {
                self.fields()?;
                return Ok(content);
            }
            content.extend(self.take(size)?);
            if self.take(2)? != b"\r\n" {
                return wrong(rfc::READING, "a chunk longer than its size");
            }
        }
    }
}

/// The code of a status line.
fn status(line: &[u8]) -> Result<u16, Bad> {
    if let [version @ .., b' ', a, b, c, b' '] = line.get(..13).unwrap_or_default()
        && matches!(version, b"HTTP/1.0" | b"HTTP/1.1")
        && [a, b, c].into_iter().all(u8::is_ascii_digit)
        && *a != b'0'
    {
        let digit = |b: &u8| u16::from(b - b'0');
        return Ok(digit(a) * 100 + digit(b) * 10 + digit(c));
    }
    wrong(rfc::READING, format!("status line {}", line.escape_ascii()))
}

/// Whether a response with `status` may say how its content is delimited, as
/// `lines` do.
fn framing_allowed(status: u16, lines: &[Line], old: bool) -> Result<(), Bad> {
    let has = |name: &[u8]| lines.iter().any(|(n, _)| n == name);
    let coded = has(b"transfer-encoding");
    let empty = status < 200 || status == 204;
    let broken = if status < 200 && old {
        rfc::OLD_INTERIM
    } else if empty && coded {
        rfc::CODED_EMPTY
    } else if empty && has(b"content-length") {
        rfc::EMPTY_LENGTH
    } else if coded && old {
        rfc::CODED_RESPONSE
    } else {
        return Ok(());
    };
    wrong(broken, format!("in a {status}"))
}

/// Reads the next answer of `octets`. `head` says that the request was HEAD,
/// `old` that it was HTTP/1.0, `ended` that the server sends no more.
///
/// # Errors
///
/// When there is no whole answer, or a wrong one.
pub fn next(octets: &[u8], head: bool, old: bool, ended: bool) -> Result<Answer, Bad> {
    let mut output = Output { octets, at: 0 };
    let mut interims = Vec::new();
    let (line, status, lines) = loop {
        if !interims.is_empty() && output.at == octets.len() {
            return Err(Bad::Interim);
        }
        let line = output.line()?;
        let status = status(&line)?;
        let lines = output.fields()?;
        framing_allowed(status, &lines, old)?;
        if status >= 200 {
            break (line, status, lines);
        }
        interims.push(status);
    };
    let has = |name: &[u8]| lines.iter().any(|(n, _)| n == name);
    let mut to_close = false;
    let content = if head || matches!(status, 204 | 304) {
        Vec::new()
    } else if has(b"transfer-encoding") {
        output.chunks()?
    } else if has(b"content-length") {
        let lengths = members(&lines, b"content-length").concat();
        let length = std::str::from_utf8(&lengths).ok();
        let Some(length) = length.and_then(|digits| digits.parse().ok()) else {
            return wrong(rfc::READING, "a Content-Length that is no number");
        };
        output.take(length)?
    } else if ended {
        to_close = true;
        output.take(octets.len() - output.at)?
    } else {
        return Err(Bad::Short);
    };
    let options = members(&lines, b"connection");
    let says = |option: &[u8]| options.iter().any(|o| o == option);
    let old_close = line.starts_with(b"HTTP/1.0") && !says(b"keep-alive");
    let seen = lines.iter().find(|(name, _)| name == FIELD.as_bytes());
    Ok(Answer {
        interims,
        status,
        closes: says(b"close") || to_close || old_close,
        seen: seen.and_then(|(_, text)| Seen::read(std::str::from_utf8(text).ok()?)),
        content,
        length: output.at,
    })
}

/// How many final answers `octets` hold for requests of which `heads` says
/// whether each was HEAD, and whether an interim one follows them.
#[must_use]
pub fn count(octets: &[u8], heads: &[bool]) -> (usize, bool) {
    let mut at = 0;
    for (index, head) in heads.iter().enumerate() {
        match next(&octets[at..], *head, false, false) {
            Ok(answer) => at += answer.length,
            Err(bad) => return (index, bad == Bad::Interim),
        }
    }
    (heads.len(), false)
}
