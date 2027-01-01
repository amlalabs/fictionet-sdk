#![no_std]
#![forbid(unsafe_code)]
//! POP3 command and response octets, including binary-safe dot transparency.
//! Framing accepts CRLF only. Status lines and commands include their CRLF.

extern crate alloc;

use alloc::{
    format,
    string::{String, ToString},
    vec::Vec,
};
use base64ct::{Base64, Encoding};
use core::fmt;

/// Wire error.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Error {
    /// Bare CR or LF, or missing final CRLF.
    LineEnding,
    /// Invalid keyword, argument, indicator or number.
    Syntax,
    /// A configured size bound would be exceeded.
    Limit,
    /// Invalid SASL encoding.
    Base64,
}

impl fmt::Display for Error {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{self:?}")
    }
}
impl core::error::Error for Error {}

/// Bounds in octets, including CRLF on each line.
#[derive(Clone, Copy, Debug)]
pub struct Limits {
    /// Command line including an initial AUTH response. Default 255.
    pub command: usize,
    /// Status or listing line. Default 512.
    pub status: usize,
    /// SASL continuation line. Default 16 KiB.
    pub sasl: usize,
    /// Unstuffed message line. Default 1000.
    pub line: usize,
    /// Header including the blank line. Default 256 KiB.
    pub headers: usize,
    /// Message or multi-line result before dot stuffing. Default 16 MiB.
    pub message: usize,
}

impl Default for Limits {
    fn default() -> Self {
        Self {
            command: 255,
            status: 512,
            sasl: 16384,
            line: 1000,
            headers: 256 << 10,
            message: 16 << 20,
        }
    }
}

/// One POP3 request. Message numbers begin at one.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Command {
    /// Capabilities.
    Capa,
    /// Begin TLS negotiation.
    Stls,
    /// Username.
    User(String),
    /// Password, including any spaces.
    Pass(String),
    /// SASL mechanism and optional decoded initial response.
    Auth(String, Option<Vec<u8>>),
    /// Number and size of undeleted messages.
    Stat,
    /// Octet counts for one or all messages.
    List(Option<u32>),
    /// Persistent IDs for one or all messages.
    Uidl(Option<u32>),
    /// Entire message.
    Retr(u32),
    /// Message and number of body lines.
    Top(u32, u32),
    /// Mark a message for deletion.
    Dele(u32),
    /// Clear all marks.
    Rset,
    /// Check connection.
    Noop,
    /// Commit a transaction and disconnect.
    Quit,
}

fn line(bytes: &[u8], max: usize) -> Result<&[u8], Error> {
    if bytes.len() > max {
        return Err(Error::Limit);
    }
    let data = bytes.strip_suffix(b"\r\n").ok_or(Error::LineEnding)?;
    if data.contains(&13) || data.contains(&10) {
        return Err(Error::LineEnding);
    }
    Ok(data)
}

fn decimal(s: &str) -> Result<u32, Error> {
    if s.starts_with('+') {
        return Err(Error::Syntax);
    }
    s.parse().map_err(|_| Error::Syntax)
}

fn id(s: &str) -> Result<u32, Error> {
    let n = decimal(s)?;
    if n == 0 {
        return Err(Error::Syntax);
    }
    Ok(n)
}

fn word(s: &str) -> bool {
    if s.is_empty() {
        return false;
    }
    for c in s.bytes() {
        if !c.is_ascii_graphic() {
            return false;
        }
    }
    true
}

/// A valid UIDL value.
#[must_use]
pub fn unique_id(s: &str) -> bool {
    s.len() <= 70 && word(s)
}

impl Command {
    /// Decode one line.
    ///
    /// # Errors
    /// Rejects unrecognized commands, bad arguments and overlong lines.
    pub fn parse(bytes: &[u8], limits: Limits) -> Result<Self, Error> {
        let s = core::str::from_utf8(line(bytes, limits.command.min(255))?)
            .map_err(|_| Error::Syntax)?;
        let (verb, arg) = match s.split_once(' ') {
            Some((v, a)) => (v, Some(a)),
            None => (s, None),
        };
        Ok(match (verb.to_ascii_uppercase().as_str(), arg) {
            ("CAPA", None) => Self::Capa,
            ("STLS", None) => Self::Stls,
            ("USER", Some(s)) if word(s) => Self::User(s.to_string()),
            ("PASS", Some(s)) if !s.is_empty() && !s.contains('\0') => Self::Pass(s.to_string()),
            ("AUTH", Some(s)) => {
                let (m, data) = match s.split_once(' ') {
                    Some((m, "=")) => (m, Some(Vec::new())),
                    Some((m, b)) if !b.is_empty() => {
                        (m, Some(Base64::decode_vec(b).map_err(|_| Error::Base64)?))
                    }
                    _ => (s, None),
                };
                if !word(m) || m.len() > 20 {
                    return Err(Error::Syntax);
                }
                Self::Auth(m.to_ascii_uppercase(), data)
            }
            ("STAT", None) => Self::Stat,
            ("LIST", None) => Self::List(None),
            ("LIST", Some(s)) => Self::List(Some(id(s)?)),
            ("UIDL", None) => Self::Uidl(None),
            ("UIDL", Some(s)) => Self::Uidl(Some(id(s)?)),
            ("RETR", Some(s)) => Self::Retr(id(s)?),
            ("TOP", Some(s)) => {
                let (n, count) = s.split_once(' ').ok_or(Error::Syntax)?;
                Self::Top(id(n)?, decimal(count)?)
            }
            ("DELE", Some(s)) => Self::Dele(id(s)?),
            ("RSET", None) => Self::Rset,
            ("NOOP", None) => Self::Noop,
            ("QUIT", None) => Self::Quit,
            _ => return Err(Error::Syntax),
        })
    }

    /// Encode a command including CRLF.
    ///
    /// # Errors
    /// Rejects unsafe arguments, invalid message numbers and excess length.
    pub fn encode(&self, limits: Limits) -> Result<Vec<u8>, Error> {
        let mut s = match self {
            Self::Capa => "CAPA".into(),
            Self::Stls => "STLS".into(),
            Self::User(u) => format!("USER {u}"),
            Self::Pass(p) => format!("PASS {p}"),
            Self::Auth(m, b) => {
                if !word(m) {
                    return Err(Error::Syntax);
                }
                match b {
                    None => format!("AUTH {m}"),
                    Some(data) if data.is_empty() => format!("AUTH {m} ="),
                    Some(data) => format!("AUTH {m} {}", Base64::encode_string(data)),
                }
            }
            Self::Stat => "STAT".into(),
            Self::List(None) => "LIST".into(),
            Self::List(Some(n)) => format!("LIST {n}"),
            Self::Uidl(None) => "UIDL".into(),
            Self::Uidl(Some(n)) => format!("UIDL {n}"),
            Self::Retr(n) => format!("RETR {n}"),
            Self::Top(n, count) => format!("TOP {n} {count}"),
            Self::Dele(n) => format!("DELE {n}"),
            Self::Rset => "RSET".into(),
            Self::Noop => "NOOP".into(),
            Self::Quit => "QUIT".into(),
        };
        s.push_str("\r\n");
        Self::parse(s.as_bytes(), limits)?;
        Ok(s.into_bytes())
    }

    /// Whether success introduces a dot-terminated block.
    #[must_use]
    pub const fn multiline(&self) -> bool {
        matches!(
            self,
            Self::Capa | Self::List(None) | Self::Uidl(None) | Self::Retr(_) | Self::Top(..)
        )
    }
}

/// First response line or SASL challenge.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Status {
    /// Positive status and accompanying text.
    Ok(String),
    /// Negative status and accompanying text.
    Err(String),
    /// Decoded challenge.
    Challenge(Vec<u8>),
}

impl Status {
    /// Read a response line.
    ///
    /// # Errors
    /// Rejects malformed status, challenge encoding and line overflow.
    pub fn parse(bytes: &[u8], limits: Limits) -> Result<Self, Error> {
        if bytes.starts_with(b"+ ") {
            let b = line(bytes, limits.sasl)?;
            return Ok(Self::Challenge(
                Base64::decode_vec(core::str::from_utf8(&b[2..]).map_err(|_| Error::Base64)?)
                    .map_err(|_| Error::Base64)?,
            ));
        }
        let s = core::str::from_utf8(line(bytes, limits.status)?).map_err(|_| Error::Syntax)?;
        let (key, text) = s.split_once(' ').unwrap_or((s, ""));
        match key {
            "+OK" => Ok(Self::Ok(text.to_string())),
            "-ERR" => Ok(Self::Err(text.to_string())),
            _ => Err(Error::Syntax),
        }
    }

    /// Write a response line.
    ///
    /// # Errors
    /// Rejects line breaks and excessive size.
    pub fn encode(&self, limits: Limits) -> Result<Vec<u8>, Error> {
        let s = match self {
            Self::Ok(t) => format!("+OK {t}\r\n"),
            Self::Err(t) => format!("-ERR {t}\r\n"),
            Self::Challenge(b) => format!("+ {}\r\n", Base64::encode_string(b)),
        };
        Self::parse(s.as_bytes(), limits)?;
        Ok(s.into_bytes())
    }
}

/// Encode RETR or TOP data after a positive response. The input must
/// already use CRLF throughout. The result includes the terminating dot.
///
/// # Errors
/// Rejects an incomplete line or an exceeded message, header or line bound.
pub fn message(bytes: &[u8], top: Option<u32>, limits: Limits) -> Result<Vec<u8>, Error> {
    if bytes.len() > limits.message {
        return Err(Error::Limit);
    }
    let mut out = Vec::new();
    let mut in_header = true;
    let mut used = 0;
    let mut remaining = top.unwrap_or(u32::MAX);
    for row in bytes.split_inclusive(|&b| b == 10) {
        let data = line(row, limits.line)?;
        used += row.len();
        if in_header {
            if used > limits.headers {
                return Err(Error::Limit);
            }
            in_header = !data.is_empty();
        } else if remaining == 0 {
            continue;
        } else {
            remaining -= 1;
        }
        if row.starts_with(b".") {
            out.push(b'.');
        }
        out.extend_from_slice(row);
    }
    out.extend_from_slice(b".\r\n");
    Ok(out)
}

/// Receiver for a dot-terminated block. Feed one complete wire line per call.
#[derive(Clone, Debug, Default)]
pub struct Block {
    data: Vec<u8>,
    body: bool,
}

impl Block {
    /// Return the complete unstuffed data on the final dot. Set mail for RETR
    /// and TOP. Other responses use the status line bound.
    ///
    /// # Errors
    /// Invalid framing or any exceeded bound invalidates this block.
    pub fn push(
        &mut self,
        row: &[u8],
        mail: bool,
        limits: Limits,
    ) -> Result<Option<Vec<u8>>, Error> {
        if row == b".\r\n" {
            self.body = false;
            return Ok(Some(core::mem::take(&mut self.data)));
        }
        let row = row.strip_prefix(b".").unwrap_or(row);
        let data = line(row, if mail { limits.line } else { limits.status })?;
        let size = self.data.len().checked_add(row.len()).ok_or(Error::Limit)?;
        if size > limits.message || (mail && !self.body && size > limits.headers) {
            return Err(Error::Limit);
        }
        if data.is_empty() {
            self.body = true;
        }
        self.data.extend_from_slice(row);
        Ok(None)
    }
}
