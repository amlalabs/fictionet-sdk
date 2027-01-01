#![no_std]
#![forbid(unsafe_code)]
//! IMAP requests and replies. Feed a decoder one octet at a time.
//! A complete frame includes its final CRLF. Literal bodies are counted,
//! including any embedded CRLF. Mailbox names use the negotiated wire spelling.

extern crate alloc;

mod code;
mod command;
pub use code::Code;
mod fetch;
mod mailbox;
pub mod message;
mod reply;
mod search;
mod send;
pub use search::Key;
mod wire;

pub use command::{Append, Command, Fetch, List, Request, Search, Select, Store, StoreMode, Sync};
pub use fetch::{Attribute, Section, SectionKind};
pub use mailbox::{decode_mailbox, encode_mailbox};
pub use reply::{Data, ESearch, Response, Status, Text};
pub use wire::{Decoder, Frame, Mode, Progress, Value};

use alloc::string::String;
use alloc::vec::Vec;
use core::fmt;

/// A syntax or resource error. Framing errors end a stream.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Error {
    /// Invalid grammar or value.
    Syntax,
    /// A decimal field cannot represent this number.
    Number,
    /// Configured line, literal, frame or nesting bound exceeded.
    Limit,
    /// Non-synchronizing literal too large for the advertised mode.
    TooBig,
    /// Bad line ending outside a counted literal.
    LineEnding,
    /// Malformed base64.
    Base64,
    /// Invalid character encoding.
    Encoding,
}

impl fmt::Display for Error {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{self:?}")
    }
}
impl core::error::Error for Error {}

/// Independent bounds on one logical request or response.
#[derive(Clone, Copy, Debug)]
pub struct Limits {
    /// Nonliteral octets per physical line including CRLF. Default 64 KiB.
    pub line: usize,
    /// Octets per literal. Default 16 MiB.
    pub literal: usize,
    /// All octets including literals and framing. Default 17 MiB.
    pub frame: usize,
    /// Total tokens including lists. Default 4096.
    pub tokens: usize,
    /// Parenthesis depth, capped at 32. Default 16.
    pub depth: usize,
}

impl Default for Limits {
    fn default() -> Self {
        Self {
            line: 65536,
            literal: 16 << 20,
            frame: 17 << 20,
            tokens: 4096,
            depth: 16,
        }
    }
}

/// Literal negotiation for client commands.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum Literals {
    /// Wait for a continuation at every count.
    #[default]
    Sync,
    /// Use plus at most through 4096 octets.
    Minus,
    /// Use plus up to the configured limit.
    Plus,
}

/// An unexpanded set. Zero never denotes a message.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum SequenceSet {
    /// The saved search result.
    Saved,
    /// Inclusive ranges. None stands for the largest number.
    Ranges(Vec<(Option<u32>, Option<u32>)>),
}

fn endpoint(s: &str) -> Result<Option<u32>, Error> {
    if s == "*" {
        return Ok(None);
    }
    Ok(Some(nonzero(s)?))
}

fn nonzero(s: &str) -> Result<u32, Error> {
    if s.starts_with('0') {
        return Err(Error::Number);
    }
    let n = number(s)?;
    if n > u64::from(u32::MAX) {
        return Err(Error::Number);
    }
    Ok(n as u32)
}

fn number(s: &str) -> Result<u64, Error> {
    if s.starts_with('+') {
        return Err(Error::Number);
    }
    let n: u64 = s.parse().map_err(|_| Error::Number)?;
    if n > i64::MAX as u64 {
        return Err(Error::Number);
    }
    Ok(n)
}

impl core::str::FromStr for SequenceSet {
    type Err = Error;
    fn from_str(s: &str) -> Result<Self, Error> {
        if s == "$" {
            return Ok(Self::Saved);
        }
        let mut ranges = Vec::new();
        for range in s.split(',') {
            let (a, b) = range.split_once(':').unwrap_or((range, range));
            ranges.push((endpoint(a)?, endpoint(b)?));
        }
        Ok(Self::Ranges(ranges))
    }
}

impl fmt::Display for SequenceSet {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let Self::Ranges(ranges) = self else {
            return f.write_str("$");
        };
        let mut first = true;
        for &(a, b) in ranges {
            if !first {
                f.write_str(",")?;
            }
            first = false;
            if let Some(n) = a {
                write!(f, "{n}")?;
            } else {
                f.write_str("*")?;
            }
            if a != b {
                if let Some(n) = b {
                    write!(f, ":{n}")?;
                } else {
                    f.write_str(":*")?;
                }
            }
        }
        Ok(())
    }
}

impl SequenceSet {
    fn concrete(s: &str) -> Result<Self, Error> {
        if s.contains(['*', '$']) {
            return Err(Error::Syntax);
        }
        s.parse()
    }

    /// Number of members of a strictly ascending set without stars.
    /// Returns None on overlap, saved results, descending ranges or zero.
    #[must_use]
    pub fn ascending_len(&self) -> Option<u32> {
        let Self::Ranges(ranges) = self else {
            return None;
        };
        let mut last = 0;
        let mut count = 0;
        for &(a, b) in ranges {
            let (Some(a), Some(b)) = (a, b) else {
                return None;
            };
            if a <= last || b < a {
                return None;
            }
            count += b - a + 1;
            last = b;
        }
        if count == 0 { None } else { Some(count) }
    }
}

fn atom(s: &str) -> bool {
    if s.is_empty() {
        return false;
    }
    for c in s.bytes() {
        if !c.is_ascii_graphic() || b"(){ %*\"\\]".contains(&c) {
            return false;
        }
    }
    true
}

fn tag(s: &str) -> bool {
    !s.contains('+') && atom(&s.replace(']', "x"))
}

fn words(values: &[Value]) -> Result<Vec<String>, Error> {
    let mut result = Vec::new();
    for v in values {
        result.push(String::from(v.atom()?));
    }
    Ok(result)
}
