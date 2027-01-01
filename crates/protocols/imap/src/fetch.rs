use crate::{Error, atom, nonzero, number};
use alloc::{
    string::{String, ToString},
    vec::Vec,
};
use core::fmt;

/// One FETCH attribute. Macros are retained for the store.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Attribute {
    /// ALL, FAST or FULL.
    Macro(String),
    /// Flags including system flags.
    Flags,
    /// Message UID.
    Uid,
    /// Current modification sequence.
    ModSeq,
    /// Time of delivery.
    InternalDate,
    /// Size in octets.
    Size,
    /// Parsed header fields.
    Envelope,
    /// BODYSTRUCTURE when true, non-extensible BODY otherwise.
    Structure(bool),
    /// A complete message, part or header subset.
    Section(Section),
    /// Legacy RFC822, RFC822.HEADER or RFC822.TEXT spelling.
    Rfc822(String),
}

/// A message section request with an optional octet window.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Section {
    /// One-based part numbers. Empty for the whole message.
    pub path: Vec<u32>,
    /// Which data to return.
    pub kind: SectionKind,
    /// Do not set the Seen flag.
    pub peek: bool,
    /// Starting octet and maximum count.
    pub partial: Option<(u64, u64)>,
}

/// What to extract from a MIME entity.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum SectionKind {
    /// Encoded body, including headers for a whole message.
    Body,
    /// Decoded content.
    Binary,
    /// Decoded octet count.
    BinarySize,
    /// Message header.
    Header,
    /// Message body without its header.
    Text,
    /// MIME header of a part.
    Mime,
    /// Header field selection. True excludes the named fields.
    Fields(bool, Vec<String>),
}

impl core::str::FromStr for Attribute {
    type Err = Error;
    fn from_str(s: &str) -> Result<Self, Error> {
        let name = s.to_ascii_uppercase();
        Ok(match name.as_str() {
            "ALL" | "FULL" | "FAST" => Self::Macro(name),
            "FLAGS" => Self::Flags,
            "UID" => Self::Uid,
            "MODSEQ" => Self::ModSeq,
            "INTERNALDATE" => Self::InternalDate,
            "RFC822.SIZE" => Self::Size,
            "ENVELOPE" => Self::Envelope,
            "BODY" => Self::Structure(false),
            "BODYSTRUCTURE" => Self::Structure(true),
            "RFC822" | "RFC822.TEXT" | "RFC822.HEADER" => Self::Rfc822(name),
            _ => Self::Section(parse_section(&name)?),
        })
    }
}

fn parse_section(s: &str) -> Result<Section, Error> {
    let (head, tail) = s.split_once('[').ok_or(Error::Syntax)?;
    let (mut part, rest) = tail.split_once(']').ok_or(Error::Syntax)?;
    let peek = head.as_bytes().ends_with(b".PEEK");
    let mut path = Vec::new();
    while part.as_bytes().first().is_some_and(u8::is_ascii_digit) {
        let (n, tail) = part.split_once('.').unwrap_or((part, ""));
        path.push(nonzero(n)?);
        if part.ends_with('.') {
            return Err(Error::Syntax);
        }
        part = tail;
    }
    let kind = match (head, part) {
        ("BINARY" | "BINARY.PEEK", "") => SectionKind::Binary,
        ("BINARY.SIZE", "") if rest.is_empty() => SectionKind::BinarySize,
        ("BODY" | "BODY.PEEK", "") => SectionKind::Body,
        ("BODY" | "BODY.PEEK", "MIME") if !path.is_empty() => SectionKind::Mime,
        ("BODY" | "BODY.PEEK", "HEADER") => SectionKind::Header,
        ("BODY" | "BODY.PEEK", "TEXT") => SectionKind::Text,
        ("BODY" | "BODY.PEEK", _) => fields(part)?,
        _ => return Err(Error::Syntax),
    };
    let partial = if rest.is_empty() {
        None
    } else {
        let raw = rest
            .strip_prefix('<')
            .ok_or(Error::Syntax)?
            .strip_suffix('>')
            .ok_or(Error::Syntax)?;
        let (a, b) = raw.split_once('.').ok_or(Error::Syntax)?;
        if b.starts_with('0') {
            return Err(Error::Number);
        }
        Some((number(a)?, number(b)?))
    };
    Ok(Section {
        path,
        kind,
        peek,
        partial,
    })
}

fn fields(part: &str) -> Result<SectionKind, Error> {
    let (name, list) = part.split_once(" (").ok_or(Error::Syntax)?;
    if !matches!(name, "HEADER.FIELDS" | "HEADER.FIELDS.NOT") {
        return Err(Error::Syntax);
    }
    let mut fields = Vec::new();
    for word in list.strip_suffix(')').ok_or(Error::Syntax)?.split(' ') {
        let word = if let Some(s) = word.strip_prefix('"') {
            s.strip_suffix('"').ok_or(Error::Syntax)?
        } else {
            word
        };
        if !atom(word) || word.contains(':') {
            return Err(Error::Syntax);
        }
        fields.push(word.to_string());
    }
    Ok(SectionKind::Fields(
        name.as_bytes().ends_with(b".NOT"),
        fields,
    ))
}

impl fmt::Display for Attribute {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            Self::Macro(name) | Self::Rfc822(name) => name,
            Self::Flags => "FLAGS",
            Self::Uid => "UID",
            Self::ModSeq => "MODSEQ",
            Self::InternalDate => "INTERNALDATE",
            Self::Size => "RFC822.SIZE",
            Self::Envelope => "ENVELOPE",
            Self::Structure(true) => "BODYSTRUCTURE",
            Self::Structure(false) => "BODY",
            Self::Section(s) => return s.fmt(f),
        })
    }
}

impl fmt::Display for Section {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self.kind {
            SectionKind::Binary => f.write_str("BINARY")?,
            SectionKind::BinarySize => f.write_str("BINARY.SIZE")?,
            _ => f.write_str("BODY")?,
        }
        if self.peek {
            f.write_str(".PEEK")?;
        }
        f.write_str("[")?;
        for (i, n) in self.path.iter().enumerate() {
            if i > 0 {
                f.write_str(".")?;
            }
            write!(f, "{n}")?;
        }
        if !self.path.is_empty()
            && !matches!(
                self.kind,
                SectionKind::Body | SectionKind::Binary | SectionKind::BinarySize
            )
        {
            f.write_str(".")?;
        }
        match &self.kind {
            SectionKind::Mime => f.write_str("MIME")?,
            SectionKind::Text => f.write_str("TEXT")?,
            SectionKind::Header => f.write_str("HEADER")?,
            SectionKind::Fields(exclude, names) => {
                f.write_str(if *exclude {
                    "HEADER.FIELDS.NOT ("
                } else {
                    "HEADER.FIELDS ("
                })?;
                f.write_str(&names.join(" "))?;
                f.write_str(")")?;
            }
            _ => (),
        }
        f.write_str("]")?;
        if let Some((start, len)) = self.partial {
            write!(f, "<{start}.{len}>")?;
        }
        Ok(())
    }
}
