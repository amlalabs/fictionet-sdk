use crate::{
    Address, Date, Error, Mailbox, Transfer,
    address::{atom, delimited},
    encode_words,
    encoding::base64,
};
use alloc::{
    boxed::Box,
    format,
    string::{String, ToString},
    vec::Vec,
};
use core::fmt::Write;

/// A new message. Identifiers omit angle brackets. The caller supplies
/// a globally unique Message-ID and chooses the multipart boundaries.
#[derive(Clone, Debug)]
pub struct Draft {
    /// Originator.
    pub from: Mailbox,
    /// Origination date.
    pub date: Date,
    /// Primary recipients.
    pub to: Vec<Address>,
    /// Copy recipients.
    pub cc: Vec<Address>,
    /// Reply destinations.
    pub reply_to: Vec<Address>,
    /// Unencoded subject.
    pub subject: String,
    /// Message identifier.
    pub id: Option<String>,
    /// Parent identifiers.
    pub in_reply_to: Vec<String>,
    /// Ancestor identifiers.
    pub references: Vec<String>,
    /// Root MIME part.
    pub body: Part,
}

/// An entity to compose.
#[derive(Clone, Debug)]
pub struct Part {
    /// A filename marks this part as an attachment.
    pub filename: Option<String>,
    /// Content before transfer encoding.
    pub content: Content,
}

/// A MIME body. Text lines must already use CRLF.
#[derive(Clone, Debug)]
pub enum Content {
    /// One discrete entity. Include just the type and subtype.
    /// Text is UTF-8. Use base64 or quoted printable for binary data.
    Data {
        /// For example, text/plain.
        media: String,
        /// Wire encoding.
        transfer: Transfer,
        /// Original bytes.
        bytes: Vec<u8>,
    },
    /// Nested MIME parts.
    Multipart {
        /// For example, alternative.
        subtype: String,
        /// A unique delimiter without the leading hyphens.
        boundary: String,
        /// At least one part.
        parts: Vec<Part>,
    },
    /// An enclosed mail message.
    Message(Box<Draft>),
}

fn safe(s: &str) -> Result<(), Error> {
    for c in s.chars() {
        if c.is_control() {
            return Err(Error::Header);
        }
    }
    Ok(())
}

fn token(s: &str) -> bool {
    if s.is_empty() {
        return false;
    }
    for c in s.bytes() {
        if !c.is_ascii_graphic() || b"()<>@,;:\\\"/[]?=".contains(&c) {
            return false;
        }
    }
    true
}

fn phrase(s: &str) -> Result<String, Error> {
    safe(s)?;
    if !s.is_ascii() || s.contains("=?") {
        return Ok(encode_words(s));
    }
    Ok(format!(
        "\"{}\"",
        s.replace('\\', "\\\\").replace('"', "\\\"")
    ))
}

fn mailbox(m: &Mailbox) -> Result<String, Error> {
    if !(atom(&m.local) || delimited(&m.local, '"', '"'))
        || !(atom(&m.domain) || delimited(&m.domain, '[', ']'))
    {
        return Err(Error::Address);
    }
    let addr = format!("{}@{}", m.local, m.domain);
    if let Some(name) = &m.name {
        return Ok(format!("{} <{addr}>", phrase(name)?));
    }
    Ok(addr)
}

fn address_list(addrs: &[Address]) -> Result<String, Error> {
    let mut out = String::new();
    for addr in addrs {
        if !out.is_empty() {
            out.push_str(", ");
        }
        match addr {
            Address::Mailbox(m) => out.push_str(&mailbox(m)?),
            Address::Group { name, members } => {
                out.push_str(&phrase(name)?);
                out.push(':');
                for (i, m) in members.iter().enumerate() {
                    if i > 0 {
                        out.push(',');
                    }
                    out.push(' ');
                    out.push_str(&mailbox(m)?);
                }
                out.push(';');
            }
        }
    }
    Ok(out)
}

fn ids(values: &[String]) -> Result<String, Error> {
    let mut out = String::new();
    for id in values {
        let (left, right) = id.split_once('@').ok_or(Error::Header)?;
        if !atom(left) || !(atom(right) || delimited(right, '[', ']')) {
            return Err(Error::Header);
        }
        if !out.is_empty() {
            out.push(' ');
        }
        out.push('<');
        out.push_str(id);
        out.push('>');
    }
    Ok(out)
}

fn field(out: &mut Vec<u8>, name: &str, value: &str) -> Result<(), Error> {
    safe(value)?;
    out.extend_from_slice(name.as_bytes());
    out.push(b':');
    let mut column = name.len() + 1;
    for word in value.split(' ') {
        if !word.is_empty() && column + 1 + word.len() > 76 {
            out.extend_from_slice(b"\r\n");
            column = 0;
        }
        column += 1 + word.len();
        if column > 998 {
            return Err(Error::Line);
        }
        out.push(b' ');
        out.extend_from_slice(word.as_bytes());
    }
    out.extend_from_slice(b"\r\n");
    Ok(())
}

impl Draft {
    /// Write a complete Internet message. Use SMTPUTF8 for non-ASCII addresses.
    ///
    /// # Errors
    /// Invalid header, date, address, transfer encoding, boundary or depth.
    pub fn write(&self) -> Result<Vec<u8>, Error> {
        let mut out = Vec::new();
        self.emit(&mut out, 0)?;
        Ok(out)
    }

    fn emit(&self, out: &mut Vec<u8>, depth: usize) -> Result<(), Error> {
        self.date.weekday()?;
        field(out, "Date", &self.date.to_string())?;
        field(out, "From", &mailbox(&self.from)?)?;
        for (key, list) in [
            ("To", &self.to),
            ("Cc", &self.cc),
            ("Reply-To", &self.reply_to),
        ] {
            if !list.is_empty() {
                field(out, key, &address_list(list)?)?;
            }
        }
        if let Some(id) = &self.id {
            field(out, "Message-ID", &ids(core::slice::from_ref(id))?)?;
        }
        for (key, list) in [
            ("In-Reply-To", &self.in_reply_to),
            ("References", &self.references),
        ] {
            if !list.is_empty() {
                field(out, key, &ids(list)?)?;
            }
        }
        safe(&self.subject)?;
        if self.subject.is_ascii() && !self.subject.contains("=?") {
            field(out, "Subject", &self.subject)?;
        } else {
            field(out, "Subject", &encode_words(&self.subject))?;
        }
        field(out, "MIME-Version", "1.0")?;
        self.body.emit(out, depth)
    }
}

fn disposition(name: &str) -> Result<String, Error> {
    safe(name)?;
    if name.is_ascii() && name.len() <= 52 && !name.contains("=?") {
        return Ok(format!("attachment; filename={}", phrase(name)?));
    }
    let mut out = "attachment".to_string();
    for (i, chunk) in name.as_bytes().chunks(16).enumerate() {
        let _ = write!(out, "; filename*{i}*=");
        if i == 0 {
            out.push_str("utf-8''");
        }
        for c in chunk {
            let _ = write!(out, "%{c:02X}");
        }
    }
    Ok(out)
}

impl Part {
    fn emit(&self, out: &mut Vec<u8>, depth: usize) -> Result<(), Error> {
        if depth > 64 {
            return Err(Error::Limit);
        }
        if let Some(name) = &self.filename {
            field(out, "Content-Disposition", &disposition(name)?)?;
        }
        match &self.content {
            Content::Data {
                media,
                transfer,
                bytes,
            } => data(out, media, *transfer, bytes),
            Content::Message(draft) => {
                let mut nested = Vec::new();
                draft.emit(&mut nested, depth + 1)?;
                let kind = if nested.is_ascii() {
                    "message/rfc822"
                } else {
                    "message/global"
                };
                field(out, "Content-Type", kind)?;
                if !nested.is_ascii() {
                    field(out, "Content-Transfer-Encoding", "8bit")?;
                }
                out.extend_from_slice(b"\r\n");
                out.extend(nested);
                Ok(())
            }
            Content::Multipart {
                subtype,
                boundary,
                parts,
            } => multipart(out, subtype, boundary, parts, depth),
        }
    }
}

fn multipart(
    out: &mut Vec<u8>,
    subtype: &str,
    boundary: &str,
    parts: &[Part],
    depth: usize,
) -> Result<(), Error> {
    if !token(subtype)
        || parts.is_empty()
        || boundary.is_empty()
        || boundary.len() > 70
        || boundary.ends_with(' ')
    {
        return Err(Error::Boundary);
    }
    for c in boundary.bytes() {
        if !c.is_ascii_alphanumeric() && !b"'()+_,-./:=? ".contains(&c) {
            return Err(Error::Boundary);
        }
    }
    field(
        out,
        "Content-Type",
        &format!("multipart/{subtype}; boundary=\"{boundary}\""),
    )?;
    let marker = format!("--{boundary}");
    let mut body = Vec::new();
    for part in parts {
        body.extend_from_slice(marker.as_bytes());
        body.extend_from_slice(b"\r\n");
        let start = body.len();
        part.emit(&mut body, depth + 1)?;
        for line in body[start..].split(|&b| b == b'\n') {
            if line.starts_with(marker.as_bytes()) {
                return Err(Error::Boundary);
            }
        }
        body.extend_from_slice(b"\r\n");
    }
    if !body.is_ascii() {
        field(out, "Content-Transfer-Encoding", "8bit")?;
    }
    out.extend_from_slice(b"\r\n");
    out.extend(body);
    out.extend_from_slice(marker.as_bytes());
    out.extend_from_slice(b"--\r\n");
    Ok(())
}

fn lines(b: &[u8], identity: bool) -> Result<(), Error> {
    let mut prev = false;
    let mut n = 0;
    for &c in b {
        if prev != (c == b'\n') || identity && c == 0 {
            return Err(Error::Encoding);
        }
        prev = c == b'\r';
        if c == b'\n' {
            n = 0;
        } else if !prev {
            n += 1;
        }
        if identity && n > 998 {
            return Err(Error::Line);
        }
    }
    if prev {
        return Err(Error::Encoding);
    }
    Ok(())
}

fn data(out: &mut Vec<u8>, media: &str, transfer: Transfer, bytes: &[u8]) -> Result<(), Error> {
    let (kind, sub) = media.split_once('/').ok_or(Error::Header)?;
    if !token(kind)
        || !token(sub)
        || kind.eq_ignore_ascii_case("multipart")
        || kind.eq_ignore_ascii_case("message")
    {
        return Err(Error::Header);
    }
    let identity = matches!(transfer, Transfer::SevenBit | Transfer::EightBit);
    let text = kind.eq_ignore_ascii_case("text");
    if text || identity {
        lines(bytes, identity)?;
    }
    if text {
        core::str::from_utf8(bytes).map_err(|_| Error::Encoding)?;
        field(out, "Content-Type", &format!("{media}; charset=utf-8"))?;
    } else {
        field(out, "Content-Type", media)?;
    }
    let label = match transfer {
        Transfer::SevenBit if bytes.is_ascii() => "7bit",
        Transfer::EightBit => "8bit",
        Transfer::Base64 => "base64",
        Transfer::QuotedPrintable => "quoted-printable",
        _ => return Err(Error::Encoding),
    };
    field(out, "Content-Transfer-Encoding", label)?;
    out.extend_from_slice(b"\r\n");
    match transfer {
        Transfer::Base64 => {
            for (i, piece) in bytes.chunks(57).enumerate() {
                if i != 0 {
                    out.extend_from_slice(b"\r\n");
                }
                out.extend_from_slice(base64(piece).as_bytes());
            }
        }
        Transfer::QuotedPrintable => printable(out, bytes, text),
        _ => out.extend_from_slice(bytes),
    }
    Ok(())
}

fn printable(out: &mut Vec<u8>, bytes: &[u8], text: bool) {
    let hex = b"0123456789ABCDEF";
    let mut n = 0;
    for &c in bytes {
        if text && (c == b'\r' || c == b'\n') {
            out.push(c);
            n = 0;
            continue;
        }
        let literal = c.is_ascii_graphic() && c != b'=';
        let width = if literal { 1 } else { 3 };
        if n + width > 75 {
            out.extend_from_slice(b"=\r\n");
            n = 0;
        }
        if literal {
            out.push(c);
        } else {
            out.extend_from_slice(&[b'=', hex[(c >> 4) as usize], hex[(c & 15) as usize]]);
        }
        n += width;
    }
}
