use crate::Error;
use alloc::{string::String, vec, vec::Vec};
use fictionet_codec::{
    base64::{Decode, Encode, Padding, digit},
    emit::Emit,
};

/// MIME transfer encoding.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Transfer {
    /// ASCII lines.
    SevenBit,
    /// Octet lines.
    EightBit,
    /// Arbitrary octets.
    Binary,
    /// Escaped octets and soft line breaks.
    QuotedPrintable,
    /// Base64 with MIME line breaks.
    Base64,
    /// Preserve the body without guessing a decoder.
    Unknown,
}

impl Transfer {
    pub(crate) fn parse(s: &str) -> Self {
        match s.to_ascii_lowercase().as_str() {
            "7bit" => Self::SevenBit,
            "8bit" => Self::EightBit,
            "binary" => Self::Binary,
            "quoted-printable" => Self::QuotedPrintable,
            "base64" => Self::Base64,
            _ => Self::Unknown,
        }
    }

    pub(crate) fn decode(self, b: &[u8]) -> Result<Vec<u8>, Error> {
        match self {
            Self::Unknown => Err(Error::Encoding),
            Self::Base64 => {
                let mut digits = Vec::new();
                for &c in b {
                    if c == b'=' || digit(c).is_some() {
                        digits.push(c);
                    }
                }
                unbase64(&digits)
            }
            Self::QuotedPrintable => Ok(unescape(b, b'=', true)),
            _ => Ok(b.to_vec()),
        }
    }
}

fn unbase64(b: &[u8]) -> Result<Vec<u8>, Error> {
    let mut d = Decode::new(b, Padding::Optional).map_err(|_| Error::Encoding)?;
    let mut bytes = vec![0; d.len()];
    d.emit(&mut bytes);
    Ok(bytes)
}

pub fn base64(b: &[u8]) -> String {
    let mut bytes = vec![0; Encode::encoded_len(b.len()).unwrap_or(0)];
    Encode::new(b).emit(&mut bytes);
    String::from_utf8(bytes).unwrap_or_default()
}

pub fn unescape(b: &[u8], escape: u8, soft: bool) -> Vec<u8> {
    let mut out = Vec::new();
    let mut i = 0;
    while i < b.len() {
        let c = b[i];
        i += 1;
        if soft && matches!(c, b' ' | b'\t') {
            let start = i - 1;
            while matches!(b.get(i), Some(b' ' | b'\t')) {
                i += 1;
            }
            if i < b.len() && !matches!(b[i], b'\r' | b'\n') {
                out.extend_from_slice(&b[start..i]);
            }
            continue;
        }
        if c == escape {
            if soft {
                let mut end = i;
                while matches!(b.get(end), Some(b' ' | b'\t')) {
                    end += 1;
                }
                if b[end..].starts_with(b"\r\n") {
                    i = end + 2;
                    continue;
                }
                if b[end..].starts_with(b"\n") {
                    i = end + 1;
                    continue;
                }
            }
            if i + 1 < b.len()
                && let Some(a) = (b[i] as char).to_digit(16)
                && let Some(z) = (b[i + 1] as char).to_digit(16)
            {
                out.push((a * 16 + z) as u8);
                i += 2;
                continue;
            }
        }
        out.push(c);
    }
    out
}

pub fn charset(name: &str, b: &[u8]) -> Option<String> {
    match name.to_ascii_lowercase().as_str() {
        "iso-8859-1" | "latin1" | "iso8859-1" => {
            let mut out = String::new();
            for &c in b {
                out.push(char::from(c));
            }
            Some(out)
        }
        "" | "utf-8" | "utf8" | "us-ascii" | "ascii" => String::from_utf8(b.to_vec()).ok(),
        _ if b.is_ascii() => String::from_utf8(b.to_vec()).ok(),
        _ => None,
    }
}

fn word(token: &str) -> Option<String> {
    let inner = token.strip_prefix("=?")?.strip_suffix("?=")?;
    let (name, rest) = inner.split_once('?')?;
    let (kind, data) = rest.split_once('?')?;
    if data.contains('?') || data.is_empty() {
        return None;
    }
    let bytes = match kind {
        "q" | "Q" => unescape(data.replace('_', " ").as_bytes(), b'=', false),
        "b" | "B" => unbase64(data.as_bytes()).ok()?,
        _ => return None,
    };
    charset(name.split_once('*').map_or(name, |p| p.0), &bytes)
}

/// Decode encoded words in unstructured text or a parsed phrase. Keep
/// unrecognized words and discard whitespace only between decoded words.
#[must_use]
pub fn decode_words(mut s: &str) -> String {
    let mut out = String::new();
    let mut last = false;
    while !s.is_empty() {
        let token = s.trim_start_matches(char::is_whitespace);
        let space = &s[..s.len() - token.len()];
        let n = token.find(char::is_whitespace).unwrap_or(token.len());
        s = &token[n..];
        if let Some(value) = word(&token[..n]) {
            if !last {
                out.push_str(space);
            }
            out.push_str(&value);
            last = true;
        } else {
            out.push_str(space);
            out.push_str(&token[..n]);
            last = false;
        }
    }
    out
}

/// UTF-8 B words separated by spaces. Never split a Unicode scalar.
#[must_use]
pub fn encode_words(mut text: &str) -> String {
    let mut out = String::new();
    while !text.is_empty() {
        let end = text.floor_char_boundary(text.len().min(45));
        if !out.is_empty() {
            out.push(' ');
        }
        out.push_str("=?UTF-8?B?");
        out.push_str(&base64(&text.as_bytes()[..end]));
        out.push_str("?=");
        text = &text[end..];
    }
    out
}
