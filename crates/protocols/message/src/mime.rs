use crate::{
    address::split_at_token,
    encoding::{charset, unescape},
};
use alloc::{
    collections::BTreeMap,
    string::{String, ToString},
    vec::Vec,
};

/// A media type or disposition with RFC 2231 continuations joined.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Media {
    /// Lowercase type/subtype or disposition.
    pub kind: String,
    /// Lowercase parameter names with unquoted values.
    pub parameters: BTreeMap<String, String>,
}

fn joined(pieces: &BTreeMap<usize, (bool, String)>) -> Option<String> {
    let mut data = Vec::new();
    let mut encoding = "";
    for (&index, (encoded, value)) in pieces {
        if index >= pieces.len() {
            return None;
        }
        let mut s = value.as_str();
        if *encoded {
            if index == 0 {
                let (name, tail) = s.split_once('\'')?;
                encoding = name;
                s = tail.split_once('\'')?.1;
            }
            data.extend(unescape(s.as_bytes(), b'%', false));
        } else {
            data.extend_from_slice(s.as_bytes());
        }
    }
    charset(encoding, &data)
}

pub fn unquote(s: &str) -> String {
    let mut out = String::new();
    let mut escaped = false;
    for c in s.chars() {
        if escaped {
            out.push(c);
            escaped = false;
        } else if c == '\\' {
            escaped = true;
        } else if c != '"' {
            out.push(c);
        }
    }
    out
}

impl Media {
    /// Parse a Content-Type or Content-Disposition value. A well-formed
    /// extended parameter takes precedence over its ASCII fallback.
    #[must_use]
    pub fn parse(value: &str) -> Self {
        let cleaned = crate::address::clean(value, false);
        let (kind, mut rest) = split_at_token(&cleaned, ';');
        let mut parameters = BTreeMap::new();
        let mut extended = BTreeMap::new();
        while !rest.is_empty() {
            let (item, tail) = split_at_token(rest, ';');
            rest = tail;
            let Some((key, v)) = item.split_once('=') else {
                continue;
            };
            let key = key.trim().to_ascii_lowercase();
            let value = unquote(v.trim());
            let Some((name, part)) = key.split_once('*') else {
                parameters.entry(key).or_insert(value);
                continue;
            };
            let encoded = part.is_empty() || part.ends_with('*');
            let digits = part.strip_suffix('*').unwrap_or(part);
            if digits.starts_with('0') && digits.len() > 1 {
                continue;
            }
            let index = if part.is_empty() {
                0
            } else if let Ok(i) = digits.parse::<usize>() {
                i
            } else {
                continue;
            };
            extended
                .entry(name.to_string())
                .or_insert_with(BTreeMap::new)
                .insert(index, (encoded, value));
        }
        for (name, pieces) in extended {
            if let Some(value) = joined(&pieces) {
                parameters.insert(name, value);
            }
        }
        Self {
            kind: crate::address::clean(kind, true).to_ascii_lowercase(),
            parameters,
        }
    }

    /// Parameter lookup by ASCII name, ignoring case.
    #[must_use]
    pub fn parameter(&self, name: &str) -> Option<&str> {
        self.parameters
            .get(&name.to_ascii_lowercase())
            .map(String::as_str)
    }
}
