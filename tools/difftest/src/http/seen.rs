//! What a program understood of a request: the common form in which every
//! side of the comparison says it.
//!
//! A server puts it in the field `seen` of its response, as groups of octets
//! in hexadecimal with a dot after each: the method, the target, the version,
//! the authority and the content, then the name and the value of each field, a
//! dash, and those of each trailer field.

use std::collections::BTreeMap;
use std::fmt::{self, Write};

/// The response field that carries it.
pub const FIELD: &str = "seen";

/// Fields by name in lower case. The values of lines with one name are
/// joined in their order, which RFC 9110 5.3 gives the same meaning.
pub type Fields = BTreeMap<Vec<u8>, Vec<u8>>;

/// The name and the value of a field line.
pub type Line = (Vec<u8>, Vec<u8>);

/// Adds a field line to `fields`.
pub fn add(fields: &mut Fields, name: &[u8], value: &[u8]) {
    fields
        .entry(name.to_ascii_lowercase())
        .and_modify(|all| {
            all.extend_from_slice(b", ");
            all.extend_from_slice(value);
        })
        .or_insert_with(|| value.to_vec());
}

/// A request as a program understood it.
#[derive(Clone, Default, PartialEq, Eq)]
pub struct Seen {
    /// The method.
    pub method: Vec<u8>,
    /// The request target as it was sent.
    pub target: Vec<u8>,
    /// The version, such as `1.1`.
    pub version: Vec<u8>,
    /// The authority that the request is for.
    pub authority: Vec<u8>,
    /// The content.
    pub content: Vec<u8>,
    /// The header fields.
    pub fields: Fields,
    /// The trailer fields.
    pub trailers: Fields,
}

fn put(out: &mut String, octets: &[u8]) {
    for octet in octets {
        let _ = write!(out, "{octet:02x}");
    }
    out.push('.');
}

fn take(group: &str) -> Option<Vec<u8>> {
    let digits = group.as_bytes().chunks(2);
    digits
        .map(|two| u8::from_str_radix(std::str::from_utf8(two).ok()?, 16).ok())
        .collect()
}

impl Seen {
    /// The value of the response field.
    #[must_use]
    pub fn write(&self) -> String {
        let mut out = String::new();
        for part in [
            &self.method,
            &self.target,
            &self.version,
            &self.authority,
            &self.content,
        ] {
            put(&mut out, part);
        }
        for (name, value) in &self.fields {
            put(&mut out, name);
            put(&mut out, value);
        }
        out.push('-');
        for (name, value) in &self.trailers {
            put(&mut out, name);
            put(&mut out, value);
        }
        out
    }

    /// Reads the value of the response field.
    #[must_use]
    pub fn read(text: &str) -> Option<Self> {
        let (head, trailers) = text.split_once('-')?;
        let groups =
            |text: &str| -> Option<Vec<Vec<u8>>> { text.split_terminator('.').map(take).collect() };
        let head = groups(head)?;
        let (parts, fields) = head.split_at_checked(5)?;
        let fields_of = |lines: &[Vec<u8>]| {
            let mut all = Fields::new();
            for [name, value] in lines.as_chunks().0 {
                add(&mut all, name, value);
            }
            all
        };
        Some(Self {
            method: parts[0].clone(),
            target: parts[1].clone(),
            version: parts[2].clone(),
            authority: parts[3].clone(),
            content: parts[4].clone(),
            fields: fields_of(fields),
            trailers: fields_of(&groups(trailers)?),
        })
    }
}

impl fmt::Debug for Seen {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            f,
            "{} {} {} for {}, content {}, fields {}, trailers {}",
            self.method.escape_ascii(),
            self.target.escape_ascii(),
            self.version.escape_ascii(),
            self.authority.escape_ascii(),
            self.content.escape_ascii(),
            Lines(&self.fields),
            Lines(&self.trailers),
        )
    }
}

struct Lines<'a>(&'a Fields);

impl fmt::Display for Lines<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("{")?;
        for (name, value) in self.0 {
            write!(f, " {}: {};", name.escape_ascii(), value.escape_ascii())?;
        }
        f.write_str(" }")
    }
}
