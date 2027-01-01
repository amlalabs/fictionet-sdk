use crate::{Error, decode_words, mime::unquote};
use alloc::{
    string::{String, ToString},
    vec::Vec,
};

/// A parsed mailbox. Local part spelling retains quotes and escapes.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Mailbox {
    /// Decoded phrase, if present.
    pub name: Option<String>,
    /// Local part, preserving case.
    pub local: String,
    /// Domain name or bracketed literal.
    pub domain: String,
}

/// One member of an address list.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum Address {
    /// A single mailbox.
    Mailbox(Mailbox),
    /// A named, possibly empty group.
    Group {
        /// Decoded display name.
        name: String,
        /// Mailboxes in source order.
        members: Vec<Mailbox>,
    },
}

#[derive(Default)]
struct Context {
    end: Option<char>,
    escaped: bool,
    comments: usize,
    angle: bool,
}

impl Context {
    const fn outside(&mut self, c: char) -> bool {
        if self.escaped {
            self.escaped = false;
            return false;
        }
        if c == '\\' && (self.end.is_some() || self.comments > 0) {
            self.escaped = true;
            return false;
        }
        if self.comments > 0 {
            match c {
                '(' => self.comments += 1,
                ')' => self.comments -= 1,
                _ => {}
            }
            return false;
        }
        if let Some(end) = self.end {
            if c == end {
                self.end = None;
            }
            return false;
        }
        match c {
            '(' => self.comments = 1,
            '[' => self.end = Some(']'),
            '"' => self.end = Some('"'),
            '<' => self.angle = true,
            '>' => self.angle = false,
            _ => return !self.angle,
        }
        false
    }
}

pub fn split_at_token(s: &str, token: char) -> (&str, &str) {
    let mut ctx = Context::default();
    for (i, c) in s.char_indices() {
        let starts_angle = c == '<' && ctx.end.is_none() && ctx.comments == 0 && !ctx.angle;
        if (ctx.outside(c) || starts_angle) && c == token {
            return (&s[..i], &s[i + c.len_utf8()..]);
        }
    }
    (s, "")
}

pub fn clean(s: &str, compact: bool) -> String {
    let mut ctx = Context::default();
    let mut out = String::new();
    for c in s.chars() {
        let comment = ctx.comments > 0;
        ctx.outside(c);
        if comment || ctx.comments > 0 {
            continue;
        }
        if !compact || ctx.end.is_some() || !c.is_ascii_whitespace() {
            out.push(c);
        }
    }
    out
}

fn phrase(s: &str) -> String {
    if s.starts_with('"') {
        unquote(s)
    } else {
        decode_words(s)
    }
}

fn mailbox(s: &str) -> Result<Mailbox, Error> {
    let mut name = None;
    let mut spec = s.trim();
    if let Some(before) = spec.strip_suffix('>') {
        let (display, inner) = split_at_token(before, '<');
        if !display.trim().is_empty() {
            name = Some(phrase(display.trim()));
        }
        spec = inner.trim();
        if spec.starts_with('@') {
            spec = split_at_token(spec, ':').1;
        }
    }
    let spec = clean(spec, true);
    let (local, domain) = split_at_token(&spec, '@');
    if local.is_empty() || domain.is_empty() || domain.contains('@') {
        return Err(Error::Address);
    }
    Ok(Mailbox {
        name,
        local: local.to_string(),
        domain: domain.to_string(),
    })
}

/// Read an unfolded address list, including comments, routes and empty entries.
///
/// # Errors
/// A mailbox lacks a local part or domain, or a group or quote is unfinished.
pub fn addresses(input: &str) -> Result<Vec<Address>, Error> {
    let s = clean(input, false);
    let mut group = None;
    let mut members = Vec::new();
    let mut out = Vec::new();
    let mut ctx = Context::default();
    let mut start = 0;
    for (i, c) in s.char_indices() {
        if !ctx.outside(c) || !matches!(c, ':' | ';' | ',') {
            continue;
        }
        let part = s[start..i].trim();
        start = i + 1;
        if c == ':' {
            if group.is_some() || part.is_empty() {
                return Err(Error::Address);
            }
            group = Some(phrase(part));
            continue;
        }
        if !part.is_empty() {
            let item = mailbox(part)?;
            if group.is_some() {
                members.push(item);
            } else {
                out.push(Address::Mailbox(item));
            }
        }
        if c == ';' {
            let name = group.take().ok_or(Error::Address)?;
            out.push(Address::Group {
                name,
                members: core::mem::take(&mut members),
            });
        }
    }
    if group.is_some() || ctx.angle || ctx.end.is_some() {
        return Err(Error::Address);
    }
    let tail = s[start..].trim();
    if !tail.is_empty() {
        out.push(Address::Mailbox(mailbox(tail)?));
    }
    Ok(out)
}

/// Extract Message-ID, In-Reply-To or References identifiers in order,
/// without brackets. Skip obsolete surrounding phrases and comments.
#[must_use]
pub fn message_ids(s: &str) -> Vec<String> {
    let s = clean(s, true);
    let mut out = Vec::new();
    let mut rest = s.as_str();
    while let Some((_, after)) = rest.split_once('<') {
        let Some((id, tail)) = after.split_once('>') else {
            break;
        };
        if let Some((a, b)) = id.split_once('@')
            && !a.is_empty()
            && !b.is_empty()
        {
            out.push(id.to_string());
        }
        rest = tail;
    }
    out
}

pub fn atom(s: &str) -> bool {
    if s.is_empty() || s.starts_with('.') || s.ends_with('.') || s.contains("..") {
        return false;
    }
    for c in s.chars() {
        if c.is_ascii()
            && !c.is_ascii_alphanumeric()
            && !"!#$%&'*+-./=?^_{|}~".contains(c)
            && c != '\x60'
        {
            return false;
        }
        if c.is_control() || c.is_whitespace() {
            return false;
        }
    }
    true
}

pub fn delimited(s: &str, open: char, close: char) -> bool {
    let Some(inner) = s.strip_prefix(open).and_then(|v| v.strip_suffix(close)) else {
        return false;
    };
    let mut escaped = false;
    for c in inner.chars() {
        if c.is_control() {
            return false;
        }
        if escaped {
            escaped = false;
        } else if c == '\\' && open == '"' {
            escaped = true;
        } else if c == open || c == close || open == '[' && (c == '\\' || c == ' ') {
            return false;
        }
    }
    !escaped
}
