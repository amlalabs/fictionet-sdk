use crate::{Error, decimal, safe};
use alloc::{
    format,
    string::{String, ToString},
    vec::Vec,
};
use core::{
    fmt::Write,
    net::{Ipv4Addr, Ipv6Addr},
};

/// Declared body transport.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Body {
    /// Seven bit lines.
    SevenBit,
    /// Eight bit lines.
    EightBit,
}

/// Amount of original mail to return in a failure report.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Return {
    /// Entire message.
    Full,
    /// Headers only.
    Headers,
}

/// MAIL FROM with extension parameters. Addresses omit the angle brackets.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct Mail {
    /// Reverse path, empty for a notification.
    pub from: String,
    /// Estimated message size before dot transparency.
    pub size: Option<u64>,
    /// BODY parameter.
    pub body: Option<Body>,
    /// Permit UTF-8 in envelope and headers.
    pub utf8: bool,
    /// DSN return preference.
    pub ret: Option<Return>,
    /// Decoded case-sensitive envelope identifier.
    pub envid: Option<String>,
    /// Decoded AUTH submitter identity, including the special <> value.
    pub auth: Option<String>,
}

/// Requested delivery notifications.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Notify {
    /// Never send a DSN.
    Never,
    /// Report success.
    Success,
    /// Report failure.
    Failure,
    /// Report delay.
    Delay,
}

/// RCPT TO with per-recipient DSN options.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct Recipient {
    /// Forward path without angle brackets.
    pub to: String,
    /// Empty means the default of failure and delay.
    pub notify: Vec<Notify>,
    /// Address type, semicolon and decoded original address.
    pub original: Option<String>,
}

/// SMTP domain or address literal. DNS and IDNA preparation belong to the caller.
#[must_use]
pub fn domain(name: &str, utf8: bool) -> bool {
    if name.len() > 255 || !utf8 && !name.is_ascii() {
        return false;
    }
    if let Some(inner) = name.strip_prefix('[').and_then(|s| s.strip_suffix(']')) {
        if let Some((kind, ip)) = inner.split_once(':') {
            return kind.eq_ignore_ascii_case("IPv6") && ip.parse::<Ipv6Addr>().is_ok();
        }
        return inner.parse::<Ipv4Addr>().is_ok();
    }
    for label in name.split('.') {
        if label.is_empty() || label.len() > 63 || label.starts_with('-') || label.ends_with('-') {
            return false;
        }
        for c in label.chars() {
            if c.is_ascii() && !c.is_ascii_alphanumeric() && c != '-'
                || c.is_control()
                || c.is_whitespace()
            {
                return false;
            }
        }
    }
    true
}

fn local_part(s: &str) -> bool {
    if s.is_empty() || s.len() > 64 {
        return false;
    }
    if let Some(q) = s.strip_prefix('"').and_then(|v| v.strip_suffix('"')) {
        let mut escape = false;
        for c in q.chars() {
            if c.is_control() {
                return false;
            }
            if escape {
                escape = false;
            } else if c == '\\' {
                escape = true;
            } else if c == '"' {
                return false;
            }
        }
        return !escape;
    }
    if s.starts_with('.') || s.ends_with('.') || s.contains("..") {
        return false;
    }
    for c in s.chars() {
        if c.is_ascii() && !c.is_ascii_alphanumeric() && !"!#$%&'*+-./=?^_\x60{|}~".contains(c) {
            return false;
        }
        if c.is_control() || c.is_whitespace() {
            return false;
        }
    }
    true
}

fn path(s: &str, reverse: bool) -> Result<(), Error> {
    if s.len() > 254 {
        return Err(Error::Length);
    }
    if reverse && s.is_empty() || !reverse && s.eq_ignore_ascii_case("postmaster") {
        return Ok(());
    }
    let (local, host) = s.rsplit_once('@').ok_or(Error::Path)?;
    if !local_part(local) || !domain(host, true) {
        return Err(Error::Path);
    }
    Ok(())
}

fn envelope<'a>(line: &'a str, prefix: &str, reverse: bool) -> Result<(&'a str, &'a str), Error> {
    safe(line)?;
    if !line
        .get(..prefix.len())
        .is_some_and(|p| p.eq_ignore_ascii_case(prefix))
    {
        return Err(Error::Syntax);
    }
    let rest = line[prefix.len()..]
        .trim_start_matches(' ')
        .strip_prefix('<')
        .ok_or(Error::Path)?;
    let mut quoted = false;
    let mut escape = false;
    for (i, c) in rest.char_indices() {
        if escape {
            escape = false;
            continue;
        }
        if c == '\\' && quoted {
            escape = true;
            continue;
        }
        if c == '"' {
            quoted = !quoted;
        }
        if c == '>' && !quoted {
            if i > 254 {
                return Err(Error::Length);
            }
            let mut addr = &rest[..i];
            if addr.starts_with('@') {
                let (routes, mailbox) = addr.split_once(':').ok_or(Error::Path)?;
                for route in routes.split(',') {
                    if !domain(route.strip_prefix('@').ok_or(Error::Path)?, true) {
                        return Err(Error::Path);
                    }
                }
                addr = mailbox;
            }
            path(addr, reverse)?;
            let tail = &rest[i + 1..];
            if !tail.is_empty() && !tail.starts_with(' ') {
                return Err(Error::Syntax);
            }
            return Ok((addr, tail));
        }
    }
    Err(Error::Path)
}

fn xtext(s: &str, max: usize) -> Result<String, Error> {
    if s.len() > max {
        return Err(Error::Length);
    }
    if s.is_empty() || !s.is_ascii() {
        return Err(Error::Syntax);
    }
    let mut out = String::new();
    let mut i = 0;
    while i < s.len() {
        let b = s.as_bytes()[i];
        i += 1;
        if b == b'+' {
            let hex = s.get(i..i + 2).ok_or(Error::Syntax)?;
            if hex.contains(['+', '-']) || hex.to_ascii_uppercase() != hex {
                return Err(Error::Syntax);
            }
            let c = u8::from_str_radix(hex, 16).map_err(|_| Error::Syntax)?;
            if !(32..=126).contains(&c) {
                return Err(Error::Syntax);
            }
            out.push(char::from(c));
            i += 2;
        } else if b == b'=' || !b.is_ascii_graphic() {
            return Err(Error::Syntax);
        } else {
            out.push(char::from(b));
        }
    }
    Ok(out)
}

fn encode(s: &str) -> String {
    let mut out = String::new();
    for c in s.bytes() {
        if !c.is_ascii_graphic() || c == b'+' || c == b'=' {
            let _ = write!(out, "+{c:02X}");
        } else {
            out.push(char::from(c));
        }
    }
    out
}

// Keep a malformed UTF-8 address as received for Original-Recipient.
fn unitext(mut encoded: &str) -> Option<String> {
    let mut decoded = String::new();
    while let Some((head, tail)) = encoded.split_once('\\') {
        let (hex, rest) = tail.strip_prefix("x{")?.split_once('}')?;
        if hex.len() < 2 || hex.len() > 6 || hex.starts_with(['+', '0']) {
            return None;
        }
        let c = char::from_u32(u32::from_str_radix(hex, 16).ok()?)?;
        if c.is_control() || c.is_ascii() && !matches!(c, ' ' | '+' | '=' | '\\') {
            return None;
        }
        decoded.push_str(head);
        decoded.push(c);
        encoded = rest;
    }
    decoded.push_str(encoded);
    if path(&decoded, false).is_err() {
        return None;
    }
    Some(decoded)
}

fn original_address(kind: &str, addr: &str) -> Result<String, Error> {
    if !kind.eq_ignore_ascii_case("utf-8") {
        return xtext(addr, 500);
    }
    if addr.is_empty() || addr.contains(['+', '=']) {
        return Err(Error::Syntax);
    }
    Ok(unitext(addr).unwrap_or_else(|| addr.to_string()))
}

fn encode_original(kind: &str, addr: &str) -> String {
    if !kind.eq_ignore_ascii_case("utf-8") {
        return encode(addr);
    }
    let mut out = String::new();
    for c in addr.chars() {
        if !c.is_ascii_graphic() || matches!(c, '+' | '=' | '\\') {
            let _ = write!(out, "\\x{{{:02X}}}", u32::from(c));
        } else {
            out.push(c);
        }
    }
    out
}

fn set<T>(slot: &mut Option<T>, value: T) -> Result<(), Error> {
    if slot.is_some() {
        return Err(Error::Duplicate);
    }
    *slot = Some(value);
    Ok(())
}

impl Mail {
    /// Parse a MAIL command, ignoring obsolete source routes.
    ///
    /// # Errors
    /// Bad path or missing, unsupported or duplicate parameters.
    pub fn parse(line: &str) -> Result<Self, Error> {
        let (addr, tail) = envelope(line, "MAIL FROM:", true)?;
        let mut mail = Self {
            from: addr.to_string(),
            ..Self::default()
        };
        for item in tail.split_ascii_whitespace() {
            if item.eq_ignore_ascii_case("SMTPUTF8") {
                if mail.utf8 {
                    return Err(Error::Duplicate);
                }
                mail.utf8 = true;
                continue;
            }
            let (key, v) = item.split_once('=').ok_or(Error::Syntax)?;
            match key.to_ascii_uppercase().as_str() {
                "SIZE" if v.len() <= 20 => set(&mut mail.size, decimal(v)?)?,
                "BODY" => set(
                    &mut mail.body,
                    match v.to_ascii_uppercase().as_str() {
                        "7BIT" => Body::SevenBit,
                        "8BITMIME" => Body::EightBit,
                        _ => return Err(Error::Syntax),
                    },
                )?,
                "RET" => set(
                    &mut mail.ret,
                    match v.to_ascii_uppercase().as_str() {
                        "FULL" => Return::Full,
                        "HDRS" => Return::Headers,
                        _ => return Err(Error::Syntax),
                    },
                )?,
                "ENVID" => set(&mut mail.envid, xtext(v, 100)?)?,
                "AUTH" => {
                    let identity = xtext(v, 500)?;
                    if identity != "<>" {
                        path(&identity, true)?;
                    }
                    set(&mut mail.auth, identity)?;
                }
                "SMTPUTF8" | "SIZE" => return Err(Error::Syntax),
                _ => return Err(Error::Unsupported),
            }
        }
        if !mail.utf8 && !addr.is_ascii() {
            return Err(Error::Path);
        }
        Ok(mail)
    }

    /// Format a command without checking advertised extensions.
    ///
    /// # Errors
    /// Invalid address or parameters.
    pub fn write(&self) -> Result<Vec<u8>, Error> {
        let mut line = format!("MAIL FROM:<{}>", self.from);
        if let Some(n) = self.size {
            let _ = write!(line, " SIZE={n}");
        }
        if let Some(b) = self.body {
            line.push_str(match b {
                Body::SevenBit => " BODY=7BIT",
                Body::EightBit => " BODY=8BITMIME",
            });
        }
        if self.utf8 {
            line.push_str(" SMTPUTF8");
        }
        if let Some(r) = self.ret {
            line.push_str(match r {
                Return::Full => " RET=FULL",
                Return::Headers => " RET=HDRS",
            });
        }
        for (k, v) in [("ENVID", &self.envid), ("AUTH", &self.auth)] {
            if let Some(value) = v {
                let _ = write!(line, " {k}={}", encode(value));
            }
        }
        if &Self::parse(&line)? != self {
            return Err(Error::Syntax);
        }
        line.push_str("\r\n");
        Ok(line.into_bytes())
    }
}

impl Recipient {
    /// Parse an RCPT command. The session controls UTF-8 permission.
    ///
    /// # Errors
    /// Invalid address, DSN syntax or unsupported extension.
    pub fn parse(line: &str) -> Result<Self, Error> {
        let (to, tail) = envelope(line, "RCPT TO:", false)?;
        let mut rcpt = Self {
            to: to.to_string(),
            ..Self::default()
        };
        for item in tail.split_ascii_whitespace() {
            let (k, v) = item.split_once('=').ok_or(Error::Syntax)?;
            if k.eq_ignore_ascii_case("ORCPT") {
                let (kind, addr) = v.split_once(';').ok_or(Error::Syntax)?;
                if kind.is_empty() || v.len() > 500 {
                    return Err(Error::Syntax);
                }
                for b in kind.bytes() {
                    if !b.is_ascii_alphanumeric() && b != b'-' {
                        return Err(Error::Syntax);
                    }
                }
                set(
                    &mut rcpt.original,
                    format!("{kind};{}", original_address(kind, addr)?),
                )?;
            } else if k.eq_ignore_ascii_case("NOTIFY") {
                if !rcpt.notify.is_empty() {
                    return Err(Error::Duplicate);
                }
                for word in v.split(',') {
                    let flag = match word.to_ascii_uppercase().as_str() {
                        "SUCCESS" => Notify::Success,
                        "FAILURE" => Notify::Failure,
                        "DELAY" => Notify::Delay,
                        "NEVER" => Notify::Never,
                        _ => return Err(Error::Syntax),
                    };
                    if rcpt.notify.contains(&flag) {
                        return Err(Error::Duplicate);
                    }
                    rcpt.notify.push(flag);
                }
                if rcpt.notify.len() > 1 && rcpt.notify.contains(&Notify::Never) {
                    return Err(Error::Syntax);
                }
            } else {
                return Err(Error::Unsupported);
            }
        }
        Ok(rcpt)
    }

    /// Format the recipient and DSN options.
    ///
    /// # Errors
    /// Invalid forward path or options.
    pub fn write(&self) -> Result<Vec<u8>, Error> {
        let mut line = format!("RCPT TO:<{}>", self.to);
        for (i, item) in self.notify.iter().enumerate() {
            line.push_str(if i == 0 { " NOTIFY=" } else { "," });
            line.push_str(match item {
                Notify::Success => "SUCCESS",
                Notify::Failure => "FAILURE",
                Notify::Delay => "DELAY",
                Notify::Never => "NEVER",
            });
        }
        if let Some(original) = &self.original {
            let (kind, addr) = original.split_once(';').ok_or(Error::Syntax)?;
            let _ = write!(line, " ORCPT={kind};{}", encode_original(kind, addr));
        }
        if &Self::parse(&line)? != self {
            return Err(Error::Syntax);
        }
        line.push_str("\r\n");
        Ok(line.into_bytes())
    }

    /// Whether the sender requested a report. A null sender always suppresses it.
    #[must_use]
    pub fn requests(&self, mail: &Mail, condition: Notify) -> bool {
        if mail.from.is_empty() || condition == Notify::Never {
            return false;
        }
        if self.notify.is_empty() {
            return matches!(condition, Notify::Failure | Notify::Delay);
        }
        self.notify.contains(&condition)
    }
}
