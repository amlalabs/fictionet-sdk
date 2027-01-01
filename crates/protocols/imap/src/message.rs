//! Compute IMAP data from a parsed message. The store supplies flags,
//! internal dates, UIDs and modification sequences separately.
use crate::{Error, Section, SectionKind, Value as V, send::a};
use alloc::{string::String, vec, vec::Vec};
use fictionet_proto_message::{Address, Mailbox, Media, Message, Transfer, addresses};

fn string(s: &str) -> V {
    if s.is_ascii() && !s.contains(['\r', '\n']) {
        V::Quoted(String::from(s))
    } else {
        V::Literal(s.as_bytes().to_vec())
    }
}

fn field(msg: &Message<'_>, key: &str) -> V {
    match msg.field(key) {
        Some(f) => string(&f.unfolded()),
        None => a("NIL"),
    }
}

fn mailbox(m: &Mailbox) -> V {
    let name = match &m.name {
        Some(n) => string(n),
        None => a("NIL"),
    };
    V::List(vec![name, a("NIL"), string(&m.local), string(&m.domain)])
}

fn address_list(msg: &Message<'_>, key: &str) -> V {
    let mut out = Vec::new();
    for f in &msg.fields {
        if !f.name.eq_ignore_ascii_case(key.as_bytes()) {
            continue;
        }
        if let Ok(addrs) = addresses(&f.unfolded()) {
            for addr in addrs {
                match addr {
                    Address::Mailbox(m) => out.push(mailbox(&m)),
                    Address::Group { name, members } => {
                        out.push(V::List(vec![a("NIL"), a("NIL"), string(&name), a("NIL")]));
                        for m in members {
                            out.push(mailbox(&m));
                        }
                        out.push(V::List(vec![a("NIL"); 4]));
                    }
                }
            }
        }
    }
    if out.is_empty() {
        a("NIL")
    } else {
        V::List(out)
    }
}

/// The ten ENVELOPE fields in wire order. Missing Sender and Reply-To
/// inherit From.
#[must_use]
pub fn envelope(msg: &Message<'_>) -> V {
    let from = address_list(msg, "From");
    let mut out = vec![field(msg, "Date"), field(msg, "Subject"), from.clone()];
    for key in ["Sender", "Reply-To"] {
        if msg.field(key).is_none() {
            out.push(from.clone());
        } else {
            out.push(address_list(msg, key));
        }
    }
    for key in ["To", "Cc", "Bcc"] {
        out.push(address_list(msg, key));
    }
    out.push(field(msg, "In-Reply-To"));
    out.push(field(msg, "Message-ID"));
    V::List(out)
}

fn parameters(media: &Media) -> V {
    let mut fields = Vec::new();
    for (k, v) in &media.parameters {
        fields.extend([string(&k.to_ascii_uppercase()), string(v)]);
    }
    if fields.is_empty() {
        a("NIL")
    } else {
        V::List(fields)
    }
}

fn lines(bytes: &[u8]) -> V {
    let mut n = 0usize;
    for &c in bytes {
        if c == b'\n' {
            n += 1;
        }
    }
    a(n)
}

fn encoding(msg: &Message<'_>) -> V {
    string(match msg.transfer {
        Transfer::SevenBit => "7BIT",
        Transfer::EightBit => "8BIT",
        Transfer::Binary => "BINARY",
        Transfer::QuotedPrintable => "QUOTED-PRINTABLE",
        Transfer::Base64 => "BASE64",
        Transfer::Unknown => return field(msg, "Content-Transfer-Encoding"),
    })
}

fn languages(msg: &Message<'_>) -> V {
    let Some(f) = msg.field("Content-Language") else {
        return a("NIL");
    };
    let value = f.unfolded();
    if !value.contains(',') {
        return string(value.trim());
    }
    let mut tags = Vec::new();
    for language in value.split(',') {
        tags.push(string(language.trim()));
    }
    V::List(tags)
}

/// BODY or, when extended, BODYSTRUCTURE. Sizes are transfer-encoded sizes.
#[must_use]
pub fn structure(msg: &Message<'_>, extended: bool) -> V {
    let (kind, sub) = msg
        .media
        .kind
        .split_once('/')
        .unwrap_or(("application", "octet-stream"));
    let mut out = Vec::new();
    if kind == "multipart" && !msg.parts.is_empty() {
        for p in &msg.parts {
            out.push(structure(p, extended));
        }
        out.push(string(&sub.to_ascii_uppercase()));
        if extended {
            out.push(parameters(&msg.media));
        }
    } else {
        out.extend([
            string(&kind.to_ascii_uppercase()),
            string(&sub.to_ascii_uppercase()),
            parameters(&msg.media),
            field(msg, "Content-ID"),
            field(msg, "Content-Description"),
            encoding(msg),
            a(msg.body.len()),
        ]);
        if kind == "text" {
            out.push(lines(msg.body));
        } else if matches!(msg.media.kind.as_str(), "message/rfc822" | "message/global")
            && let Some(p) = msg.parts.first()
        {
            out.extend([envelope(p), structure(p, extended), lines(msg.body)]);
        }
        if extended {
            out.push(field(msg, "Content-MD5"));
        }
    }
    if extended {
        let disposition = match &msg.disposition {
            Some(d) => V::List(vec![string(&d.kind.to_ascii_uppercase()), parameters(d)]),
            None => a("NIL"),
        };
        out.extend([disposition, languages(msg), field(msg, "Content-Location")]);
    }
    V::List(out)
}

fn headers(msg: &Message<'_>, exclude: bool, names: &[String]) -> Vec<u8> {
    let mut out = Vec::new();
    for field in &msg.fields {
        let mut found = false;
        for name in names {
            if field.name.eq_ignore_ascii_case(name.as_bytes()) {
                found = true;
                break;
            }
        }
        if found != exclude {
            out.extend_from_slice(field.raw);
        }
    }
    out.extend_from_slice(b"\r\n");
    out
}

fn part<'a>(mut msg: &'a Message<'a>, path: &[u32]) -> Option<&'a Message<'a>> {
    for (i, &n) in path.iter().enumerate() {
        if i != 0 {
            if matches!(msg.media.kind.as_str(), "message/rfc822" | "message/global") {
                msg = msg.parts.first()?;
            } else if !msg.media.kind.starts_with("multipart/") {
                return None;
            }
        }
        if msg.media.kind.starts_with("multipart/") {
            msg = msg.parts.get(n.checked_sub(1)? as usize)?;
        } else if n != 1 {
            return None;
        }
    }
    Some(msg)
}

fn decoded(entity: &Message<'_>) -> Result<Vec<u8>, Error> {
    let data = entity.decoded().map_err(|_| Error::Encoding)?;
    if !entity.media.kind.starts_with("text/") {
        return Ok(data);
    }
    let mut cr = false;
    let mut out = Vec::with_capacity(data.len());
    for byte in data {
        match byte {
            b'\n' if cr => (),
            b'\n' | b'\r' => out.extend_from_slice(b"\r\n"),
            _ => out.push(byte),
        }
        cr = byte == b'\r';
    }
    Ok(out)
}

/// Section value. A missing part gives NIL. Partial ranges apply after
/// filtering headers or decoding a BINARY section.
///
/// # Errors
/// Returns an encoding error when transfer decoding fails.
pub fn section(msg: &Message<'_>, s: &Section) -> Result<V, Error> {
    let Some(entity) = part(msg, &s.path) else {
        return Ok(a("NIL"));
    };
    let binary = matches!(s.kind, SectionKind::Binary | SectionKind::BinarySize);
    let mut data = if binary {
        if s.path.is_empty() {
            msg.raw.to_vec()
        } else {
            decoded(entity)?
        }
    } else if s.kind == SectionKind::Body {
        if s.path.is_empty() {
            msg.raw.to_vec()
        } else {
            entity.body.to_vec()
        }
    } else if s.kind == SectionKind::Mime {
        entity.headers.to_vec()
    } else {
        let target = if s.path.is_empty() {
            msg
        } else if matches!(
            entity.media.kind.as_str(),
            "message/rfc822" | "message/global"
        ) {
            let Some(p) = entity.parts.first() else {
                return Ok(a("NIL"));
            };
            p
        } else {
            return Ok(a("NIL"));
        };
        match &s.kind {
            SectionKind::Header => target.headers.to_vec(),
            SectionKind::Text => target.body.to_vec(),
            SectionKind::Fields(exclude, names) => headers(target, *exclude, names),
            _ => return Err(Error::Syntax),
        }
    };
    if s.kind == SectionKind::BinarySize {
        return Ok(a(data.len()));
    }
    if let Some((start, len)) = s.partial {
        let end = start.saturating_add(len).min(data.len() as u64) as usize;
        data = data[start.min(end as u64) as usize..end].to_vec();
    }
    if binary && data.contains(&0) {
        Ok(V::Binary(data))
    } else {
        Ok(V::Literal(data))
    }
}
