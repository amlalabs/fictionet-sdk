//! Citations: which document and which sections a quote names.

/// A cited document.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Source {
    /// An RFC, by number.
    Rfc(u32),
    /// An Internet-Draft, by its full name with its version.
    Draft(String),
    /// A document that is not an RFC or an Internet-Draft (an IEEE or ITU-T
    /// standard, the Modbus specification, an erratum), as cited.
    Other(String),
    /// A section cited with no document named anywhere in its comment.
    Missing,
}

impl Source {
    /// The file name of the vendored text, for an RFC or an Internet-Draft.
    pub fn file_name(&self) -> Option<String> {
        match self {
            Self::Rfc(number) => Some(format!("rfc{number}.txt")),
            Self::Draft(name) => Some(format!("{name}.txt")),
            Self::Other(_) | Self::Missing => None,
        }
    }
}

impl std::fmt::Display for Source {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Rfc(number) => write!(f, "RFC {number}"),
            Self::Draft(name) | Self::Other(name) => f.write_str(name),
            Self::Missing => f.write_str("(no document)"),
        }
    }
}

/// The sections a citation names.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Sections {
    /// No section: the whole document.
    Whole,
    /// Any of these sections, each with its subsections.
    Listed(Vec<String>),
    /// Every section from the first to the last, inclusive.
    Range(String, String),
    /// Any of the sections whose headings start with these names (old RFCs
    /// without numbered sections: `RFC 894, Frame Format and Address
    /// Mappings`).
    Named(Vec<String>),
    /// A name before a colon in prose (`RFC 768 Fields: "..."`): the
    /// section with that heading when the text has one; otherwise the name
    /// labels the quote (`RFC 5961 ACK check:`, `RFC 2131 Figure 2:`) and
    /// names no section.
    Label(String),
}

/// A citation of a quote.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Citation {
    /// The document.
    pub source: Source,
    /// The sections.
    pub sections: Sections,
    /// The citation as written.
    pub text: String,
}

/// Internet-Drafts the specs cite by a short name, with the full name the
/// same files give it (`rfc/ssh/SshConnection.lean`: "`SshStrictKex`
/// (draft-miller-sshm-strict-kex-01)").
const ALIASES: [(&str, &str); 1] = [("strict-kex-01", "draft-miller-sshm-strict-kex-01")];

/// How citations of documents other than RFCs and Internet-Drafts begin.
const OTHER_SOURCES: [&str; 15] = [
    "IEEE", "ITU-T", "X.6", "UAX", "ECMA-", "SEC 1", "SEC 2", "FIPS", "WHATWG", "[", "NIST",
    "Unicode", "ISO", "Modbus", "MODBUS",
];

/// A document named in `text`: (start, end, source).
fn next_source(text: &str, from: usize) -> Option<(usize, usize, Source)> {
    let bytes = text.as_bytes();
    let mut at = from;
    while at < bytes.len() {
        let boundary = at == 0 || !bytes[at - 1].is_ascii_alphanumeric();
        if boundary && let Some(found) = source_at(text, at) {
            return Some(found);
        }
        at += 1;
        while at < bytes.len() && !text.is_char_boundary(at) {
            at += 1;
        }
    }
    None
}

/// The document named at byte `at` of `text`, if one starts there.
fn source_at(text: &str, at: usize) -> Option<(usize, usize, Source)> {
    let rest = &text[at..];
    if let Some(after) = rest.strip_prefix("RFC") {
        // `RFC 9293`, `RFC-9293`, and `RFC` at a line's end with the number
        // on the next line of the prose.
        let digits_from = if after.starts_with('-') {
            1
        } else {
            let space = after.len() - after.trim_start_matches([' ', '\t']).len();
            let rest = &after[space..];
            match rest.strip_prefix('\n') {
                Some(next) => space + 1 + next.len() - next.trim_start_matches([' ', '\t']).len(),
                None => usize::from(space == 1),
            }
        };
        let digits = after[digits_from..]
            .bytes()
            .take_while(u8::is_ascii_digit)
            .count();
        if digits == 0 {
            return None;
        }
        let end = at + 3 + digits_from + digits;
        if text
            .as_bytes()
            .get(end)
            .is_some_and(u8::is_ascii_alphanumeric)
        {
            return None;
        }
        let number = text[end - digits..end].parse().ok()?;
        return Some((at, end, Source::Rfc(number)));
    }
    if rest.starts_with("draft-") {
        let len = rest
            .bytes()
            .take_while(|b| b.is_ascii_lowercase() || b.is_ascii_digit() || *b == b'-')
            .count();
        let name = rest[..len].trim_end_matches('-');
        let version = name.rsplit('-').next().unwrap_or("");
        if version.len() == 2 && version.bytes().all(|b| b.is_ascii_digit()) {
            return Some((at, at + name.len(), Source::Draft(name.to_owned())));
        }
        return None;
    }
    for (alias, name) in ALIASES {
        if rest.starts_with(alias) {
            return Some((at, at + alias.len(), Source::Draft(name.to_owned())));
        }
    }
    None
}

/// The last RFC or Internet-Draft named in `text`.
pub fn last_source(text: &str) -> Option<Source> {
    let mut found = None;
    let mut from = 0;
    while let Some((_, end, source)) = next_source(text, from) {
        found = Some(source);
        from = end;
    }
    found
}

/// Whether `text` names a document of any kind.
pub fn names_document(text: &str) -> bool {
    next_source(text, 0).is_some() || OTHER_SOURCES.iter().any(|p| text.contains(p))
}

/// The citation line of a block (`RFC 9293 3.10.7.4`, without the colon),
/// if it is one.
pub fn block_citation(head: &str) -> Option<Citation> {
    if let Some((0, end, source)) = next_source(head, 0) {
        return Some(Citation {
            source,
            sections: sections(&head[end..], Named::Allowed),
            text: head.to_owned(),
        });
    }
    if OTHER_SOURCES.iter().any(|p| head.starts_with(p)) {
        return Some(other(head));
    }
    None
}

/// The citation of a header (`RFC 9293 §3.8.3`): the first document it
/// names; with none, a section of the comment's last document `last`.
pub fn header_citation(text: &str, last: Option<&Source>) -> Citation {
    if let Some((_, end, source)) = next_source(text, 0) {
        return Citation {
            source,
            sections: sections(&text[end..], Named::Allowed),
            text: text.to_owned(),
        };
    }
    let trimmed = text.trim();
    let section_only = trimmed.starts_with('§')
        || trimmed.starts_with("section")
        || trimmed.starts_with("Section")
        || trimmed.starts_with(|c: char| c.is_ascii_digit());
    if section_only && !OTHER_SOURCES.iter().any(|p| text.contains(p)) {
        return Citation {
            source: last.cloned().unwrap_or(Source::Missing),
            sections: sections(trimmed, Named::Allowed),
            text: text.to_owned(),
        };
    }
    other(text)
}

/// A citation of a document that is not vendored.
fn other(text: &str) -> Citation {
    Citation {
        source: Source::Other(text.trim().to_owned()),
        sections: Sections::Whole,
        text: text.to_owned(),
    }
}

/// The citation nearest before byte `before` of a paragraph: the last
/// document named before it, with the sections that follow the name.
pub fn inline_before(paragraph: &str, before: usize) -> Option<(usize, Citation)> {
    let mut found = None;
    let mut from = 0;
    while let Some((start, end, source)) = next_source(paragraph, from) {
        if end > before {
            break;
        }
        found = Some((start, end, source));
        from = end;
    }
    let (start, end, source) = found?;
    if ends_sentence(&paragraph[end..before]) {
        return None;
    }
    Some((
        end,
        Citation {
            source,
            sections: sections(&paragraph[end..before], Named::BeforeColon),
            text: citation_text(&paragraph[start..before]),
        },
    ))
}

/// Whether `text`, outside the passages it quotes, ends a sentence: a
/// full stop followed by whitespace and a capital, or by whitespace alone
/// at its end; a blank line; a line starting a list item or table row.
fn ends_sentence(text: &str) -> bool {
    let mut quoted = false;
    let chars: Vec<char> = text.chars().collect();
    for (i, &c) in chars.iter().enumerate() {
        match c {
            '\n' if !quoted => {
                let rest = &chars[i + 1..];
                // The last line of `text` is cut at the quote: only whole
                // lines are read here.
                let Some(len) = rest.iter().position(|c| *c == '\n') else {
                    continue;
                };
                let line: String = rest[..len].iter().collect();
                let line = line.trim_start();
                if line.is_empty() || ["* ", "- ", "| "].iter().any(|p| line.starts_with(p)) {
                    return true;
                }
            }
            '"' => quoted = !quoted,
            '\u{201c}' => quoted = true,
            '\u{201d}' => quoted = false,
            '.' if !quoted => {
                let mut rest = chars[i + 1..].iter();
                let space = rest.next().is_some_and(|c| c.is_whitespace());
                let next = rest.find(|c| !c.is_whitespace());
                // A full stop just before the quote ends the sentence too.
                if space && next.is_none_or(|c| c.is_uppercase()) {
                    return true;
                }
            }
            _ => {}
        }
    }
    false
}

/// The citation as written, up to the next quotation mark, at most 80
/// characters.
fn citation_text(text: &str) -> String {
    let end = text.find(['"', '\u{201c}']).unwrap_or(text.len());
    text[..end]
        .split_whitespace()
        .collect::<Vec<_>>()
        .join(" ")
        .chars()
        .take(80)
        .collect()
}

/// The citation nearest after byte `after` of a paragraph, within the
/// same sentence.
///
/// The quote ends at `after`, just past its closing mark. A citation past a
/// closing parenthesis or a semicolon is of the clause after it, and one
/// after a quote that ends its sentence (a full stop, question mark or
/// exclamation mark inside it, then whitespace and a capital: `"... limit."
/// RFC 9113 ...`) is of the next sentence.
pub fn inline_after(paragraph: &str, after: usize) -> Option<(usize, Citation)> {
    let (start, end, source) = next_source(paragraph, after)?;
    let between = &paragraph[after..start];
    if ends_sentence(between)
        || between.contains(['"', '\u{201c}', ')', ';'])
        || (quote_ends_sentence(&paragraph[..after])
            && between.starts_with(char::is_whitespace)
            && paragraph[after..]
                .trim_start()
                .starts_with(char::is_uppercase))
    {
        return None;
    }
    let tail = &paragraph[end..];
    let stop = tail.find([')', ';', '\n']).unwrap_or(tail.len());
    Some((
        start,
        Citation {
            source,
            sections: sections(&tail[..stop], Named::Never),
            text: citation_text(&paragraph[start..end + stop]),
        },
    ))
}

/// Whether the quote that `text` ends with (its closing mark the last
/// character) ends with a full stop, a question mark or an exclamation mark.
fn quote_ends_sentence(text: &str) -> bool {
    let mut chars = text.chars().rev();
    chars.next();
    chars.next().is_some_and(|c| matches!(c, '.' | '?' | '!'))
}

/// Whether a citation may name a section by its heading.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Named {
    /// Yes (headers and block citations).
    Allowed,
    /// Only a short name followed by a colon (`RFC 768 Fields: "..."`).
    BeforeColon,
    /// No.
    Never,
}

/// The sections named by the text after a document name.
fn sections(text: &str, named: Named) -> Sections {
    let mut rest = skip_section_words(text);
    let Some((first, after)) = section_id(rest) else {
        return named_section(rest, named);
    };
    rest = after;
    let mut listed = vec![first];
    loop {
        let trimmed = rest.trim_start();
        let (range, after_sep) = if let Some(r) = strip_any(trimmed, &["to ", "– ", "- "]) {
            (true, r)
        } else if let Some(r) = strip_any(trimmed, &["and ", ", and ", ","]) {
            (false, r)
        } else {
            break;
        };
        let Some((next, after)) = section_id(skip_section_words(after_sep)) else {
            break;
        };
        if range {
            let from = listed.pop().unwrap_or_default();
            return Sections::Range(from, next);
        }
        listed.push(next);
        rest = after;
    }
    Sections::Listed(listed)
}

/// `text` without the first of `prefixes` it starts with.
fn strip_any<'a>(text: &'a str, prefixes: &[&str]) -> Option<&'a str> {
    prefixes.iter().find_map(|p| text.strip_prefix(p))
}

/// `text` without leading spaces, commas, `§` and the words "section",
/// "sections", "Section", "Sections".
fn skip_section_words(text: &str) -> &str {
    let mut rest = text;
    loop {
        let trimmed = rest.trim_start_matches([' ', ',', '§', '\n']);
        let next = strip_any(trimmed, &["sections ", "section ", "Sections ", "Section "]);
        match next {
            Some(after) => rest = after,
            None => return trimmed,
        }
    }
}

/// A section number at the start of `text` (`3.10.7.4`, `A.1`,
/// `Appendix B.2`, `B`), normalised (`Appendix ` and a final dot dropped),
/// and the text after it.
fn section_id(text: &str) -> Option<(String, &str)> {
    let (appendix, body) = match text.strip_prefix("Appendix ") {
        Some(after) => (true, after.trim_start_matches('§')),
        None => (false, text),
    };
    let bytes = body.as_bytes();
    let first = *bytes.first()?;
    let mut end = if first.is_ascii_digit() {
        bytes.iter().take_while(|b| b.is_ascii_digit()).count()
    } else if first.is_ascii_uppercase() {
        // `A.1`, and `B2.1` (RFC 4302 numbers its appendix so).
        1 + bytes[1..].iter().take_while(|b| b.is_ascii_digit()).count()
    } else {
        return None;
    };
    while end + 1 < bytes.len() && bytes[end] == b'.' && bytes[end + 1].is_ascii_digit() {
        end += 1;
        end += bytes[end..]
            .iter()
            .take_while(|b| b.is_ascii_digit())
            .count();
    }
    if bytes.get(end).is_some_and(u8::is_ascii_alphanumeric) {
        return None;
    }
    if first.is_ascii_uppercase() && end == 1 && !appendix {
        // A lone capital is an appendix only when followed by punctuation
        // or the end: "B," "B:" "B." but not "Broadcast".
        if bytes.get(1).is_some_and(|b| *b == b' ') {
            return None;
        }
    }
    let rest = &body[end..];
    let rest = rest.strip_prefix('.').map_or(rest, |r| {
        if r.starts_with(|c: char| c.is_whitespace() || c == ',' || c == ':') || r.is_empty() {
            r
        } else {
            rest
        }
    });
    Some((super::sections::without_zero(&body[..end]).to_owned(), rest))
}

/// A section named by its heading, or none.
fn named_section(text: &str, named: Named) -> Sections {
    let quoted = text.strip_prefix('"').and_then(|t| t.split('"').next());
    let name = match named {
        Named::Never => return Sections::Whole,
        Named::Allowed => {
            quoted.unwrap_or_else(|| text.split([',', ':', '(', ';']).next().unwrap_or(""))
        }
        Named::BeforeColon => {
            let Some(colon) = text.find(':') else {
                return Sections::Whole;
            };
            let name = &text[..colon];
            let short = name.split_whitespace().count() <= 4;
            let capital = name.trim().starts_with(|c: char| c.is_ascii_uppercase());
            if !(short && capital) || name.contains(['"', '(', ',']) {
                return Sections::Whole;
            }
            let label = name.split_whitespace().collect::<Vec<_>>().join(" ");
            return Sections::Label(label);
        }
    };
    let name = name.split_whitespace().collect::<Vec<_>>().join(" ");
    let parts: Vec<String> = name
        .split(" and ")
        .map(|n| n.trim().to_owned())
        .filter(|n| !n.is_empty())
        .collect();
    if parts.is_empty() {
        Sections::Whole
    } else {
        Sections::Named(parts)
    }
}
