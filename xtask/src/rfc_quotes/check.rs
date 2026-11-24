//! Checking one quote against its document.

use super::cite::{Citation, Sections};
use super::doc::{Document, normalise};
use super::sections::{named_at, named_span, span};

/// The result of checking one quote.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Status {
    /// The quote's lines are the document's lines in the cited section,
    /// each with its leading and trailing whitespace dropped.
    Exact,
    /// The quote is in the cited section once whitespace, line breaks and
    /// page breaks are normalised (see `doc::normalise`).
    Normalised,
    /// The parts of the quote between its elision marks (`...`, `[...]`,
    /// `…`) are in the cited section, in order, once normalised.
    Elided,
    /// The quote's paragraphs (split at its blank lines) are each in the
    /// cited section, in order, once normalised, with text of the section
    /// left out between them.
    Passages,
    /// The quote is in the document, but not in the cited section.
    WrongSection(String),
    /// The quote is not in the document; the nearest text the document has.
    NotFound(String),
}

/// Checks a quote of `document` cited by `citation`.
pub fn check(document: &Document, citation: &Citation, text: &[String]) -> Status {
    let quote = normalise(text);
    if quote.is_empty() {
        return Status::NotFound("the quote is empty".to_owned());
    }
    let allowed = allowed_lines(document, &citation.sections);
    let found = occurrences(&document.canonical, &quote, 0, document.canonical.len());
    let inside = |line: usize| match &allowed {
        Allowed::Whole => true,
        Allowed::Spans(spans) => spans.iter().any(|(s, e)| *s <= line && line < *e),
        Allowed::Unknown(_) => false,
    };
    let mut normalised = false;
    for &at in &found {
        let line = document.line_of(at);
        if inside(line) {
            if is_exact(document, text, line) {
                return Status::Exact;
            }
            normalised = true;
        }
    }
    if normalised {
        return Status::Normalised;
    }
    if !found.is_empty() {
        return wrong_section(document, &allowed, &found);
    }
    if let Some(status) = elided(document, &allowed, &quote) {
        return status;
    }
    if let Some(status) = passages(document, &allowed, text) {
        return status;
    }
    Status::NotFound(nearest(document, &quote))
}

/// The canonical ranges of the allowed lines.
fn ranges(document: &Document, allowed: &Allowed) -> Vec<(usize, usize)> {
    match allowed {
        Allowed::Spans(spans) => spans
            .iter()
            .map(|(s, e)| (document.offset_of_line(*s), document.offset_of_line(*e)))
            .collect(),
        Allowed::Whole => vec![(0, document.canonical.len())],
        Allowed::Unknown(_) => Vec::new(),
    }
}

/// Checks a quote of several paragraphs, paragraph by paragraph: each in
/// order in one cited section. When one is not in the text at all, the
/// report names it and the nearest text.
fn passages(document: &Document, allowed: &Allowed, text: &[String]) -> Option<Status> {
    let paragraphs: Vec<String> = text
        .split(|l| l.trim().is_empty())
        .filter(|p| !p.is_empty())
        .map(normalise)
        .collect();
    if paragraphs.len() < 2 {
        return None;
    }
    let parts: Vec<&str> = paragraphs.iter().map(String::as_str).collect();
    if ranges(document, allowed)
        .iter()
        .any(|&(from, to)| in_order(&document.canonical, &parts, from, to).is_some())
    {
        return Some(Status::Passages);
    }
    let n = parts.len();
    let mut places = Vec::new();
    for (k, part) in parts.iter().enumerate() {
        let found = occurrences(&document.canonical, part, 0, document.canonical.len());
        let Some(&at) = found.first() else {
            let words = part.split(' ').take(8).collect::<Vec<_>>().join(" ");
            let detail = format!(
                "paragraph {} of {n} («{words}») is not in the text: {}",
                k + 1,
                nearest(document, part)
            );
            return Some(Status::NotFound(detail));
        };
        places.push(format!(
            "paragraph {}: {}",
            k + 1,
            section_at(document, document.line_of(at))
        ));
    }
    Some(Status::WrongSection(format!(
        "its paragraphs are not all in the cited section in order: {}",
        places.join("; ")
    )))
}

/// The lines a quote may come from.
enum Allowed {
    /// Anywhere: no section was cited.
    Whole,
    /// These line ranges.
    Spans(Vec<(usize, usize)>),
    /// A cited section that has no heading in the text.
    Unknown(String),
}

/// The lines of the cited sections.
fn allowed_lines(document: &Document, sections: &Sections) -> Allowed {
    let located = |id: &str| span(document, id).ok_or_else(|| format!("section {id}"));
    let spans = match sections {
        Sections::Whole => return Allowed::Whole,
        Sections::Listed(ids) => ids
            .iter()
            .map(|id| located(id))
            .collect::<Result<Vec<_>, _>>(),
        Sections::Range(from, to) => match (located(from), located(to)) {
            (Ok((start, _)), Ok((_, end))) => Ok(vec![(start, end)]),
            (Err(e), _) | (_, Err(e)) => Err(e),
        },
        Sections::Label(name) => match named_span(document, name) {
            Some(span) => Ok(vec![span]),
            None => return Allowed::Whole,
        },
        Sections::Named(names) => names
            .iter()
            .map(|name| {
                named_span(document, name).ok_or_else(|| format!("a section headed \"{name}\""))
            })
            .collect(),
    };
    match spans {
        Ok(spans) => Allowed::Spans(spans),
        Err(missing) => Allowed::Unknown(missing),
    }
}

/// The section holding line `line`: the last heading at or before it.
fn section_at(document: &Document, line: usize) -> String {
    if document.headings.is_empty()
        && let Some(name) = named_at(document, line)
    {
        return format!("section \"{name}\", line {}", line + 1);
    }
    format!("section {}, line {}", section_id(document, line), line + 1)
}

/// The number of the section holding line `line` (`3.10.7.4`), the heading
/// of an unnumbered one in quotation marks, `(front matter)` before the
/// first heading, or `(unnumbered section)`.
pub fn section_id(document: &Document, line: usize) -> String {
    if document.headings.is_empty()
        && let Some(name) = named_at(document, line)
    {
        return format!("\"{name}\"");
    }
    let i = document.headings.partition_point(|h| h.line <= line);
    let id = i
        .checked_sub(1)
        .map_or("(front matter)", |i| document.headings[i].id.as_str());
    if id.is_empty() {
        "(unnumbered section)".to_owned()
    } else {
        id.to_owned()
    }
}

/// The lines of the document (first and last, from 0) where a quote that
/// checks as exact or normalised is, in its cited section: the first such
/// place. `None` for any other quote.
pub fn locate(document: &Document, citation: &Citation, text: &[String]) -> Option<(usize, usize)> {
    let quote = normalise(text);
    if quote.is_empty() {
        return None;
    }
    let allowed = allowed_lines(document, &citation.sections);
    let inside = |line: usize| match &allowed {
        Allowed::Whole => true,
        Allowed::Spans(spans) => spans.iter().any(|(s, e)| *s <= line && line < *e),
        Allowed::Unknown(_) => false,
    };
    occurrences(&document.canonical, &quote, 0, document.canonical.len())
        .into_iter()
        .find(|&at| inside(document.line_of(at)))
        .map(|at| {
            let end = at + quote.len();
            (
                document.line_of(at),
                document.line_of(end.saturating_sub(1)),
            )
        })
}

/// The report for a quote found only outside the cited sections.
fn wrong_section(document: &Document, allowed: &Allowed, found: &[usize]) -> Status {
    let mut places: Vec<String> = found
        .iter()
        .map(|&at| section_at(document, document.line_of(at)))
        .collect();
    places.dedup();
    let places = places.join("; ");
    match allowed {
        Allowed::Unknown(missing) => Status::WrongSection(format!(
            "the text has no heading for {missing}; the quote is at {places}"
        )),
        _ => Status::WrongSection(format!("found at {places}")),
    }
}

/// Every place `needle` occurs in `haystack[from..to]` starting and ending
/// at a word boundary.
fn occurrences(haystack: &str, needle: &str, from: usize, to: usize) -> Vec<usize> {
    let mut found = Vec::new();
    let mut at = from;
    while at <= to {
        let Some(p) = haystack[at..to].find(needle) else {
            break;
        };
        let start = at + p;
        if bounded(haystack, start, needle) {
            found.push(start);
        }
        at = start + needle.chars().next().map_or(1, char::len_utf8);
    }
    found
}

/// Whether `needle` at `start` of `haystack` neither starts nor ends
/// inside a word.
fn bounded(haystack: &str, start: usize, needle: &str) -> bool {
    let alnum = |c: Option<char>| c.is_some_and(char::is_alphanumeric);
    let before = haystack[..start].chars().next_back();
    let after = haystack[start + needle.len()..].chars().next();
    (!alnum(needle.chars().next()) || !alnum(before))
        && (!alnum(needle.chars().next_back()) || !alnum(after))
}

/// Whether the quote's lines, from the document's line `line`, are the
/// document's lines: the first a tail of its line, the last a head of
/// its line, the others whole, blank lines included, each compared without
/// leading and trailing whitespace.
fn is_exact(document: &Document, text: &[String], line: usize) -> bool {
    let trimmed: Vec<&str> = text.iter().map(|l| l.trim()).collect();
    let first = trimmed.iter().position(|l| !l.is_empty()).unwrap_or(0);
    let last = trimmed.iter().rposition(|l| !l.is_empty()).unwrap_or(0);
    let quote = &trimmed[first..=last];
    let lines = &document.lines;
    if line + quote.len() > lines.len() {
        return false;
    }
    let doc = |k: usize| lines[line + k].trim();
    if quote.len() == 1 {
        return doc(0).contains(quote[0]);
    }
    let end = quote.len() - 1;
    doc(0).ends_with(quote[0])
        && (1..end).all(|k| doc(k) == quote[k])
        && doc(end).starts_with(quote[end])
}

/// The quote split at its elision marks, when it has any.
fn pieces(quote: &str) -> Option<Vec<&str>> {
    const MARKS: [&str; 5] = ["[...]", "[\u{2026}]", "(...)", "...", "\u{2026}"];
    let mut parts = vec![quote];
    for mark in MARKS {
        parts = parts.iter().flat_map(|p| p.split(mark)).collect();
    }
    let parts: Vec<&str> = parts
        .into_iter()
        .map(|p| p.trim_matches(|c: char| c == ' ' || c == ','))
        .filter(|p| !p.is_empty())
        .collect();
    (parts.len() > 1).then_some(parts)
}

/// Checks an elided quote: its pieces in order in one cited section, or
/// in order anywhere.
fn elided(document: &Document, allowed: &Allowed, quote: &str) -> Option<Status> {
    let parts = pieces(quote)?;
    if ranges(document, allowed)
        .iter()
        .any(|&(from, to)| in_order(&document.canonical, &parts, from, to).is_some())
    {
        return Some(Status::Elided);
    }
    let at = in_order(&document.canonical, &parts, 0, document.canonical.len())?;
    Some(wrong_section(document, allowed, &[at]))
}

/// Where the first of `parts` starts, when they all occur in order in
/// `text[from..to]`.
fn in_order(text: &str, parts: &[&str], from: usize, to: usize) -> Option<usize> {
    let mut first = None;
    let mut at = from;
    for part in parts {
        let found = *occurrences(text, part, at, to).first()?;
        first.get_or_insert(found);
        at = found + part.len();
    }
    first
}

/// The longest start (or, failing that, end) of the quote the document
/// has, and where the two part.
fn nearest(document: &Document, quote: &str) -> String {
    let words: Vec<&str> = quote.split(' ').collect();
    let text = &document.canonical;
    let found = |k: usize, tail: bool| {
        let part = if tail {
            words[words.len() - k..].join(" ")
        } else {
            words[..k].join(" ")
        };
        text.find(&part).map(|at| (at, part.len()))
    };
    let longest = |tail: bool| {
        let (mut low, mut high) = (0, words.len());
        while low < high {
            let mid = (low + high).div_ceil(2);
            if found(mid, tail).is_some() {
                low = mid;
            } else {
                high = mid - 1;
            }
        }
        low
    };
    let head = longest(false);
    let n = words.len();
    if head > 0 {
        let (at, len) = found(head, false).unwrap_or((0, 0));
        let place = section_at(document, document.line_of(at));
        let quote_next = clip(&quote[words[..head].join(" ").len()..], false);
        let rfc_next = clip(&text[at + len..], false);
        return format!(
            "the first {head} of {n} words are at {place}; then the quote has «{quote_next}» where the RFC has «{rfc_next}»"
        );
    }
    let tail = longest(true);
    if tail > 0 {
        let (at, _) = found(tail, true).unwrap_or((0, 0));
        let place = section_at(document, document.line_of(at));
        let quote_before = clip(
            &quote[..quote.len() - words[n - tail..].join(" ").len()],
            true,
        );
        let rfc_before = clip(&text[..at], true);
        return format!(
            "the last {tail} of {n} words are at {place}; before them the quote has «{quote_before}» where the RFC has «{rfc_before}»"
        );
    }
    "no word of the quote's start or end is in the text".to_owned()
}

/// At most 70 characters of `text`: its start, or with `end` its end.
fn clip(text: &str, end: bool) -> String {
    let text = text.trim();
    let count = text.chars().count();
    if end {
        text.chars().skip(count.saturating_sub(70)).collect()
    } else {
        text.chars().take(70).collect()
    }
}
