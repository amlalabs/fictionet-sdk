//! The sections of an RFC text.
//!
//! The table of contents gives the section numbers and titles; each is
//! found in the body as a line starting with its number and its title.
//! Sections deeper than the table lists, and documents without one, are
//! found by their numbered headings in order: a line starting with a number
//! that follows the current section (its first subsection, its next
//! sibling, or the next sibling of a section above it) after a blank line.

use super::doc::{Document, Heading};
use super::lean::indent;

/// A table of contents entry: number (empty for an unnumbered entry such
/// as "References") and title.
struct Entry {
    id: String,
    title: String,
}

/// The headings of a document's lines.
pub fn headings(lines: &[String], furniture: &[bool]) -> Vec<Heading> {
    let (entries, toc_end) = table_of_contents(lines, furniture);
    let mut found = Vec::new();
    let mut cursor = toc_end;
    for entry in &entries {
        if let Some(line) = find_entry(lines, furniture, entry, cursor) {
            found.push(Heading {
                id: entry.id.clone(),
                line,
            });
            cursor = line + 1;
        }
    }
    if found.iter().filter(|h| !h.id.is_empty()).count() < 3 {
        return successor_headings(lines, furniture, toc_end, &[]);
    }
    let deeper = successor_headings(lines, furniture, toc_end, &found);
    for heading in deeper {
        let at = found.partition_point(|h| h.line < heading.line);
        found.insert(at, heading);
    }
    found
}

/// The section number above `id` (`3.10` for `3.10.7`).
fn parent(id: &str) -> Option<&str> {
    id.rfind('.').map(|p| &id[..p])
}

/// Whether `id` is `section` or one of its subsections.
pub fn within(id: &str, section: &str) -> bool {
    id == section
        || (id.len() > section.len()
            && id.starts_with(section)
            && id.as_bytes()[section.len()] == b'.')
}

/// The lines `start..end` of section `id` in `headings`: from its heading
/// to the next heading that is not one of its subsections.
fn span_in(headings: &[Heading], id: &str) -> Option<(usize, usize)> {
    let at = headings.iter().position(|h| h.id == id)?;
    let start = headings[at].line;
    let end = headings[at + 1..]
        .iter()
        .find(|h| h.id.is_empty() || !within(&h.id, id))
        .map_or(usize::MAX, |h| h.line);
    Some((start, end))
}

/// The lines of section `id` of a document.
pub fn span(document: &Document, id: &str) -> Option<(usize, usize)> {
    span_in(&document.headings, id)
}

/// The lines of the section whose heading starts with `name` (ignoring
/// case and a final colon), for RFCs whose sections are named, not
/// numbered (RFC 768, 792, 826, 894), indented at most three spaces: from
/// the heading to the next heading no more indented.
pub fn named_span(document: &Document, name: &str) -> Option<(usize, usize)> {
    let lines = &document.lines;
    let wanted = name.to_ascii_lowercase();
    let start = (0..lines.len()).find(|&i| {
        named_heading(document, i, 3) && lines[i].trim().to_ascii_lowercase().starts_with(&wanted)
    })?;
    let margin = indent(&lines[start]);
    // Where headings are underlined (RFC 768, 826), only an underlined
    // line is the next heading.
    let underlined = |i: usize| lines.get(i + 1).is_some_and(|l| is_rule(l.trim()));
    let style = underlined(start);
    let end = (start + 1..lines.len())
        .find(|&i| named_heading(document, i, margin) && (!style || underlined(i)))
        .unwrap_or(lines.len());
    Some((start, end))
}

/// The heading of the named section holding line `line`, for a document
/// whose sections are named, not numbered.
pub fn named_at(document: &Document, line: usize) -> Option<&str> {
    (0..=line.min(document.lines.len().saturating_sub(1)))
        .rev()
        .find(|&i| named_heading(document, i, 3))
        .map(|i| document.lines[i].trim())
}

/// Whether line `i` is a heading of a document with named sections: text
/// at the start of the line, after a blank line, short, not ending a
/// sentence, no more indented than `margin`, and either underlined
/// (`-----`) or followed by a blank line.
fn named_heading(document: &Document, i: usize, margin: usize) -> bool {
    let lines = &document.lines;
    let line = &lines[i];
    let trimmed = line.trim();
    if document.is_furniture(i) || trimmed.is_empty() || indent(line) > margin || trimmed.len() > 60
    {
        return false;
    }
    if is_rule(trimmed) || trimmed.ends_with(['.', ',', ';']) {
        return false;
    }
    let after_blank = i == 0 || lines[i - 1].trim().is_empty() || document.is_furniture(i - 1);
    let next = lines.get(i + 1).map_or("", |l| l.trim());
    after_blank && (is_rule(next) || next.is_empty())
}

/// Whether a line is an underline (`------`, `======`).
fn is_rule(trimmed: &str) -> bool {
    trimmed.len() >= 3 && trimmed.bytes().all(|b| b == b'-' || b == b'=')
}

/// The entries of the table of contents, and the line after its last: the
/// lines under a "Table of Contents" line, or, in a text without one, the
/// lines with leader dots and a page number.
fn table_of_contents(lines: &[String], furniture: &[bool]) -> (Vec<Entry>, usize) {
    let titled = lines.iter().take(lines.len() / 2).position(|l| {
        let t = l.trim();
        t.eq_ignore_ascii_case("table of contents") || t.eq_ignore_ascii_case("contents")
    });
    match titled {
        Some(title) => titled_contents(lines, furniture, title + 1),
        None => leader_contents(lines),
    }
}

/// The entries under the "Table of Contents" line, which end at the first
/// line less indented than the first entry (or, when the entries start at
/// the margin, at the first line without leader dots).
fn titled_contents(lines: &[String], furniture: &[bool], from: usize) -> (Vec<Entry>, usize) {
    let mut entries = Vec::new();
    let mut base = None;
    let mut end = from;
    for (index, line) in lines.iter().enumerate().skip(from) {
        if furniture[index] || line.trim().is_empty() {
            continue;
        }
        // A line of the table ends in a page number, after leader dots or
        // spaces (RFC 1001 has no leaders); a long title's first line may
        // have neither.
        let paged = leader_head(line).or_else(|| with_page(line));
        let margin = *base.get_or_insert_with(|| indent(line));
        let past = if margin == 0 {
            paged.is_none()
        } else {
            indent(line) < margin && paged.is_none()
        };
        if past {
            break;
        }
        end = index + 1;
        let head = paged.unwrap_or(line);
        if let Some(entry) = entry_parts(head) {
            entries.push(entry);
        } else if indent(line) <= margin {
            entries.push(Entry {
                id: String::new(),
                title: head.trim().to_owned(),
            });
        }
        // Otherwise the line continues the title above it.
    }
    (entries, end)
}

/// The lines with leader dots and a page number, up to the first gap of
/// more than twelve lines after one.
fn leader_contents(lines: &[String]) -> (Vec<Entry>, usize) {
    let mut entries = Vec::new();
    let mut end = 0;
    for (index, line) in lines.iter().enumerate() {
        let Some(head) = leader_head(line) else {
            if !entries.is_empty() && index > end + 12 {
                break;
            }
            continue;
        };
        if let Some(entry) = entry_parts(head) {
            entries.push(entry);
        } else {
            entries.push(Entry {
                id: String::new(),
                title: head.trim().to_owned(),
            });
        }
        end = index + 1;
    }
    (entries, end)
}

/// A table of contents line without the page number at its end, when it
/// has one after two or more spaces (RFC 1001, RFC 1035).
fn with_page(line: &str) -> Option<&str> {
    let trimmed = line.trim_end();
    let head = trimmed.trim_end_matches(|c: char| c.is_ascii_digit());
    (head.len() < trimmed.len() && head.ends_with("  ")).then(|| head.trim_end())
}

/// The text of a table of contents line before its leader dots and page
/// number, if the line has them.
fn leader_head(line: &str) -> Option<&str> {
    let trimmed = line.trim_end();
    let without_page = trimmed.trim_end_matches(|c: char| c.is_ascii_digit());
    if without_page.len() == trimmed.len() {
        return None;
    }
    let before = without_page.trim_end();
    let head = before.trim_end_matches(['.', ' ']);
    let leader = &before[head.len()..];
    if leader.bytes().filter(|b| *b == b'.').count() < 3 {
        return None;
    }
    Some(head)
}

/// The number, label and title of a table of contents entry.
fn entry_parts(head: &str) -> Option<Entry> {
    let trimmed = head.trim();
    let (label, rest) = number_at(trimmed)?;
    let title = rest.trim();
    if title.is_empty() {
        return None;
    }
    Some(Entry {
        id: without_zero(label.trim_start_matches("Appendix ")).to_owned(),
        title: title.to_owned(),
    })
}

/// A section number at the start of `text` (`3.10.7.4.`, `A.1.`,
/// `Appendix A.`) followed by whitespace: the label without its final dot,
/// and the rest.
fn number_at(text: &str) -> Option<(&str, &str)> {
    let skip = if text.starts_with("Appendix ") {
        "Appendix ".len()
    } else {
        0
    };
    let bytes = text.as_bytes();
    let first = *bytes.get(skip)?;
    let mut end = skip;
    if first.is_ascii_digit() {
        end += bytes[skip..]
            .iter()
            .take_while(|b| b.is_ascii_digit())
            .count();
    } else if first.is_ascii_uppercase() {
        // `A.1`, and `B2.1` (RFC 4302 numbers its appendix so).
        end += 1;
        end += bytes[end..]
            .iter()
            .take_while(|b| b.is_ascii_digit())
            .count();
    } else {
        return None;
    }
    while end + 1 < bytes.len() && bytes[end] == b'.' && bytes[end + 1].is_ascii_digit() {
        end += 1;
        end += bytes[end..]
            .iter()
            .take_while(|b| b.is_ascii_digit())
            .count();
    }
    let label_end = end;
    if bytes.get(end) == Some(&b'.') {
        end += 1;
    }
    if !bytes.get(end).is_some_and(u8::is_ascii_whitespace) {
        return None;
    }
    if first.is_ascii_uppercase()
        && skip == 0
        && label_end == skip + 1
        && bytes.get(skip + 1) != Some(&b'.')
    {
        // A lone capital is an appendix only as "Appendix A" or "A.".
        return None;
    }
    Some((&text[..label_end], &text[end..]))
}

/// The first 16 characters of a title, whitespace collapsed, lower case.
fn title_key(title: &str) -> String {
    let words: Vec<&str> = title.split_whitespace().collect();
    words.join(" ").to_lowercase().chars().take(16).collect()
}

/// The body line of a table of contents entry, at or after `from`.
fn find_entry(lines: &[String], furniture: &[bool], entry: &Entry, from: usize) -> Option<usize> {
    let key = title_key(&entry.title);
    (from..lines.len()).find(|&i| {
        if furniture[i] {
            return false;
        }
        let trimmed = lines[i].trim();
        if entry.id.is_empty() {
            return indent(&lines[i]) <= 3 && title_key(trimmed).starts_with(&key);
        }
        let Some((label, rest)) = number_at(trimmed) else {
            return false;
        };
        without_zero(label.trim_start_matches("Appendix ")) == entry.id
            && title_key(rest).starts_with(&key)
    })
}

/// The numbered headings after line `from` that are not among `known`
/// (the headings the table of contents gave): each follows the heading
/// before it, known or found, and, when headings are known, is a
/// subsection of one.
fn successor_headings(
    lines: &[String],
    furniture: &[bool],
    from: usize,
    known: &[Heading],
) -> Vec<Heading> {
    let mut found: Vec<Heading> = Vec::new();
    let mut current: Option<String> = None;
    // Every heading is as indented as the first known one, or without a
    // table of contents as the first found one, so numbered list items
    // indented under their section are not headings (RFC 9421 2.5's
    // algorithm steps "2.6." are not section 2.6).
    let mut margin: Option<usize> = known.first().map(|h| indent(&lines[h.line]));
    // RFC 1071 indents section 2 alone. Remember a possible missing
    // top-level heading until the next number at the left margin confirms it.
    let mut indented: Option<Heading> = None;
    let mut next_known = known.iter().peekable();
    for i in from..lines.len() {
        if let Some(anchor) = next_known.next_if(|h| h.line == i) {
            if !anchor.id.is_empty() {
                current = Some(anchor.id.clone());
            }
            continue;
        }
        let Some(id) = numbered_heading(lines, furniture, i) else {
            continue;
        };
        let id = without_zero(id);
        if margin.is_some_and(|m| m != indent(&lines[i])) {
            if known.is_empty()
                && id.bytes().all(|b| b.is_ascii_digit())
                && current.as_deref().is_some_and(|c| follows(c, id))
            {
                indented = Some(Heading {
                    id: id.to_owned(),
                    line: i,
                });
            }
            continue;
        }
        if let Some(middle) = indented.take()
            && increment(&middle.id) == id
        {
            current = Some(middle.id.clone());
            found.push(middle);
        }
        let follows = current
            .as_deref()
            .map_or(id == "1" || id == "A", |c| follows(c, id));
        let new = known.is_empty()
            || (!known.iter().any(|h| h.id == id)
                && match parent(id) {
                    Some(p) => known.iter().chain(&found).any(|h| h.id == p),
                    None => is_appendix(id),
                });
        if follows && new {
            margin.get_or_insert_with(|| indent(&lines[i]));
            current = Some(id.to_owned());
            found.push(Heading {
                id: id.to_owned(),
                line: i,
            });
        }
    }
    found
}

/// A section number without a final `.0` (RFC 2113 numbers its sections
/// `1.0`, `2.0`, `2.1`: `2.0` is section 2).
pub fn without_zero(id: &str) -> &str {
    id.strip_suffix(".0").unwrap_or(id)
}

/// Whether `id` is a top-level appendix (`A`).
fn is_appendix(id: &str) -> bool {
    id.len() == 1 && id.bytes().all(|b| b.is_ascii_uppercase())
}

/// The section number of line `i`, if it looks like a numbered heading:
/// after a blank line, short, not ending a sentence, a number and then a
/// capital.
fn numbered_heading<'a>(lines: &'a [String], furniture: &[bool], i: usize) -> Option<&'a str> {
    if furniture[i] {
        return None;
    }
    let after_blank = i == 0 || lines[i - 1].trim().is_empty() || furniture[i - 1];
    let trimmed = lines[i].trim();
    if !after_blank || trimmed.len() > 76 || trimmed.ends_with(['.', ',', ';', ':']) {
        return None;
    }
    let (label, rest) = number_at(trimmed)?;
    // "1 - Terminology" (RFC 2308) as well as "1.  Terminology".
    let rest = rest.trim_start();
    let rest = rest.strip_prefix("- ").unwrap_or(rest).trim_start();
    if !rest.starts_with(|c: char| c.is_ascii_alphabetic()) {
        return None;
    }
    Some(label.trim_start_matches("Appendix "))
}

/// Whether section `next` can follow section `current`: its first
/// subsection, or the next sibling of it or of a section above it.
fn follows(current: &str, next: &str) -> bool {
    if next == format!("{current}.1") {
        return true;
    }
    let parts: Vec<&str> = current.split('.').collect();
    for depth in (0..parts.len()).rev() {
        let mut candidate: Vec<String> = parts[..depth].iter().map(|p| (*p).to_owned()).collect();
        candidate.push(increment(parts[depth]));
        if candidate.join(".") == next {
            return true;
        }
    }
    // An appendix after the numbered sections.
    is_appendix(next) && current.starts_with(|c: char| c.is_ascii_digit())
}

/// The next number or letter.
fn increment(part: &str) -> String {
    if let Ok(n) = part.parse::<u32>() {
        return (n + 1).to_string();
    }
    let mut chars = part.chars();
    match (chars.next(), chars.next()) {
        (Some(c), None) if c.is_ascii_uppercase() && c != 'Z' => {
            char::from(c as u8 + 1).to_string()
        }
        _ => String::new(),
    }
}

#[test]
fn the_middle_heading_can_be_indented_without_promoting_list_items() {
    let doc = Document::new(
        "1.  First\n\n     2.  Middle\n\n3.  Third\n\n     4.  List item\n\n4.  Last\n",
    );
    let rows: Vec<_> = doc
        .headings
        .iter()
        .map(|h| (h.id.as_str(), h.line))
        .collect();
    assert_eq!(rows, [("1", 0), ("2", 2), ("3", 4), ("4", 8)]);
}
