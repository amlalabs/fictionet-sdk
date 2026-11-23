//! A vendored RFC or Internet-Draft text: its lines, the page furniture of
//! the `.txt` format, its sections, and its text with whitespace normalised.

/// A document's text.
pub struct Document {
    /// The lines as published, without carriage returns.
    pub lines: Vec<String>,
    /// Lines that are page furniture: page headers and footers, form feeds,
    /// and the blank lines around them.
    furniture: Vec<bool>,
    /// The normalised text (see [`normalise`]).
    pub canonical: String,
    /// For each line in the normalised text: (byte where it starts there,
    /// line index).
    canonical_lines: Vec<(usize, usize)>,
    /// The section headings, in order.
    pub headings: Vec<Heading>,
}

/// A section heading.
#[derive(Debug)]
pub struct Heading {
    /// The section number (`3.10.7.4`, `A.1`; `A` for "Appendix A").
    pub id: String,
    /// The line index of the heading.
    pub line: usize,
}

impl Document {
    /// Reads a document from its text.
    pub fn new(text: &str) -> Self {
        let lines: Vec<String> = text
            .split('\n')
            .map(|l| l.trim_end_matches('\r').to_owned())
            .collect();
        let furniture = furniture(&lines);
        let (canonical, canonical_lines) = canonical(&lines, &furniture);
        let headings = super::sections::headings(&lines, &furniture);
        Self {
            lines,
            furniture,
            canonical,
            canonical_lines,
            headings,
        }
    }

    /// The line index holding byte `at` of the normalised text.
    pub fn line_of(&self, at: usize) -> usize {
        let i = self
            .canonical_lines
            .partition_point(|(start, _)| *start <= at);
        self.canonical_lines[i.saturating_sub(1)].1
    }

    /// The byte of the normalised text where line `line` (or the first
    /// line after it that has text) starts.
    pub fn offset_of_line(&self, line: usize) -> usize {
        let i = self.canonical_lines.partition_point(|(_, l)| *l < line);
        self.canonical_lines
            .get(i)
            .map_or(self.canonical.len(), |(start, _)| *start)
    }

    /// Whether line `line` is page furniture.
    pub fn is_furniture(&self, line: usize) -> bool {
        self.furniture.get(line).copied().unwrap_or(false)
    }
}

/// Marks the page furniture: each form feed line, the footer before it
/// (the last line with text, ending in `[Page N]`), the header after it
/// (the first lines with text, up to the first blank line, at most three),
/// and the blank lines between them.
fn furniture(lines: &[String]) -> Vec<bool> {
    let mut marked = vec![false; lines.len()];
    for (index, line) in lines.iter().enumerate() {
        if !line.contains('\u{c}') {
            continue;
        }
        marked[index] = true;
        let header_here = !line
            .trim_matches(|c: char| c.is_whitespace() || c == '\u{c}')
            .is_empty();
        let mut before = index;
        while before > 0 && lines[before - 1].trim().is_empty() {
            before -= 1;
            marked[before] = true;
        }
        if before > 0 && is_footer(&lines[before - 1]) {
            before -= 1;
            marked[before] = true;
            while before > 0 && lines[before - 1].trim().is_empty() {
                before -= 1;
                marked[before] = true;
            }
        }
        if header_here {
            // The header shares the form feed's line (`\fRFC 791 ...`).
            mark_blank(lines, index + 1, &mut marked);
        } else {
            mark_header(lines, index + 1, &mut marked);
        }
    }
    marked
}

/// Whether a line is a page footer: it has `[Page 12]` (RFC 768 writes
/// `[page 2]`, at either end of the line).
fn is_footer(line: &str) -> bool {
    let lower = line.to_ascii_lowercase();
    lower.match_indices("[page ").any(|(at, tag)| {
        let rest = &lower[at + tag.len()..];
        let digits = rest.bytes().take_while(u8::is_ascii_digit).count();
        digits > 0 && rest.as_bytes().get(digits) == Some(&b']')
    })
}

/// Marks the page header starting at or after line `from`, and the blank
/// lines around it.
fn mark_header(lines: &[String], from: usize, marked: &mut [bool]) {
    let mut at = from;
    while at < lines.len() && lines[at].trim().is_empty() {
        marked[at] = true;
        at += 1;
    }
    let start = at;
    if !lines.get(start).is_some_and(|l| is_header(l)) {
        // No running header on this page (RFC 826): the text goes on.
        return;
    }
    while at < lines.len() && !lines[at].trim().is_empty() && !lines[at].contains('\u{c}') {
        at += 1;
    }
    let header = if at - start <= 3 { at } else { start + 1 };
    for mark in marked.iter_mut().take(header).skip(start) {
        *mark = true;
    }
    mark_blank(lines, header, marked);
}

/// Whether a line is the first line of a running page header: it names
/// the document (`RFC 9293`, `Internet-Draft`) or a date (a year).
fn is_header(line: &str) -> bool {
    let year = line
        .split(|c: char| !c.is_ascii_digit())
        .any(|w| w.len() == 4 && (w.starts_with("19") || w.starts_with("20")));
    line.contains("RFC") || line.contains("Internet-Draft") || line.contains("Draft") || year
}

/// Marks the blank lines starting at line `from`.
fn mark_blank(lines: &[String], from: usize, marked: &mut [bool]) {
    let mut at = from;
    while at < lines.len() && lines[at].trim().is_empty() {
        marked[at] = true;
        at += 1;
    }
}

/// The normalised text of `lines`, skipping furniture, and where each line
/// starts in it.
fn canonical(lines: &[String], furniture: &[bool]) -> (String, Vec<(usize, usize)>) {
    let mut text = String::new();
    let mut starts = Vec::new();
    let mut joiner = Joiner::default();
    for (index, line) in lines.iter().enumerate() {
        if furniture[index] {
            continue;
        }
        if let Some(start) = joiner.push(&mut text, line) {
            starts.push((start, index));
        }
    }
    (text, starts)
}

/// Normalises lines of text: each line's leading and trailing whitespace
/// dropped, every run of whitespace one space, and lines joined by one
/// space, except after a line that ends in a hyphen following a letter or
/// digit, when the next line starts with one (a word broken or a compound
/// split at the end of a line: `zero-` / `length` is `zero-length`).
pub fn normalise<S: AsRef<str>>(lines: &[S]) -> String {
    let mut text = String::new();
    let mut joiner = Joiner::default();
    for line in lines {
        joiner.push(&mut text, line.as_ref());
    }
    text
}

/// The state of [`normalise`] between lines.
#[derive(Default)]
struct Joiner {
    /// The last line with text ended in a hyphen after a letter or digit.
    hyphen: bool,
}

impl Joiner {
    /// Appends a line; returns where it starts in `text`, if it has text.
    fn push(&mut self, text: &mut String, line: &str) -> Option<usize> {
        let trimmed = line.trim_matches(|c: char| c.is_whitespace() || c == '\u{c}');
        if trimmed.is_empty() {
            return None;
        }
        let first_alnum = trimmed.starts_with(|c: char| c.is_alphanumeric());
        if !text.is_empty() && (!self.hyphen || !first_alnum) {
            text.push(' ');
        }
        let start = text.len();
        let mut space = false;
        for c in trimmed.chars() {
            if c.is_whitespace() {
                space = true;
                continue;
            }
            if space {
                text.push(' ');
                space = false;
            }
            text.push(c);
        }
        let mut tail = trimmed.chars().rev();
        self.hyphen = tail.next() == Some('-') && tail.next().is_some_and(char::is_alphanumeric);
        Some(start)
    }
}
