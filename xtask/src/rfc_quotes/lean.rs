//! Comments of a Lean file, and the quotes of RFC text in them.
//!
//! Three forms of quote are read:
//!
//! * a block: a line `RFC text (verbatim):` (or `Modbus text (verbatim):`,
//!   any `... text (verbatim):`), then one or more citation lines such as
//!   `RFC 9293 3.10.7.4:`, each followed by the quoted text, more indented;
//! * a header: a line `RFC 9293 §3.8.3, verbatim:` followed by the quoted
//!   text;
//! * an inline quote: a passage in double quotation marks in prose, with an
//!   RFC cited in the same paragraph.
//!
//! Every block or header that cannot be read is reported, never dropped.

use super::cite::{self, Citation, Source};

/// One comment: its lines, and the file line of the first.
pub struct Comment {
    /// The file line (from 1) of `lines[0]`.
    pub line: usize,
    /// The comment's text, line by line, without the comment markers.
    pub lines: Vec<String>,
    /// Whether it is a module doc comment (`/-! ... -/`): it documents a
    /// file or a section, not the declaration after it.
    pub module_doc: bool,
}

/// How a quote was written.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Form {
    /// Under an `RFC text (verbatim):` line.
    Block,
    /// Under a `<citation>, verbatim:` line.
    Header,
    /// In quotation marks in prose.
    Inline,
}

/// A quote of a document, as written in a spec.
pub struct Quote {
    /// The file line (from 1) of the quote's first line of text.
    pub line: usize,
    /// The file line (from 1) of the citation.
    pub cited_at: usize,
    /// The document and sections cited.
    pub citation: Citation,
    /// The quoted text, line by line, comment indentation included.
    pub text: Vec<String>,
    /// How it was written.
    pub form: Form,
}

/// Something that looks like a quote but could not be read as one.
pub struct Unread {
    /// The file line (from 1).
    pub line: usize,
    /// What is wrong.
    pub reason: String,
}

/// Everything read from one file.
#[derive(Default)]
pub struct Found {
    /// The quotes.
    pub quotes: Vec<Quote>,
    /// Blocks that say they quote nothing (`None: ...`).
    pub none_blocks: usize,
    /// Passages in quotation marks in prose that are not checked: no
    /// document cited in their sentence, or under three words.
    pub uncited: Vec<Unread>,
    /// Blocks and headers that could not be read.
    pub unread: Vec<Unread>,
}

/// The comments of a Lean source, in order. Block comments nest, as in
/// Lean; strings and character literals are skipped; consecutive lines that
/// hold only a `--` comment form one comment.
pub fn comments(source: &str) -> Vec<Comment> {
    let bytes = source.as_bytes();
    let mut scan = Scan {
        bytes,
        at: 0,
        line: 1,
        line_start: 0,
    };
    let mut found = Vec::new();
    let mut run: Option<(usize, Comment)> = None;
    while scan.at < bytes.len() {
        match bytes[scan.at] {
            b'\n' => scan.newline(),
            b'"' => scan.skip_string(),
            b'\'' if scan.char_literal() => {}
            b'/' if bytes.get(scan.at + 1) == Some(&b'-') => {
                flush(&mut run, &mut found);
                found.push(scan.block_comment(source));
            }
            b'-' if bytes.get(scan.at + 1) == Some(&b'-') => {
                let own_line = bytes[scan.line_start..scan.at]
                    .iter()
                    .all(u8::is_ascii_whitespace);
                let (line, text) = scan.line_comment(source);
                line_comment(&mut run, &mut found, own_line, line, text);
            }
            _ => scan.at += 1,
        }
    }
    flush(&mut run, &mut found);
    found
}

/// Adds one `--` comment to the current run, or starts a new one.
fn line_comment(
    run: &mut Option<(usize, Comment)>,
    found: &mut Vec<Comment>,
    own_line: bool,
    line: usize,
    text: String,
) {
    if !own_line {
        flush(run, found);
        found.push(Comment {
            line,
            lines: vec![text],
            module_doc: false,
        });
        return;
    }
    if let Some((last, comment)) = run
        && *last + 1 == line
    {
        comment.lines.push(text);
        *last = line;
        return;
    }
    flush(run, found);
    *run = Some((
        line,
        Comment {
            line,
            lines: vec![text],
            module_doc: false,
        },
    ));
}

/// Ends the current run of `--` comments.
fn flush(run: &mut Option<(usize, Comment)>, found: &mut Vec<Comment>) {
    if let Some((_, comment)) = run.take() {
        found.push(comment);
    }
}

/// A position in a Lean source.
struct Scan<'a> {
    bytes: &'a [u8],
    at: usize,
    line: usize,
    line_start: usize,
}

impl Scan<'_> {
    const fn newline(&mut self) {
        self.at += 1;
        self.line += 1;
        self.line_start = self.at;
    }

    /// Skips a string literal, escapes included.
    fn skip_string(&mut self) {
        self.at += 1;
        while self.at < self.bytes.len() {
            match self.bytes[self.at] {
                b'\\' => {
                    if self.bytes.get(self.at + 1) == Some(&b'\n') {
                        self.at += 1;
                        self.newline();
                    } else {
                        self.at += 2;
                    }
                }
                b'"' => {
                    self.at += 1;
                    return;
                }
                b'\n' => self.newline(),
                _ => self.at += 1,
            }
        }
    }

    /// Skips a character literal (`'a'`, `'\n'`, `'"'`) when one starts
    /// here; a prime after a name (`x'`) is not one.
    fn char_literal(&mut self) -> bool {
        let at = self.at;
        if at > 0 {
            let before = self.bytes[at - 1];
            if before.is_ascii_alphanumeric()
                || before >= 0x80
                || matches!(before, b'_' | b'\'' | b'.' | b'!' | b'?')
            {
                return false;
            }
        }
        if self.bytes.get(at + 1) == Some(&b'\\') {
            let mut end = at + 3;
            while end < self.bytes.len() && end < at + 12 {
                if self.bytes[end] == b'\'' {
                    self.at = end + 1;
                    return true;
                }
                end += 1;
            }
            return false;
        }
        let Some(&first) = self.bytes.get(at + 1) else {
            return false;
        };
        let width = utf8_width(first);
        if self.bytes.get(at + 1 + width) == Some(&b'\'') && first != b'\n' {
            self.at = at + 2 + width;
            return true;
        }
        false
    }

    /// Reads a block comment starting at `/-`, nested ones included.
    fn block_comment(&mut self, source: &str) -> Comment {
        let line = self.line;
        self.at += 2;
        let module_doc = self.bytes.get(self.at) == Some(&b'!');
        if matches!(self.bytes.get(self.at), Some(b'-' | b'!'))
            && self.bytes.get(self.at + 1) != Some(&b'/')
        {
            self.at += 1;
        }
        let start = self.at;
        let mut depth = 1;
        let mut end = self.bytes.len();
        while self.at < self.bytes.len() {
            if self.bytes[self.at] == b'/' && self.bytes.get(self.at + 1) == Some(&b'-') {
                depth += 1;
                self.at += 2;
            } else if self.bytes[self.at] == b'-' && self.bytes.get(self.at + 1) == Some(&b'/') {
                depth -= 1;
                if depth == 0 {
                    end = self.at;
                    self.at += 2;
                    break;
                }
                self.at += 2;
            } else if self.bytes[self.at] == b'\n' {
                self.newline();
            } else {
                self.at += 1;
            }
        }
        Comment {
            line,
            lines: source[start..end].split('\n').map(str::to_owned).collect(),
            module_doc,
        }
    }

    /// Reads a `--` comment to the end of its line.
    fn line_comment(&mut self, source: &str) -> (usize, String) {
        let start = self.at + 2;
        let mut end = start;
        while end < self.bytes.len() && self.bytes[end] != b'\n' {
            end += 1;
        }
        self.at = end;
        (self.line, source[start..end].to_owned())
    }
}

/// The length in bytes of the UTF-8 character starting with `first`.
const fn utf8_width(first: u8) -> usize {
    if first < 0x80 {
        1
    } else if first >= 0xF0 {
        4
    } else if first >= 0xE0 {
        3
    } else {
        2
    }
}

/// The number of leading spaces of a line, a tab counted as one.
pub fn indent(line: &str) -> usize {
    line.len() - line.trim_start().len()
}

/// Reads every quote of one comment into `found`.
pub fn read_comment(comment: &Comment, found: &mut Found) {
    let mut reader = Reader {
        comment,
        found,
        prose: Vec::new(),
        last_source: None,
    };
    reader.run();
}

/// The state of reading one comment.
struct Reader<'a> {
    comment: &'a Comment,
    found: &'a mut Found,
    /// Lines of prose not yet read for inline quotes: (index, text).
    prose: Vec<(usize, String)>,
    /// The last document this comment cited.
    last_source: Option<Source>,
}

impl Reader<'_> {
    fn run(&mut self) {
        let lines = &self.comment.lines;
        let mut at = 0;
        while at < lines.len() {
            let text = lines[at].as_str();
            if is_block_marker(text) {
                self.flush_prose(None);
                at = self.block(at);
            } else if let Some(header) = header(text) {
                at = self.header(at, &header);
            } else {
                self.prose.push((at, text.to_owned()));
                at += 1;
            }
        }
        self.flush_prose(None);
    }

    /// The file line of the comment's line `index`.
    const fn file_line(&self, index: usize) -> usize {
        self.comment.line + index
    }

    fn unread(&mut self, index: usize, reason: impl Into<String>) {
        let line = self.file_line(index);
        self.found.unread.push(Unread {
            line,
            reason: reason.into(),
        });
    }

    /// Reads the inline quotes of the prose gathered so far.
    fn flush_prose(&mut self, forced: Option<&(usize, Citation)>) {
        let prose = std::mem::take(&mut self.prose);
        for (_, text) in &prose {
            if let Some(source) = cite::last_source(text) {
                self.last_source = Some(source);
            }
        }
        let base = self.comment.line;
        super::inline::read(base, &prose, forced, self.found);
    }

    /// Reads a block starting at the marker line `at`; returns the index
    /// after it (the end of the comment).
    fn block(&mut self, at: usize) -> usize {
        let lines = &self.comment.lines;
        let marker = lines[at].trim();
        let after = marker
            .find("(verbatim)")
            .map_or("", |p| &marker[p + "(verbatim)".len()..]);
        let own = after
            .trim()
            .trim_end_matches(':')
            .trim_start_matches(',')
            .trim();
        if !own.is_empty() {
            let citation = cite::header_citation(own, self.last_source.as_ref());
            self.push_body(at, at + 1, lines.len(), citation, Form::Block);
            return lines.len();
        }
        let Some(first) = (at + 1..lines.len()).find(|&i| !lines[i].trim().is_empty()) else {
            self.unread(at, "a verbatim block with nothing under it");
            return lines.len();
        };
        let base = indent(&lines[first]);
        let mut current: Option<(usize, Citation)> = None;
        let mut start = first;
        for index in first..lines.len() {
            let text = &lines[index];
            let Some(next) = block_citation(text, base) else {
                if index == first {
                    self.unread(
                        index,
                        "a verbatim block that does not start with a citation",
                    );
                    return lines.len();
                }
                continue;
            };
            // Text after a `None:` line is its own explanation: nothing to check.
            if let Some((cited, citation)) = current.take() {
                self.push_body(cited, start, index, citation, Form::Block);
            }
            start = index + 1;
            match next {
                BlockLine::None => self.found.none_blocks += 1,
                BlockLine::Cite(citation) => {
                    if let Source::Rfc(_) | Source::Draft(_) = citation.source {
                        self.last_source = Some(citation.source.clone());
                    }
                    current = Some((index, citation));
                }
            }
        }
        if let Some((cited, citation)) = current {
            self.push_body(cited, start, lines.len(), citation, Form::Block);
        }
        lines.len()
    }

    /// Records the quote in lines `start..end` cited at line `cited`.
    fn push_body(
        &mut self,
        cited: usize,
        start: usize,
        end: usize,
        citation: Citation,
        form: Form,
    ) {
        let lines = &self.comment.lines[start..end];
        let Some(first) = lines.iter().position(|l| !l.trim().is_empty()) else {
            self.unread(cited, format!("no quoted text under \"{}\"", citation.text));
            return;
        };
        let last = lines
            .iter()
            .rposition(|l| !l.trim().is_empty())
            .unwrap_or(first);
        let line = self.file_line(start + first);
        let cited_at = self.file_line(cited);
        self.found.quotes.push(Quote {
            line,
            cited_at,
            citation,
            text: lines[first..=last].to_vec(),
            form,
        });
    }

    /// Reads a header quote at line `at`; returns the index after it.
    fn header(&mut self, at: usize, header: &Header) -> usize {
        let lines = &self.comment.lines;
        let mut cite_text = header.citation.clone();
        let mut header_indent = indent(&lines[at]);
        if !cite::names_document(&cite_text)
            && let Some((_, previous)) = self.prose.last()
            && !previous.trim().is_empty()
        {
            // The citation starts on the line before: that line is part of
            // the header.
            cite_text = format!("{} {}", previous.trim(), cite_text);
            header_indent = header_indent.min(indent(previous));
            self.prose.pop();
        }
        let first_in_comment = self.prose.iter().all(|(_, l)| l.trim().is_empty());
        self.flush_prose(None);
        let citation = cite::header_citation(&cite_text, self.last_source.as_ref());
        if let Source::Rfc(_) | Source::Draft(_) = citation.source {
            self.last_source = Some(citation.source.clone());
        }
        let mut start = at + 1;
        let mut rest = header.rest.clone();
        if header.open_paren {
            let Some(close) = (at..lines.len()).find(|&i| lines[i].contains("):")) else {
                self.unread(at, "a verbatim header whose parenthesis never closes");
                return lines.len();
            };
            lines[close][lines[close].find("):").unwrap_or(0) + 2..].clone_into(&mut rest);
            start = close + 1;
        }
        let end = self.header_end(header_indent, start, first_in_comment);
        if rest.trim_start().starts_with(['"', '\u{201c}']) {
            self.prose.push((at, rest));
            self.prose
                .extend((start..end).map(|i| (i, lines[i].clone())));
            self.flush_prose(Some(&(at, citation)));
            return end;
        }
        if rest.trim().is_empty() {
            self.push_body(at, start, end, citation, Form::Header);
        } else {
            let mut body = vec![rest];
            body.extend(lines[start..end].iter().cloned());
            self.push_lines(at, at, body, citation);
        }
        end
    }

    /// Records a header quote whose first line is on the header line.
    fn push_lines(
        &mut self,
        cited: usize,
        start: usize,
        mut text: Vec<String>,
        citation: Citation,
    ) {
        let last = text.iter().rposition(|l| !l.trim().is_empty()).unwrap_or(0);
        text.truncate(last + 1);
        self.found.quotes.push(Quote {
            line: self.file_line(start),
            cited_at: self.file_line(cited),
            citation,
            text,
            form: Form::Header,
        });
    }

    /// Where the text of a header quote ends: at the next block or header,
    /// at the end of the comment, or, for a header placed after prose, at
    /// the first line no more indented than the header (`header_indent`).
    fn header_end(&self, header_indent: usize, start: usize, first_in_comment: bool) -> usize {
        let lines = &self.comment.lines;
        for (index, text) in lines.iter().enumerate().skip(start) {
            if is_block_marker(text) || header(text).is_some() {
                return index;
            }
            if !first_in_comment && !text.trim().is_empty() && indent(text) <= header_indent {
                return index;
            }
        }
        lines.len()
    }
}

/// Whether a line opens a block: `RFC text (verbatim):` and the like.
fn is_block_marker(text: &str) -> bool {
    let trimmed = text.trim();
    trimmed.contains(" text (verbatim)") && trimmed.ends_with(':')
}

/// A line of a block at the citation indentation.
enum BlockLine {
    /// `None: ...`: the definition quotes nothing.
    None,
    /// A citation.
    Cite(Citation),
}

/// The citation on line `text` of a block whose citations are indented
/// `base`, if the line is one.
fn block_citation(text: &str, base: usize) -> Option<BlockLine> {
    let trimmed = text.trim();
    if trimmed.is_empty() || indent(text) > base {
        return None;
    }
    if trimmed.starts_with("None:") {
        return Some(BlockLine::None);
    }
    let head = trimmed.strip_suffix(':')?;
    let citation = cite::block_citation(head)?;
    Some(BlockLine::Cite(citation))
}

/// A `<citation>, verbatim:` line.
struct Header {
    /// The text before `verbatim`.
    citation: String,
    /// The text after the colon.
    rest: String,
    /// `verbatim (` with the parenthesis closed on a later line.
    open_paren: bool,
}

/// Reads a header line, if `text` is one.
fn header(text: &str) -> Option<Header> {
    let at = text.find("verbatim")?;
    let after = &text[at + "verbatim".len()..];
    let before = text[..at]
        .trim()
        .trim_start_matches(['/', '-', '!'])
        .trim()
        .trim_end_matches(',')
        .trim();
    if before.is_empty() && !text.trim_start().starts_with("verbatim") {
        return None;
    }
    let after_trim = after.trim_start();
    if let Some(rest) = after_trim.strip_prefix(':') {
        return Some(Header {
            citation: before.to_owned(),
            rest: rest.to_owned(),
            open_paren: false,
        });
    }
    if after_trim.starts_with('(') {
        if let Some(close) = after_trim.find("):") {
            return Some(Header {
                citation: before.to_owned(),
                rest: after_trim[close + 2..].to_owned(),
                open_paren: false,
            });
        }
        if !after_trim.contains(')') {
            return Some(Header {
                citation: before.to_owned(),
                rest: String::new(),
                open_paren: true,
            });
        }
    }
    None
}

/// The first `n` words of a quote, for the report.
pub fn first_words(text: &[String], n: usize) -> String {
    text.iter()
        .flat_map(|l| l.split_whitespace())
        .take(n)
        .collect::<Vec<_>>()
        .join(" ")
}
