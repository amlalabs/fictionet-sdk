//! Quotes in quotation marks in a comment's prose.
//!
//! A passage in double quotation marks (straight or curly; it may run over
//! blank lines and list items) is a quote of the document cited nearest to
//! it in the same sentence: the last one named before it or, when that is
//! nearer, the first one named after it (`RFC 768 Fields: "..."`,
//! `"..." (RFC 4862 5.4)`). A sentence ends at a full stop followed by a
//! capital, a blank line, or a list item or table row. Text in backticks is
//! code and is not read. A passage with no document cited in its sentence,
//! or of fewer than three words (a name or a literal, such as
//! `"publickey"`), is counted as not checked.

use super::cite::{self, Citation};
use super::lean::{Form, Found, Quote, Unread};

/// The fewest words a passage in quotation marks must have to be checked
/// as a quote.
const MIN_WORDS: usize = 3;

/// Reads the inline quotes of prose lines `(index, text)` of a comment
/// whose first line is file line `base`. With `forced`, every quote is of
/// that citation (written at that line index).
pub fn read(
    base: usize,
    prose: &[(usize, String)],
    forced: Option<&(usize, Citation)>,
    found: &mut Found,
) {
    let mut text = Prose {
        text: String::new(),
        starts: Vec::new(),
    };
    for (index, line) in prose {
        if !text.starts.is_empty() {
            text.text.push('\n');
        }
        text.starts.push((text.text.len(), *index));
        if !line.trim().is_empty() {
            text.text.push_str(line);
        }
    }
    if !text.starts.is_empty() {
        read_prose(base, &text, forced, found);
    }
}

/// Prose lines joined, a blank line empty, and where each line starts
/// (byte, line index).
struct Prose {
    text: String,
    starts: Vec<(usize, usize)>,
}

impl Prose {
    /// The comment line index holding byte `at`.
    fn line_of(&self, at: usize) -> usize {
        let i = self.starts.partition_point(|(start, _)| *start <= at);
        self.starts[i.saturating_sub(1)].1
    }
}

/// `text` with every byte inside backticks (and the backticks) a space.
fn mask_code(text: &str) -> String {
    let mut masked = Vec::with_capacity(text.len());
    let mut in_code = false;
    let bytes = text.as_bytes();
    for (i, &byte) in bytes.iter().enumerate() {
        // A code span ends at a blank line at the latest.
        if byte == b'\n' && bytes.get(i + 1) == Some(&b'\n') {
            in_code = false;
        }
        if byte == b'`' {
            in_code = !in_code;
            masked.push(b' ');
        } else if in_code && byte != b'\n' {
            masked.push(b' ');
        } else {
            masked.push(byte);
        }
    }
    // Only whole characters are replaced, so the text stays UTF-8; a code
    // span left open swallows the rest of the paragraph.
    String::from_utf8(masked).unwrap_or_default()
}

/// The quotation marks that open and close a quote.
const MARKS: [(&str, &str); 2] = [("\"", "\""), ("\u{201c}", "\u{201d}")];

/// The next quote in `masked` from byte `from`: (open, start, end, close
/// end), the text being `start..end`; or the opening of an unclosed one.
fn next_quote(masked: &str, from: usize) -> Option<Result<(usize, usize, usize, usize), usize>> {
    let (open, (opening, closing)) = MARKS
        .iter()
        .filter_map(|mark| masked[from..].find(mark.0).map(|p| (from + p, *mark)))
        .min_by_key(|(p, _)| *p)?;
    let start = open + opening.len();
    Some(
        masked[start..]
            .find(closing)
            .map(|p| (open, start, start + p, start + p + closing.len()))
            .ok_or(open),
    )
}

/// Reads the quotes of a comment's prose.
fn read_prose(
    base: usize,
    paragraph: &Prose,
    forced: Option<&(usize, Citation)>,
    found: &mut Found,
) {
    let masked = mask_code(&paragraph.text);
    let mut from = 0;
    while let Some(next) = next_quote(&masked, from) {
        let (open, start, end, close) = match next {
            Ok(quote) => quote,
            Err(open) => {
                let line = base + paragraph.line_of(open);
                let reason = "an opening quotation mark with no closing one in its comment";
                if forced.is_some() || cite::inline_before(&masked, open).is_some() {
                    found.unread.push(Unread {
                        line,
                        reason: reason.to_owned(),
                    });
                }
                return;
            }
        };
        from = close;
        let line = base + paragraph.line_of(open);
        let citation = match forced {
            Some((at, citation)) => Some((base + at, citation.clone())),
            None => nearest(&masked, open, close).map(|(at, c)| (base + paragraph.line_of(at), c)),
        };
        let text: Vec<String> = paragraph.text[start..end]
            .split('\n')
            .map(str::to_owned)
            .collect();
        if text.iter().flat_map(|l| l.split_whitespace()).count() < MIN_WORDS {
            found.uncited.push(Unread {
                line,
                reason: format!("under {MIN_WORDS} words: \"{}\"", text.join(" ")),
            });
            continue;
        }
        match citation {
            Some((cited_at, citation)) => found.quotes.push(Quote {
                line,
                cited_at,
                citation,
                text,
                form: Form::Inline,
            }),
            None => found.uncited.push(Unread {
                line,
                reason: format!("no citation in its sentence: \"{}\"", text.join(" ")),
            }),
        }
    }
}

/// The citation nearest to the quote `open..close` in a paragraph, and the
/// byte where it is written.
fn nearest(masked: &str, open: usize, close: usize) -> Option<(usize, Citation)> {
    let before = cite::inline_before(masked, open);
    let after = cite::inline_after(masked, close);
    match (before, after) {
        (Some((end, b)), Some((start, a))) => {
            if start - close < open - end {
                Some((start, a))
            } else {
                Some((end, b))
            }
        }
        (Some((end, b)), None) => Some((end, b)),
        (None, Some((start, a))) => Some((start, a)),
        (None, None) => None,
    }
}
