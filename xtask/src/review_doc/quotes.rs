//! The RFC quotes of the reviewed files, as `cargo xtask rfc-quotes` reads
//! and checks them, and the declaration each belongs to.

use std::collections::BTreeMap;
use std::fs;
use std::io;
use std::path::Path;

use crate::rfc_quotes::check::{self, Status};
use crate::rfc_quotes::cite::{Sections, Source};
use crate::rfc_quotes::doc::Document;
use crate::rfc_quotes::lean::{self, Found, Quote};
use crate::rfc_quotes::{self, Outcome};

/// One quote, checked, ready to show.
#[derive(Clone, Debug)]
pub struct Shown {
    /// The citation as written.
    pub citation: String,
    /// The document cited.
    pub source: Source,
    /// The section it is in: where the text has it, else the first cited.
    pub section: String,
    /// The check's result, in the words of `cargo xtask rfc-quotes`.
    pub status: String,
    /// What the check found, for a quote that fails.
    pub detail: String,
    /// Whether the check passes it.
    pub ok: bool,
    /// Whether `cargo xtask rfc-quotes` reads it as a quote: false for a
    /// passage in quotation marks it does not check (no document cited in
    /// its sentence, or under three words), shown apart.
    pub read: bool,
    /// The line of the quote in its Lean file.
    pub line: usize,
    /// Whether it is in a module doc comment (`/-! ... -/`).
    pub module_doc: bool,
    /// The quote as the spec writes it.
    pub text: Vec<String>,
    /// Where the vendored text has it: the text's file name, its first line
    /// (from 1), and its lines (page furniture left out).
    pub found: Option<(String, usize, Vec<String>)>,
}

/// Reads and checks the quotes of Lean files, keeping each text read once.
pub struct Reader<'a> {
    texts: &'a Path,
    documents: BTreeMap<String, Option<Document>>,
    used: BTreeMap<String, usize>,
}

impl<'a> Reader<'a> {
    /// A reader of the texts in `texts`.
    pub const fn new(texts: &'a Path) -> Self {
        Self {
            texts,
            documents: BTreeMap::new(),
            used: BTreeMap::new(),
        }
    }

    /// Every quote of the Lean file at `path`, checked, then the passages
    /// in quotation marks the check does not read.
    pub fn file(&mut self, path: &Path) -> io::Result<Vec<Shown>> {
        let source = fs::read_to_string(path)?;
        let mut out = Vec::new();
        for comment in lean::comments(&source) {
            let mut found = Found::default();
            lean::read_comment(&comment, &mut found);
            for quote in found.quotes {
                out.push(self.shown(quote, comment.module_doc)?);
            }
            for passage in found.uncited {
                out.push(Shown {
                    citation: String::new(),
                    source: Source::Missing,
                    section: String::new(),
                    status: "not read".to_owned(),
                    detail: passage.reason,
                    ok: true,
                    read: false,
                    line: passage.line,
                    module_doc: comment.module_doc,
                    text: Vec::new(),
                    found: None,
                });
            }
        }
        Ok(out)
    }

    /// One quote, checked.
    fn shown(&mut self, quote: Quote, module_doc: bool) -> io::Result<Shown> {
        let result = rfc_quotes::outcome(&quote, self.texts, &mut self.documents, &mut self.used)?;
        let name = quote.citation.source.file_name();
        let document = name
            .as_ref()
            .and_then(|n| self.documents.get(n))
            .and_then(Option::as_ref);
        let located = document.and_then(|d| check::locate(d, &quote.citation, &quote.text));
        let section = match (document, located) {
            (Some(d), Some((first, _))) => check::section_id(d, first),
            _ => cited_section(&quote.citation.sections),
        };
        let found = match (document, located, name) {
            (Some(d), Some((first, last)), Some(n)) => Some((
                n,
                first + 1,
                (first..=last)
                    .filter(|&l| !d.is_furniture(l))
                    .map(|l| d.lines[l].clone())
                    .collect(),
            )),
            _ => None,
        };
        let (status, detail, ok) = describe(&result);
        Ok(Shown {
            citation: quote
                .citation
                .text
                .split_whitespace()
                .collect::<Vec<_>>()
                .join(" "),
            source: quote.citation.source,
            section,
            status,
            detail,
            ok,
            read: true,
            line: quote.line,
            module_doc,
            text: quote.text,
            found,
        })
    }
}

/// The first section a citation names.
fn cited_section(sections: &Sections) -> String {
    match sections {
        Sections::Whole => "(no section cited)".to_owned(),
        Sections::Listed(ids) => ids.first().cloned().unwrap_or_default(),
        Sections::Range(from, _) => from.clone(),
        Sections::Named(names) => names
            .first()
            .map(|n| format!("\"{n}\""))
            .unwrap_or_default(),
        Sections::Label(label) => format!("\"{label}\""),
    }
}

/// The status, its detail, and whether it passes.
fn describe(result: &Outcome) -> (String, String, bool) {
    match result {
        Outcome::Checked(Status::Exact) => ("exact".to_owned(), String::new(), true),
        Outcome::Checked(Status::Normalised) => ("normalised".to_owned(), String::new(), true),
        Outcome::Checked(Status::Elided) => ("elided".to_owned(), String::new(), true),
        Outcome::Checked(Status::Passages) => ("passages".to_owned(), String::new(), true),
        Outcome::Checked(Status::WrongSection(d)) => ("wrong section".to_owned(), d.clone(), false),
        Outcome::Checked(Status::NotFound(d)) => ("not found".to_owned(), d.clone(), false),
        Outcome::NotVendored => (
            "not vendored".to_owned(),
            "not an RFC or Internet-Draft; not checked".to_owned(),
            true,
        ),
        Outcome::NoDocument => ("no document".to_owned(), String::new(), false),
        Outcome::TextMissing(name) => (
            "text missing".to_owned(),
            format!("no {}/{name}", rfc_quotes::TEXTS),
            false,
        ),
    }
}

/// The declaration a quote at `line` belongs to, from the declarations of
/// its file (`(start, end, name)`, sorted by start): the innermost one
/// holding the line, else the first one after it. `None` after the last.
pub fn owner(decls: &[(usize, usize, String)], line: usize) -> Option<(usize, usize)> {
    let holding = decls
        .iter()
        .filter(|(s, e, _)| *s <= line && line <= *e)
        .max_by_key(|(s, e, _)| (*s, std::cmp::Reverse(*e)));
    if let Some((s, e, _)) = holding {
        return Some((*s, *e));
    }
    decls
        .iter()
        .filter(|(s, _, _)| *s > line)
        .min_by_key(|(s, _, _)| *s)
        .map(|(s, e, _)| (*s, *e))
}

/// The order of sections: numbered parts by number, other parts after
/// them by text (`3.10.7.4` before `3.10.10`; `A.1` after `9`).
pub fn section_key(section: &str) -> Vec<(u8, u64, String)> {
    section
        .split('.')
        .map(|part| match part.parse::<u64>() {
            Ok(n) => (0, n, String::new()),
            Err(_) => (1, 0, part.to_owned()),
        })
        .collect()
}
