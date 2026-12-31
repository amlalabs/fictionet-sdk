//! `cargo xtask rfc-quotes`: checks every verbatim quote of an RFC or an
//! Internet-Draft in the Lean specs against the official texts vendored in
//! `rfc/texts`, after checking each text against `rfc/texts/SHA256SUMS`
//! (`sums`): a listed text missing or changed, or a text not listed, fails.
//!
//! The quotes are read from comments in three forms (see `lean`): under an
//! `RFC text (verbatim):` line, under a `<citation>, verbatim:` line, and in
//! quotation marks in prose with a citation in the same sentence. Each is
//! checked against the text of the document it cites (see `check`):
//!
//! * exact: its lines are the text's lines, each without leading and
//!   trailing whitespace;
//! * normalised: it matches once whitespace, line breaks, page breaks (the
//!   page headers, footers and form feeds of the `.txt` format) and a
//!   hyphen at a line's end are normalised (`doc::normalise`); nothing else
//!   is: not case, not punctuation, not quotation marks;
//! * elided: its parts between `...` marks match, in order;
//! * passages: its paragraphs each match, in order, with text between them
//!   left out;
//!
//! each in the cited section or one of its subsections. A quote found only
//! elsewhere is in the wrong section; one not found is reported with the
//! nearest text the document has. Quotes of documents that are not RFCs or
//! Internet-Drafts are counted by source, not checked. Nothing is skipped
//! without being counted.

pub mod check;
pub mod cite;
pub mod doc;
mod inline;
pub mod lean;
mod sections;
mod sums;

use std::collections::BTreeMap;
use std::ffi::OsString;
use std::fmt::Write as _;
use std::fs;
use std::io::{self, Error, Write as _};
use std::path::{Path, PathBuf};

use check::Status;
use cite::Source;
use doc::Document;
use lean::{Form, Found, Quote};

/// The RFC specifications and their witnesses.
const SPEC_FOLDERS: [&str; 5] = [
    "rfc",
    "crates/layers/ip/verification/rfc-form",
    "crates/layers/link/verification/rfc-form",
    "crates/layers/tcp/verification/rfc-form",
    "crates/layers/udp/verification/rfc-form",
];

/// The folder of the vendored texts, from the workspace root.
pub const TEXTS: &str = "rfc/texts";

/// `cargo xtask rfc-quotes [--verbose] [--texts <folder>] [<folder or file>...]`.
pub fn command(root: &Path, arguments: impl Iterator<Item = OsString>) -> io::Result<()> {
    let mut verbose = false;
    let mut texts = root.join(TEXTS);
    let mut chosen = Vec::new();
    let mut arguments = arguments;
    while let Some(argument) = arguments.next() {
        match argument.to_str() {
            Some("--verbose" | "-v") => verbose = true,
            Some("--sections") => {
                let name = arguments
                    .next()
                    .ok_or_else(|| Error::other("--sections needs a text"))?;
                return print_sections(&texts.join(name));
            }
            Some("--texts") => {
                texts = arguments
                    .next()
                    .map(PathBuf::from)
                    .ok_or_else(|| Error::other("--texts needs a folder"))?;
            }
            _ => chosen.push(root.join(argument)),
        }
    }
    let problems = sums::problems(&texts)?;
    if !problems.is_empty() {
        for problem in &problems {
            writeln!(io::stderr().lock(), "error: {problem}")?;
        }
        return Err(Error::other(format!(
            "rfc-quotes: {} problems with the texts in {} against their SHA256SUMS",
            problems.len(),
            texts.display()
        )));
    }
    let files = quote_files(root, chosen)?;
    let report = run(root, &texts, &files)?;
    let mut out = String::new();
    report.write(&mut out, verbose);
    io::stdout().lock().write_all(out.as_bytes())?;
    let failures = report.failures();
    if failures > 0 {
        return Err(Error::other(format!(
            "rfc-quotes: {failures} quotes are not in their cited section or could not be checked"
        )));
    }
    Ok(())
}

/// Acceptance files stand alone or sit in folders such as
/// `acceptance`, `Acceptance` or `RouterAcceptance`.
fn acceptance(path: &Path) -> bool {
    path.iter().filter_map(|s| s.to_str()).any(|name| {
        name == "acceptance" || name.ends_with("Acceptance") || name.ends_with("Acceptance.lean")
    })
}

/// With no names, check the specifications, witnesses and acceptance files.
fn quote_files(root: &Path, mut chosen: Vec<PathBuf>) -> io::Result<Vec<PathBuf>> {
    let mut files = Vec::new();
    if chosen.is_empty() {
        chosen = SPEC_FOLDERS.iter().map(|f| root.join(f)).collect();
        for file in crate::sources::lean_files(root, &[root.join(TEXTS)])? {
            if acceptance(&file) {
                files.push(root.join(file));
            }
        }
    }
    for path in &chosen {
        lean_files(path, &root.join(TEXTS), &mut files)?;
    }
    files.sort();
    files.dedup();
    Ok(files)
}

/// Prints the section headings found in a text, with their lines.
fn print_sections(path: &Path) -> io::Result<()> {
    let document = Document::new(&fs::read_to_string(path)?);
    let mut out = String::new();
    for heading in &document.headings {
        let _ = writeln!(
            out,
            "{}\t{}\t{}",
            heading.line + 1,
            heading.id,
            document.lines[heading.line].trim()
        );
    }
    io::stdout().lock().write_all(out.as_bytes())
}

/// The `.lean` files under `path` (or `path` itself), skipping `skip` and
/// Lake's build folders.
fn lean_files(path: &Path, skip: &Path, files: &mut Vec<PathBuf>) -> io::Result<()> {
    if path == skip {
        return Ok(());
    }
    if path.is_file() {
        if path.extension().is_some_and(|e| e == "lean") {
            files.push(path.to_owned());
        }
        return Ok(());
    }
    for entry in fs::read_dir(path)? {
        let entry = entry?;
        let name = entry.file_name();
        if name == ".lake" || name == "build" {
            continue;
        }
        lean_files(&entry.path(), skip, files)?;
    }
    Ok(())
}

/// One quote and its result.
struct Checked {
    file: String,
    package: String,
    quote: Quote,
    result: Outcome,
}

/// What became of a quote.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Outcome {
    /// It was checked.
    Checked(Status),
    /// Its document is not an RFC or an Internet-Draft.
    NotVendored,
    /// No document is named for it.
    NoDocument,
    /// Its RFC's text is not in the texts folder.
    TextMissing(String),
}

/// Everything found and checked.
#[derive(Default)]
struct Report {
    checked: Vec<Checked>,
    /// (file, package, what was found apart from quotes).
    files: Vec<(String, String, Found)>,
    /// The texts used, with the number of quotes of each.
    texts: BTreeMap<String, usize>,
}

/// Reads every file and checks every quote.
fn run(root: &Path, texts: &Path, files: &[PathBuf]) -> io::Result<Report> {
    let mut report = Report::default();
    let mut documents: BTreeMap<String, Option<Document>> = BTreeMap::new();
    for path in files {
        let source = fs::read_to_string(path)?;
        let file = path
            .strip_prefix(root)
            .unwrap_or(path)
            .display()
            .to_string();
        let package = package_of(&file);
        let mut found = Found::default();
        for comment in lean::comments(&source) {
            lean::read_comment(&comment, &mut found);
        }
        for quote in std::mem::take(&mut found.quotes) {
            let result = outcome(&quote, texts, &mut documents, &mut report.texts)?;
            report.checked.push(Checked {
                file: file.clone(),
                package: package.clone(),
                quote,
                result,
            });
        }
        report.files.push((file, package, found));
    }
    Ok(report)
}

/// The package of a file: `rfc/<name>`, or the first three folders.
fn package_of(file: &str) -> String {
    let parts: Vec<&str> = file.split('/').collect();
    let depth = if parts.first() == Some(&"rfc") { 2 } else { 3 };
    parts[..depth.min(parts.len().saturating_sub(1)).max(1)].join("/")
}

/// Checks one quote.
pub fn outcome(
    quote: &Quote,
    texts: &Path,
    documents: &mut BTreeMap<String, Option<Document>>,
    used: &mut BTreeMap<String, usize>,
) -> io::Result<Outcome> {
    let source = &quote.citation.source;
    let Some(name) = source.file_name() else {
        return Ok(match source {
            Source::Missing => Outcome::NoDocument,
            _ => Outcome::NotVendored,
        });
    };
    if !documents.contains_key(&name) {
        let path = texts.join(&name);
        let document = if path.exists() {
            let bytes = fs::read(&path)?;
            let text = String::from_utf8(bytes)
                .map_err(|e| Error::other(format!("{} is not UTF-8: {e}", path.display())))?;
            Some(Document::new(&text))
        } else {
            None
        };
        documents.insert(name.clone(), document);
    }
    let Some(Some(document)) = documents.get(&name) else {
        return Ok(Outcome::TextMissing(name));
    };
    *used.entry(name).or_default() += 1;
    Ok(Outcome::Checked(check::check(
        document,
        &quote.citation,
        &quote.text,
    )))
}

/// The columns of the summary.
const COLUMNS: [&str; 11] = [
    "exact",
    "normalised",
    "elided",
    "passages",
    "wrong section",
    "not found",
    "not vendored",
    "no document",
    "text missing",
    "unread",
    "inline not checked",
];

impl Outcome {
    /// The summary column of the outcome.
    const fn column(&self) -> usize {
        match self {
            Self::Checked(Status::Exact) => 0,
            Self::Checked(Status::Normalised) => 1,
            Self::Checked(Status::Elided) => 2,
            Self::Checked(Status::Passages) => 3,
            Self::Checked(Status::WrongSection(_)) => 4,
            Self::Checked(Status::NotFound(_)) => 5,
            Self::NotVendored => 6,
            Self::NoDocument => 7,
            Self::TextMissing(_) => 8,
        }
    }
}

impl Report {
    /// Quotes that fail: wrong section, not found, no document, text
    /// missing, and blocks or headers that could not be read.
    fn failures(&self) -> usize {
        let failing = self
            .checked
            .iter()
            .filter(|c| matches!(c.result.column(), 4 | 5 | 7 | 8))
            .count();
        failing
            + self
                .files
                .iter()
                .map(|(_, _, f)| f.unread.len())
                .sum::<usize>()
    }

    /// Writes the report: each quote that is not an exact or normalised
    /// match, then the counts.
    fn write(&self, out: &mut String, verbose: bool) {
        for c in &self.checked {
            let column = c.result.column();
            if !verbose && matches!(column, 0 | 1 | 3 | 6) {
                continue;
            }
            let detail = match &c.result {
                Outcome::Checked(Status::WrongSection(d) | Status::NotFound(d)) => d.clone(),
                Outcome::TextMissing(name) => format!("no {TEXTS}/{name}"),
                _ => String::new(),
            };
            let first = lean::first_words(&c.quote.text, 12);
            let cited = if c.quote.cited_at == c.quote.line {
                String::new()
            } else {
                format!(", line {}", c.quote.cited_at)
            };
            let _ = writeln!(
                out,
                "{}\t{}:{}\t{} [{}{cited}]\t\"{first}\"\t{detail}",
                COLUMNS[column],
                c.file,
                c.quote.line,
                c.quote
                    .citation
                    .text
                    .split_whitespace()
                    .collect::<Vec<_>>()
                    .join(" "),
                form_name(c.quote.form),
            );
        }
        for (file, _, found) in &self.files {
            for unread in &found.unread {
                let _ = writeln!(out, "unread\t{file}:{}\t{}", unread.line, unread.reason);
            }
            if verbose {
                for uncited in &found.uncited {
                    let _ = writeln!(
                        out,
                        "inline not checked\t{file}:{}\t{}",
                        uncited.line, uncited.reason
                    );
                }
            }
        }
        self.write_counts(out);
    }

    /// Writes the counts per package, per form, the sources not vendored,
    /// and the texts used.
    fn write_counts(&self, out: &mut String) {
        let mut packages: BTreeMap<&str, [usize; 11]> = BTreeMap::new();
        let mut forms: BTreeMap<&str, [usize; 11]> = BTreeMap::new();
        let mut other: BTreeMap<String, usize> = BTreeMap::new();
        for c in &self.checked {
            packages.entry(&c.package).or_default()[c.result.column()] += 1;
            forms.entry(form_name(c.quote.form)).or_default()[c.result.column()] += 1;
            if c.result == Outcome::NotVendored {
                *other
                    .entry(c.quote.citation.source.to_string())
                    .or_default() += 1;
            }
        }
        let mut none_blocks = 0;
        for (_, package, found) in &self.files {
            let row = packages.entry(package).or_default();
            row[9] += found.unread.len();
            row[10] += found.uncited.len();
            none_blocks += found.none_blocks;
        }
        let _ = writeln!(out, "\npackage\t{}", COLUMNS.join("\t"));
        let mut total = [0; 11];
        for (package, row) in &packages {
            let _ = writeln!(out, "{package}\t{}", join(row));
            for (t, r) in total.iter_mut().zip(row) {
                *t += r;
            }
        }
        let _ = writeln!(out, "total\t{}", join(&total));
        let _ = writeln!(out, "\nform\t{}", COLUMNS[..9].join("\t"));
        for (form, row) in &forms {
            let _ = writeln!(out, "{form}\t{}", join(&row[..9]));
        }
        let _ = writeln!(out, "\nblocks that quote nothing (None:): {none_blocks}");
        let _ = writeln!(
            out,
            "\nnot vendored (not an RFC or Internet-Draft), quotes per source:"
        );
        for (source, count) in &other {
            let _ = writeln!(out, "  {count}\t{source}");
        }
        let _ = writeln!(out, "\ntexts used, quotes per text:");
        for (text, count) in &self.texts {
            let _ = writeln!(out, "  {count}\t{text}");
        }
    }
}

/// The name of a form in the report.
const fn form_name(form: Form) -> &'static str {
    match form {
        Form::Block => "block",
        Form::Header => "header",
        Form::Inline => "inline",
    }
}

/// Numbers joined by tabs.
fn join(row: &[usize]) -> String {
    row.iter()
        .map(ToString::to_string)
        .collect::<Vec<_>>()
        .join("\t")
}

#[test]
fn default_sources_include_acceptance_beside_the_specs() -> io::Result<()> {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    let files = quote_files(&root, Vec::new())?;
    for name in [
        "crates/layers/tcp/verification/acceptance/LayerTcpAcceptance.lean",
        "crates/stack/verification/proofs/StackProofs/Acceptance/Sent.lean",
        "crates/router/verification/RouterAcceptance.lean",
        "crates/router/verification/RouterAcceptance",
    ] {
        assert!(
            files.iter().any(|p| p.starts_with(root.join(name))),
            "{name}"
        );
    }
    assert!(files.windows(2).all(|pair| pair[0] < pair[1]));
    let one = root.join("crates/layers/tcp/verification/acceptance/LayerTcpAcceptance.lean");
    assert_eq!(quote_files(&root, vec![one.clone()])?, [one]);
    Ok(())
}
