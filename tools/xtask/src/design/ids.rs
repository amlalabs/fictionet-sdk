//! Review identifiers in Rust identifiers and Rust or Lean comments.
//! Protocol rule names, standardized identifiers and code spans are kept.

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::io::{self, Write};
use std::path::{Path, PathBuf};
use std::process::Command;

use serde::Deserialize;

use super::text::{self, shown};

/// Standard type and protocol names that share the identifier shape.
fn kept_name(token: &str, file: &str) -> bool {
    matches!(
        token,
        "U8" | "U16" | "U24" | "U32" | "U64" | "U128" | "R1" | "R2"
    ) || (token == "R3" && file.starts_with("rfc/aauth/"))
}

/// Whether `token` has the shape of an ID: `#` or one of `R`, `U`, `N`,
/// then digits only.
fn id_shaped(token: &str) -> bool {
    let mut chars = token.chars();
    matches!(chars.next(), Some('#' | 'R' | 'U' | 'N'))
        && token.len() > 1
        && chars.all(|c| c.is_ascii_digit())
}

fn numbered_document(prefix: &str) -> bool {
    ["Unicode Standard Annex", "PKCS", "UAX", "Corrigendum"]
        .iter()
        .any(|kind| {
            prefix.rsplit_once(kind).is_some_and(|(_, numbers)| {
                numbers.starts_with(char::is_whitespace)
                    && numbers.split_whitespace().all(|word| {
                        let word = word.trim_end_matches(',');
                        matches!(word, "and" | "or")
                            || word.strip_prefix('#').is_some_and(|digits| {
                                !digits.is_empty() && digits.bytes().all(|c| c.is_ascii_digit())
                            })
                    })
            })
        })
}

fn ack_ordinal(prefix: &str) -> bool {
    let prefix = prefix
        .strip_suffix('/')
        .and_then(|paired| paired.rsplit_once('#'))
        .filter(|(_, digits)| !digits.is_empty() && digits.bytes().all(|c| c.is_ascii_digit()))
        .map_or(prefix, |(before, _)| before);
    [
        "duplicate ACK ",
        "dup ACK ",
        "dupACK ",
        "at ACK ",
        "where ACK ",
    ]
    .iter()
    .any(|term| prefix.ends_with(term))
}

struct CommentContext<'a> {
    previous_line: &'a str,
    quoted_rfc: bool,
    timestamp_rules: bool,
}

impl CommentContext<'_> {
    fn is_reference(&self, line_has_standard: bool, prefix: &str, token: &str) -> bool {
        if prefix.split_whitespace().next_back().is_some_and(|word| {
            ["review", "finding", "audit", "lane"]
                .iter()
                .any(|label| word.trim_end_matches(':').eq_ignore_ascii_case(label))
        }) {
            return false;
        }
        if token.starts_with('#') {
            return ack_ordinal(prefix)
                || numbered_document(prefix)
                || numbered_document(&format!("{} {prefix}", self.previous_line.trim_end()));
        }
        line_has_standard
            || (token.starts_with('R') && (self.quoted_rfc || self.timestamp_rules))
            || (token.starts_with('U') && self.quoted_rfc && prefix.ends_with("U-label "))
    }
}

/// The ID tokens of one comment line, after backquoted spans are dropped.
fn line_ids(line: &str, file: &str, context: &CommentContext<'_>) -> Vec<String> {
    let unquoted: String = line.split('`').step_by(2).collect::<Vec<_>>().join(" ");
    let standard = ["RFC", "§", "I-D"].iter().any(|s| unquoted.contains(s));
    let chars: Vec<char> = unquoted.chars().collect();
    let mut found = Vec::new();
    let mut i = 0;
    while i < chars.len() {
        let before = i.checked_sub(1).map(|k| chars[k]);
        let starts = matches!(chars[i], '#' | 'R' | 'U' | 'N')
            && !before.is_some_and(|c| c.is_alphanumeric() || matches!(c, '_' | '#' | '&'));
        let mut end = i + 1;
        while end < chars.len() && chars[end].is_ascii_digit() {
            end += 1;
        }
        let ends = chars
            .get(end)
            .is_none_or(|c| !(c.is_alphanumeric() || *c == '_'));
        if starts && end > i + 1 && ends {
            let token: String = chars[i..end].iter().collect();
            let prefix: String = chars[..i].iter().collect();
            if !context.is_reference(standard, &prefix, &token) && !kept_name(&token, file) {
                found.push(token);
            }
        }
        i = end;
    }
    found
}

/// The parts of an identifier: split at `_` and where a capital follows a
/// small letter or digit (camel-case parts).
fn parts(identifier: &str) -> Vec<String> {
    let mut found = Vec::new();
    for piece in identifier.split('_') {
        let mut current = String::new();
        let mut last: Option<char> = None;
        for c in piece.chars() {
            if c.is_uppercase() && last.is_some_and(|l| l.is_lowercase() || l.is_ascii_digit()) {
                found.push(std::mem::take(&mut current));
            }
            current.push(c);
            last = Some(c);
        }
        found.push(current);
    }
    found
}

#[derive(Deserialize)]
struct CargoMetadata {
    packages: Vec<CargoPackage>,
}

#[derive(Deserialize)]
struct CargoPackage {
    manifest_path: PathBuf,
    dependencies: Vec<CargoDependency>,
}

#[derive(Deserialize)]
struct CargoDependency {
    name: String,
    rename: Option<String>,
    source: Option<String>,
}

fn external_dependencies(root: &Path) -> io::Result<BTreeMap<PathBuf, BTreeSet<String>>> {
    let cargo = std::env::var_os("CARGO").unwrap_or_else(|| "cargo".into());
    let output = Command::new(cargo)
        .current_dir(root)
        .args([
            "metadata",
            "--offline",
            "--no-deps",
            "--format-version",
            "1",
        ])
        .output()?;
    if !output.status.success() {
        return Err(io::Error::other(format!(
            "cargo metadata: {}",
            String::from_utf8_lossy(&output.stderr).trim()
        )));
    }
    let cargo: CargoMetadata = serde_json::from_slice(&output.stdout)?;
    Ok(cargo
        .packages
        .into_iter()
        .filter_map(|package| {
            let directory = package.manifest_path.parent()?.to_owned();
            let dependencies = package
                .dependencies
                .into_iter()
                .filter(|dependency| dependency.source.is_some())
                .map(|dependency| {
                    dependency
                        .rename
                        .unwrap_or(dependency.name)
                        .replace('-', "_")
                })
                .collect();
            Some((directory, dependencies))
        })
        .collect())
}

/// The first identifier of a qualified path ending at the current name.
fn path_root(mut prefix: &str) -> Option<&str> {
    let mut root = None;
    while let Some(before) = prefix.trim_end().strip_suffix("::") {
        let before = before.trim_end();
        let start = before
            .trim_end_matches(|c: char| c.is_alphanumeric() || c == '_')
            .len();
        let name = &before[start..];
        if name.is_empty() {
            break;
        }
        root = Some(name);
        prefix = &before[..start];
    }
    root
}

/// The IDs in one file: in comments (Rust and Lean) and in Rust
/// identifiers. Each as `line: token`.
fn ids_in(text: &str, file: &str, dependencies: Option<&BTreeSet<String>>) -> Vec<(usize, String)> {
    let mut found = Vec::new();
    let comments = if Path::new(file).extension().is_some_and(|e| e == "rs") {
        let (code, comments) = text::rust(text);
        let identifiers = text::identifiers(&code);
        let locally_bound: BTreeSet<&str> = identifiers
            .iter()
            .filter_map(|&(_, at, name)| {
                (dependencies.is_some_and(|deps| deps.contains(name))
                    && (!code[at + name.len()..].trim_start().starts_with("::")
                        || matches!(path_root(&code[..at]), Some("crate" | "self" | "super"))))
                .then_some(name)
            })
            .collect();
        let glob_import = identifiers.iter().any(|&(_, at, name)| {
            name == "use"
                && code[at + name.len()..]
                    .split(';')
                    .next()
                    .is_some_and(|tree| tree.contains('*'))
        });
        for (line, at, identifier) in identifiers {
            for part in parts(identifier) {
                if !id_shaped(&part) || kept_name(&part, file) {
                    continue;
                }
                let external = !glob_import
                    && path_root(&code[..at]).is_some_and(|root| {
                        !matches!(root, "crate" | "self" | "super")
                            && dependencies.is_some_and(|deps| deps.contains(root))
                            && !locally_bound.contains(root)
                    });
                if !external {
                    found.push((line, format!("{part} in identifier {identifier}")));
                }
            }
        }
        comments
    } else {
        text::lean(text).1
    };
    for comment in comments {
        let mut context = CommentContext {
            previous_line: "",
            quoted_rfc: comment.text.lines().next().is_some_and(|line| {
                line.starts_with("/- RFC ")
                    && (line.ends_with("verbatim:") || line.ends_with("(verbatim):"))
            }),
            timestamp_rules: comment.text.contains("TS.Recent")
                && (comment.text.contains("TSval") || comment.text.contains("RFC 7323")),
        };
        for (offset, line) in comment.text.lines().enumerate() {
            for token in line_ids(line, file, &context) {
                found.push((comment.line + offset, format!("{token} in a comment")));
            }
            context.previous_line = line;
        }
    }
    found.sort();
    found
}

/// Check 5: no review IDs in identifiers or comments.
pub fn check(root: &Path, out: &mut impl Write) -> io::Result<bool> {
    let root = &root.canonicalize()?;
    let dependencies = external_dependencies(root)?;
    let mut count = 0;
    let mut paths = text::files(root, "rs")?;
    paths.extend(text::files(root, "lean")?);
    for path in paths {
        let file = shown(root, &path);
        if file.contains("/generated/") || file.contains("/counted/") || file.ends_with("Pz.lean") {
            continue;
        }
        let package = path.ancestors().find_map(|parent| dependencies.get(parent));
        for (line, what) in ids_in(&fs::read_to_string(&path)?, &file, package) {
            writeln!(
                out,
                "error: review id: {file}:{line}: {what}: describe the behavior in plain words"
            )?;
            count += 1;
        }
    }
    if count == 0 {
        writeln!(
            out,
            "review id: no review or lane IDs in identifiers or comments"
        )?;
    }
    Ok(count == 0)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn distinguishes_document_numbers_from_review_numbers() {
        let annex = format!("{}{}", '#', 15);
        let issue = format!("{}{}", '#', 47);
        let source = format!(
            "/- See Unicode Standard Annex\n {annex}. See also PKCS #{} and {annex}.\n Review {issue}. -/",
            12
        );
        assert_eq!(
            ids_in(&source, "source.lean", None),
            [(3, format!("{issue} in a comment"))]
        );
    }

    #[test]
    fn distinguishes_protocol_rules_and_ack_ordinals_from_review_ids() {
        let rule = format!("{}{}", 'R', 3);
        let first = format!("{}{}", '#', 3);
        let next = format!("{}{}", '#', 4);
        let source = format!(
            "/- RFC 7323 §5.3, verbatim:\n {rule}) Check timestamps.\n Review: {rule}.\n-/"
        );
        assert_eq!(
            ids_in(&source, "source.lean", None),
            [(3, format!("{rule} in a comment"))]
        );
        let source =
            format!("// A dup ACK {first}/{next} requires bookkeeping.\n// Review {next}.");
        assert_eq!(
            ids_in(&source, "source.rs", None),
            [(2, format!("{next} in a comment"))]
        );
    }
    #[test]
    fn only_resolved_external_names_are_left_alone() {
        let type_name = format!("{}{}", 'R', 20);
        let deps = BTreeSet::from([String::from("fixture_crypto")]);
        let source = format!(
            "type External = fixture_crypto::{type_name};\ntype Local = crate::{type_name};\nstruct {type_name};"
        );
        let found = format!("{type_name} in identifier {type_name}");
        assert_eq!(
            ids_in(&source, "source.rs", Some(&deps)),
            [(2, found.clone()), (3, found.clone())]
        );

        let shadow = format!("mod fixture_crypto {{}}\ntype Local = fixture_crypto::{type_name};");
        assert_eq!(ids_in(&shadow, "source.rs", Some(&deps)), [(2, found)]);
    }
}
