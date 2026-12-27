//! The Rust sources: no unused code kept behind an allow, and net's size.

use std::fs;
use std::io::{self, Write};
use std::path::Path;

use super::text::{self, shown};

/// The most lines `crates/net/src` may have, all its `.rs` files together: its
/// size when the check came in (the slimmed facade sets the final number).
pub const NET_SRC_LINES: usize = 21_738;

/// Whether `lint` (an allow or expect item) silences unused code.
fn silences_unused(lint: &str) -> bool {
    let lint = lint.trim();
    lint == "dead_code" || lint.starts_with("unused")
}

/// The items of each `allow(...)` or `expect(...)` attribute in `code`
/// (comments and strings blanked), with its line.
fn allowed(code: &str) -> Vec<(usize, Vec<String>)> {
    let mut found = Vec::new();
    for word in ["allow", "expect"] {
        let mut from = 0;
        while let Some(at) = code[from..].find(word) {
            let start = from + at;
            from = start + word.len();
            let before = code[..start].trim_end().chars().last();
            let after = code[from..].trim_start();
            let ident_before = code[..start]
                .chars()
                .last()
                .is_some_and(|c| c.is_alphanumeric() || c == '_');
            if ident_before || !matches!(before, Some('[' | ',')) || !after.starts_with('(') {
                continue;
            }
            let open = from + code[from..].find('(').unwrap_or(0);
            let mut depth = 0usize;
            let mut end = code.len();
            for (i, c) in code[open..].char_indices() {
                match c {
                    '(' => depth += 1,
                    ')' => {
                        depth -= 1;
                        if depth == 0 {
                            end = open + i;
                            break;
                        }
                    }
                    _ => {}
                }
            }
            let items = code[open + 1..end].split(',').map(str::to_owned).collect();
            found.push((code[..start].matches('\n').count() + 1, items));
        }
    }
    found
}

/// The `key = value` lines of section `name` in a TOML `text`.
fn section<'a>(text: &'a str, name: &str) -> Option<Vec<&'a str>> {
    let mut lines = text.lines();
    lines.find(|l| l.trim() == format!("[{name}]"))?;
    Some(
        lines
            .take_while(|l| !l.trim_start().starts_with('['))
            .filter(|l| !l.trim_start().starts_with('#'))
            .collect(),
    )
}

/// Whether the lint lines deny `dead_code` and the `unused` group.
fn denies_unused(lines: &[&str]) -> bool {
    let denies = |key: &str| {
        lines.iter().any(|l| {
            let (k, v) = l.split_once('=').unwrap_or(("", ""));
            k.trim() == key && (v.contains("\"deny\"") || v.contains("\"forbid\""))
        })
    };
    denies("dead_code") && denies("unused")
}

/// What is wrong with the lint settings: the workspace's must deny unused
/// code, and each crate takes them or denies it itself.
fn lint_settings(root: &Path) -> io::Result<Vec<String>> {
    let mut wrong = Vec::new();
    let workspace = fs::read_to_string(root.join("Cargo.toml"))?;
    if !section(&workspace, "workspace.lints.rust").is_some_and(|l| denies_unused(&l)) {
        wrong.push(
            "Cargo.toml: [workspace.lints.rust] does not deny dead_code and unused".to_owned(),
        );
    }
    for path in text::files(root, "toml")? {
        let file = shown(root, &path);
        if !file.ends_with("Cargo.toml") || file == "Cargo.toml" {
            continue;
        }
        let text = fs::read_to_string(&path)?;
        if section(&text, "package").is_none() {
            continue;
        }
        let takes = section(&text, "lints")
            .is_some_and(|l| l.iter().any(|l| l.replace(' ', "") == "workspace=true"));
        let own = section(&text, "lints.rust").is_some_and(|l| denies_unused(&l));
        if !takes && !own {
            wrong.push(format!(
                "{file}: neither takes the workspace lints nor denies dead_code and unused in [lints.rust]"
            ));
        }
    }
    Ok(wrong)
}

/// Check 2: no unused Rust code is let through.
pub fn check_unused(root: &Path, out: &mut impl Write) -> io::Result<bool> {
    let mut wrong = lint_settings(root)?;
    for path in text::files(root, "rs")? {
        let (code, _) = text::rust(&fs::read_to_string(&path)?);
        for (line, items) in allowed(&code) {
            if items.iter().any(|i| silences_unused(i)) {
                wrong.push(format!(
                    "{}:{line}: lets unused code through ({}): delete what is unused",
                    shown(root, &path),
                    items
                        .join(",")
                        .split_whitespace()
                        .collect::<Vec<_>>()
                        .join(" ")
                ));
            }
        }
    }
    for line in &wrong {
        writeln!(out, "error: rust unused: {line}")?;
    }
    if wrong.is_empty() {
        writeln!(
            out,
            "rust unused: dead_code and unused denied in every crate, no allow or expect of them"
        )?;
    }
    Ok(wrong.is_empty())
}

/// Check 4: `crates/net/src` stays under its line budget.
pub fn check_net_budget(root: &Path, out: &mut impl Write) -> io::Result<bool> {
    let mut lines = 0;
    for path in text::files(&root.join("crates/net/src"), "rs")? {
        lines += fs::read_to_string(&path)?.lines().count();
    }
    if lines > NET_SRC_LINES {
        writeln!(
            out,
            "error: net budget: crates/net/src has {lines} lines, over its budget of {NET_SRC_LINES}"
        )?;
        Ok(false)
    } else {
        writeln!(
            out,
            "net budget: crates/net/src has {lines} lines, budget {NET_SRC_LINES}"
        )?;
        Ok(true)
    }
}
