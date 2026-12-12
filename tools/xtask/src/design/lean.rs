//! The Lean sources: every hand-written module is reached from the accepted
//! theorems, and the line limit for new or growing hand-written files.
//!
//! Reachability is the import graph read from the sources. The roots are
//! the accepted theorems and what is kept beside them on purpose:
//!
//! - every acceptance file (`*Acceptance.lean`, the theorems its pins
//!   name) and every file in a `Top/` or `Required/` folder (the top
//!   theorems);
//! - the work bounds: the roots of each library whose folder is `work`;
//! - the RFC specs (`rfc/`), their witnesses (each `rfc-form/` folder) and
//!   the Lean tools (`tools/lean/`): specs may come before their code, and
//!   witnesses show a spec is not empty;
//! - each configured hand-written library or program root module; and
//! - each counted library root, whose generated imports are verified by
//!   the counted freshness check against the configured function closure.
//!
//! A hand-written module no root imports, directly or through others, is
//! unreachable. A crate's translation (`generated/`) and its `*Pz.lean`
//! count as reached when some reached module imports them (a translation
//! is one crate's, whole).

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::io::{self, Write};
use std::path::Path;
use std::process::{Command, Output};

use super::text::{self, shown};

/// The most lines a hand-written Lean file may have (owner 2026-12-01: "a
/// shit ton of small lean files", "no large files").
pub const MOST_LINES: usize = 1000;

/// One `lean_lib` or `lean_exe` of the lakefile: where its modules are
/// and its roots.
struct Library {
    src_dir: String,
    roots: Vec<String>,
}

/// The libraries and programs of `lakefile` (its text): each block's name,
/// `srcDir` (the package folder when it has none) and `roots` (its name when
/// it has none), or a program's `root`.
fn libraries(lakefile: &str) -> Vec<Library> {
    let mut found = Vec::new();
    let lines: Vec<&str> = lakefile.lines().collect();
    for (index, line) in lines.iter().enumerate() {
        if line.starts_with("--") {
            continue;
        }
        let (program, rest) = if let Some(at) = line.find("lean_lib ") {
            (false, &line[at + "lean_lib ".len()..])
        } else if let Some(at) = line.find("lean_exe ") {
            (true, &line[at + "lean_exe ".len()..])
        } else {
            continue;
        };
        let Some(name) = rest.strip_suffix(" where").map(str::trim) else {
            continue;
        };
        let body: Vec<&str> = lines[index + 1..]
            .iter()
            .take_while(|l| l.starts_with(' ') || l.is_empty())
            .copied()
            .collect();
        let body = body.join("\n");
        let src_dir = quoted_after(&body, "srcDir :=").unwrap_or_else(|| ".".to_owned());
        let key = if program { "root :=" } else { "roots :=" };
        let mut roots = names_after(&body, key);
        if roots.is_empty() {
            roots.push(name.to_owned());
        }
        found.push(Library { src_dir, roots });
    }
    found
}

/// The string after `key` in `body`: `key "text"`.
fn quoted_after(body: &str, key: &str) -> Option<String> {
    let rest = &body[body.find(key)? + key.len()..];
    let rest = &rest[rest.find('"')? + 1..];
    Some(rest[..rest.find('"')?].to_owned())
}

/// The backquoted names after `key` in `body`, to the closing `]` of an
/// array or the end of the line of a single name.
fn names_after(body: &str, key: &str) -> Vec<String> {
    let Some(at) = body.find(key) else {
        return Vec::new();
    };
    let rest = &body[at + key.len()..];
    let end = if rest.trim_start().starts_with("#[") {
        rest.find(']').unwrap_or(rest.len())
    } else {
        rest.find('\n').unwrap_or(rest.len())
    };
    rest[..end]
        .split('`')
        .skip(1)
        .map(|n| {
            n.split(|c: char| !(c.is_alphanumeric() || c == '.' || c == '_'))
                .next()
                .unwrap_or("")
                .to_owned()
        })
        .filter(|n| !n.is_empty())
        .collect()
}

/// Whether `path` (shown from the root) is generated: a translation, a
/// counted twin, or a `*Pz.lean` file.
fn generated(path: &str) -> bool {
    path.contains("/generated/") || path.contains("/counted/") || path.ends_with("Pz.lean")
}

/// The modules each import line of `text` names.
fn imports(text: &str) -> Vec<String> {
    let mut found = Vec::new();
    for line in text.lines() {
        let mut words = line.split_whitespace().peekable();
        while matches!(words.peek(), Some(&("public" | "meta" | "private"))) {
            words.next();
        }
        if words.next() != Some("import") {
            continue;
        }
        found.extend(words.filter(|w| *w != "all").map(str::to_owned));
    }
    found
}

/// Every Lean file of the tree, by the module names it has in the
/// libraries whose folders hold it.
struct Modules {
    by_name: BTreeMap<String, BTreeSet<String>>,
    files: BTreeSet<String>,
}

fn modules(root: &Path, libraries: &[Library]) -> io::Result<Modules> {
    let mut by_name: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    let mut files = BTreeSet::new();
    let folders: BTreeSet<&str> = libraries.iter().map(|l| l.src_dir.as_str()).collect();
    for folder in folders {
        let base = root.join(folder);
        if !base.is_dir() {
            continue;
        }
        for path in text::files(&base, "lean")? {
            let module = shown(&base, &path)
                .trim_end_matches(".lean")
                .replace('/', ".");
            let file = shown(root, &path);
            if file == "lakefile.lean" {
                continue;
            }
            files.insert(file.clone());
            by_name.entry(module).or_default().insert(file);
        }
    }
    Ok(Modules { by_name, files })
}

/// The roots, as files shown from the tree's root.
fn roots(modules: &Modules, libraries: &[Library]) -> BTreeSet<String> {
    let mut found: BTreeSet<String> = modules
        .files
        .iter()
        .filter(|f| {
            let parts: Vec<&str> = f.split('/').collect();
            f.ends_with("Acceptance.lean")
                || parts.contains(&"Top")
                || parts.contains(&"Required")
                || parts.contains(&"rfc-form")
                || f.starts_with("rfc/")
                || f.starts_with("tools/lean/")
        })
        .cloned()
        .collect();
    for library in libraries {
        for name in &library.roots {
            let held = modules.by_name.get(name).into_iter().flatten();
            found.extend(
                held.filter(|file| {
                    in_library(file, library)
                        && (!generated(file) || library.src_dir.ends_with("/counted"))
                })
                .cloned(),
            );
        }
    }
    found
}

fn in_library(file: &str, library: &Library) -> bool {
    library.src_dir == "." || Path::new(file).starts_with(&library.src_dir)
}

/// The files reached from `roots` through imports.
fn reached(
    root: &Path,
    modules: &Modules,
    roots: BTreeSet<String>,
) -> io::Result<BTreeSet<String>> {
    let mut seen = BTreeSet::new();
    let mut stack: Vec<String> = roots.into_iter().collect();
    while let Some(file) = stack.pop() {
        if !seen.insert(file.clone()) {
            continue;
        }
        let text = fs::read_to_string(root.join(&file))?;
        for module in imports(&text) {
            for held in modules.by_name.get(&module).into_iter().flatten() {
                if !seen.contains(held) {
                    stack.push(held.clone());
                }
            }
        }
    }
    Ok(seen)
}

/// The library root files of the generated libraries (each counted
/// library's file that imports all its twins).
fn generated_roots(modules: &Modules, libraries: &[Library]) -> BTreeSet<String> {
    let mut found = BTreeSet::new();
    for library in libraries {
        for name in &library.roots {
            let held = modules.by_name.get(name).into_iter().flatten();
            found.extend(
                held.filter(|f| in_library(f, library) && generated(f))
                    .cloned(),
            );
        }
    }
    found
}

/// The unreachable files: hand-written modules and counted twins one by
/// one, a translation (`generated/` folder) or `*Pz.lean` as a whole.
pub fn unreachable(root: &Path) -> io::Result<Vec<String>> {
    let lakefile = fs::read_to_string(root.join("lakefile.lean"))?;
    let libraries = libraries(&lakefile);
    let modules = modules(root, &libraries)?;
    let seen = reached(root, &modules, roots(&modules, &libraries))?;
    let library_roots = generated_roots(&modules, &libraries);
    let mut translations: BTreeMap<String, bool> = BTreeMap::new();
    let mut found = Vec::new();
    for file in &modules.files {
        if let Some(at) = file.find("/generated/") {
            let folder = &file[..at + "/generated".len()];
            *translations.entry(folder.to_owned()).or_default() |= seen.contains(file);
        } else if !seen.contains(file) && !library_roots.contains(file) {
            found.push(file.clone());
        }
    }
    found.extend(
        translations
            .into_iter()
            .filter(|(_, reached)| !reached)
            .map(|(folder, _)| format!("{folder}/ (the whole translation)")),
    );
    found.sort();
    Ok(found)
}

/// Check 1: every Lean module is reached from the accepted theorems.
pub fn check_reachable(root: &Path, out: &mut impl Write) -> io::Result<bool> {
    let found = unreachable(root)?;
    for file in &found {
        writeln!(
            out,
            "error: lean unreachable: {file}: no acceptance, theorem, work, specification, witness or configured source root reaches it"
        )?;
    }
    if found.is_empty() {
        writeln!(
            out,
            "lean reachable: every module is reached from the source roots"
        )?;
    }
    Ok(found.is_empty())
}

/// The checked tree at the start of the cleanup queue.
const SIZE_BASE: &str = "b93678cfe5bfaa5296331ca1cdd07d88238b3a04";

/// The fixture used to test Lean's size lint.
const SIZE_FIXTURE: &str = "tools/lean/lint/test/LongFile.lean";

fn git(root: &Path, args: &[&str]) -> io::Result<Output> {
    let output = Command::new("git").current_dir(root).args(args).output()?;
    if !output.status.success() {
        return Err(io::Error::other(format!(
            "Lean size baseline: git {}: {}",
            args.join(" "),
            String::from_utf8_lossy(&output.stderr).trim()
        )));
    }
    Ok(output)
}

fn git_paths(root: &Path, args: &[&str]) -> io::Result<BTreeSet<String>> {
    let output = git(root, args)?;
    Ok(String::from_utf8_lossy(&output.stdout)
        .split_terminator('\0')
        .map(ToOwned::to_owned)
        .collect())
}

fn code_lines(source: &str) -> usize {
    text::lean_code(source)
        .lines()
        .filter(|line| !line.trim().is_empty())
        .count()
}

/// Apply the limit to new sources and files whose code grows.
pub fn check_sizes(root: &Path, out: &mut impl Write) -> io::Result<bool> {
    let mut changed = git_paths(
        root,
        &[
            "diff",
            "--name-only",
            "--diff-filter=ACMRT",
            "--no-renames",
            "-z",
            SIZE_BASE,
            "--",
            "*.lean",
        ],
    )?;
    changed.extend(git_paths(
        root,
        &[
            "ls-files",
            "--others",
            "--exclude-standard",
            "-z",
            "--",
            "*.lean",
        ],
    )?);
    let mut over = Vec::new();
    for path in text::files(root, "lean")? {
        let file = shown(root, &path);
        if generated(&file) || file == "lakefile.lean" || file == SIZE_FIXTURE {
            continue;
        }
        let lines = fs::read_to_string(&path)?.lines().count();
        if lines > MOST_LINES {
            over.push((lines, file));
        }
    }
    over.sort_by(|a, b| b.cmp(a));
    let mut held = true;
    let mut inherited = 0;
    let baseline = git_paths(root, &["ls-tree", "-r", "--name-only", "-z", SIZE_BASE])?;
    for (lines, file) in over {
        let grows = if !changed.contains(&file) {
            false
        } else if !baseline.contains(&file) {
            true
        } else {
            let old_path = format!("{SIZE_BASE}:{file}");
            let old = git(root, &["show", &old_path])?;
            let old = String::from_utf8_lossy(&old.stdout);
            let now = fs::read_to_string(root.join(&file))?;
            code_lines(&now) > code_lines(&old)
        };
        if grows {
            held = false;
            writeln!(
                out,
                "error: lean file size: {file} has {lines} lines, over {MOST_LINES}"
            )?;
        } else {
            inherited += 1;
            writeln!(out, "lean file size: inherited {file} has {lines} lines")?;
        }
    }
    writeln!(
        out,
        "lean file size: {inherited} inherited files over {MOST_LINES} lines, size-lint fixture exempt"
    )?;
    Ok(held)
}
