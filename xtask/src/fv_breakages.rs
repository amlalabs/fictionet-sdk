//! `cargo xtask fv breakages [target]...`: applies every breakage record in
//! `fv/src/` and checks that it breaks its property.
//!
//! A property in an `fv/` target names a one-line change that must make it
//! fire, in OSS Verify's form, in the comment above the check:
//!
//! ```text
//! // mutant: <path>:<line> `<old>` -> `<new>`
//! // input: seed-<n>
//! ```
//!
//! `<line>` may instead be the name of the function that holds the text,
//! `function` or `Type::method`, which survives edits elsewhere in the
//! file. `cargo xtask fv breakages
//! --place [target]...` finds where every record applies and builds
//! nothing: run it before merging a change to `fv/` or the code it covers.
//!
//! It works on a copy of the tree, never the live one. For each record it
//! replaces `<old>` with `<new>` on that line, or, if the text has moved, on
//! the one line of the file that holds it. It builds the target for this
//! machine and runs it on the named seed (or a file under `fv/findings/`).
//! The record holds when that run stops on the check below the record:
//! its output must hold the check's message, so another check's panic does
//! not count. A change that
//! does not compile, text found nowhere or on several lines, and a run that
//! passes are each reported. One `input:` line covers the `mutant:` lines
//! before it.
//!
//! Each record rebuilds the code it changes, so a full pass takes hours.

use std::path::{Path, PathBuf};
use std::process::Command;

use crate::Result;

struct Record {
    /// The target: the file name of its module in `fv/src/`.
    target: String,
    /// Where the record is, for the report.
    at: String,
    /// The change: the `mutant:` line, then any `and:` lines that go with
    /// it, all applied in one build.
    edits: Vec<Edit>,
    input: String,
    /// The message of the check below the record, which its run must
    /// print: a panic of another check does not count.
    expect: String,
}

/// How far from its recorded line a record's text may be found when the
/// text is on several lines of the file.
const NEAR: usize = 40;

/// One line's change.
struct Edit {
    path: String,
    /// Where the record says the text is: a line number, or the name of
    /// the function that holds it, which survives edits around it.
    place: Place,
    old: String,
    new: String,
}

enum Place {
    Line(usize),
    Function(String),
}

impl std::fmt::Display for Place {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Place::Line(n) => write!(f, "{n}"),
            Place::Function(name) => write!(f, "{name}"),
        }
    }
}

/// The line, from 1, of `lines` that `e` changes, or why there is none.
/// A line number is taken if the text is on it, else the one line of the
/// file that has the text, or the one within NEAR lines of the number. A
/// function name is the one line of that function that has the text.
fn place(e: &Edit, lines: &[&str]) -> std::result::Result<(usize, bool), String> {
    let has = |i: usize| lines[i].contains(&e.old);
    let (range, near) = match &e.place {
        Place::Line(n) => {
            if lines
                .get(n.wrapping_sub(1))
                .is_some_and(|l| l.contains(&e.old))
            {
                return Ok((*n, false));
            }
            ((0..lines.len()).collect(), Some(*n))
        }
        Place::Function(name) => {
            // `Type::method` looks only inside `Type`'s impl blocks.
            let (ty, name) = match name.rsplit_once("::") {
                Some((ty, name)) => (Some(ty), name),
                None => (None, name.as_str()),
            };
            let ranges: Vec<(usize, usize)> = match ty {
                None => vec![(0, lines.len())],
                Some(ty) => (0..lines.len())
                    .filter(|&i| impl_of(lines[i]) == Some(ty))
                    .map(|i| (i, block_end(lines, i)))
                    .collect(),
            };
            // Every function of that name there, such as `sub` in both
            // `impl Sub for T` and `impl Sub<usize> for T`: the text must
            // be on one line of them all.
            let mut starts: Vec<usize> = ranges
                .iter()
                .flat_map(|&(from, to)| (from..to).filter(|&i| is_fn(lines[i], name)))
                .collect();
            starts.dedup();
            if starts.is_empty() {
                return Err(format!("no function `{}` in {}", e.place, e.path));
            }
            let range: Vec<usize> = starts
                .iter()
                .flat_map(|&start| start..block_end(lines, start))
                .collect();
            (range, None)
        }
    };
    let found: Vec<usize> = range
        .into_iter()
        .filter(|&i| has(i))
        .map(|i| i + 1)
        .collect();
    let found = match near {
        Some(n) if found.len() > 1 => {
            let close: Vec<usize> = found
                .iter()
                .copied()
                .filter(|&l| l.abs_diff(n) <= NEAR)
                .collect();
            if close.len() == 1 { close } else { found }
        }
        _ => found,
    };
    match found[..] {
        [one] => Ok((one, matches!(e.place, Place::Line(n) if n != one))),
        [] => Err(format!("`{}` is not in {} at {}", e.old, e.path, e.place)),
        _ => Err(format!(
            "`{}` is on several lines of {} at {}: {found:?}",
            e.old, e.path, e.place
        )),
    }
}

/// Whether `line` declares the function `name`, with any visibility and
/// qualifiers.
fn is_fn(line: &str, name: &str) -> bool {
    let l = line.trim_start();
    // Any visibility: `pub`, `pub(crate)`, `pub(super)`.
    let l = match l.strip_prefix("pub") {
        Some(r) if r.starts_with(' ') => r.trim_start(),
        Some(r) if r.starts_with('(') => r.split_once(')').map_or(l, |(_, r)| r.trim_start()),
        _ => l,
    };
    let l = ["const ", "async ", "unsafe "]
        .iter()
        .fold(l, |l, q| l.strip_prefix(q).unwrap_or(l));
    l.strip_prefix("fn ")
        .and_then(|r| r.strip_prefix(name))
        .is_some_and(|r| r.starts_with('(') || r.starts_with('<'))
}

/// The type an `impl` line implements for: the name after `for`, or after
/// `impl` and its generics.
fn impl_of(line: &str) -> Option<&str> {
    let l = line.trim_start().strip_prefix("impl")?;
    if !(l.starts_with(' ') || l.starts_with('<')) {
        return None;
    }
    let l = match l.split_once(" for ") {
        Some((_, ty)) => ty,
        None => {
            let l = l.trim_start();
            if l.starts_with('<') {
                let mut depth = 0;
                let mut cut = l.len();
                for (i, c) in l.char_indices() {
                    match c {
                        '<' => depth += 1,
                        '>' => {
                            depth -= 1;
                            if depth == 0 {
                                cut = i + 1;
                                break;
                            }
                        }
                        _ => {}
                    }
                }
                &l[cut..]
            } else {
                l
            }
        }
    };
    let l = l.trim_start();
    let end = l
        .find(|c: char| !(c.is_alphanumeric() || c == '_'))
        .unwrap_or(l.len());
    Some(&l[..end]).filter(|t| !t.is_empty())
}

/// The line after the one where the braces opened at or after `start`
/// close again.
fn block_end(lines: &[&str], start: usize) -> usize {
    let mut depth = 0i32;
    let mut opened = false;
    for (i, l) in lines.iter().enumerate().skip(start) {
        for c in l.chars() {
            match c {
                '{' => {
                    depth += 1;
                    opened = true;
                }
                '}' => depth -= 1,
                _ => {}
            }
        }
        if opened && depth <= 0 {
            return i + 1;
        }
    }
    lines.len()
}

/// `--place`: reads every record and finds where it applies, building
/// nothing. A lane runs it before it merges.
pub fn place_all(root: &Path, only: &[String]) -> Result {
    let records = records(&root.join("fv").join("src"))?;
    let mut bad = Vec::new();
    let mut n = 0;
    for r in records
        .iter()
        .filter(|r| only.is_empty() || only.contains(&r.target))
    {
        n += 1;
        for e in &r.edits {
            let text = match std::fs::read_to_string(root.join(&e.path)) {
                Ok(t) => t,
                Err(_) => {
                    bad.push(format!("{}: no file {}", r.at, e.path));
                    continue;
                }
            };
            let lines: Vec<&str> = text.split_inclusive('\n').collect();
            if let Err(why) = place(e, &lines) {
                bad.push(format!("{}: {why}", r.at));
            }
        }
    }
    println!("{n} records: {} do not place", bad.len());
    for b in &bad {
        println!("  {b}");
    }
    if bad.is_empty() {
        Ok(())
    } else {
        Err("some breakage records do not place".into())
    }
}

/// Removes every file under `dir` in the copy at `root` that the live
/// tree no longer lists, and every directory left empty, so the copy holds
/// exactly the listed files once rsync has refreshed them.
fn remove_unlisted(
    root: &Path,
    dir: &Path,
    keep: &std::collections::BTreeSet<PathBuf>,
) -> std::io::Result<()> {
    for entry in std::fs::read_dir(dir)? {
        let path = entry?.path();
        let kind = std::fs::symlink_metadata(&path)?.file_type();
        if kind.is_dir() {
            remove_unlisted(root, &path, keep)?;
            if std::fs::read_dir(&path)?.next().is_none() {
                std::fs::remove_dir(&path)?;
            }
        } else if !path.strip_prefix(root).is_ok_and(|rel| keep.contains(rel)) {
            std::fs::remove_file(&path)?;
        }
    }
    Ok(())
}

pub fn run(live: &Path, only: &[String]) -> Result {
    if only.first().map(String::as_str) == Some("--place") {
        return place_all(live, &only[1..]);
    }
    let target_dir = std::env::var_os("CARGO_TARGET_DIR")
        .map(PathBuf::from)
        .unwrap_or_else(|| live.join("fv").join("target"));
    // A copy of the tree, so that the live one is never changed, whatever
    // stops this run. One copy per target dir, refreshed in place, of the
    // files git knows: what .gitignore leaves out (build output, demo
    // downloads, .env) never enters it.
    let root = target_dir.join("fv-breakage-tree");
    std::fs::create_dir_all(&root)?;
    let listed = Command::new("git")
        .arg("-C")
        .arg(live)
        .args([
            "ls-files",
            "-z",
            "--cached",
            "--others",
            "--exclude-standard",
        ])
        .output()?;
    if !listed.status.success() {
        return Err("listing the tree's files failed".into());
    }
    let mut present = Vec::with_capacity(listed.stdout.len());
    for path in listed.stdout.split(|b| *b == 0).filter(|p| !p.is_empty()) {
        let file = live.join(String::from_utf8_lossy(path).as_ref());
        match std::fs::symlink_metadata(file) {
            Ok(_) => {
                present.extend_from_slice(path);
                present.push(0);
            }
            Err(error) if error.kind() == std::io::ErrorKind::NotFound => {}
            Err(error) => return Err(error.into()),
        }
    }
    let keep: std::collections::BTreeSet<PathBuf> = present
        .split(|b| *b == 0)
        .filter(|p| !p.is_empty())
        .map(|p| PathBuf::from(String::from_utf8_lossy(p).into_owned()))
        .collect();
    remove_unlisted(&root, &root, &keep)?;
    let mut rsync = Command::new("rsync")
        .args(["-a", "--from0", "--files-from=-"])
        .arg(format!("{}/", live.display()))
        .arg(&root)
        .stdin(std::process::Stdio::piped())
        .spawn()?;
    std::io::Write::write_all(
        &mut rsync.stdin.take().ok_or("rsync has no stdin")?,
        &present,
    )?;
    if !rsync.wait()?.success() {
        return Err("copying the tree failed".into());
    }
    let fv = root.join("fv");
    let records = records(&fv.join("src"))?;
    let records: Vec<_> = records
        .into_iter()
        .filter(|r| only.is_empty() || only.contains(&r.target))
        .collect();
    let seeds = target_dir.join("fv-breakage-seeds");
    if seeds.exists() {
        std::fs::remove_dir_all(&seeds)?;
    }
    let mut targets: Vec<&str> = records.iter().map(|r| r.target.as_str()).collect();
    targets.sort_unstable();
    targets.dedup();
    let status = cargo(&fv)
        .args([
            "run",
            "--release",
            "--quiet",
            "--features",
            "reasons",
            "--example",
            "inputs",
            "--",
        ])
        .arg(&seeds)
        .arg("0")
        .args(&targets)
        .status()?;
    if !status.success() {
        return Err("writing the seeds failed".into());
    }

    let (mut held, mut missed, mut stale, mut broken, mut moved) =
        (0, Vec::new(), Vec::new(), Vec::new(), Vec::new());
    for r in &records {
        // Each edit's text decides where it applies: its own line if the
        // text is there, else the one line of the file (or the one within
        // NEAR lines of the record's) that has it.
        let mut originals: Vec<(PathBuf, String)> = Vec::new();
        let mut placed = true;
        for e in &r.edits {
            let file = root.join(&e.path);
            let text = match originals.iter().find(|(f, _)| *f == file) {
                Some(_) => std::fs::read_to_string(&file)?,
                None => match std::fs::read_to_string(&file) {
                    Ok(t) => {
                        originals.push((file.clone(), t.clone()));
                        t
                    }
                    Err(_) => {
                        stale.push(format!("{}: no file {}", r.at, e.path));
                        placed = false;
                        break;
                    }
                },
            };
            let mut lines: Vec<&str> = text.split_inclusive('\n').collect();
            let at = match place(e, &lines) {
                Ok((at, moved_here)) => {
                    if moved_here {
                        moved.push(format!("{}: {}:{} is now line {at}", r.at, e.path, e.place));
                    }
                    at
                }
                Err(why) => {
                    stale.push(format!("{}: {why}", r.at));
                    placed = false;
                    break;
                }
            };
            let changed = lines[at - 1].replacen(&e.old, &e.new, 1);
            lines[at - 1] = &changed;
            std::fs::write(&file, lines.concat())?;
        }
        let one = target_dir.join("fv-breakage-one");
        if one.exists() {
            std::fs::remove_dir_all(&one)?;
        }
        std::fs::create_dir_all(one.join(&r.target))?;
        let input = if r.input.starts_with("findings/") {
            fv.join(&r.input)
        } else {
            seeds.join(&r.target).join(&r.input)
        };
        let name = input.file_name().ok_or("an input has no name")?;
        if placed && std::fs::copy(&input, one.join(&r.target).join(name)).is_err() {
            stale.push(format!("{}: no input {}", r.at, r.input));
            placed = false;
        }
        // A change that does not compile breaks nothing: it is reported,
        // not counted as firing.
        let run = if placed {
            let built = cargo(&fv)
                .args([
                    "build",
                    "--release",
                    "--quiet",
                    "--features",
                    "reasons",
                    "--example",
                    "check",
                ])
                .status();
            match built {
                Ok(b) if b.success() => Some(
                    cargo(&fv)
                        .args([
                            "run",
                            "--release",
                            "--quiet",
                            "--features",
                            "reasons",
                            "--example",
                            "check",
                            "--",
                        ])
                        .arg(&one)
                        .arg(&r.target)
                        .output(),
                ),
                _ => None,
            }
        } else {
            None
        };
        for (file, text) in &originals {
            std::fs::write(file, text)?;
        }
        if !placed {
            continue;
        }
        match run {
            None => broken.push(format!("{}: the change does not compile", r.at)),
            // Fired: the target stopped on a broken property.
            Some(Ok(out)) if !out.status.success() => {
                let err = String::from_utf8_lossy(&out.stderr);
                if err.contains(r.expect.as_str()) {
                    held += 1;
                } else {
                    // Say what it stopped on: the panic's message, the
                    // line after "panicked at".
                    let got = err
                        .lines()
                        .skip_while(|l| !l.contains("panicked"))
                        .nth(1)
                        .unwrap_or("no panic message");
                    missed.push(format!(
                        "{}: {} stopped, but not on its check (`{}`): {got}",
                        r.at, r.input, r.expect
                    ));
                }
            }
            Some(Ok(_)) => missed.push(format!("{}: {} did not fire", r.at, r.input)),
            Some(Err(e)) => return Err(e.into()),
        }
    }
    println!(
        "{} records: {held} fire, {} do not, {} do not compile, {} stale ({} found on another line)",
        records.len(),
        missed.len(),
        broken.len(),
        stale.len(),
        moved.len()
    );
    for m in missed.iter().chain(&broken).chain(&stale).chain(&moved) {
        println!("  {m}");
    }
    if missed.is_empty() && stale.is_empty() && broken.is_empty() {
        Ok(())
    } else {
        Err("some breakage records do not hold".into())
    }
}

/// Cargo in `fv/`, building the release profile for speed of build rather
/// than size: every record is a rebuild, and the shipped profile's fat LTO
/// over one codegen unit costs minutes a link. The checks and their
/// messages are the same; `panic = "abort"` stays. The runs here also take
/// the `reasons` feature, so a failed check prints its message with its
/// values filled in, as the text a record expects may come from them.
fn cargo(fv: &Path) -> Command {
    let mut c = Command::new("cargo");
    c.current_dir(fv)
        .env_remove("RUSTUP_TOOLCHAIN")
        .env_remove("CARGO")
        .env_remove("RUSTC")
        .env_remove("RUSTFLAGS")
        .env("CARGO_PROFILE_RELEASE_LTO", "false")
        .env("CARGO_PROFILE_RELEASE_CODEGEN_UNITS", "16")
        .env("CARGO_PROFILE_RELEASE_INCREMENTAL", "true")
        .env("CARGO_PROFILE_RELEASE_DEBUG", "0");
    c
}

/// The records in each `fv/src/<target>.rs`, in order.
fn records(src: &Path) -> Result<Vec<Record>> {
    let mut out = Vec::new();
    let mut errors = Vec::new();
    let mut files: Vec<PathBuf> = std::fs::read_dir(src)?
        .map(|e| Ok(e?.path()))
        .collect::<Result<_>>()?;
    files.sort();
    for file in files {
        let Some(target) = file.file_stem().and_then(|s| s.to_str()) else {
            continue;
        };
        let text = std::fs::read_to_string(&file)?;
        let lines: Vec<&str> = text.lines().collect();
        let mut waiting: Vec<Record> = Vec::new();
        for (n, line) in lines.iter().enumerate() {
            let at = format!("fv/src/{target}.rs:{}", n + 1);
            if let Some(rest) = line.split("mutant: ").nth(1) {
                match parse(target, &at, rest) {
                    Some(r) => waiting.push(r),
                    None => errors.push(format!("{at}: a mutant line that does not parse")),
                }
            } else if let Some(rest) = line.split("// and: ").nth(1) {
                match (parse(target, &at, rest), waiting.last_mut()) {
                    (Some(r), Some(last)) => last.edits.extend(r.edits),
                    (None, _) => errors.push(format!("{at}: an and line that does not parse")),
                    (_, None) => {
                        errors.push(format!("{at}: an and line with no mutant line before it"))
                    }
                }
            } else if let Some(input) = line.split("input: ").nth(1) {
                let input = input.trim().to_string();
                match message_below(&lines[n + 1..]) {
                    Ok(expect) => {
                        for mut r in waiting.drain(..) {
                            r.input.clone_from(&input);
                            r.expect.clone_from(&expect);
                            out.push(r);
                        }
                    }
                    Err(why) if !waiting.is_empty() => {
                        errors.push(format!("{at}: {why}"));
                        waiting.clear();
                    }
                    Err(_) => {}
                }
            }
        }
        for r in waiting {
            errors.push(format!(
                "{}: a mutant line with no input line after it",
                r.at
            ));
        }
    }
    if errors.is_empty() {
        Ok(out)
    } else {
        Err(errors.join("\n").into())
    }
}

/// The text the check below a record prints when it fails: the last
/// string literal in the check's call, from its first `(` to the `)` that
/// closes it, up to the literal's first `{`. The check is the first call
/// past the control flow that leads to it (`if`, `let ... else`, `match`
/// and its arm's pattern). An error, with why, when the
/// call does not close within 20 lines, has no literal, or its message is
/// too short to tell one check from another. There is no fallback.
fn message_below(lines: &[&str]) -> std::result::Result<String, String> {
    let mut last: Option<String> = None;
    let mut depth = 0usize;
    let mut opened = false;
    for line in lines.iter().take(20) {
        let mut code = line.trim_start();
        if code.starts_with("//") {
            continue;
        }
        if !opened {
            // The control flow around the check is not the check.
            if CONTROL.iter().any(|w| code.starts_with(w)) {
                continue;
            }
            if let Some((_, arm)) = code.split_once("=>") {
                code = arm;
            }
        }
        let mut chars = code.chars();
        while let Some(c) = chars.next() {
            match c {
                '"' => {
                    let mut literal = String::new();
                    while let Some(c) = chars.next() {
                        match c {
                            '\\' => literal.extend(chars.next()),
                            '"' => break,
                            c => literal.push(c),
                        }
                    }
                    let text = literal.split('{').next().unwrap_or("").trim_end();
                    if opened && !text.is_empty() {
                        last = Some(text.to_string());
                    }
                }
                '(' => {
                    depth += 1;
                    opened = true;
                }
                ')' if opened => {
                    depth -= 1;
                    if depth == 0 {
                        return match last {
                            Some(t) if t.len() >= MIN_MESSAGE => Ok(t),
                            Some(t) => Err(format!(
                                "the check's message `{t}` is shorter than {MIN_MESSAGE} characters"
                            )),
                            None => Err("the check below has no message".to_string()),
                        };
                    }
                }
                _ => {}
            }
        }
    }
    Err("no check call closing within 20 lines below".to_string())
}

/// Line starts that lead to a check rather than make it.
const CONTROL: [&str; 11] = [
    "if ", "let ", "match ", "while ", "for ", "else", "{", "}", ".", "&&", "||",
];

/// The shortest check message a record may be matched by.
const MIN_MESSAGE: usize = 12;

/// `<path>:<line> `<old>` -> `<new>``.
fn parse(target: &str, at: &str, rest: &str) -> Option<Record> {
    let (place, rest) = rest.split_once(' ')?;
    let (path, line) = place.split_once(':')?;
    let rest = rest.trim().strip_prefix('`')?;
    let (old, rest) = rest.split_once("` -> `")?;
    let new = rest.strip_suffix('`')?;
    Some(Record {
        target: target.to_string(),
        at: at.to_string(),
        edits: vec![Edit {
            path: path.to_string(),
            place: match line.parse() {
                Ok(n) => Place::Line(n),
                Err(_) if !line.is_empty() => Place::Function(line.to_string()),
                Err(_) => return None,
            },
            old: old.to_string(),
            new: new.to_string(),
        }],
        input: String::new(),
        expect: String::new(),
    })
}
