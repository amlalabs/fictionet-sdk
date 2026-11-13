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
    path: String,
    line: usize,
    old: String,
    new: String,
    input: String,
    /// The message of the check below the record, which its run must
    /// print: a panic of another check does not count.
    expect: Option<String>,
}

/// How far from its recorded line a record's text may be found when the
/// text is on several lines of the file.
const NEAR: usize = 40;

pub fn run(live: &Path, only: &[String]) -> Result {
    let target_dir = std::env::var_os("CARGO_TARGET_DIR")
        .map(PathBuf::from)
        .unwrap_or_else(|| live.join("fv").join("target"));
    // A copy of the tree, so that the live one is never changed, whatever
    // stops this run.
    let root = target_dir.join("fv-breakage-tree");
    std::fs::create_dir_all(&root)?;
    let status = Command::new("rsync")
        .args([
            "-a",
            "--delete",
            "--exclude",
            "/target",
            "--exclude",
            "/fv/target",
        ])
        .args(["--exclude", ".git"])
        .arg(format!("{}/", live.display()))
        .arg(&root)
        .status()?;
    if !status.success() {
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
        .args(["run", "--release", "--quiet", "--example", "inputs", "--"])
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
        let file = root.join(&r.path);
        let Ok(text) = std::fs::read_to_string(&file) else {
            stale.push(format!("{}: no file {}", r.at, r.path));
            continue;
        };
        let mut lines: Vec<&str> = text.split_inclusive('\n').collect();
        // The record's text decides where it applies: its own line if the
        // text is there, else the one line of the file that has it.
        let at = if lines
            .get(r.line.wrapping_sub(1))
            .is_some_and(|l| l.contains(&r.old))
        {
            r.line
        } else {
            let found: Vec<usize> = (0..lines.len())
                .filter(|&i| lines[i].contains(&r.old))
                .map(|i| i + 1)
                .collect();
            let near: Vec<usize> = found
                .iter()
                .copied()
                .filter(|&l| l.abs_diff(r.line) <= NEAR)
                .collect();
            let found = if found.len() > 1 && near.len() == 1 {
                near
            } else {
                found
            };
            match found[..] {
                [one] => {
                    moved.push(format!("{}: {}:{} is now line {one}", r.at, r.path, r.line));
                    one
                }
                [] => {
                    stale.push(format!("{}: `{}` is not in {}", r.at, r.old, r.path));
                    continue;
                }
                _ => {
                    stale.push(format!(
                        "{}: `{}` is on several lines of {}: {found:?}",
                        r.at, r.old, r.path
                    ));
                    continue;
                }
            }
        };
        let changed = lines[at - 1].replacen(&r.old, &r.new, 1);
        lines[at - 1] = &changed;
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
        if std::fs::copy(&input, one.join(&r.target).join(name)).is_err() {
            stale.push(format!("{}: no input {}", r.at, r.input));
            continue;
        }
        std::fs::write(&file, lines.concat())?;
        // A change that does not compile breaks nothing: it is reported,
        // not counted as firing.
        let built = cargo(&fv)
            .args(["build", "--release", "--quiet", "--example", "check"])
            .status();
        let run = match built {
            Ok(b) if b.success() => Some(
                cargo(&fv)
                    .args(["run", "--release", "--quiet", "--example", "check", "--"])
                    .arg(&one)
                    .arg(&r.target)
                    .output(),
            ),
            _ => None,
        };
        std::fs::write(&file, &text)?;
        match run {
            None => broken.push(format!("{}: the change does not compile", r.at)),
            // Fired: the target stopped on a broken property.
            Some(Ok(out)) if !out.status.success() => {
                let err = String::from_utf8_lossy(&out.stderr);
                match &r.expect {
                    Some(text) if err.contains(text.as_str()) => held += 1,
                    Some(text) => missed.push(format!(
                        "{}: {} stopped, but not on its check (`{text}`)",
                        r.at, r.input
                    )),
                    None => missed.push(format!(
                        "{}: no check message below the record to match",
                        r.at
                    )),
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

fn cargo(fv: &Path) -> Command {
    let mut c = Command::new("cargo");
    c.current_dir(fv)
        .env_remove("RUSTUP_TOOLCHAIN")
        .env_remove("CARGO")
        .env_remove("RUSTC")
        .env_remove("RUSTFLAGS");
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
            } else if let Some(input) = line.split("input: ").nth(1) {
                let input = input.trim().to_string();
                let expect = message_below(&lines[n + 1..]);
                for mut r in waiting.drain(..) {
                    r.input.clone_from(&input);
                    r.expect.clone_from(&expect);
                    out.push(r);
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

/// The first string literal in the lines below a record, up to its first
/// `{`: the text the check prints when it fails. `None` when there is none
/// within a few lines.
fn message_below(lines: &[&str]) -> Option<String> {
    for line in lines.iter().take(12) {
        let line = line.trim_start();
        if line.starts_with("//") {
            continue;
        }
        if let Some((_, rest)) = line.split_once('"') {
            let text = rest.split(['"', '{']).next().unwrap_or("").trim_end();
            if !text.is_empty() {
                return Some(text.to_string());
            }
        }
    }
    None
}

/// `<path>:<line> `<old>` -> `<new>``.
fn parse(target: &str, at: &str, rest: &str) -> Option<Record> {
    let (place, rest) = rest.split_once(' ')?;
    let (path, line) = place.rsplit_once(':')?;
    let rest = rest.trim().strip_prefix('`')?;
    let (old, rest) = rest.split_once("` -> `")?;
    let new = rest.strip_suffix('`')?;
    Some(Record {
        target: target.to_string(),
        at: at.to_string(),
        path: path.to_string(),
        line: line.parse().ok()?,
        old: old.to_string(),
        new: new.to_string(),
        input: String::new(),
        expect: None,
    })
}
