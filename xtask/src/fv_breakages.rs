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
//! For each record this replaces `<old>` with `<new>` on that line of the
//! file, builds the target for this machine, and runs it on the named
//! seed. The record holds when that run fails. The file is put back after
//! each record, whatever happens. A record whose `<old>` is not on its line
//! is reported as stale and not run. One `input:` line covers the
//! `mutant:` lines before it.
//!
//! Each record rebuilds the code it changes, so a full pass takes hours.
//! It edits the working tree while it runs: run it in a worktree no one
//! else is building in.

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
}

pub fn run(root: &Path, only: &[String]) -> Result {
    let fv = root.join("fv");
    let records = records(&fv.join("src"))?;
    let records: Vec<_> = records
        .into_iter()
        .filter(|r| only.is_empty() || only.contains(&r.target))
        .collect();
    let target_dir = std::env::var_os("CARGO_TARGET_DIR")
        .map(PathBuf::from)
        .unwrap_or_else(|| fv.join("target"));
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

    let (mut held, mut missed, mut stale) = (0, Vec::new(), Vec::new());
    for r in &records {
        let file = root.join(&r.path);
        let Ok(text) = std::fs::read_to_string(&file) else {
            stale.push(format!("{}: no file {}", r.at, r.path));
            continue;
        };
        let mut lines: Vec<&str> = text.split_inclusive('\n').collect();
        let Some(line) = lines.get(r.line.wrapping_sub(1)).copied() else {
            stale.push(format!("{}: {} has no line {}", r.at, r.path, r.line));
            continue;
        };
        if !line.contains(&r.old) {
            stale.push(format!(
                "{}: `{}` is not on {}:{}",
                r.at, r.old, r.path, r.line
            ));
            continue;
        }
        let changed = line.replacen(&r.old, &r.new, 1);
        lines[r.line - 1] = &changed;
        let one = target_dir.join("fv-breakage-one");
        if one.exists() {
            std::fs::remove_dir_all(&one)?;
        }
        std::fs::create_dir_all(one.join(&r.target))?;
        std::fs::copy(
            seeds.join(&r.target).join(&r.input),
            one.join(&r.target).join(&r.input),
        )?;
        std::fs::write(&file, lines.concat())?;
        let run = cargo(&fv)
            .args(["run", "--release", "--quiet", "--example", "check", "--"])
            .arg(&one)
            .arg(&r.target)
            .output();
        std::fs::write(&file, &text)?;
        match run {
            Ok(out) if !out.status.success() => held += 1,
            Ok(_) => missed.push(format!("{}: {} did not fire", r.at, r.input)),
            Err(e) => return Err(e.into()),
        }
    }
    println!(
        "{} records: {held} fire, {} do not, {} stale",
        records.len(),
        missed.len(),
        stale.len()
    );
    for m in missed.iter().chain(&stale) {
        println!("  {m}");
    }
    if missed.is_empty() && stale.is_empty() {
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
    let mut files: Vec<PathBuf> = std::fs::read_dir(src)?
        .map(|e| Ok(e?.path()))
        .collect::<Result<_>>()?;
    files.sort();
    for file in files {
        let Some(target) = file.file_stem().and_then(|s| s.to_str()) else {
            continue;
        };
        let text = std::fs::read_to_string(&file)?;
        let mut waiting: Vec<Record> = Vec::new();
        for (n, line) in text.lines().enumerate() {
            let at = format!("fv/src/{target}.rs:{}", n + 1);
            if let Some(rest) = line.split("mutant: ").nth(1) {
                if let Some(r) = parse(target, &at, rest) {
                    waiting.push(r);
                }
            } else if let Some(input) = line.split("input: ").nth(1) {
                let input = input.trim().to_string();
                for mut r in waiting.drain(..) {
                    r.input.clone_from(&input);
                    out.push(r);
                }
            }
        }
    }
    Ok(out)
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
    })
}
