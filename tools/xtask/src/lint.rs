//! `cargo xtask lint`: the fragile-proof lint of `tools/lean/lint`.
//!
//! `lint sites` lists every fragile site in the hand-written Lean of the tree
//! (the inventory the cleanup scripts work from), with counts per package
//! and rule, and, with `--against`, the sites that touch each translated
//! definition a native change alters. `lint test` builds the lint's test
//! files and checks that each fails exactly as it says.

use std::collections::{BTreeMap, BTreeSet};
use std::ffi::OsString;
use std::fmt::Write as _;
use std::fs;
use std::io::{self, BufRead, BufReader, Error, Read, Write};
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::sync::{Mutex, PoisonError};
use std::thread;

use serde::Deserialize;

/// The text `--help` prints.
pub const USAGE: &str = "cargo xtask lint sites [--jobs <n>] [--against <git ref>] <output folder>\n\
        Run the fragile-proof lint of tools/lean/lint over every built hand-written module of the\n\
        tree (lean with the lint as a plugin, <n> at a time, default half the processors) and\n\
        write, to <output folder>: sites.jsonl, every site (refused or not) with its package;\n\
        counts.tsv, per package and rule, the sites the lint refuses and all sites; failed.txt,\n\
        the modules that did not elaborate. With --against, the translated definitions the\n\
        generated Lean of <git ref> (a native change) changes from HEAD's (changed, removed: in\n\
        HEAD and not in <git ref>, added; by the text of each declaration) and, for each changed\n\
        or removed one, the sites that name it: surface.tsv (one line per definition) and surface-sites.tsv (one line per site).\n\
        The tree must be built (lake build).\n\
        \n\
        cargo xtask lint test\n\
        Build each file of tools/lean/lint/test (lake build +<module> there). A file with\n\
        `-- error: <message>` lines must fail with exactly those lint messages; a file with none\n\
        must build.\n";

/// The rules, in the order the counts list them.
const RULES: [&str; 9] = [
    "projection",
    "slots",
    "unfold",
    "loop",
    "literal",
    "conjunction",
    "limit",
    "step-import",
    "length",
];

/// The lint's package and its tests, from the root.
const LINT: &str = "tools/lean/lint";
const TESTS: &str = "tools/lean/lint/test";

/// `cargo xtask lint`, with the arguments after the subcommand.
pub fn command(root: &Path, arguments: impl Iterator<Item = OsString>) -> io::Result<()> {
    let mut arguments = arguments.map(|a| {
        a.into_string()
            .map_err(|_| Error::other("arguments must be UTF-8"))
    });
    match arguments.next().transpose()?.as_deref() {
        Some("test") => test(root),
        Some("sites") => {
            let mut out = None;
            let mut against = None;
            let mut jobs =
                thread::available_parallelism().map_or(4, |n| (usize::from(n) / 2).max(1));
            while let Some(argument) = arguments.next().transpose()? {
                let mut value = |flag: &str| {
                    arguments
                        .next()
                        .transpose()?
                        .ok_or_else(|| Error::other(format!("{flag} needs a value")))
                };
                match argument.as_str() {
                    "--against" => against = Some(value("--against")?),
                    "--jobs" => {
                        jobs = value("--jobs")?
                            .parse()
                            .map_err(|_| Error::other("--jobs needs a number"))?;
                    }
                    "--help" | "-h" => return writeln!(io::stdout().lock(), "{USAGE}"),
                    _ if out.is_none() && !argument.starts_with('-') => {
                        out = Some(PathBuf::from(argument));
                    }
                    _ => return Err(Error::other(format!("unexpected argument {argument}"))),
                }
            }
            let out = out.ok_or_else(|| Error::other("lint sites needs an output folder"))?;
            sites(root, &out, against.as_deref(), jobs.max(1))
        }
        Some("--help" | "-h") | None => writeln!(io::stdout().lock(), "{USAGE}"),
        Some(other) => Err(Error::other(format!(
            "expected lint sites or lint test, not lint {other}"
        ))),
    }
}

/// One site, as the lint writes it (`tools/lean/lint/FragileLint.lean`).
#[derive(Debug, Deserialize)]
struct Site {
    file: String,
    line: u64,
    col: u64,
    rule: String,
    shape: String,
    name: String,
    decl: String,
    refused: bool,
}

/// One module to run the lint on.
struct Job {
    package: String,
    dir: PathBuf,
    file: PathBuf,
}

/// Runs `lake` with `arguments` in `dir`, failing with its output if it fails.
fn lake(dir: &Path, arguments: &[&str]) -> io::Result<String> {
    let output = Command::new(crate::lake())
        .current_dir(dir)
        .args(arguments)
        .output()?;
    let text = String::from_utf8_lossy(&output.stdout).into_owned()
        + &String::from_utf8_lossy(&output.stderr);
    if output.status.success() {
        Ok(text)
    } else {
        Err(Error::other(format!(
            "lake {} in {} failed:\n{text}",
            arguments.join(" "),
            dir.display()
        )))
    }
}

/// The lint's plugin, built in the root workspace.
fn plugin(root: &Path) -> io::Result<PathBuf> {
    lake(root, &["build", "toolsLint/FragileLint:shared"])?;
    let lib = root.join(LINT).join(".lake/build/lib");
    fs::read_dir(&lib)?
        .filter_map(Result::ok)
        .map(|e| e.path())
        .find(|p| {
            p.extension().is_some_and(|e| e == "so" || e == "dylib")
                && p.to_string_lossy().contains("FragileLint")
        })
        .ok_or_else(|| Error::other(format!("no FragileLint plugin in {}", lib.display())))
}

/// The package folders of the tree: every folder with a `lakefile.lean`
/// but the root, hidden folders, `target`, and the lint's own tests.
fn package_dirs(root: &Path) -> io::Result<Vec<PathBuf>> {
    let mut found = Vec::new();
    let mut pending = vec![root.to_path_buf()];
    while let Some(dir) = pending.pop() {
        for entry in fs::read_dir(&dir)? {
            let entry = entry?;
            let name = entry.file_name();
            let name = name.to_string_lossy();
            if entry.file_type()?.is_dir() && !name.starts_with('.') && name != "target" {
                pending.push(entry.path());
            }
        }
        if dir != root && dir.join("lakefile.lean").exists() && !dir.starts_with(root.join(TESTS)) {
            found.push(dir);
        }
    }
    found.sort();
    Ok(found)
}

/// The lines of `text` that are a lint message (`fragile proof (...)`) at
/// `file`: the message after the position.
fn messages(text: &str, file: &str) -> Vec<String> {
    let prefix = format!("error: {file}:");
    text.lines()
        .filter_map(|line| line.strip_prefix(&prefix))
        .filter_map(|rest| {
            rest.find("fragile proof (")
                .map(|i| rest[i..].trim_end().to_owned())
        })
        .collect()
}

/// The test files: every `.lean` file under `dir` but the lakefile and the
/// generated stand-in.
fn test_files(dir: &Path) -> io::Result<Vec<PathBuf>> {
    let mut files = Vec::new();
    let mut pending = vec![dir.to_path_buf()];
    while let Some(folder) = pending.pop() {
        for entry in fs::read_dir(&folder)? {
            let path = entry?.path();
            let name = path
                .file_name()
                .map(|n| n.to_string_lossy().into_owned())
                .unwrap_or_default();
            if path.is_dir() {
                if !name.starts_with('.') && name != "generated" {
                    pending.push(path);
                }
            } else if path.extension().is_some_and(|e| e == "lean") && name != "lakefile.lean" {
                files.push(path);
            }
        }
    }
    files.sort();
    Ok(files)
}

/// Builds one test file; its verdict line, and whether it passed.
fn test_one(dir: &Path, path: &Path) -> io::Result<(bool, String)> {
    let relative = path.strip_prefix(dir).map_err(Error::other)?;
    let file = relative.display().to_string();
    let module = relative
        .with_extension("")
        .display()
        .to_string()
        .replace('/', ".");
    let mut expected: Vec<String> = fs::read_to_string(path)?
        .lines()
        .filter_map(|l| l.strip_prefix("-- error: ").map(str::to_owned))
        .collect();
    let output = Command::new(crate::lake())
        .current_dir(dir)
        .args(["build", &format!("+{module}")])
        .output()?;
    let text = String::from_utf8_lossy(&output.stdout).into_owned()
        + &String::from_utf8_lossy(&output.stderr);
    let mut got = messages(&text, &file);
    expected.sort();
    got.sort();
    Ok(if expected.is_empty() {
        let ok = output.status.success() && got.is_empty();
        (
            ok,
            if ok {
                format!("ok {file}: builds")
            } else {
                format!("FAILED {file}: does not build\n{text}")
            },
        )
    } else if !output.status.success() && got == expected {
        (
            true,
            format!(
                "ok {file}: fails with the {} lint {} it lists",
                expected.len(),
                if expected.len() == 1 {
                    "message"
                } else {
                    "messages"
                }
            ),
        )
    } else {
        (
            false,
            format!("FAILED {file}: expected {expected:#?}\ngot {got:#?}\n{text}"),
        )
    })
}

/// `cargo xtask lint test`.
fn test(root: &Path) -> io::Result<()> {
    let dir = root.join(TESTS);
    let files = test_files(&dir)?;
    let mut failed = 0;
    let mut stdout = io::stdout().lock();
    for path in &files {
        let (ok, line) = test_one(&dir, path)?;
        if !ok {
            failed += 1;
        }
        writeln!(stdout, "{line}")?;
    }
    if failed > 0 {
        return Err(Error::other(format!(
            "{failed} of {} lint tests failed",
            files.len()
        )));
    }
    writeln!(stdout, "{} lint tests passed", files.len())
}

/// Where `lean` and the tree's modules are, from the root workspace.
struct Runner {
    lean: PathBuf,
    lean_path: String,
    plugin: PathBuf,
}

/// The modules to run the lint on: every built hand-written module of every
/// package.
fn work(root: &Path) -> io::Result<Vec<Job>> {
    let mut work = Vec::new();
    for dir in package_dirs(root)? {
        let lakefile = fs::read_to_string(dir.join("lakefile.lean"))?;
        let Some(package) = package_name(&lakefile) else {
            continue;
        };
        for module in modules(&dir)? {
            let file = dir.join(module.replace('.', "/")).with_extension("lean");
            work.push(Job {
                package: package.clone(),
                dir: dir.clone(),
                file,
            });
        }
    }
    Ok(work)
}

/// Runs the lint on one module, writing its sites to `folder`; the first
/// errors when the module did not elaborate.
fn run_one(lean: &Runner, job: &Job, folder: &Path) -> Option<String> {
    let result = fs::create_dir_all(folder).and_then(|()| {
        Command::new(&lean.lean)
            .current_dir(&job.dir)
            .env("LEAN_PATH", &lean.lean_path)
            .arg(format!("--plugin={}", lean.plugin.display()))
            .arg(format!("-Dweak.fragile.sites={}", folder.display()))
            .arg(format!("--root={}", job.dir.display()))
            .arg(&job.file)
            .stdin(Stdio::null())
            .output()
    });
    match result {
        Ok(output) if output.status.success() => None,
        Ok(output) => Some(
            String::from_utf8_lossy(&output.stdout)
                .lines()
                .filter(|l| l.contains("error"))
                .take(3)
                .collect::<Vec<_>>()
                .join("\n"),
        ),
        Err(error) => Some(error.to_string()),
    }
}

/// Runs the lint on every module, `jobs` at a time, module `i` writing to
/// `raw/<i>`; the modules that did not elaborate.
fn run_all(lean: &Runner, work: &[Job], raw: &Path, jobs: usize) -> Vec<String> {
    let next = Mutex::new(work.iter().enumerate());
    let failed = Mutex::new(Vec::new());
    let done = Mutex::new(0usize);
    thread::scope(|scope| {
        for _ in 0..jobs {
            scope.spawn(|| {
                loop {
                    let item = next.lock().unwrap_or_else(PoisonError::into_inner).next();
                    let Some((i, job)) = item else {
                        break;
                    };
                    if let Some(report) = run_one(lean, job, &raw.join(i.to_string())) {
                        failed
                            .lock()
                            .unwrap_or_else(PoisonError::into_inner)
                            .push(format!("{}\n{report}\n", job.file.display()));
                    }
                    let count = {
                        let mut done = done.lock().unwrap_or_else(PoisonError::into_inner);
                        *done += 1;
                        *done
                    };
                    if count.is_multiple_of(200) {
                        let _ = writeln!(
                            io::stderr().lock(),
                            "lint sites: {count} of {} modules",
                            work.len()
                        );
                    }
                }
            });
        }
    });
    let mut failed = failed.into_inner().unwrap_or_else(PoisonError::into_inner);
    failed.sort();
    failed
}

/// The sites the runs wrote, with their packages and files relative to
/// `root`; and the same as JSON lines.
fn gather(root: &Path, work: &[Job], raw: &Path) -> io::Result<(Vec<(String, Site)>, String)> {
    let mut all: Vec<(String, Site)> = Vec::new();
    let mut lines = String::new();
    let mut seen: BTreeSet<String> = BTreeSet::new();
    for (i, job) in work.iter().enumerate() {
        let mut parts: Vec<PathBuf> = fs::read_dir(raw.join(i.to_string()))?
            .filter_map(Result::ok)
            .map(|e| e.path())
            .collect();
        parts.sort();
        for part in parts {
            for line in fs::read_to_string(&part)?.lines() {
                let mut value: serde_json::Value =
                    serde_json::from_str(line).map_err(Error::other)?;
                let relative = Path::new(value["file"].as_str().unwrap_or_default())
                    .strip_prefix(root)
                    .map(|p| p.display().to_string())
                    .unwrap_or_default();
                value["file"] = relative.into();
                value["package"] = job.package.clone().into();
                // A command linted twice, or a `variable` elaborated for each
                // declaration, gives the same site again: keep one.
                let key = [
                    "file", "line", "col", "end_line", "end_col", "rule", "shape", "name",
                ]
                .map(|k| value[k].to_string())
                .join("\t");
                if !seen.insert(key) {
                    continue;
                }
                lines.push_str(&value.to_string());
                lines.push('\n');
                all.push((
                    job.package.clone(),
                    serde_json::from_value(value).map_err(Error::other)?,
                ));
            }
        }
    }
    Ok((all, lines))
}

/// `cargo xtask lint sites`.
fn sites(root: &Path, out: &Path, against: Option<&str>, jobs: usize) -> io::Result<()> {
    let plugin = plugin(root)?;
    let env_text = lake(root, &["env", "printenv", "LEAN_PATH", "LEAN_SYSROOT"])?;
    let mut env_lines = env_text.lines();
    let lean_path = env_lines.next().unwrap_or_default().to_owned();
    let sysroot = env_lines.next().unwrap_or_default().to_owned();
    let lean = Runner {
        lean: Path::new(&sysroot).join("bin/lean"),
        lean_path,
        plugin,
    };
    let work = work(root)?;
    let raw = out.join("raw");
    if raw.exists() {
        fs::remove_dir_all(&raw)?;
    }
    fs::create_dir_all(&raw)?;
    let failed = run_all(&lean, &work, &raw, jobs);
    let (all, lines) = gather(root, &work, &raw)?;
    fs::remove_dir_all(&raw)?;
    fs::write(out.join("sites.jsonl"), lines)?;
    fs::write(out.join("failed.txt"), failed.concat())?;
    let counts = counts(&all);
    fs::write(out.join("counts.tsv"), &counts)?;
    let mut stdout = io::stdout().lock();
    writeln!(
        stdout,
        "{} modules, {} sites, {} refused, {} modules did not elaborate (failed.txt)\n{counts}",
        work.len(),
        all.len(),
        all.iter().filter(|(_, s)| s.refused).count(),
        failed.len()
    )?;
    if let Some(reference) = against {
        let report = surface(root, reference, &all, out)?;
        writeln!(stdout, "{report}")?;
    }
    Ok(())
}

/// The counts table: per package, the refused sites of each rule, then the
/// totals, then all sites (refused or not) per rule.
fn counts(all: &[(String, Site)]) -> String {
    let mut refused: BTreeMap<&str, BTreeMap<&str, usize>> = BTreeMap::new();
    let mut every: BTreeMap<&str, usize> = BTreeMap::new();
    for (package, site) in all {
        *every.entry(site.rule.as_str()).or_default() += 1;
        if site.refused {
            *refused
                .entry(package.as_str())
                .or_default()
                .entry(site.rule.as_str())
                .or_default() += 1;
        }
    }
    let mut out = format!("refused\tpackage\t{}\ttotal\n", RULES.join("\t"));
    let mut totals = [0usize; RULES.len()];
    for (package, rules) in &refused {
        let _ = write!(out, "refused\t{package}");
        let mut sum = 0;
        for (i, rule) in RULES.iter().enumerate() {
            let n = rules.get(rule).copied().unwrap_or(0);
            totals[i] += n;
            sum += n;
            let _ = write!(out, "\t{n}");
        }
        let _ = writeln!(out, "\t{sum}");
    }
    let _ = write!(out, "refused\tall packages");
    for n in totals {
        let _ = write!(out, "\t{n}");
    }
    let _ = writeln!(out, "\t{}", totals.iter().sum::<usize>());
    let _ = write!(out, "sites\tall packages");
    for rule in RULES {
        let _ = write!(out, "\t{}", every.get(rule).copied().unwrap_or(0));
    }
    let _ = writeln!(out, "\t(uses: {})", every.get("uses").copied().unwrap_or(0));
    out
}

/// The generated Lean files of `reference` (by their Aeneas header), read
/// with one `git cat-file --batch`.
fn generated_files(root: &Path, reference: &str) -> io::Result<Vec<String>> {
    let list = Command::new("git")
        .current_dir(root)
        .args(["ls-tree", "-r", "--name-only", reference])
        .output()?;
    if !list.status.success() {
        return Err(Error::other(format!("git ls-tree {reference} failed")));
    }
    let paths: Vec<String> = String::from_utf8_lossy(&list.stdout)
        .lines()
        .filter(|p| {
            Path::new(p).extension().is_some_and(|e| e == "lean")
                && p.split('/').any(|c| c.starts_with("Fictionet"))
        })
        .map(str::to_owned)
        .collect();
    let mut child = Command::new("git")
        .current_dir(root)
        .args(["cat-file", "--batch"])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .spawn()?;
    let mut stdin = child.stdin.take().ok_or_else(|| Error::other("no stdin"))?;
    let requests = paths.iter().fold(String::new(), |mut acc, p| {
        let _ = writeln!(acc, "{reference}:{p}");
        acc
    });
    let writer = thread::spawn(move || stdin.write_all(requests.as_bytes()));
    let mut reader = BufReader::new(
        child
            .stdout
            .take()
            .ok_or_else(|| Error::other("no stdout"))?,
    );
    let mut texts = Vec::new();
    for _ in &paths {
        let mut header = String::new();
        reader.read_line(&mut header)?;
        let size: usize = header
            .split_whitespace()
            .nth(2)
            .and_then(|s| s.parse().ok())
            .ok_or_else(|| Error::other(format!("git cat-file: {header}")))?;
        let mut body = vec![0; size + 1];
        reader.read_exact(&mut body)?;
        body.pop();
        let text = String::from_utf8_lossy(&body).into_owned();
        if text.starts_with("-- THIS FILE WAS AUTOMATICALLY GENERATED BY AENEAS") {
            texts.push(text);
        }
    }
    writer
        .join()
        .map_err(|_| Error::other("git cat-file writer panicked"))??;
    child.wait()?;
    Ok(texts)
}

/// The name a line of generated Lean declares, if it starts a declaration.
fn declared(line: &str) -> Option<&str> {
    let mut words = line.split_whitespace();
    let mut word = words.next()?;
    while matches!(
        word,
        "private" | "protected" | "noncomputable" | "partial" | "unsafe"
    ) {
        word = words.next()?;
    }
    matches!(
        word,
        "def"
            | "structure"
            | "inductive"
            | "impl_def"
            | "abbrev"
            | "opaque"
            | "theorem"
            | "axiom"
            | "class"
    )
    .then(|| words.next())
    .flatten()
    .map(|name| name.trim_end_matches(':'))
}

/// The declarations of generated Lean files, by full name, each with its
/// text (from its first line to the next declaration, doc comment,
/// attribute or `end`; doc comments, which carry the source path, are left
/// out).
fn declarations(texts: &[String]) -> BTreeMap<String, String> {
    let mut out = BTreeMap::new();
    for text in texts {
        let mut namespace: Vec<&str> = Vec::new();
        let mut current: Option<(String, String)> = None;
        for line in text.lines() {
            let boundary = line.starts_with("/-")
                || line.starts_with("@[")
                || line.starts_with("end ")
                || line.starts_with("namespace ")
                || line.starts_with("set_option ")
                || line.starts_with("open ");
            if let Some(name) = declared(line) {
                if let Some((n, body)) = current.take() {
                    out.insert(n, body);
                }
                let name = name.strip_prefix("_root_.").unwrap_or(name);
                let full = if namespace.is_empty() || line.contains("_root_.") {
                    name.to_owned()
                } else {
                    format!("{}.{name}", namespace.join("."))
                };
                current = Some((full, format!("{}\n", line.trim_end())));
                continue;
            }
            if boundary {
                if let Some((n, body)) = current.take() {
                    out.insert(n, body);
                }
                if let Some(ns) = line.strip_prefix("namespace ") {
                    namespace.push(ns.trim());
                } else if line.starts_with("end ") {
                    namespace.pop();
                }
                continue;
            }
            if let Some((_, body)) = &mut current {
                body.push_str(line.trim_end());
                body.push('\n');
            }
        }
        if let Some((n, body)) = current.take() {
            out.insert(n, body);
        }
    }
    out
}

/// The native surface: the translated definitions that differ between
/// `reference` and HEAD, and the sites that name each changed or removed
/// one. Writes surface.tsv and surface-sites.tsv; returns the summary.
fn surface(root: &Path, reference: &str, all: &[(String, Site)], out: &Path) -> io::Result<String> {
    // HEAD's definitions, which the proofs name, against those of the change.
    let before = declarations(&generated_files(root, "HEAD")?);
    let after = declarations(&generated_files(root, reference)?);
    let mut status: BTreeMap<&str, &str> = BTreeMap::new();
    for (name, text) in &before {
        match after.get(name) {
            None => {
                status.insert(name, "removed");
            }
            Some(now) if now != text => {
                status.insert(name, "changed");
            }
            Some(_) => {}
        }
    }
    let added = after.keys().filter(|n| !before.contains_key(*n)).count();
    let mut by_name: BTreeMap<&str, Vec<&Site>> = BTreeMap::new();
    for (_, site) in all {
        if status.contains_key(site.name.as_str()) {
            by_name.entry(site.name.as_str()).or_default().push(site);
        }
    }
    let mut rows: Vec<(&str, &str, usize, usize)> = status
        .iter()
        .map(|(name, st)| {
            let sites = by_name.get(name).map_or(&[][..], Vec::as_slice);
            let files: BTreeSet<&str> = sites.iter().map(|s| s.file.as_str()).collect();
            (*st, *name, files.len(), sites.len())
        })
        .collect();
    rows.sort_by(|a, b| a.0.cmp(b.0).then(b.3.cmp(&a.3)).then(a.1.cmp(b.1)));
    let mut table = String::from("status\tdefinition\tfiles\tsites\n");
    for (st, name, files, sites) in &rows {
        let _ = writeln!(table, "{st}\t{name}\t{files}\t{sites}");
    }
    fs::write(out.join("surface.tsv"), table)?;
    let mut detail = String::from("definition\tfile\tline\tcol\trule\tshape\tdecl\n");
    for (name, sites) in &by_name {
        for s in sites {
            let _ = writeln!(
                detail,
                "{name}\t{}\t{}\t{}\t{}\t{}\t{}",
                s.file, s.line, s.col, s.rule, s.shape, s.decl
            );
        }
    }
    fs::write(out.join("surface-sites.tsv"), detail)?;
    let touched: BTreeSet<&str> = by_name
        .values()
        .flatten()
        .map(|s| s.file.as_str())
        .collect();
    let changed = status.values().filter(|s| **s == "changed").count();
    let removed = status.len() - changed;
    let named = rows.iter().filter(|r| r.3 > 0).count();
    Ok(format!(
        "against {reference}: {changed} translated definitions changed, {removed} removed, {added} added; \
         {named} of the changed and removed are named by {} sites in {} files (surface.tsv, surface-sites.tsv)",
        by_name.values().map(Vec::len).sum::<usize>(),
        touched.len()
    ))
}

/// The name a lakefile declares: `package <name>`.
fn package_name(lakefile: &str) -> Option<String> {
    lakefile.lines().find_map(|line| {
        let mut words = line.split_whitespace();
        (words.next() == Some("package"))
            .then(|| words.next().map(str::to_owned))
            .flatten()
    })
}

/// The built hand-written modules of the package in `dir`: each `.lean`
/// file under it (not in `.lake`, not the lakefile, not in a folder that is
/// a package of its own) whose `.olean` its build wrote, without the
/// generated translation (modules whose name starts with `Fictionet`).
fn modules(dir: &Path) -> io::Result<Vec<String>> {
    let mut out = Vec::new();
    collect(dir, dir, &mut out)?;
    out.sort();
    Ok(out)
}

/// The modules under `folder` of the package in `dir`.
fn collect(dir: &Path, folder: &Path, out: &mut Vec<String>) -> io::Result<()> {
    for entry in fs::read_dir(folder)? {
        let path = entry?.path();
        let name = path
            .file_name()
            .map(|n| n.to_string_lossy().into_owned())
            .unwrap_or_default();
        if path.is_dir() {
            if name.starts_with('.') || path.join("lakefile.lean").exists() {
                continue;
            }
            collect(dir, &path, out)?;
            continue;
        }
        if path.extension().is_none_or(|e| e != "lean") || name == "lakefile.lean" {
            continue;
        }
        let Ok(relative) = path.strip_prefix(dir) else {
            continue;
        };
        let module = relative
            .with_extension("")
            .components()
            .map(|c| c.as_os_str().to_string_lossy().into_owned())
            .collect::<Vec<_>>()
            .join(".");
        if module.starts_with("Fictionet") {
            continue;
        }
        let olean = dir
            .join(".lake/build/lib/lean")
            .join(relative.with_extension("olean"));
        if olean.exists() {
            out.push(module);
        }
    }
    Ok(())
}
