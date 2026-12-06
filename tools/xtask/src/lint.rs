//! `cargo xtask lint`: the fragile-proof lint of `tools/lean/lint`.
//!
//! `lint sites` lists every fragile site in the hand-written Lean of the tree
//! (the inventory the cleanup scripts work from), with counts per library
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
        write, to <output folder>: sites.jsonl, every site (refused or not) with its library;\n\
        counts.tsv, per library and rule, the sites the lint refuses and all sites; failed.txt,\n\
        the modules that did not elaborate. With --against, the translated definitions the\n\
        generated Lean of <git ref> (a native change) changes from HEAD's (changed, removed: in\n\
        HEAD and not in <git ref>, added; by the text of each declaration) and, for each changed\n\
        or removed one, the sites that name it: surface.tsv (one line per definition) and surface-sites.tsv (one line per site).\n\
        The tree must be built (lake build).\n\
        \n\
        cargo xtask lint test\n\
        Build each file of tools/lean/lint/test (lake build +<module>). A file with\n\
        `-- error: <message>` lines must fail with exactly those lint messages; a file with none\n\
        must build.\n";

/// The rules, in the order the counts list them.
const RULES: [&str; 10] = [
    "projection",
    "slots",
    "unfold",
    "loop",
    "literal",
    "conjunction",
    "restated",
    "limit",
    "step-import",
    "length",
];

/// The lint's tests, from the root: the source folder of their library.
pub const TESTS: &str = "tools/lean/lint/test";

/// `cargo xtask lint`, with the arguments after the subcommand.
pub fn command(root: &Path, arguments: impl Iterator<Item = OsString>) -> io::Result<()> {
    let mut arguments = arguments.map(|a| {
        a.into_string()
            .map_err(|_| Error::other("arguments must be UTF-8"))
    });
    match arguments.next().transpose()?.as_deref() {
        Some("test") => test(root, &mut io::stdout().lock()),
        Some("sites") => {
            let mut out = None;
            let mut against = None;
            let mut jobs = default_jobs();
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
    /// A site of a rule added after packages switched the lint on: an
    /// error only where `weak.fragile.strict` is on too.
    #[serde(default)]
    strict: bool,
}

/// One module to run the lint on.
struct Job {
    library: String,
    dir: PathBuf,
    file: PathBuf,
    /// The library's Lean options (`-Dname=value`), so each module
    /// elaborates as `lake build` elaborates it.
    options: Vec<String>,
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

/// The `lake` arguments that build the lint's plugin alone. Every library
/// that loads the plugin makes Lake (4.36) fetch it again: on a fresh
/// `.lake/build` those jobs restore the same files at once and one fails
/// (or leaves a trace Lake reads as empty, a warning `--wfail` fails). Built
/// first, alone, the plugin is up to date for every build after it.
pub const PLUGIN_BUILD: [&str; 2] = ["build", "FragileLint:shared"];

/// The lint's plugin, the shared library of the `FragileLint` library.
fn plugin(root: &Path) -> io::Result<PathBuf> {
    lake(root, &PLUGIN_BUILD)?;
    let lib = root.join(".lake/build/lib");
    fs::read_dir(&lib)?
        .filter_map(Result::ok)
        .map(|e| e.path())
        .find(|p| {
            p.extension().is_some_and(|e| e == "so" || e == "dylib")
                && p.to_string_lossy().contains("FragileLint")
        })
        .ok_or_else(|| Error::other(format!("no FragileLint plugin in {}", lib.display())))
}

/// The lines of `text` that are a lint message (`fragile proof (...)` or
/// `raised limit: ...`) at `file`: the message after the position.
fn messages(text: &str, file: &str) -> Vec<String> {
    let prefix = format!("error: {file}:");
    text.lines()
        .filter_map(|line| line.strip_prefix(&prefix))
        .filter_map(|rest| {
            ["fragile proof (", "raised limit: "]
                .iter()
                .find_map(|start| rest.find(start))
                .map(|i| rest[i..].trim_end().to_owned())
        })
        .collect()
}

/// The test files: every `.lean` file under `dir` but the generated
/// stand-in.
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
            } else if path.extension().is_some_and(|e| e == "lean") {
                files.push(path);
            }
        }
    }
    files.sort();
    Ok(files)
}

/// Builds one test file of the tests in `dir` below `root`; its verdict
/// line, and whether it passed.
fn test_one(root: &Path, dir: &Path, path: &Path) -> io::Result<(bool, String)> {
    let relative = path.strip_prefix(dir).map_err(Error::other)?;
    let file = relative.display().to_string();
    // Lake names the file from the root in its messages.
    let shown = path
        .strip_prefix(root)
        .map_err(Error::other)?
        .display()
        .to_string();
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
        .current_dir(root)
        .args(["build", &format!("+{module}")])
        .output()?;
    let text = String::from_utf8_lossy(&output.stdout).into_owned()
        + &String::from_utf8_lossy(&output.stderr);
    let mut got = messages(&text, &shown);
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

/// `cargo xtask lint test`: builds each test file and checks it, a line each to `out`;
/// fails if any test fails.
pub fn test(root: &Path, out: &mut impl Write) -> io::Result<()> {
    // Both test libraries load the plugin (see `PLUGIN_BUILD`).
    plugin(root)?;
    let dir = root.join(TESTS);
    let files = test_files(&dir)?;
    let mut failed = 0;
    for path in &files {
        let (ok, line) = test_one(root, &dir, path)?;
        if !ok {
            failed += 1;
        }
        writeln!(out, "{line}")?;
    }
    if failed > 0 {
        return Err(Error::other(format!(
            "{failed} of {} lint tests failed",
            files.len()
        )));
    }
    writeln!(out, "{} lint tests passed", files.len())
}

/// Where `lean` and the tree's modules are, from the root workspace.
struct Runner {
    lean: PathBuf,
    lean_path: String,
    plugin: PathBuf,
}

/// The modules to run the lint on: every built hand-written module of every
/// library `lake build` builds (each module with an `.olean`, without the
/// generated translations: modules whose name starts with `Fictionet`).
fn work(root: &Path) -> io::Result<Vec<Job>> {
    let libraries = crate::libraries::read(root)?;
    let outputs = root.join(".lake/build/lib/lean");
    let mut work = Vec::new();
    for library in libraries.iter().filter(|library| library.default) {
        let dir = root.join(&library.src_dir);
        for (module, path) in crate::libraries::modules(root, &libraries, library)? {
            if module.starts_with("Fictionet")
                || !outputs.join(&path).with_extension("olean").exists()
            {
                continue;
            }
            work.push(Job {
                library: library.name.clone(),
                dir: dir.clone(),
                file: dir.join(path),
                options: library.options.clone(),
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
            .args(&job.options)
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

/// The sites the runs wrote, with their libraries and files relative to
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
                value["library"] = job.library.clone().into();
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
                    job.library.clone(),
                    serde_json::from_value(value).map_err(Error::other)?,
                ));
            }
        }
    }
    Ok((all, lines))
}

/// What one run of the lint over the tree found.
struct Inventory {
    /// The modules it ran on.
    modules: usize,
    /// Every site, with its library.
    all: Vec<(String, Site)>,
    /// The modules that did not elaborate, with their first errors.
    failed: Vec<String>,
}

/// Runs the lint over every built hand-written module, `jobs` at a time,
/// and writes `sites.jsonl` and `failed.txt` to `out`.
fn inventory(root: &Path, out: &Path, jobs: usize) -> io::Result<Inventory> {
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
    Ok(Inventory {
        modules: work.len(),
        all,
        failed,
    })
}

/// The default number of modules linted at a time: half the processors.
fn default_jobs() -> usize {
    thread::available_parallelism().map_or(4, |n| (usize::from(n) / 2).max(1))
}

/// `cargo xtask lint sites`.
fn sites(root: &Path, out: &Path, against: Option<&str>, jobs: usize) -> io::Result<()> {
    let Inventory {
        modules,
        all,
        failed,
    } = inventory(root, out, jobs)?;
    let counts = counts(&all);
    fs::write(out.join("counts.tsv"), &counts)?;
    let mut stdout = io::stdout().lock();
    writeln!(
        stdout,
        "{} modules, {} sites, {} refused, {} modules did not elaborate (failed.txt)\n{counts}",
        modules,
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

/// The text `--help` of `cargo xtask lint-report` prints.
pub const REPORT_USAGE: &str = "cargo xtask lint-report\n\
        Run the fragile-proof lint over every built hand-written module and print, per library,\n\
        the sites it refuses, the strict ones among them, the library's switch\n\
        (weak.fragile.enabled, weak.fragile.strict) and how many of them the switch makes errors,\n\
        then the counts per rule; it fails if there are any errors. The sites go to\n\
        $CARGO_TARGET_DIR/lint-report. The tree must be built (lake build). For the audit and by\n\
        hand: lake build already fails on every one of those errors.";

/// `cargo xtask lint-report`, with the arguments after the subcommand.
pub fn report_command(root: &Path, arguments: impl Iterator<Item = OsString>) -> io::Result<()> {
    if let Some(argument) = arguments.into_iter().next() {
        return match argument.to_str() {
            Some("--help" | "-h") => writeln!(io::stdout().lock(), "{REPORT_USAGE}"),
            _ => Err(Error::other(format!(
                "cargo xtask lint-report takes no arguments, not {}",
                argument.to_string_lossy()
            ))),
        };
    }
    let out = crate::target()?.join("lint-report");
    let (passed, _) = check(root, &out, &mut io::stdout().lock())?;
    if passed {
        Ok(())
    } else {
        Err(Error::other(
            "lint-report: refused sites in libraries whose lint switch is on",
        ))
    }
}

/// `cargo xtask lint-report`: the lint over every built
/// hand-written module (its sites in `out`), and to `log`, per library, the
/// sites it refuses, its strict ones among them, whether its switch is on
/// (`weak.fragile.enabled`, and `weak.fragile.strict`), and how many of them
/// its switches make errors. It fails only on those: a library whose switch
/// is off is counted, not failed. Its details: those counts per library.
pub fn check(
    root: &Path,
    out: &Path,
    log: &mut impl Write,
) -> io::Result<(bool, Option<serde_json::Value>)> {
    let libraries = crate::libraries::read(root)?;
    fs::create_dir_all(out)?;
    let Inventory {
        modules,
        all,
        failed,
    } = inventory(root, out, default_jobs())?;
    // Library: refused, strict among them, errors.
    let mut rows: BTreeMap<&str, (usize, usize, usize)> = BTreeMap::new();
    for library in libraries
        .iter()
        .filter(|library| library.lint && library.default)
    {
        rows.insert(&library.name, (0, 0, 0));
    }
    for (name, site) in &all {
        if !site.refused {
            continue;
        }
        let library = libraries.iter().find(|library| &library.name == name);
        let error = library.is_some_and(|l| l.switch.refuses(site.strict)) || site.rule == "limit";
        let row = rows.entry(name).or_default();
        row.0 += 1;
        row.1 += usize::from(site.strict);
        row.2 += usize::from(error);
    }
    writeln!(
        log,
        "{modules} modules, {} sites, {} modules did not elaborate (in {})",
        all.len(),
        failed.len(),
        out.join("failed.txt").display()
    )?;
    writeln!(log, "library\tswitch\trefused\tstrict\terrors")?;
    let mut details = serde_json::Map::new();
    let mut errors = 0;
    for (name, (refused, strict, error)) in &rows {
        let switch = libraries
            .iter()
            .find(|library| &library.name == name)
            .map_or("off", |library| library.switch.name());
        writeln!(log, "{name}\t{switch}\t{refused}\t{strict}\t{error}")?;
        errors += error;
        details.insert(
            (*name).to_owned(),
            serde_json::json!({"switch": switch, "refused": refused, "strict": strict, "errors": error}),
        );
    }
    writeln!(log, "{}", counts(&all))?;
    if errors > 0 {
        writeln!(
            log,
            "error: {errors} refused sites in libraries whose lint switch is on; the sites are in {}",
            out.join("sites.jsonl").display()
        )?;
    }
    Ok((errors == 0, Some(serde_json::Value::Object(details))))
}

/// The counts table: per library, the refused sites of each rule, then the
/// totals, then all sites (refused or not) per rule.
fn counts(all: &[(String, Site)]) -> String {
    let mut refused: BTreeMap<&str, BTreeMap<&str, usize>> = BTreeMap::new();
    let mut every: BTreeMap<&str, usize> = BTreeMap::new();
    for (library, site) in all {
        *every.entry(site.rule.as_str()).or_default() += 1;
        if site.refused {
            *refused
                .entry(library.as_str())
                .or_default()
                .entry(site.rule.as_str())
                .or_default() += 1;
        }
    }
    let mut out = format!("refused\tlibrary\t{}\ttotal\n", RULES.join("\t"));
    let mut totals = [0usize; RULES.len()];
    for (library, rules) in &refused {
        let _ = write!(out, "refused\t{library}");
        let mut sum = 0;
        for (i, rule) in RULES.iter().enumerate() {
            let n = rules.get(rule).copied().unwrap_or(0);
            totals[i] += n;
            sum += n;
            let _ = write!(out, "\t{n}");
        }
        let _ = writeln!(out, "\t{sum}");
    }
    let _ = write!(out, "refused\tall libraries");
    for n in totals {
        let _ = write!(out, "\t{n}");
    }
    let _ = writeln!(out, "\t{}", totals.iter().sum::<usize>());
    let _ = write!(out, "sites\tall libraries");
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
