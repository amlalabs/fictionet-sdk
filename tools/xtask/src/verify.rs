//! `cargo xtask verify`: the one check of the whole workspace, run the same
//! way by every lane and every landing. It starts every check at once and
//! runs them in parallel, every time, over everything:
//!
//! - `cargo fmt --all --check`;
//! - `cargo clippy --workspace --all-targets -- -D warnings`;
//! - `cargo test --workspace --no-fail-fast`;
//! - `cargo doc --workspace --no-deps`;
//! - `cargo xtask aeneas --check`: every checked-in translation is what
//!   Charon and Aeneas give now;
//! - `cargo xtask rfc-quotes`: every RFC quote in the Lean specs is in the
//!   vendored RFC text, in its cited section;
//! - `cargo xtask difftest`: the differential tests against Linux in a QEMU
//!   guest and against smoltcp (it fails where QEMU or KVM is missing);
//! - one ripgrep of the hand-written Lean files for what they may not hold:
//!   a raised limit (`set_option maxHeartbeats`, `maxRecDepth` or
//!   `synthInstance.*`), an `axiom` declaration, `native_decide` or
//!   `bv_decide` (a `sorry` is a warning, which fails the build);
//! - the Lean checks of `proofs::check`: `lake build --wfail` (every proof,
//!   every RFC acceptance file and each library's release theorems, checked
//!   to rest on Lean's foundations alone), the checks of the Lean sources
//!   (`sources`), and, once the build passes, the fragile-proof lint's
//!   tests.
//!
//! Each check's whole output goes to `$CARGO_TARGET_DIR/verify/<check>.log`,
//! a line is printed as each finishes (with the lines that say why, if it
//! failed), and `$CARGO_TARGET_DIR/verify/summary.json` records the run. Any
//! failure fails the command. Nothing is skipped and nothing is limited: Lake
//! and Cargo reuse their own up-to-date output, and limits on CPU or memory,
//! if any, come from the cgroup verify runs in.

use std::env;
use std::ffi::{OsStr, OsString};
use std::fs;
use std::io::{self, BufRead, BufReader, Error, ErrorKind, Write};
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::sync::Mutex;
use std::thread;
use std::time::{Instant, SystemTime, UNIX_EPOCH};

use serde::Serialize;

/// The text `--help` prints.
pub const USAGE: &str = "cargo xtask verify [--difftest-elsewhere]\n\
        The one check of the workspace, for every lane and every landing. Every check that\n\
        exists runs here, all at once, in parallel, over everything, every time:\n\
        cargo fmt --all --check; cargo clippy --workspace --all-targets -- -D warnings;\n\
        cargo test --workspace; cargo doc --workspace --no-deps; cargo xtask aeneas --check;\n\
        cargo xtask rfc-quotes; cargo xtask difftest (needs qemu-system-x86_64 and /dev/kvm;\n\
        with --difftest-elsewhere, which the build server's wrapper passes while it runs the\n\
        difftest on the workstation at the same time, the record says \"difftest: run on the KVM\n\
        host\" instead; no other check can be moved or skipped);\n\
        one ripgrep of the hand-written Lean files (all but <crate>/verification/generated, the\n\
        generated Fictionet*Pz.lean files, the lint's test files and the acceptance checker's own\n\
        test of an axiom) for a set_option of maxHeartbeats, maxRecDepth or synthInstance.*, an\n\
        axiom declaration, native_decide or bv_decide; lake build --wfail at the root (every\n\
        proof, every RFC acceptance file, and each library's release theorems in\n\
        tools/lean/required, checked to rest on propext, Classical.choice and Quot.sound alone;\n\
        a sorry is a warning, which fails it); the Lean sources (every Lean file built by a\n\
        default library or a program, generated headers only on translations); then, once the\n\
        build passes, the fragile-proof lint's tests (cargo xtask lint test). Any failure fails\n\
        it. Logs: $CARGO_TARGET_DIR/verify/<check>.log; the record of the run:\n\
        $CARGO_TARGET_DIR/verify/summary.json. Clippy, doc, aeneas and difftest build in their\n\
        own folders under $CARGO_TARGET_DIR, so they do not wait for the tests' build. LAKE names\n\
        Lake (default $HOME/.elan/bin/lake); rg (ripgrep) must be on the PATH. Limits on CPU or\n\
        memory, if wanted, come from running verify in a cgroup.";

/// How a check ended.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum Status {
    Passed,
    Failed,
    /// It needs a check that failed.
    NotRun,
    /// It runs on another host at the same time: the difftest, on the host
    /// with KVM, when verify is given `--difftest-elsewhere`.
    Elsewhere,
}

/// One check's result.
#[derive(Debug, Serialize)]
pub struct Outcome {
    pub name: &'static str,
    pub command: String,
    pub status: Status,
    pub seconds: f64,
    pub log: PathBuf,
    /// The lines of the log that say why it failed, or why it did not run.
    pub failures: Vec<String>,
    /// What the check counted, for the record.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub details: Option<serde_json::Value>,
}

impl Outcome {
    pub fn passed(&self) -> bool {
        self.status == Status::Passed
    }

    /// Whether it fails the run: it failed, or did not run.
    pub const fn fails(&self) -> bool {
        matches!(self.status, Status::Failed | Status::NotRun)
    }

    /// A check that did not run, because `reason`.
    pub fn not_run(name: &'static str, command: String, log: &Path, reason: String) -> Self {
        Self {
            name,
            command,
            status: Status::NotRun,
            seconds: 0.0,
            log: log.to_owned(),
            failures: vec![reason],
            details: None,
        }
    }
}

/// At most this many lines of a log say why a check failed.
const FAILURE_LINES: usize = 40;

/// The lines of a failed check's log that say why: errors, failed tests,
/// panics, warnings and formatting differences, or its last lines if none.
fn failure_lines(log: &Path) -> Vec<String> {
    let Ok(file) = fs::File::open(log) else {
        return Vec::new();
    };
    let lines: Vec<String> = BufReader::new(file).lines().map_while(Result::ok).collect();
    let telling: Vec<String> = lines
        .iter()
        .filter(|line| {
            let lower = line.to_ascii_lowercase();
            lower.contains("error")
                || line.contains("FAILED")
                || line.contains("panicked")
                || line.starts_with("warning")
                || line.starts_with("Diff in")
                || line.starts_with("  --> ")
        })
        .take(FAILURE_LINES)
        .cloned()
        .collect();
    if telling.is_empty() {
        lines[lines.len().saturating_sub(20)..].to_vec()
    } else {
        telling
    }
}

/// A command as a reader would type it.
pub fn shown(command: &Command) -> String {
    std::iter::once(command.get_program())
        .chain(command.get_args())
        .map(|part| part.to_string_lossy().into_owned())
        .collect::<Vec<_>>()
        .join(" ")
}

/// Runs `command`, its output and errors to `log`.
pub fn run(name: &'static str, command: &mut Command, log: &Path) -> Outcome {
    let started = Instant::now();
    let shown = shown(command);
    let result = fs::File::create(log).and_then(|file| {
        let errors = file.try_clone()?;
        command
            .stdin(Stdio::null())
            .stdout(file)
            .stderr(errors)
            .status()
            .map_err(|error| {
                Error::new(
                    error.kind(),
                    format!(
                        "could not start {}: {error}",
                        command.get_program().to_string_lossy()
                    ),
                )
            })
    });
    let (status, failures) = match result {
        Ok(status) if status.success() => (Status::Passed, Vec::new()),
        Ok(status) => {
            let mut failures = failure_lines(log);
            failures.push(format!("{shown}: {status}"));
            (Status::Failed, failures)
        }
        Err(error) => (Status::Failed, vec![error.to_string()]),
    };
    Outcome {
        name,
        command: shown,
        status,
        seconds: started.elapsed().as_secs_f64(),
        log: log.to_owned(),
        failures,
        details: None,
    }
}

/// Runs a check in this process: `check` writes to `log` and says whether
/// it passed, with what it counted.
pub fn run_here(
    name: &'static str,
    description: &str,
    log: &Path,
    check: impl FnOnce(&mut fs::File) -> io::Result<(bool, Option<serde_json::Value>)>,
) -> Outcome {
    let started = Instant::now();
    let result = fs::File::create(log).and_then(|mut file| {
        let result = check(&mut file);
        if let Err(error) = &result {
            writeln!(file, "error: {error}")?;
        }
        result
    });
    let (status, details) = match result {
        Ok((true, details)) => (Status::Passed, details),
        Ok((false, details)) => (Status::Failed, details),
        Err(_) => (Status::Failed, None),
    };
    let failures = if status == Status::Passed {
        Vec::new()
    } else {
        failure_lines(log)
    };
    Outcome {
        name,
        command: description.to_owned(),
        status,
        seconds: started.elapsed().as_secs_f64(),
        log: log.to_owned(),
        failures,
        details,
    }
}

/// What the forbidden check looks for in hand-written Lean: a `set_option`
/// of a heartbeat or search limit, an `axiom` declaration, or the tactics
/// `native_decide` and `bv_decide`, which rest on the compiler
/// (`Lean.ofReduceBool`).
pub const FORBIDDEN: &str = concat!(
    r"^\s*set_option\s+(maxHeartbeats|maxRecDepth|synthInstance\.[A-Za-z]+)\b",
    r"|^\s*(@\[[^\]]*\]\s*)?((private|protected|noncomputable|unsafe)\s+)*axiom\s",
    r"|(^\s*|\bby\s+|<;>\s*|·\s*)(native_decide|bv_decide)\b",
);

/// What the forbidden check leaves out: Aeneas's output (which sets
/// `maxHeartbeats` in every group and declares the translation's axioms),
/// the generated `<Module>Pz.lean` files, the fragile-proof lint's test
/// files, which raise limits on purpose, and `CoreAcceptance.lean`, the
/// acceptance checker's own test, whose axiom shows check 5 refusing a
/// theorem that rests on one.
const FORBIDDEN_LEFT_OUT: [&str; 4] = [
    "!**/verification/generated/**",
    "!**/verification/Fictionet*Pz.lean",
    "!tools/lean/lint/test/**",
    "!base/core/verification/CoreAcceptance.lean",
];

/// The forbidden check: one ripgrep of the Lean files below `root`; each
/// hit is an error line in `log`.
pub fn forbidden(root: &Path, log: &mut fs::File) -> io::Result<(bool, Option<serde_json::Value>)> {
    let mut command = Command::new("rg");
    command
        .current_dir(root)
        // With no input to read, ripgrep searches the path it is given.
        .stdin(Stdio::null())
        .args(["--line-number", "--no-ignore-parent", "--glob", "*.lean"]);
    for left_out in FORBIDDEN_LEFT_OUT {
        command.args(["--glob", left_out]);
    }
    let output = command
        .args(["--", FORBIDDEN, "."])
        .output()
        .map_err(|error| Error::new(error.kind(), format!("could not start rg: {error}")))?;
    log.write_all(&output.stderr)?;
    // ripgrep exits 1 when nothing matches, 0 when something does.
    match output.status.code() {
        Some(1) => {
            writeln!(
                log,
                "forbidden: nothing forbidden in a hand-written Lean file"
            )?;
            Ok((true, Some(serde_json::json!({ "hits": 0 }))))
        }
        Some(0) => {
            let hits = String::from_utf8_lossy(&output.stdout);
            let count = hits.lines().count();
            for hit in hits.lines() {
                writeln!(log, "error: {}", hit.trim_start_matches("./"))?;
            }
            writeln!(
                log,
                "forbidden: {count} forbidden lines in hand-written Lean files"
            )?;
            Ok((false, Some(serde_json::json!({ "hits": count }))))
        }
        _ => Err(Error::other(format!("rg: {}", output.status))),
    }
}

/// Prints each check's line as it finishes.
struct Printer(Mutex<()>);

impl Printer {
    fn done(&self, outcome: &Outcome) {
        let _guard = self
            .0
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner);
        let mut out = io::stdout().lock();
        let _ = match outcome.status {
            Status::Passed => writeln!(
                out,
                "verify: {} passed in {:.0} s",
                outcome.name, outcome.seconds
            ),
            Status::Failed => writeln!(
                out,
                "verify: {} FAILED in {:.0} s; log: {}",
                outcome.name,
                outcome.seconds,
                outcome.log.display()
            ),
            Status::NotRun => writeln!(out, "verify: {} NOT RUN", outcome.name),
            Status::Elsewhere => writeln!(out, "verify: {}: run on the KVM host", outcome.name),
        };
        for line in &outcome.failures {
            let _ = writeln!(out, "    {line}");
        }
    }
}

/// The record of one run, written to `summary.json`.
#[derive(Serialize)]
struct Summary<'a> {
    /// `git rev-parse HEAD`.
    commit: String,
    /// `git status --porcelain`: what differs from the commit.
    changes: Vec<String>,
    started_unix_seconds: u64,
    seconds: f64,
    passed: bool,
    checks: &'a [Outcome],
}

/// A git command's trimmed output in `root`, or why it failed.
fn git(root: &Path, arguments: &[&str]) -> String {
    match Command::new("git")
        .current_dir(root)
        .args(arguments)
        .output()
    {
        Ok(output) if output.status.success() => String::from_utf8_lossy(&output.stdout)
            .trim_end()
            .to_owned(),
        Ok(output) => format!("unavailable: {}", output.status),
        Err(error) => format!("unavailable: {error}"),
    }
}

/// The checks that are one command each, by name. Each Cargo build that
/// runs beside another gets its own target folder: Cargo locks a target
/// folder for one build at a time.
fn commands(root: &Path, target: &Path) -> io::Result<Vec<(&'static str, Command)>> {
    let cargo = env::var_os("CARGO").unwrap_or_else(|| OsString::from("cargo"));
    let xtask = env::current_exe()?;
    let with = |program: &OsStr, arguments: &[&str], own_target: Option<&str>| {
        let mut command = Command::new(program);
        command.current_dir(root).args(arguments);
        if let Some(own_target) = own_target {
            command.env("CARGO_TARGET_DIR", target.join(own_target));
        }
        command
    };
    Ok(vec![
        ("fmt", with(&cargo, &["fmt", "--all", "--check"], None)),
        (
            "clippy",
            with(
                &cargo,
                &[
                    "clippy",
                    "--workspace",
                    "--all-targets",
                    "--",
                    "-D",
                    "warnings",
                ],
                Some("clippy"),
            ),
        ),
        (
            "test",
            with(&cargo, &["test", "--workspace", "--no-fail-fast"], None),
        ),
        (
            "doc",
            with(&cargo, &["doc", "--workspace", "--no-deps"], Some("doc")),
        ),
        // The checked-in translations are what Charon and Aeneas give now.
        (
            "aeneas-check",
            with(xtask.as_os_str(), &["aeneas", "--check"], Some("aeneas")),
        ),
        ("rfc-quotes", with(xtask.as_os_str(), &["rfc-quotes"], None)),
        (
            "difftest",
            with(xtask.as_os_str(), &["difftest"], Some("difftest")),
        ),
    ])
}

/// Why the difftest cannot compare with Linux here, if it cannot: it runs
/// Linux in a QEMU guest with KVM.
fn difftest_missing() -> Option<String> {
    let qemu = env::var_os("PATH").is_some_and(|path| {
        env::split_paths(&path).any(|folder| folder.join("qemu-system-x86_64").is_file())
    });
    if !qemu {
        return Some("the difftest needs qemu-system-x86_64 on the PATH".to_owned());
    }
    if !Path::new("/dev/kvm").exists() {
        return Some("the difftest needs /dev/kvm".to_owned());
    }
    None
}

/// Every check at once, each line printed as it finishes.
fn run_all(
    root: &Path,
    target: &Path,
    folder: &Path,
    difftest_elsewhere: bool,
) -> io::Result<Vec<Outcome>> {
    let printer = Printer(Mutex::new(()));
    let report = |outcome: &Outcome| printer.done(outcome);
    let commands = commands(root, target)?;
    Ok(thread::scope(|scope| {
        let mut runs = Vec::new();
        for (name, mut command) in commands {
            let report = &report;
            runs.push(scope.spawn(move || {
                let log = folder.join(format!("{name}.log"));
                let outcome = if name == "difftest" && difftest_elsewhere {
                    Outcome {
                        status: Status::Elsewhere,
                        ..Outcome::not_run(
                            name,
                            shown(&command),
                            &log,
                            "difftest: run on the KVM host".to_owned(),
                        )
                    }
                } else if let Some(why) = (name == "difftest").then(difftest_missing).flatten() {
                    Outcome {
                        status: Status::Failed,
                        ..Outcome::not_run(name, shown(&command), &log, why)
                    }
                } else {
                    run(name, &mut command, &log)
                };
                report(&outcome);
                outcome
            }));
        }
        let forbidden_run = scope.spawn(|| {
            let outcome = run_here(
                "forbidden",
                &format!("rg {FORBIDDEN}"),
                &folder.join("forbidden.log"),
                |log| forbidden(root, log),
            );
            report(&outcome);
            outcome
        });
        let lean = scope.spawn(|| {
            crate::proofs::check(root, &crate::lake(), folder, &[target.to_owned()], &report)
        });
        let mut outcomes: Vec<Outcome> = runs
            .into_iter()
            .map(|command_run| command_run.join().expect("a check panicked"))
            .collect();
        outcomes.push(forbidden_run.join().expect("the forbidden check panicked"));
        outcomes.extend(lean.join().expect("the Lean checks panicked"));
        outcomes
    }))
}

/// Prints the table of every check, and where the record is.
fn print_summary(outcomes: &[Outcome], seconds: f64, record: &Path) -> io::Result<()> {
    let mut out = io::stdout().lock();
    let failed = outcomes.iter().filter(|outcome| outcome.fails()).count();
    writeln!(
        out,
        "verify: {} checks, {failed} failed or not run, in {seconds:.0} s; record: {}",
        outcomes.len(),
        record.display()
    )?;
    for outcome in outcomes {
        let status = match outcome.status {
            Status::Passed => "passed",
            Status::Failed => "FAILED",
            Status::NotRun => "NOT RUN",
            Status::Elsewhere => "ELSEWHERE",
        };
        writeln!(
            out,
            "  {status:<8} {:<14} {:>5.0} s  {}",
            outcome.name,
            outcome.seconds,
            outcome.log.display()
        )?;
    }
    Ok(())
}

/// `cargo xtask verify`, with the arguments after the subcommand.
pub fn command(root: &Path, arguments: impl Iterator<Item = OsString>) -> io::Result<()> {
    let mut difftest_elsewhere = false;
    for argument in arguments {
        match argument.to_str() {
            Some("--help" | "-h") => return writeln!(io::stdout().lock(), "{USAGE}"),
            Some("--difftest-elsewhere") if !difftest_elsewhere => difftest_elsewhere = true,
            _ => {
                return Err(Error::other(format!(
                    "cargo xtask verify takes only --difftest-elsewhere, not {}",
                    argument.to_string_lossy()
                )));
            }
        }
    }
    let target = crate::target()?;
    let folder = target.join("verify");
    match fs::remove_dir_all(&folder) {
        Err(error) if error.kind() != ErrorKind::NotFound => return Err(error),
        _ => {}
    }
    fs::create_dir_all(&folder)?;
    let started = SystemTime::now();
    let clock = Instant::now();
    writeln!(
        io::stdout().lock(),
        "verify: every check at once; logs in {}",
        folder.display()
    )?;
    let mut outcomes = run_all(root, &target, &folder, difftest_elsewhere)?;
    outcomes.sort_by_key(|outcome| outcome.status != Status::Failed);
    let passed = !outcomes.iter().any(Outcome::fails);
    let summary = Summary {
        commit: git(root, &["rev-parse", "HEAD"]),
        changes: git(root, &["status", "--porcelain"])
            .lines()
            .map(str::to_owned)
            .collect(),
        started_unix_seconds: started
            .duration_since(UNIX_EPOCH)
            .map_err(Error::other)?
            .as_secs(),
        seconds: clock.elapsed().as_secs_f64(),
        passed,
        checks: &outcomes,
    };
    let record = folder.join("summary.json");
    fs::write(
        &record,
        serde_json::to_vec_pretty(&summary).map_err(Error::other)?,
    )?;
    print_summary(&outcomes, summary.seconds, &record)?;
    if passed {
        Ok(())
    } else {
        Err(Error::other("verification failed"))
    }
}
