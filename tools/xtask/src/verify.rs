//! `cargo xtask verify`: the one check of the whole workspace, run the same
//! way by hand and at every landing. It starts every check at once and
//! runs them in parallel, every time, over everything:
//!
//! - `cargo fmt --all --check`;
//! - `cargo clippy --workspace --all-targets -- -D warnings`;
//! - `cargo test --workspace --no-fail-fast`;
//! - the real web client tests in private network namespaces;
//! - the same clippy and tests with every feature of every crate on, but the
//!   few that build from outside sources (`EXTERNAL_FEATURES`), and
//!   clippy of each crate with default features without them (`--lib`);
//! - `cargo test -p fictionet-layer-tcp --no-default-features` for Reno alone;
//! - `cargo doc --workspace --no-deps`;
//! - `cargo xtask aeneas --check`: every checked-in translation is what
//!   Charon and Aeneas give now;
//! - `cargo xtask design`: workspace design requirements;
//! - `cargo xtask counted --check`: every checked-in counted twin is what
//!   the translation gives now;
//! - `cargo xtask rfc-quotes`: every RFC quote in the Lean specs is in the
//!   vendored RFC text, in its cited section;
//! - `speed`: the benches against smoltcp and the goodput paths, on this
//!   commit and on the commit of main it goes on top of; a row of ours more
//!   than 10% worse, or a new stall, fails it, and the record holds every row;
//! - the Lean checks of `proofs::check`: `lake build --wfail` (every proof,
//!   every RFC acceptance file and each library's release theorems, checked
//!   to rest on Lean's foundations alone; the lint plugin every hand-written
//!   library loads fails a raised limit, and a `sorry` is a warning, which
//!   fails the build), the checks of the Lean sources (`sources`), and, once
//!   the build passes, the environment linters (no `axiom` declaration,
//!   nothing resting on the compiler) and the fragile-proof lint's tests. The
//!   lint's refused sites fail `lake build` itself, in every library whose
//!   `weak.fragile.enabled` is on; `cargo xtask lint-report` counts them in
//!   every library.
//!
//! Each check's whole output goes to `$CARGO_TARGET_DIR/verify/<check>.log`,
//! a line is printed as each finishes (with the lines that say why, if it
//! failed), and `$CARGO_TARGET_DIR/verify/summary.json` records the run. Any
//! failure fails the command. Nothing is skipped and nothing is limited: Lake
//! and Cargo reuse their own up-to-date output, and limits on CPU or memory,
//! if any, come from the cgroup verify runs in.

use std::env;
use std::ffi::OsString;
use std::fs;
use std::io::{self, BufRead, BufReader, Error, ErrorKind, Write};
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::sync::Mutex;
use std::thread;
use std::time::{Instant, SystemTime, UNIX_EPOCH};

use serde::Serialize;

/// The text `--help` prints.
pub const USAGE: &str = "cargo xtask verify\n\
        The one check of the workspace. Every check that\n\
        exists runs here, all at once, in parallel, over everything, every time:\n\
        cargo fmt --all --check; cargo clippy --workspace --all-targets -- -D warnings;\n\
        cargo test --workspace; the same two with every feature of every crate on (but\n\
        fictionet-net-bench/bench-lwip and fictionet-difftest/lwip, lwip-noassert, freertos, rattle, formal-tcpip and smollet, which\n\
        build peers, or a judge, from sources outside the repository); cargo clippy --no-default-features\n\
        --lib of each crate with default features; cargo test -p fictionet-layer-tcp\n\
        --no-default-features; cargo build -p fictionet\n\
        --no-default-features --target thumbv7em-none-eabihf; cargo doc --workspace --no-deps; cargo xtask aeneas --check;\n\
        cargo xtask counted --check; cargo xtask rfc-quotes;\n\
        test-web-clients runs the real clients under unshare -Urn;\n\
        speed: the against, workloads and goodput benches of fictionet-net-bench, on this commit\n\
        and on the commit of main it goes on top of (its parent, if it is on it),\n\
        built and run side by side. It fails when a row of Fictionet's is more than 10% worse\n\
        (instructions per call; goodput), when a path stalls more often, when a row is gone, or\n\
        when a bench does not build, run or count. Where the kernel keeps the counters from\n\
        ordinary programs it gives the benches cap_perfmon with sudo;\n\
        lake build --wfail at the root (every proof, every RFC acceptance file, and each\n\
        library's release theorems in tools/lean/required, checked to rest on propext,\n\
        Classical.choice and Quot.sound alone; every hand-written library loads the lint plugin,\n\
        which fails a set_option of maxHeartbeats, maxRecDepth, maxSynthPendingDepth,\n\
        debug.skipKernelTC or synthInstance.*, unlock_limits, a maxSteps configuration,\n\
        run_cmd, run_elab, run_meta and meta code changing the options or the scope; a\n\
        sorry is a warning, which fails it); the Lean sources (every Lean file built by a default\n\
        library or a program, generated headers only on translations, every hand-written library\n\
        loading the lint plugin, generated libraries holding only translations, weak.fragile.meta\n\
        set only by toolsAcceptance and FragileLint); then, once the\n\
        build passes, Batteries' #lint with the environment linters noAxiom and noCompilerTrust\n\
        (tools/lean/envlint) over every hand-written library, and the fragile-proof lint's tests\n\
        (cargo xtask lint test). The fragile-proof lint's refused sites fail lake build in every\n\
        library whose weak.fragile.enabled is on; cargo xtask lint-report counts them in every\n\
        library. Any failure fails\n\
        it. The differential tests are not part of it: run cargo xtask difftest by hand.\n\
        Logs: $CARGO_TARGET_DIR/verify/<check>.log; the record of the run:\n\
        $CARGO_TARGET_DIR/verify/summary.json. Clippy, doc and aeneas build in their\n\
        own folders under $CARGO_TARGET_DIR, so they do not wait for the tests' build. LAKE names\n\
        Lake (default $HOME/.elan/bin/lake). Limits on CPU or\n\
        memory, if wanted, come from running verify in a cgroup.";

/// How a check ended.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum Status {
    Passed,
    Failed,
    /// It needs a check that failed.
    NotRun,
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
    /// Every check passed.
    passed: bool,
    checks: &'a [Outcome],
}

/// A git command's trimmed output in `root`, or why it is unavailable.
fn git(root: &Path, arguments: &[&str]) -> String {
    crate::git(root, arguments).unwrap_or_else(|error| format!("unavailable: {error}"))
}

/// Features no check turns on: each builds from sources outside the
/// repository: the peers lwIP, FreeRTOS-Plus-TCP, rattle-network and
/// Formal-TCPIP, for the difftest and a bench, and the difftest's second
/// judge, from smollet's specification.
const EXTERNAL_FEATURES: [&str; 7] = [
    "fictionet-net-bench/bench-lwip",
    "fictionet-difftest/lwip",
    "fictionet-difftest/lwip-noassert",
    "fictionet-difftest/freertos",
    "fictionet-difftest/rattle",
    "fictionet-difftest/formal-tcpip",
    "fictionet-difftest/smollet",
];

/// The workspace's features as `cargo metadata` lists them: every feature
/// of every crate but `default` and `EXTERNAL_FEATURES`, as
/// `<crate>/<feature>`, and the crates that have default features.
fn features(root: &Path) -> io::Result<(Vec<String>, Vec<String>)> {
    let cargo = env::var_os("CARGO").unwrap_or_else(|| OsString::from("cargo"));
    let output = Command::new(cargo)
        .current_dir(root)
        .args(["metadata", "--format-version", "1", "--no-deps"])
        .stderr(Stdio::inherit())
        .output()?;
    if !output.status.success() {
        return Err(Error::other(format!("cargo metadata: {}", output.status)));
    }
    let metadata: serde_json::Value =
        serde_json::from_slice(&output.stdout).map_err(Error::other)?;
    let mut all = Vec::new();
    let mut defaults = Vec::new();
    for package in metadata["packages"].as_array().into_iter().flatten() {
        let Some(name) = package["name"].as_str() else {
            continue;
        };
        for feature in package["features"]
            .as_object()
            .into_iter()
            .flatten()
            .map(|(k, _)| k)
        {
            let named = format!("{name}/{feature}");
            if feature == "default" {
                defaults.push(name.to_owned());
            } else if !EXTERNAL_FEATURES.contains(&named.as_str()) {
                all.push(named);
            }
        }
    }
    all.sort();
    defaults.sort();
    Ok((all, defaults))
}

/// The arguments of Cargo's clippy and test runs: clippy and test as they
/// are, each with every feature on, and clippy of each crate with default
/// features without them.
fn cargo_arguments(root: &Path) -> io::Result<[Vec<String>; 5]> {
    let (features, defaults) = features(root)?;
    let features = features.join(",");
    let words = |words: &[&str]| words.iter().map(|&w| w.to_owned()).collect::<Vec<_>>();
    let deny = ["--", "-D", "warnings"];
    let clippy = words(&["clippy", "--workspace", "--all-targets"]);
    let test = words(&["test", "--workspace", "--no-fail-fast"]);
    let with_features = |mut arguments: Vec<String>| {
        arguments.extend(words(&["--features", &features]));
        arguments
    };
    let mut no_default = words(&["clippy", "--no-default-features", "--lib"]);
    for package in &defaults {
        no_default.extend(words(&["-p", package]));
    }
    no_default.extend(words(&deny));
    Ok([
        [clippy.clone(), words(&deny)].concat(),
        [with_features(clippy), words(&deny)].concat(),
        test.clone(),
        with_features(test),
        no_default,
    ])
}

/// Run TCP by itself so another package cannot enable CUBIC.
const RENO: [&str; 4] = ["test", "-p", "fictionet-layer-tcp", "--no-default-features"];

/// Each test starts its own private network before starting either endpoint.
const WEB_CLIENTS: &[&str] = &[
    "test",
    "-p",
    "fictionet-web",
    "-p",
    "fictionet-web-app-paste",
    "-p",
    "fictionet-web-app-github",
    "--features",
    "fictionet-web/rustls",
    "--test",
    "git",
    "--test",
    "curl",
    "--test",
    "site",
    "--",
    "--ignored",
];

/// The build of `fictionet` for a target without a standard library.
const BARE: [&str; 6] = [
    "build",
    "-p",
    "fictionet",
    "--no-default-features",
    "--target",
    "thumbv7em-none-eabihf",
];

/// The checks that are one command each, by name. Each Cargo build that
/// runs beside another gets its own target folder: Cargo locks a target
/// folder for one build at a time.
fn commands(root: &Path, target: &Path) -> io::Result<Vec<(&'static str, Command)>> {
    let cargo = env::var_os("CARGO").unwrap_or_else(|| OsString::from("cargo"));
    let xtask = env::current_exe()?.into_os_string();
    let [clippy, clippy_features, test, test_features, no_default] = cargo_arguments(root)?;
    let [clippy, clippy_features, test, test_features, no_default] = [
        &clippy,
        &clippy_features,
        &test,
        &test_features,
        &no_default,
    ]
    .map(|arguments| arguments.iter().map(String::as_str).collect::<Vec<_>>());
    // Name, program, arguments, own target folder.
    let table: [(&'static str, &OsString, &[&str], Option<&str>); 14] = [
        ("fmt", &cargo, &["fmt", "--all", "--check"], None),
        ("clippy", &cargo, &clippy, Some("clippy")),
        ("test", &cargo, &test, None),
        ("test-web-clients", &cargo, WEB_CLIENTS, None),
        // Every feature on but those that need outside sources: the code
        // `#[cfg(feature = ...)]` keeps out of the default build.
        (
            "clippy-features",
            &cargo,
            &clippy_features,
            Some("clippy-features"),
        ),
        (
            "test-features",
            &cargo,
            &test_features,
            Some("test-features"),
        ),
        // Each crate with default features, without them (TCP without
        // `cubic`, the stack without `cubic`, net without std): the library.
        (
            "clippy-no-default",
            &cargo,
            &no_default,
            Some("clippy-no-default"),
        ),
        ("test-tcp-reno", &cargo, &RENO, Some("test-tcp-reno")),
        ("build-bare", &cargo, &BARE, Some("build-bare")),
        (
            "doc",
            &cargo,
            &["doc", "--workspace", "--no-deps"],
            Some("doc"),
        ),
        // The checked-in translations are what Charon and Aeneas give now.
        (
            "aeneas-check",
            &xtask,
            &["aeneas", "--check"],
            Some("aeneas"),
        ),
        // The checked-in counted twins are what the translation gives now.
        ("counted-check", &xtask, &["counted", "--check"], None),
        ("design", &xtask, &["design"], None),
        ("rfc-quotes", &xtask, &["rfc-quotes"], None),
    ];
    Ok(table
        .into_iter()
        .map(|(name, program, arguments, own_target)| {
            let mut command = Command::new(program);
            command.current_dir(root).args(arguments);
            if let Some(own_target) = own_target {
                command.env("CARGO_TARGET_DIR", target.join(own_target));
            }
            (name, command)
        })
        .collect())
}

/// Every check at once, each line printed as it finishes.
fn run_all(root: &Path, target: &Path, folder: &Path) -> io::Result<Vec<Outcome>> {
    let printer = Printer(Mutex::new(()));
    let report = |outcome: &Outcome| printer.done(outcome);
    let commands = commands(root, target)?;
    Ok(thread::scope(|scope| {
        let mut runs = Vec::new();
        for (name, mut command) in commands {
            let report = &report;
            runs.push(scope.spawn(move || {
                let log = folder.join(format!("{name}.log"));
                let outcome = run(name, &mut command, &log);
                report(&outcome);
                outcome
            }));
        }
        let lean = scope.spawn(|| {
            crate::proofs::check(root, &crate::lake(), folder, &[target.to_owned()], &report)
        });
        let speed = scope.spawn(|| {
            let log = folder.join("speed.log");
            let outcome = run_here(
                "speed",
                "the benches against smoltcp, here and on main",
                &log,
                |log| crate::speed::check(root, target, folder, log),
            );
            report(&outcome);
            outcome
        });
        let mut outcomes: Vec<Outcome> = runs
            .into_iter()
            .map(|command_run| command_run.join().expect("a check panicked"))
            .collect();
        outcomes.push(speed.join().expect("the speed check panicked"));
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
    if let Some(argument) = arguments.into_iter().next() {
        return match argument.to_str() {
            Some("--help" | "-h") => writeln!(io::stdout().lock(), "{USAGE}"),
            _ => Err(Error::other(format!(
                "cargo xtask verify takes no arguments, not {}",
                argument.to_string_lossy()
            ))),
        };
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
    let mut outcomes = run_all(root, &target, &folder)?;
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
