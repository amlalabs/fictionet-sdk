//! The light checks share Cargo's cache and preserve each command's failure.

use std::path::Path;
use std::process::Command;
use std::time::Instant;

use crate::Result;
use crate::work_slice::{Gib, scoped};

/// The cap on checking a grouped Kani run's harnesses. Kani links and
/// instruments the whole `fictionet` crate in the same scope as CBMC,
/// before CBMC starts, and that takes more than 4 GiB; CBMC's run is held
/// to `--timeout-secs`.
const KANI_MEMORY: Gib = Gib(12);

/// The limit on each harness's CBMC run, in seconds, unless
/// `--timeout-secs` gives another: a harness left without one once ran
/// 350 s and took 4.6 GB.
pub(crate) const KANI_TIMEOUT_SECS: u64 = 60;

/// The cap on building a grouped Kani run's harnesses: Kani's compiler
/// takes a crate as large as `fictionet` whole, past a proof's few GiB.
const KANI_BUILD_MEMORY: Gib = Gib(16);

pub fn run(args: &[String]) -> Result {
    let dry_run = match args
        .iter()
        .map(String::as_str)
        .collect::<Vec<_>>()
        .as_slice()
    {
        [] => false,
        ["--dry-run"] => true,
        _ => return Err("expected gate [--dry-run]".into()),
    };
    let root = Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .ok_or("xtask lives in the repository")?;
    let target = crate::target_dir(root);
    let jobs = std::env::var_os("CARGO_BUILD_JOBS").unwrap_or_else(|| "8".into());
    let cargo = std::env::var_os("CARGO").unwrap_or_else(|| "cargo".into());
    // Cargo serializes builds in this directory. Formatting and test execution
    // can overlap other work without multiplying compiler processes or caches.
    let lanes: &[&[&[&str]]] = &[
        &[&["fmt", "--all", "--", "--check"]],
        &[
            &[
                "clippy",
                "--locked",
                "--workspace",
                "--all-targets",
                "--features",
                "xtask/host-tools",
                "--",
                "-D",
                "warnings",
            ],
            &[
                "nextest",
                "run",
                "--locked",
                "--workspace",
                "--features",
                "xtask/host-tools",
            ],
            &[
                "test",
                "--locked",
                "--workspace",
                "--features",
                "xtask/host-tools",
                "--doc",
            ],
        ],
        &[&[
            "build",
            "--locked",
            "-p",
            "fictionet",
            "--lib",
            "--no-default-features",
            "--target",
            "wasm32-unknown-unknown",
        ]],
    ];
    println!("Cargo target: {}", target.display());
    if dry_run {
        println!("stdlib-generic: no code under src/stdlib names the async world");
        for (lane, commands) in lanes.iter().enumerate() {
            for args in *commands {
                println!("lane {}: cargo {}", lane + 1, args.join(" "));
            }
        }
        return Ok(());
    }
    crate::stdlib_generic::check(&root.join("src/stdlib"))?;
    // Keep another gate from replacing test binaries between build and execution.
    // This lock is separate from Cargo's build lock, which children must acquire.
    std::fs::create_dir_all(&target)?;
    let gate_lock = std::fs::OpenOptions::new()
        .create(true)
        .truncate(false)
        .read(true)
        .write(true)
        .open(target.join("fictionet-gate.lock"))?;
    gate_lock.lock()?;
    std::thread::scope(|scope| {
        let handles: Vec<_> = lanes
            .iter()
            .map(|commands| {
                let cargo = &cargo;
                let target = &target;
                let jobs = &jobs;
                scope.spawn(move || {
                    let mut failures = Vec::new();
                    for args in *commands {
                        let started = Instant::now();
                        let status = Command::new(cargo)
                            .args(*args)
                            .current_dir(root)
                            .env("CARGO_TARGET_DIR", target)
                            .env("CARGO_BUILD_JOBS", jobs)
                            .status();
                        println!(
                            "cargo {}: {:.1}s",
                            args.join(" "),
                            started.elapsed().as_secs_f64()
                        );
                        match status {
                            Ok(status) if status.success() => {}
                            Ok(status) => {
                                failures.push(format!("cargo {}: {status}", args.join(" ")))
                            }
                            Err(error) => {
                                failures.push(format!("cargo {}: {error}", args.join(" ")))
                            }
                        }
                    }
                    failures
                })
            })
            .collect();
        let mut failures = Vec::new();
        for handle in handles {
            match handle.join() {
                Ok(errors) => failures.extend(errors),
                Err(_) => failures.push("a gate worker panicked".into()),
            }
        }
        if failures.is_empty() {
            Ok(())
        } else {
            Err(failures.join("\n").into())
        }
    })
}

/// What `cargo kani list` writes: each source file with the harnesses
/// Kani compiled from it, after every macro is expanded.
#[derive(serde::Deserialize)]
pub(crate) struct KaniList {
    #[serde(rename = "standard-harnesses")]
    pub(crate) harnesses: std::collections::BTreeMap<String, Vec<String>>,
}

/// The harnesses Kani compiles in `package`'s `target` (`lib` or
/// `tests`), as `cargo kani list` gives them, built in the same scope as a
/// harness's build. The list is written into `out`.
pub(crate) fn kani_list(root: &Path, out: &Path, package: &str, target: &str) -> Result<KaniList> {
    std::fs::create_dir_all(out)?;
    let cargo = std::env::var_os("CARGO").unwrap_or_else(|| "cargo".into());
    let mut list = scoped(&cargo, KANI_BUILD_MEMORY);
    list.args(["kani", "--manifest-path"])
        .arg(root.join("Cargo.toml"))
        .args(["-p", package])
        .arg(format!("--{target}"))
        .args([
            "list",
            "-Z",
            "stubbing",
            "-Z",
            "restrict-vtable",
            "--format",
            "json",
        ])
        .current_dir(out)
        .env("CARGO_BUILD_JOBS", "8");
    let status = {
        let _slot = crate::kani_slot::take(root, KANI_BUILD_MEMORY)?;
        list.status()?
    };
    if !status.success() {
        return Err(format!("listing the Kani harnesses of {package} failed: {status}").into());
    }
    let text = std::fs::read_to_string(out.join("kani-list.json"))?;
    Ok(serde_json::from_str(&text)?)
}

/// Batch explicitly selected passing harnesses in one compiler invocation.
///
/// It runs in two scopes. The first builds the harnesses, with Kani's
/// `--only-codegen`, under `--build-memory-gib` (16 by default) and no time
/// limit. The second checks them, reusing that build, under `--memory-gib`
/// (12 by default).
/// `--timeout-secs` (60 by default) bounds each harness's CBMC run, through Kani's
/// `--harness-timeout`: CBMC reading the harness's program, its symbolic
/// execution, which unwinds the loops and recursion, and the SAT solve.
/// The work before CBMC, Kani's linking and instrumentation of the build,
/// has no time limit. Each phase's time is reported: the build, the work
/// around CBMC, and CBMC's time for each harness that finished, which
/// Kani reports as its verification time.
pub fn kani(args: &[String]) -> Result {
    let mut args = args;
    let mut memory = KANI_MEMORY;
    let mut build_memory = KANI_BUILD_MEMORY;
    let mut timeout = KANI_TIMEOUT_SECS;
    let gib = |value: &str| -> Result<Gib> {
        let limit = value.parse::<u64>()?;
        if limit == 0 || limit > u64::MAX >> 30 {
            return Err("memory limit must be a positive number of GiB".into());
        }
        Ok(Gib(limit))
    };
    while let [option, value, rest @ ..] = args {
        match option.as_str() {
            "--memory-gib" => memory = gib(value)?,
            "--build-memory-gib" => build_memory = gib(value)?,
            "--timeout-secs" => {
                let limit = value.parse::<u64>()?;
                if limit == 0 {
                    return Err("timeout must be a positive number of seconds".into());
                }
                timeout = limit;
            }
            _ => break,
        }
        args = rest;
    }
    let [package, target, harnesses @ ..] = args else {
        return Err("expected kani PACKAGE lib|tests HARNESS...".into());
    };
    if !matches!(target.as_str(), "lib" | "tests") || harnesses.is_empty() {
        return Err("expected kani PACKAGE lib|tests HARNESS...".into());
    }
    let root = Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .ok_or("xtask lives in the repository")?;
    let cargo = std::env::var_os("CARGO").unwrap_or_else(|| "cargo".into());
    let kani_args = |command: &mut Command| {
        command.args([
            "kani",
            "-p",
            package,
            "-Z",
            "stubbing",
            // Calls through `dyn` go only to the implementations of their
            // trait, not to every function of matching type.
            "-Z",
            "restrict-vtable",
            "-j",
            "1",
            "--exact",
        ]);
        command.arg(format!("--{target}"));
        for harness in harnesses {
            command.arg("--harness").arg(harness);
        }
        command.current_dir(root).env("CARGO_BUILD_JOBS", "8");
    };

    let mut build = scoped(&cargo, build_memory);
    kani_args(&mut build);
    build.arg("--only-codegen");
    let began = Instant::now();
    {
        let _slot = crate::kani_slot::take(root, build_memory)?;
        let status = build.status()?;
        if !status.success() {
            return Err(format!("building the Kani harnesses failed: {status}").into());
        }
    }
    println!("Kani build: {:.1?}", began.elapsed());

    let mut check = scoped(&cargo, memory);
    kani_args(&mut check);
    check.args([
        "-Z",
        "unstable-options",
        "--harness-timeout",
        &format!("{timeout}s"),
    ]);
    check.stdout(std::process::Stdio::piped());
    let _slot = crate::kani_slot::take(root, memory)?;
    let began = Instant::now();
    let mut child = check.spawn()?;
    let mut log = CheckLog::default();
    let stdout = child.stdout.take().ok_or("the check's output is piped")?;
    for line in std::io::BufRead::lines(std::io::BufReader::new(stdout)) {
        let line = line?;
        println!("{line}");
        log.read(&line, began.elapsed());
    }
    let status = child.wait()?;
    let checked = began.elapsed();
    let CheckLog {
        cbmc,
        solved,
        timed_out,
        ..
    } = log;
    println!(
        "Kani check: {checked:.1?} in all, {cbmc:.1?} in CBMC over {solved} finished harnesses, \
         {:.1?} before and around it",
        checked.saturating_sub(cbmc)
    );
    for (harness, before) in &timed_out {
        println!(
            "Kani check: {harness} timed out at the {timeout} s limit, {before:.1?} into the \
             check, before CBMC finished"
        );
    }
    if !timed_out.is_empty() {
        let names: Vec<&str> = timed_out.iter().map(|(name, _)| name.as_str()).collect();
        return Err(format!("Kani timed out on {}", names.join(", ")).into());
    }
    if status.success() {
        Ok(())
    } else {
        Err(format!("grouped Kani run failed: {status}").into())
    }
}

/// What the check's output says, line by line: CBMC's time for
/// each harness that reached a verdict, and each harness whose CBMC run
/// timed out, with how far into the check it was when it did.
#[derive(Default)]
struct CheckLog {
    cbmc: std::time::Duration,
    solved: usize,
    /// The harness being checked, from Kani's "Checking harness" line.
    checking: Option<String>,
    timed_out: Vec<(String, std::time::Duration)>,
}

impl CheckLog {
    /// Reads one line of Kani's output, printed `at` into the check.
    fn read(&mut self, line: &str, at: std::time::Duration) {
        let line = line.trim();
        if let Some(seconds) = line
            .strip_prefix("Verification Time: ")
            .and_then(|rest| rest.strip_suffix('s'))
            .and_then(|seconds| seconds.parse::<f64>().ok())
        {
            self.cbmc += std::time::Duration::from_secs_f64(seconds);
            self.solved += 1;
        } else if let Some(harness) = line
            .strip_prefix("Checking harness ")
            .map(|rest| rest.trim_end_matches("..."))
        {
            self.checking = Some(harness.to_string());
        } else if line.starts_with("CBMC timed out")
            && let Some(harness) = self.checking.take()
        {
            self.timed_out.push((harness, at));
        }
    }
}

#[cfg(test)]
mod tests {
    use super::CheckLog;
    use std::time::Duration;

    /// A harness whose CBMC run timed out is named, at the time its
    /// timeout was read, and one that finished is not; CBMC's time
    /// counts only the one that finished.
    #[test]
    fn a_timed_out_harness_is_named() {
        let mut log = CheckLog::default();
        let lines = [
            "Checking harness proofs::finishes...",
            "VERIFICATION:- SUCCESSFUL",
            "Verification Time: 1.5s",
            "Checking harness proofs::runs_long...",
            "VERIFICATION:- FAILED",
            "CBMC timed out. You may want to rerun your proof with a larger timeout.",
        ];
        for (at, line) in lines.iter().enumerate() {
            log.read(line, Duration::from_secs(at as u64));
        }
        let names: Vec<&str> = log
            .timed_out
            .iter()
            .map(|(name, _)| name.as_str())
            .collect();
        assert_eq!(names, ["proofs::runs_long"]);
        assert_eq!(log.timed_out[0].1, Duration::from_secs(5));
        assert_eq!(log.solved, 1);
    }
}
