//! The light checks share Cargo's cache and preserve each command's failure.

use std::path::Path;
use std::process::Command;
use std::time::Instant;

use crate::Result;
use crate::work_slice::{Gib, scoped};

/// The cap on checking a grouped Kani run's harnesses. Kani links and
/// instruments the whole `fictionet` crate in the same scope as the
/// solver, before it starts, and that takes more than 4 GiB; the solver
/// itself is held to `--timeout-secs`.
const KANI_MEMORY: Gib = Gib(12);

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

/// Batch explicitly selected passing harnesses in one compiler invocation.
///
/// It runs in two scopes. The first builds the harnesses, with Kani's
/// `--only-codegen`, under `--build-memory-gib` (16 by default) and no time
/// limit. The second checks them, reusing that build, under `--memory-gib`
/// (12 by default).
/// `--timeout-secs` bounds each harness's solver run, through Kani's
/// `--harness-timeout`; the work before the solver, Kani's linking and
/// instrumentation of the build, has no time limit. Each phase's time is
/// reported: the build, the work before the solver, and the solver's time
/// for each harness as Kani reports it.
pub fn kani(args: &[String]) -> Result {
    let mut args = args;
    let mut memory = KANI_MEMORY;
    let mut build_memory = KANI_BUILD_MEMORY;
    let mut timeout = None;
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
                timeout = Some(limit);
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
    if let Some(seconds) = timeout {
        check.args([
            "-Z",
            "unstable-options",
            "--harness-timeout",
            &format!("{seconds}s"),
        ]);
    }
    check.stdout(std::process::Stdio::piped());
    let _slot = crate::kani_slot::take(root, memory)?;
    let began = Instant::now();
    let mut child = check.spawn()?;
    let mut solver = std::time::Duration::ZERO;
    let mut solved = 0;
    let stdout = child.stdout.take().ok_or("the check's output is piped")?;
    for line in std::io::BufRead::lines(std::io::BufReader::new(stdout)) {
        let line = line?;
        println!("{line}");
        if let Some(seconds) = line
            .trim()
            .strip_prefix("Verification Time: ")
            .and_then(|rest| rest.strip_suffix('s'))
            .and_then(|seconds| seconds.parse::<f64>().ok())
        {
            solver += std::time::Duration::from_secs_f64(seconds);
            solved += 1;
        }
    }
    let status = child.wait()?;
    let checked = began.elapsed();
    println!(
        "Kani check: {checked:.1?} in all, {solver:.1?} in the solver over {solved} harnesses, \
         {:.1?} before and around it",
        checked.saturating_sub(solver)
    );
    if status.success() {
        Ok(())
    } else {
        Err(format!("grouped Kani run failed: {status}").into())
    }
}
