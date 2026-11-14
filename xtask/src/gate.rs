//! The light checks share Cargo's cache and preserve each command's failure.

use std::path::Path;
use std::process::Command;
use std::time::Instant;

use crate::Result;
use crate::work_slice::{Gib, scoped};

/// The cap on a grouped Kani run.
const KANI_MEMORY: Gib = Gib(12);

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
/// Optional leading memory and timeout limits apply to compilation and proof.
pub fn kani(args: &[String]) -> Result {
    let mut args = args;
    let mut memory = KANI_MEMORY;
    let mut timeout = None;
    while let [option, value, rest @ ..] = args {
        match option.as_str() {
            "--memory-gib" => {
                let limit = value.parse::<u64>()?;
                if limit == 0 || limit > u64::MAX >> 30 {
                    return Err("memory limit must be a positive number of GiB".into());
                }
                memory = Gib(limit);
            }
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
    let mut command = if let Some(seconds) = timeout {
        let mut command = scoped("timeout", memory);
        // Kill the whole proof process group when its budget expires.
        command.args(["--signal=KILL", &format!("{seconds}s")]);
        command.arg(cargo);
        command
    } else {
        scoped(cargo, memory)
    };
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
    let _slot = crate::kani_slot::take(root, memory)?;
    let status = command
        .current_dir(root)
        .env("CARGO_BUILD_JOBS", "8")
        .status()?;
    if status.success() {
        Ok(())
    } else {
        Err(format!("grouped Kani run failed: {status}").into())
    }
}
