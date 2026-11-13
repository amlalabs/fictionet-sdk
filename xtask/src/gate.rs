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
        for (lane, commands) in lanes.iter().enumerate() {
            for args in *commands {
                println!("lane {}: cargo {}", lane + 1, args.join(" "));
            }
        }
        return Ok(());
    }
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

/// Runs explicitly selected harnesses. Bounded mode allows one harness,
/// four GiB and sixty seconds, including compilation, with a kill grace
/// period of two seconds for descendants that ignore termination.
pub fn kani(args: &[String]) -> Result {
    let bounded = args.first().is_some_and(|arg| arg == "--bounded");
    let args = if bounded { &args[1..] } else { args };
    let [package, target, harnesses @ ..] = args else {
        return Err("expected kani [--bounded] PACKAGE lib|tests HARNESS...".into());
    };
    if !matches!(target.as_str(), "lib" | "tests") || harnesses.is_empty() {
        return Err("expected kani [--bounded] PACKAGE lib|tests HARNESS...".into());
    }
    if bounded && harnesses.len() != 1 {
        return Err("bounded Kani runs take exactly one harness".into());
    }
    let root = Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .ok_or("xtask lives in the repository")?;
    let cargo = std::env::var_os("CARGO").unwrap_or_else(|| "cargo".into());
    let memory = if bounded { Gib(4) } else { KANI_MEMORY };
    let mut command = if bounded {
        let mut command = scoped("timeout", memory);
        command.args(["--kill-after=2s", "60s"]).arg(cargo);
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
        Err(format!("Kani run failed: {status}").into())
    }
}
