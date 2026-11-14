//! Runs the pinned Verus release against the shipping containers, budgets and world.

use std::path::{Path, PathBuf};
use std::time::Instant;

use crate::Result;
use crate::work_slice::{Gib, scoped};

const VERSION: &str = "0.2026.11.02.8bf68ee";
const TOOLCHAIN: &str = "1.99.1";

#[derive(Clone, Copy)]
enum Subject {
    Store,
    Fixed,
    Arena,
    World,
    Budget,
}

impl Subject {
    fn module(self) -> &'static str {
        match self {
            Self::Store => "store",
            Self::Fixed => "store::fixed",
            Self::Arena => "arena",
            Self::World => "world",
            Self::Budget => "world::budget",
        }
    }

    fn cfg(self) -> &'static str {
        match self {
            Self::Store => "verus_store",
            Self::Fixed => "verus_fixed",
            Self::Arena => "verus_arena",
            Self::World => "verus_world",
            Self::Budget => "verus_budget",
        }
    }

    /// Further modules a focused selection checks: the arena selection also
    /// checks the indexed arena, which keeps its values in an arena.
    fn also(self) -> &'static [&'static str] {
        match self {
            Self::Arena => &[
                "store::indexed",
                "store::fixed::indexed",
                "store::grown::indexed",
            ],
            Self::Store | Self::Fixed | Self::World | Self::Budget => &[],
        }
    }

    /// Whether the selection verifies the containers it uses and imports
    /// their proofs, instead of focusing on one module of one crate.
    fn imports(self) -> bool {
        matches!(self, Self::World | Self::Budget)
    }

    /// The other selections whose annotations this one rests on: the world
    /// calls the budget tree, and both read the arena.
    fn under(self) -> &'static [&'static str] {
        match self {
            Self::World => &["verus_arena", "verus_budget"],
            Self::Budget => &["verus_arena"],
            Self::Store | Self::Fixed | Self::Arena => &[],
        }
    }

    fn package(self) -> &'static str {
        match self {
            Self::Store | Self::Fixed | Self::Arena => "fictionet-buf",
            Self::World | Self::Budget => "fictionet",
        }
    }
}

pub fn run(args: &[String]) -> Result {
    let subjects: &[Subject] = match args {
        [] => &[
            Subject::Store,
            Subject::Fixed,
            Subject::Arena,
            Subject::Budget,
            Subject::World,
        ],
        [subject] if subject == "store" => &[Subject::Store],
        [subject] if subject == "fixed" => &[Subject::Fixed],
        [subject] if subject == "arena" => &[Subject::Arena],
        [subject] if subject == "world" => &[Subject::World],
        [subject] if subject == "budget" => &[Subject::Budget],
        _ => {
            return Err("expected cargo xtask verus [store|fixed|arena|budget|world]".into());
        }
    };
    let root = Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .ok_or("xtask has no workspace parent")?;
    let verus = executable()?;
    let install = verus.parent().ok_or("VERUS_PATH has no parent directory")?;
    let target = crate::target_dir(root);
    let temporary = target.join("verus-tmp");
    std::fs::create_dir_all(&temporary)?;
    let version = scoped(&verus, Gib(16))
        .env("RUSTUP_TOOLCHAIN", TOOLCHAIN)
        .arg("--version")
        .output()?;
    let printed = String::from_utf8_lossy(&version.stdout);
    if !version.status.success()
        || !printed
            .lines()
            .any(|line| line.trim() == format!("Version: {VERSION}"))
    {
        return Err(format!(
            "expected Verus {VERSION} at {}; version command returned {}: {}{}",
            verus.display(),
            version.status,
            printed,
            String::from_utf8_lossy(&version.stderr)
        )
        .into());
    }
    print!("{printed}");
    let mut paths = vec![install.to_path_buf()];
    if let Some(path) = std::env::var_os("PATH") {
        paths.extend(std::env::split_paths(&path));
    }
    let path = std::env::join_paths(paths)?;
    let mut failed = false;
    for &subject in subjects {
        let module = subject.module();
        let selection = subject.cfg();
        let started = Instant::now();
        println!("Verifying {module} with {selection}");
        let mut command = scoped(install.join("cargo-verus"), Gib(16));
        command
            .env("RUSTUP_TOOLCHAIN", TOOLCHAIN)
            .env("CARGO_BUILD_JOBS", "8")
            .env("CARGO_INCREMENTAL", "0")
            .env("CARGO_TARGET_DIR", target.join(subject.cfg()))
            .env("TMPDIR", &temporary)
            .env("PATH", &path)
            .current_dir(root)
            .args([
                if subject.imports() { "verify" } else { "focus" },
                "-p",
                subject.package(),
                "--fwd-verus-args-to",
                if subject.imports() { "all" } else { "roots" },
                "--lib",
                "--",
            ])
            .args([
                "--num-threads",
                "8",
                "--time",
                "--cfg",
                subject.cfg(),
                "--cfg",
                "verus_store",
                "--extern",
            ])
            .arg(format!("vstd={}", install.join("libvstd.rlib").display()))
            .arg("-L")
            .arg(format!("dependency={}", install.display()))
            .arg("--import")
            .arg(format!("vstd={}", install.join("vstd.vir").display()));
        if subject.imports() {
            for &cfg in subject.under() {
                command.args(["--cfg", cfg]);
            }
            let mut flags = match std::env::var("CARGO_ENCODED_RUSTFLAGS") {
                Ok(flags) => flags
                    .split('\u{1f}')
                    .filter(|flag| !flag.is_empty())
                    .map(str::to_owned)
                    .collect::<Vec<_>>(),
                Err(_) => std::env::var("RUSTFLAGS")
                    .unwrap_or_default()
                    .split_whitespace()
                    .map(str::to_owned)
                    .collect(),
            };
            flags.extend(["-L".to_owned(), format!("dependency={}", install.display())]);
            command.env("CARGO_ENCODED_RUSTFLAGS", flags.join("\u{1f}"));
        } else {
            command.args(["--verify-module", module]);
            for &also in subject.also() {
                command.args(["--verify-module", also]);
            }
        }
        let status = command.status();
        println!(
            "Verus {selection} ({module}) elapsed: {:.3}s",
            started.elapsed().as_secs_f64()
        );
        match status {
            Ok(status) if status.success() => println!("Verus {selection} ({module}): {status}"),
            Ok(status) => {
                eprintln!("Verus {selection} ({module}): {status}");
                failed = true;
            }
            Err(error) => {
                eprintln!("Verus {selection} ({module}) could not start: {error}");
                failed = true;
            }
        }
    }
    if failed {
        Err("Verus did not verify every requested module".into())
    } else {
        Ok(())
    }
}

fn executable() -> Result<PathBuf> {
    if let Some(path) = std::env::var_os("VERUS_PATH") {
        return Ok(std::fs::canonicalize(path)?);
    }
    let home = std::env::var_os("HOME").ok_or("HOME is unset; set VERUS_PATH")?;
    Ok(PathBuf::from(home)
        .join("tools/verus")
        .join(VERSION)
        .join("verus-x86-linux/verus"))
}
