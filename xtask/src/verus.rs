//! Runs the pinned Verus release against the shipping world and budget code.

use std::path::{Path, PathBuf};
use std::time::Instant;

use crate::Result;
use crate::work_slice::{Gib, scoped};

const VERSION: &str = "0.2026.11.02.8bf68ee";
const TOOLCHAIN: &str = "1.99.1";

#[derive(Clone, Copy)]
enum Subject {
    World,
    Budget,
}

impl Subject {
    fn module(self) -> &'static str {
        match self {
            Self::World => "world",
            Self::Budget => "world::budget",
        }
    }

    fn cfg(self) -> &'static str {
        match self {
            Self::World => "verus_world",
            Self::Budget => "verus_budget",
        }
    }
}

pub fn run(args: &[String]) -> Result {
    let subjects: &[Subject] = match args {
        [] => &[Subject::World, Subject::Budget],
        [subject] if subject == "world" => &[Subject::World],
        [subject] if subject == "budget" => &[Subject::Budget],
        _ => return Err("expected cargo xtask verus [world|budget]".into()),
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
        let started = Instant::now();
        println!("Verifying {module}");
        let status = scoped(install.join("cargo-verus"), Gib(16))
            .env("RUSTUP_TOOLCHAIN", TOOLCHAIN)
            .env("CARGO_BUILD_JOBS", "8")
            .env("CARGO_TARGET_DIR", &target)
            .env("TMPDIR", &temporary)
            .env("PATH", &path)
            .current_dir(root)
            .args([
                "focus",
                "-p",
                "fictionet",
                "--fwd-verus-args-to",
                "roots",
                "--lib",
                "--",
            ])
            .args([
                "--verify-module",
                module,
                "--num-threads",
                "8",
                "--time",
                "--cfg",
                subject.cfg(),
                "--extern",
            ])
            .arg(format!("vstd={}", install.join("libvstd.rlib").display()))
            .arg("-L")
            .arg(format!("dependency={}", install.display()))
            .arg("--import")
            .arg(format!("vstd={}", install.join("vstd.vir").display()))
            .status();
        println!(
            "Verus {module} elapsed: {:.3}s",
            started.elapsed().as_secs_f64()
        );
        match status {
            Ok(status) if status.success() => println!("Verus {module}: {status}"),
            Ok(status) => {
                eprintln!("Verus {module}: {status}");
                failed = true;
            }
            Err(error) => {
                eprintln!("Verus {module} could not start: {error}");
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
