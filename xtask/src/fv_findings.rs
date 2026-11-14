//! `cargo xtask fv findings [target]...`: runs every saved finding,
//! `fv/findings/<target>/<name>`, through its target on this machine, and
//! says which still break a property and which now hold.
//!
//! A finding is an input on which the code broke its specification. Once
//! the code is fixed the input holds, and the finding can be deleted, or
//! kept among the target's seeds. The command fails while any finding
//! still breaks its target, so a fix shows here as the line going away.

use std::path::{Path, PathBuf};
use std::process::Command;

use crate::Result;

pub fn run(root: &Path, only: &[String]) -> Result {
    let fv = root.join("fv");
    let findings = fv.join("findings");
    let target_dir = std::env::var_os("CARGO_TARGET_DIR")
        .map(PathBuf::from)
        .unwrap_or_else(|| fv.join("target"));
    let mut cases: Vec<(String, PathBuf)> = Vec::new();
    if findings.is_dir() {
        for target in std::fs::read_dir(&findings)? {
            let target = target?.path();
            let Some(name) = target.file_name().and_then(|n| n.to_str()) else {
                continue;
            };
            if !target.is_dir() || (!only.is_empty() && !only.iter().any(|o| o == name)) {
                continue;
            }
            for file in std::fs::read_dir(&target)? {
                cases.push((name.to_string(), file?.path()));
            }
        }
    }
    cases.sort();
    let status = cargo(&fv)
        .args(["build", "--release", "--quiet", "--example", "check"])
        .status()?;
    if !status.success() {
        return Err("the check example does not build".into());
    }
    let (mut broken, mut holds) = (Vec::new(), Vec::new());
    for (target, file) in &cases {
        let one = target_dir.join("fv-finding-one");
        if one.exists() {
            std::fs::remove_dir_all(&one)?;
        }
        std::fs::create_dir_all(one.join(target))?;
        let name = file.file_name().ok_or("a finding has no name")?;
        std::fs::copy(file, one.join(target).join(name))?;
        let out = cargo(&fv)
            .args(["run", "--release", "--quiet", "--example", "check", "--"])
            .arg(&one)
            .arg(target)
            .output()?;
        let shown = format!("{target}/{}", name.to_string_lossy());
        if out.status.success() {
            holds.push(shown);
        } else {
            let why = String::from_utf8_lossy(&out.stderr)
                .lines()
                .skip_while(|l| !l.contains("panicked"))
                .nth(1)
                .unwrap_or("no panic message")
                .to_string();
            broken.push(format!("{shown}: {why}"));
        }
    }
    println!(
        "{} findings: {} still break their target, {} now hold",
        cases.len(),
        broken.len(),
        holds.len()
    );
    for b in &broken {
        println!("  breaks  {b}");
    }
    for h in &holds {
        println!("  holds   {h}");
    }
    if broken.is_empty() {
        Ok(())
    } else {
        Err("some findings still break their targets".into())
    }
}

fn cargo(fv: &Path) -> Command {
    let mut c = Command::new("cargo");
    c.current_dir(fv)
        .env_remove("RUSTUP_TOOLCHAIN")
        .env_remove("CARGO")
        .env_remove("RUSTC")
        .env_remove("RUSTFLAGS");
    c
}
