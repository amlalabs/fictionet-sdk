//! Runs the pinned Verus release against the shipping containers, budgets and world.

use std::collections::{BTreeMap, BTreeSet};
use std::io::{BufRead, BufReader, Write};
use std::path::{Path, PathBuf};
use std::process::{Command, ExitStatus, Stdio};
use std::time::Instant;

use crate::Result;
use crate::work_slice::{Gib, scoped};

mod trust;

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
    /// checks the indexed arena, which keeps its values in an arena, and the
    /// paired arena, which keeps its values in an indexed arena and an arena.
    fn also(self) -> &'static [&'static str] {
        match self {
            Self::Arena => &[
                "store::indexed",
                "store::fixed::indexed",
                "store::grown::indexed",
                "store::paired",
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
            Self::World | Self::Budget => "fictionet-world",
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
        // A build Cargo finds fresh runs no Verus at all, so every run
        // starts by cleaning the checked packages out of the selection's
        // own build directory, and out of the one Cargo Verus keeps inside
        // it for focus mode.
        let built = target.join(subject.cfg());
        for directory in [built.join("verus-partial"), built] {
            let mut clean = Command::new("cargo");
            clean
                .env("RUSTUP_TOOLCHAIN", TOOLCHAIN)
                .env("CARGO_TARGET_DIR", directory)
                .current_dir(root)
                .args(["clean", "--quiet", "-p", "fictionet-buf"]);
            if subject.package() != "fictionet-buf" {
                clean.args(["-p", subject.package()]);
            }
            if !clean.status()?.success() {
                return Err(format!("could not clean the {selection} build directory").into());
            }
        }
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
        let run = forwarded(&mut command);
        println!(
            "Verus {selection} ({module}) elapsed: {:.3}s",
            started.elapsed().as_secs_f64()
        );
        match run {
            Ok((status, results)) => {
                for result in &results {
                    println!("Verus {selection} ({module}): {result}");
                }
                if status.success() && results.is_empty() {
                    eprintln!("Verus {selection} ({module}) reported no results");
                    failed = true;
                } else if status.success() {
                    println!("Verus {selection} ({module}): {status}");
                } else {
                    eprintln!("Verus {selection} ({module}): {status}");
                    failed = true;
                }
            }
            Err(error) => {
                eprintln!("Verus {selection} ({module}) could not start: {error}");
                failed = true;
            }
        }
        report_trust(root, subject)?;
    }
    if failed {
        Err("Verus did not verify every requested module".into())
    } else {
        Ok(())
    }
}

/// Runs `command` with its output passed through as it comes, and returns
/// how it ended with Verus's lines of results: one for each crate it
/// verified, with the count of verified items and of errors.
fn forwarded(command: &mut Command) -> std::io::Result<(ExitStatus, Vec<String>)> {
    let mut child = command
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()?;
    let stdout = child.stdout.take().expect("stdout is piped");
    let stderr = child.stderr.take().expect("stderr is piped");
    let errors = std::thread::spawn(move || pass_through(stderr, std::io::stderr()));
    let mut results = pass_through(stdout, std::io::stdout());
    results.extend(errors.join().expect("the stderr reader does not panic"));
    Ok((child.wait()?, results))
}

/// Copies lines from `from` to `to`, and returns those that give Verus's
/// results.
fn pass_through(from: impl std::io::Read, mut to: impl Write) -> Vec<String> {
    let mut results = Vec::new();
    for line in BufReader::new(from).lines() {
        let Ok(line) = line else { break };
        // A closed terminal leaves nothing to show the line on.
        let _ = writeln!(to, "{line}");
        if let Some(result) = line.strip_prefix("verification results::") {
            results.push(result.trim().to_owned());
        }
    }
    results
}

/// Prints what the selection rests on without proof, and what it leaves
/// out, as the sources it compiles say.
fn report_trust(root: &Path, subject: Subject) -> Result {
    let mut roots = vec![root.join("buf/src/lib.rs")];
    let mut packages = vec!["fictionet-buf"];
    if subject.package() == "fictionet-world" {
        roots.push(root.join("world/src/lib.rs"));
        packages.push("fictionet-world");
    }
    let mut cfgs = vec![
        "verus_keep_ghost".to_owned(),
        "debug_assertions".to_owned(),
        "verus_store".to_owned(),
        subject.cfg().to_owned(),
    ];
    cfgs.extend(subject.under().iter().map(|cfg| (*cfg).to_owned()));
    // Cargo Verus builds for the host, with each package's default
    // features.
    cfgs.push(format!("target_arch=\"{}\"", std::env::consts::ARCH));
    cfgs.push(format!("target_os=\"{}\"", std::env::consts::OS));
    for feature in default_features(root, &packages)? {
        cfgs.push(format!("feature=\"{feature}\""));
    }
    let cfgs: Vec<&str> = cfgs.iter().map(String::as_str).collect();
    let items = trust::scan(root, &roots, &cfgs)?;
    let selection = subject.cfg();
    let (trusted, left_out): (Vec<_>, Vec<_>) =
        items.into_iter().partition(|item| item.kind.trusted());
    println!(
        "Verus {selection} rests on {} trusted items:",
        trusted.len()
    );
    for item in &trusted {
        println!(
            "  {}: {} ({}:{})",
            item.kind,
            item.name,
            item.file.display(),
            item.line
        );
    }
    println!(
        "Verus {selection} leaves out {} items, which have no contract and which verified code cannot call:",
        left_out.len()
    );
    for item in &left_out {
        println!("  {} ({}:{})", item.name, item.file.display(), item.line);
    }
    Ok(())
}

/// The features a build of `packages` with their default features turns
/// on: `default`'s, and every feature those turn on in turn.
fn default_features(root: &Path, packages: &[&str]) -> Result<BTreeSet<String>> {
    #[derive(serde::Deserialize)]
    struct Metadata {
        packages: Vec<Package>,
    }
    #[derive(serde::Deserialize)]
    struct Package {
        name: String,
        features: BTreeMap<String, Vec<String>>,
    }
    let metadata: Metadata = crate::workspace_metadata(root)?;
    let mut on = BTreeSet::new();
    for package in metadata.packages {
        if !packages.contains(&package.name.as_str()) {
            continue;
        }
        // A name that is not one of the package's features, such as
        // `dep:name` or `crate/feature`, turns on none of its own.
        let mut next: Vec<&String> = package
            .features
            .get("default")
            .into_iter()
            .flatten()
            .collect();
        while let Some(feature) = next.pop() {
            if let Some(turned_on) = package.features.get(feature)
                && on.insert(feature.clone())
            {
                next.extend(turned_on);
            }
        }
    }
    Ok(on)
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
