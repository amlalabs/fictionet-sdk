//! The Lean checks of `cargo xtask verify`, over the package at a root:
//!
//! 1. `lake build libraries executables` writes the package's metadata, and
//!    `lake env` gives Lean's environment;
//! 2. then at once: `lake build --wfail` (every default library: the proofs,
//!    the specs, the translations, the RFC acceptance files and each
//!    library's release theorems, `#rests_on_foundations`; warnings fail the
//!    build, replayed ones included) and the checks of the Lean sources
//!    (`sources`);
//! 3. once the build passes, if the root has them, the fragile-proof lint's
//!    tests.

use std::ffi::OsString;
use std::fs;
use std::io::{self, Error, Write};
use std::path::{Path, PathBuf};
use std::process::Command;
use std::thread;

use crate::sources::Tree;
use crate::verify::{Outcome, run, run_here};

/// Lean's environment, as `lake env` sets it.
type Environment = Vec<(OsString, OsString)>;

/// The variables `lake env` sets, from its output.
fn lake_environment(root: &Path, lake: &Path, log: &Path) -> io::Result<Environment> {
    let output = Command::new(lake).current_dir(root).arg("env").output()?;
    fs::write(log, [&output.stdout[..], &output.stderr[..]].concat())?;
    if !output.status.success() {
        return Err(Error::other(format!("lake env: {}", output.status)));
    }
    Ok(String::from_utf8_lossy(&output.stdout)
        .lines()
        .filter_map(|line| line.split_once('='))
        .map(|(name, value)| (OsString::from(name), OsString::from(value)))
        .collect())
}

/// Lean, as `lake env` names it.
fn lean(environment: &[(OsString, OsString)]) -> PathBuf {
    environment
        .iter()
        .find(|(name, _)| name == "LEAN")
        .map_or_else(|| PathBuf::from("lean"), |(_, value)| PathBuf::from(value))
}

/// What the Lean checks share: the package, Lake, the logs' folder and who
/// hears each outcome.
struct Lean<'a> {
    root: &'a Path,
    lake: &'a Path,
    folder: &'a Path,
    skip: &'a [PathBuf],
    report: &'a (dyn Fn(&Outcome) + Sync),
}

impl Lean<'_> {
    fn finish(&self, outcome: Outcome) -> Outcome {
        (self.report)(&outcome);
        outcome
    }

    fn log(&self, name: &str) -> PathBuf {
        self.folder.join(format!("{name}.log"))
    }

    fn lake(&self, name: &'static str, arguments: &[&str]) -> Outcome {
        self.finish(run(
            name,
            Command::new(self.lake)
                .current_dir(self.root)
                .args(arguments),
            &self.log(name),
        ))
    }

    fn not_run(&self, name: &'static str, command: &str, why: &str) -> Outcome {
        self.finish(Outcome::not_run(
            name,
            command.to_owned(),
            &self.log(name),
            why.to_owned(),
        ))
    }

    /// The checks of the Lean sources.
    fn sources(&self, environment: &[(OsString, OsString)]) -> Outcome {
        let outcome = run_here(
            "lean-sources",
            "the checks of the Lean sources",
            &self.log("lean-sources"),
            |log| {
                let tree = Tree::read(self.root, self.skip, &lean(environment), environment)?;
                let problems = tree.problems();
                for problem in &problems {
                    writeln!(log, "error: {problem}")?;
                }
                let (files, modules) = tree.counts();
                writeln!(
                    log,
                    "lean sources: {files} Lean files, {modules} modules built, {} problems",
                    problems.len()
                )?;
                Ok((
                    problems.is_empty(),
                    Some(serde_json::json!({ "files": files, "modules_built": modules })),
                ))
            },
        );
        self.finish(outcome)
    }
}

/// Runs the Lean checks of the package at `root` with `lake`, logs in
/// `folder`, leaving `skip` out of the source checks; `report` hears each
/// outcome as it comes.
pub fn check(
    root: &Path,
    lake: &Path,
    folder: &Path,
    skip: &[PathBuf],
    report: &(dyn Fn(&Outcome) + Sync),
) -> Vec<Outcome> {
    let lean = Lean {
        root,
        lake,
        folder,
        skip,
        report,
    };
    let metadata = lean.lake("lake-metadata", &["build", "libraries", "executables"]);
    let environment = if metadata.passed() {
        lake_environment(root, lake, &lean.log("lake-env")).map_err(|error| error.to_string())
    } else {
        Err(format!(
            "the package's metadata did not build; log: {}",
            metadata.log.display()
        ))
    };
    let (build, sources) = thread::scope(|scope| {
        let build = scope.spawn(|| lean.lake("lake-build", &["build", "--wfail"]));
        let sources = match &environment {
            Ok(environment) => lean.sources(environment),
            Err(why) => lean.not_run("lean-sources", "the checks of the Lean sources", why),
        };
        (build.join().expect("the Lake build panicked"), sources)
    });
    let build_passed = build.passed();
    let mut outcomes = vec![metadata, build, sources];
    if root.join(crate::lint::TESTS).is_dir() {
        outcomes.push(if build_passed {
            lean.finish(run_here(
                "lint-test",
                "cargo xtask lint test",
                &lean.log("lint-test"),
                |log| crate::lint::test(root, log).map(|()| (true, None)),
            ))
        } else {
            lean.not_run(
                "lint-test",
                "cargo xtask lint test",
                "it builds on what lake build builds, and lake build failed",
            )
        });
    }
    outcomes
}
