//! The Lean checks of `cargo xtask verify`, over the package at a root:
//!
//! 1. `lake build libraries executables` writes the package's metadata, and
//!    `lake env` gives Lean's environment;
//! 2. then at once: `lake build --wfail` (every default library: the proofs,
//!    the specs, the translations, the RFC acceptance files and each
//!    library's release theorems, `#rests_on_foundations`; warnings fail the
//!    build, replayed ones included) and the checks of the Lean sources
//!    (`sources`);
//! 3. once the build passes: the environment linters of `EnvLints`
//!    (Batteries' `#lint`: no `axiom` declaration, nothing resting on the
//!    compiler) over every hand-written library, one Lean run each, and, if
//!    the root has them, the fragile-proof lint's tests.

use std::ffi::OsString;
use std::fmt::Write as _;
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

    /// The `lint-sites` check (`lint::check`), once the build passed.
    fn lint_sites(&self, build_passed: bool) -> Outcome {
        const WHAT: &str = "the fragile-proof lint over every hand-written library";
        if !build_passed {
            return self.not_run(
                "lint-sites",
                WHAT,
                "it lints what lake build builds, and lake build failed",
            );
        }
        self.finish(run_here(
            "lint-sites",
            WHAT,
            &self.log("lint-sites"),
            |log| crate::lint::check(self.root, &self.folder.join("lint-sites"), log),
        ))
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

    /// The environment linters over the hand-written libraries: the files
    /// of `env_lint_sources`, each in a Lean run of its own, all at once.
    fn env_lint(&self, environment: &[(OsString, OsString)]) -> Outcome {
        let outcome = run_here(
            "lean-env-lint",
            "#lint only noAxiom noCompilerTrust over the hand-written libraries",
            &self.log("lean-env-lint"),
            |log| {
                let folder = self.folder.join("env-lint");
                fs::create_dir_all(&folder)?;
                let mut files = Vec::new();
                for (name, source) in env_lint_sources(self.root)? {
                    let file = folder.join(format!("{name}.lean"));
                    fs::write(&file, source)?;
                    files.push(file);
                }
                let results: Vec<io::Result<std::process::Output>> = thread::scope(|scope| {
                    let mut runs = Vec::new();
                    for file in &files {
                        runs.push(scope.spawn(move || {
                            Command::new(lean(environment))
                                .current_dir(self.root)
                                .envs(environment.iter().map(|(name, value)| (name, value)))
                                .arg(file)
                                .output()
                        }));
                    }
                    runs.into_iter()
                        .map(|run| run.join().expect("a lint run panicked"))
                        .collect()
                });
                let mut failed = 0;
                for (file, result) in files.iter().zip(results) {
                    let output = result?;
                    log.write_all(&output.stdout)?;
                    log.write_all(&output.stderr)?;
                    if !output.status.success() {
                        failed += 1;
                        writeln!(log, "error: {}: {}", file.display(), output.status)?;
                    }
                }
                writeln!(log, "lean-env-lint: {} runs, {failed} failed", files.len())?;
                Ok((
                    failed == 0,
                    Some(serde_json::json!({ "runs": files.len(), "failed": failed })),
                ))
            },
        );
        self.finish(outcome)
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

/// The Lean files that run the environment linters (`EnvLints`) over the
/// hand-written libraries, one per library, by name: each imports the
/// library's modules and lints the declarations of each top-level name they
/// start with (`#lint ... in <name>`). Libraries cannot share a file:
/// different libraries declare the same names.
fn env_lint_sources(root: &Path) -> io::Result<Vec<(String, String)>> {
    let libraries = crate::libraries::read(root)?;
    let generated = crate::translation_modules(root)?;
    let mut sources = Vec::new();
    for library in libraries.iter().filter(|library| library.default) {
        if library.generated(&generated) {
            continue;
        }
        let mut modules: Vec<String> = crate::libraries::modules(root, &libraries, library)?
            .into_iter()
            .map(|(module, _)| module)
            .collect();
        if modules.is_empty() {
            continue;
        }
        modules.sort();
        sources.push((library.name.clone(), env_lint_source(&modules, &generated)?));
    }
    Ok(sources)
}

/// One file of `env_lint_sources`.
fn env_lint_source(modules: &[String], generated: &[String]) -> io::Result<String> {
    let mut tops: Vec<&str> = modules
        .iter()
        .map(|module| module.split('.').next().unwrap_or(module))
        .collect();
    tops.sort_unstable();
    tops.dedup();
    if let Some(top) = tops.iter().find(|top| {
        generated
            .iter()
            .any(|module| **top == *module || **top == format!("{module}Pz"))
    }) {
        return Err(Error::other(format!(
            "hand-written modules start with {top}, a generated module's name; rename them"
        )));
    }
    let mut source = String::from("import EnvLints\n");
    for module in modules {
        let _ = writeln!(source, "import {module}");
    }
    for top in tops {
        let _ = writeln!(source, "#lint only noAxiom noCompilerTrust in {top}");
    }
    Ok(source)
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
    // The lint plugin first, alone (see `lint::PLUGIN_BUILD`).
    let plugin = lean.lake("lake-plugin", &crate::lint::PLUGIN_BUILD);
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
    // The environment linters and the fragile-proof lint over every
    // hand-written library (counts per library every run, failing only where
    // a library's switch is on) run side by side once the build passes.
    let (env_lint, lint_sites) = thread::scope(|scope| {
        let lint_sites = scope.spawn(|| lean.lint_sites(build_passed));
        let env_lint = match (&environment, build_passed) {
            (Ok(environment), true) => lean.env_lint(environment),
            (Err(why), _) => lean.not_run(
                "lean-env-lint",
                "#lint over the hand-written libraries",
                why,
            ),
            (_, false) => lean.not_run(
                "lean-env-lint",
                "#lint over the hand-written libraries",
                "it lints what lake build builds, and lake build failed",
            ),
        };
        (
            env_lint,
            lint_sites.join().expect("the lint sites check panicked"),
        )
    });
    let mut outcomes = vec![plugin, metadata, build, sources, env_lint, lint_sites];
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
