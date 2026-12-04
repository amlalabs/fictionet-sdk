//! `cargo xtask mutants`: seeded mutants of the shipped Rust, each refuted
//! by the theorems it names. See `tools/xtask/mutants/README.md`.

use std::collections::{BTreeMap, BTreeSet};
use std::ffi::OsString;
use std::fmt::Write as _;
use std::fs;
use std::io::{self, Error, Write};
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::sync::{Mutex, PoisonError};
use std::thread;

use crate::{git, lake, module, translations};

/// The axioms a theorem may rest on: Lean's foundations.
const FOUNDATIONS: [&str; 3] = ["propext", "Classical.choice", "Quot.sound"];

/// The marker lines of the closure report (`tools/lean/mutants/Closure.lean`).
const THEOREM_LINE: &str = "MUTANTS-THEOREM\t";
const RANGES_LINE: &str = "MUTANTS-RANGES\t";
const END_LINE: &str = "MUTANTS-END\t";

/// One seeded mutant: a patch file in `tools/xtask/mutants/` and its header.
struct Mutant {
    /// The file name without `.patch`.
    id: String,
    /// The RFC rule the patch breaks.
    rule: String,
    /// An input the theorems' hypotheses allow on which the mutant breaks
    /// the rule, so the statement of a theorem is false for the mutant.
    /// Without one, a proof that breaks shows only that it depended on the
    /// code's text.
    counterexample: Option<String>,
    /// The translated crate the patch changes, as `cargo xtask aeneas` names it.
    krate: String,
    /// Further crates to translate again (crates whose translation the patch
    /// changes through the first one).
    also: Vec<String>,
    /// The Lean packages to build, relative to the workspace root.
    packages: Vec<String>,
    /// The theorems that must fail, fully qualified.
    theorems: Vec<String>,
    /// The patch file.
    patch: PathBuf,
}

/// Where and how a run builds.
struct Run {
    root: PathBuf,
    base: String,
    work: PathBuf,
    logs: PathBuf,
    cargo: Option<Vec<String>>,
    lake: Option<Vec<String>>,
    /// How many worktrees build mutants at once; each takes the next
    /// mutant when it is done with one.
    trees: usize,
}

/// The command line of `cargo xtask mutants`.
#[derive(Default)]
struct Options {
    base: Option<String>,
    work: Option<PathBuf>,
    keep: bool,
    trees: Option<usize>,
    chosen: BTreeSet<String>,
    help: bool,
}

fn options(mut arguments: impl Iterator<Item = OsString>) -> io::Result<Options> {
    let mut options = Options::default();
    while let Some(argument) = arguments.next() {
        match argument.to_str() {
            Some("--base") => {
                options.base = Some(string(arguments.next(), "--base needs a revision")?);
            }
            Some("--work") => {
                options.work = Some(string(arguments.next(), "--work needs a folder")?.into());
            }
            Some("--keep") => options.keep = true,
            Some("--trees") => {
                let count = string(arguments.next(), "--trees needs a number")?;
                options.trees = Some(
                    count
                        .parse::<usize>()
                        .ok()
                        .filter(|&n| n > 0)
                        .ok_or_else(|| Error::other("--trees needs a positive number"))?,
                );
            }
            Some("--help" | "-h") => options.help = true,
            Some(id) if !id.starts_with('-') => {
                options.chosen.insert(id.to_owned());
            }
            _ => {
                return Err(Error::other(format!(
                    "unknown argument {}",
                    argument.display()
                )));
            }
        }
    }
    Ok(options)
}

/// `cargo xtask mutants`, with the arguments after the subcommand.
pub fn command(root: &Path, arguments: impl Iterator<Item = OsString>) -> io::Result<()> {
    let options = options(arguments)?;
    if options.help {
        return crate::help();
    }
    let mut mutants = read_mutants(root)?;
    if !options.chosen.is_empty() {
        for id in &options.chosen {
            if !mutants.iter().any(|mutant| &mutant.id == id) {
                return Err(Error::other(format!(
                    "no mutant {id} in tools/xtask/mutants"
                )));
            }
        }
        mutants.retain(|mutant| options.chosen.contains(&mutant.id));
    }
    let work = match options.work {
        Some(work) => work,
        None => crate::target()?.join("mutants"),
    };
    let work = std::path::absolute(work)?;
    let base = options.base.as_deref().unwrap_or("HEAD");
    let run = Run {
        root: root.to_owned(),
        base: git(
            root,
            &["rev-parse", "--verify", &format!("{base}^{{commit}}")],
            None,
        )?,
        logs: work.join("logs"),
        work,
        cargo: runner("XTASK_MUTANTS_CARGO"),
        lake: runner("XTASK_MUTANTS_LAKE"),
        trees: options
            .trees
            .unwrap_or(mutants.len())
            .clamp(1, mutants.len().max(1)),
    };
    fs::create_dir_all(&run.logs)?;
    let outcome = run_all(&run, &mutants);
    if !options.keep {
        remove_worktree(&run, &run.work.join("baseline"))?;
        for tree in 0..run.trees {
            remove_worktree(&run, &run.work.join(format!("tree-{tree}")))?;
        }
    }
    outcome
}

fn string(value: Option<OsString>, missing: &str) -> io::Result<String> {
    value
        .and_then(|value| value.into_string().ok())
        .ok_or_else(|| Error::other(missing.to_owned()))
}

/// A runner command from the environment, split on whitespace.
fn runner(variable: &str) -> Option<Vec<String>> {
    let words: Vec<String> = std::env::var(variable)
        .ok()?
        .split_whitespace()
        .map(str::to_owned)
        .collect();
    (!words.is_empty()).then_some(words)
}

/// Every `tools/xtask/mutants/*.patch`, in name order, with its header read.
fn read_mutants(root: &Path) -> io::Result<Vec<Mutant>> {
    let folder = root.join("tools/xtask/mutants");
    let mut files: Vec<PathBuf> = fs::read_dir(&folder)?
        .map(|entry| entry.map(|entry| entry.path()))
        .collect::<io::Result<_>>()?;
    files.retain(|file| {
        file.extension()
            .is_some_and(|extension| extension == "patch")
    });
    files.sort();
    let known: Vec<String> = translations(root)?.into_iter().map(|t| t.name).collect();
    files
        .iter()
        .map(|file| read_mutant(root, file, &known))
        .collect()
}

fn read_mutant(root: &Path, file: &Path, known: &[String]) -> io::Result<Mutant> {
    let text = fs::read_to_string(file)?;
    let id = file
        .file_stem()
        .and_then(|stem| stem.to_str())
        .ok_or_else(|| Error::other(format!("{}: bad name", file.display())))?
        .to_owned();
    let mut fields: BTreeMap<&str, Vec<String>> = BTreeMap::new();
    for line in text
        .lines()
        .take_while(|line| !line.starts_with("diff --git"))
    {
        if let Some((key, value)) = line.split_once(": ") {
            fields
                .entry(key.trim())
                .or_default()
                .push(value.trim().to_owned());
        }
    }
    let bad = |what: &str| Error::other(format!("{}: {what}", file.display()));
    let one = |key: &str| -> io::Result<String> {
        match fields.get(key).map(Vec::as_slice) {
            Some([value]) => Ok(value.clone()),
            _ => Err(bad(&format!("needs exactly one `{key}:` line"))),
        }
    };
    let many = |key: &str| fields.get(key).cloned().unwrap_or_default();
    let mutant = Mutant {
        rule: one("rule")?,
        counterexample: fields
            .get("counterexample")
            .and_then(|values| values.first().cloned()),
        krate: one("crate")?,
        also: many("translate"),
        packages: many("package"),
        theorems: many("theorem"),
        patch: file.to_owned(),
        id,
    };
    for name in std::iter::once(&mutant.krate).chain(&mutant.also) {
        if !known.contains(name) {
            return Err(bad(&format!("{name} is not a translated crate")));
        }
    }
    if mutant.packages.is_empty() || mutant.theorems.is_empty() {
        return Err(bad("needs at least one `package:` and one `theorem:` line"));
    }
    for package in &mutant.packages {
        if !root.join(package).join("lakefile.lean").is_file() {
            return Err(bad(&format!("{package} is not a Lean package")));
        }
    }
    if !text.contains("\ndiff --git ") {
        return Err(bad("holds no patch"));
    }
    Ok(mutant)
}

/// What a mutant came to.
enum Verdict {
    /// Every theorem named failed, or at least one did: the theorems and the
    /// Lean error inside each one's proof.
    Killed(Vec<(String, String)>),
    /// A named theorem's proof breaks, but the mutant names no input on
    /// which its statement is false: the hypotheses may exclude every
    /// input where the rule breaks, so the break may be the proof's
    /// dependence on the code's text, not a refutation.
    Broken(Vec<(String, String)>),
    /// The proofs of every theorem named still build.
    Survived,
    /// The patch does not apply, compile, translate, or elaborate as Lean,
    /// or it leaves the translation as it was.
    Invalid(String),
    /// A theorem's module was not built (an error outside its proof stopped
    /// the build first), and no theorem failed.
    Inconclusive(String),
}

/// The unmutated tree's report: each theorem's module, axioms and closure.
#[derive(Default)]
struct Baseline {
    /// Theorem to its module and axioms.
    theorems: BTreeMap<String, Head>,
    /// Theorem to the declarations of its closure.
    closure: BTreeMap<String, Vec<Declaration>>,
}

/// A theorem's module and the axioms it rests on.
type Head = (String, Vec<String>);

/// Source lines of a closure: a module, and the first and last line of one
/// of its declarations.
type Declaration = (String, u32, u32);

fn run_all(run: &Run, mutants: &[Mutant]) -> io::Result<()> {
    let baseline_tree = run.work.join("baseline");
    make_worktree(run, &baseline_tree)?;
    writeln!(
        io::stdout().lock(),
        "mutants: base {}, {} mutants in {} worktrees, logs in {}",
        run.base,
        mutants.len(),
        run.trees,
        run.logs.display()
    )?;
    let next = Mutex::new(0_usize);
    let done: Mutex<Vec<Option<io::Result<Outcome>>>> =
        Mutex::new(mutants.iter().map(|_| None).collect());
    let baseline = thread::scope(|scope| {
        let baseline = scope.spawn(|| baseline(run, &baseline_tree, mutants));
        for tree in 0..run.trees {
            let (next, done) = (&next, &done);
            scope.spawn(move || {
                let tree = run.work.join(format!("tree-{tree}"));
                loop {
                    let index = {
                        let mut next = next.lock().unwrap_or_else(PoisonError::into_inner);
                        *next += 1;
                        *next - 1
                    };
                    let Some(mutant) = mutants.get(index) else {
                        return;
                    };
                    let outcome =
                        make_worktree(run, &tree).and_then(|()| mutate(run, mutant, &tree));
                    done.lock().unwrap_or_else(PoisonError::into_inner)[index] = Some(outcome);
                }
            });
        }
        baseline
            .join()
            .unwrap_or_else(|_| Err(Error::other("the baseline's thread panicked")))
    });
    let outcomes = done
        .into_inner()
        .unwrap_or_else(PoisonError::into_inner)
        .into_iter()
        .map(|outcome| outcome.unwrap_or_else(|| Err(Error::other("its thread stopped"))))
        .collect();
    report(run, mutants, &baseline?, outcomes)
}

/// Judges each mutant, prints the table and writes it to `results.md`.
fn report(
    run: &Run,
    mutants: &[Mutant],
    baseline: &Baseline,
    outcomes: Vec<io::Result<Outcome>>,
) -> io::Result<()> {
    let mut table = String::from(
        "| Mutant | Crate | Rule broken | Counterexample | Theorems | Result |\n| --- | --- | --- | --- | --- | --- |\n",
    );
    let mut killed = 0;
    for (mutant, outcome) in mutants.iter().zip(outcomes) {
        let verdict = match outcome {
            Ok(outcome) => judge(run, mutant, baseline, &outcome),
            Err(error) => Verdict::Invalid(format!("the harness could not run it: {error}")),
        };
        killed += usize::from(matches!(verdict, Verdict::Killed(_)));
        let _ = writeln!(
            table,
            "| `{}` | {} | {} | {} | {} | {} |",
            mutant.id,
            mutant.krate,
            mutant.rule.replace('|', "\\|"),
            mutant
                .counterexample
                .as_deref()
                .unwrap_or("none named")
                .replace('|', "\\|"),
            mutant
                .theorems
                .iter()
                .map(|t| format!("`{t}`"))
                .collect::<Vec<_>>()
                .join(", "),
            describe(&verdict).replace('|', "\\|").replace('\n', " "),
        );
    }
    let results = run.work.join("results.md");
    fs::write(&results, format!("Base {}\n\n{table}", run.base))?;
    writeln!(
        io::stdout().lock(),
        "{table}\nmutants: {killed} of {} killed; table in {}",
        mutants.len(),
        results.display()
    )?;
    if killed == mutants.len() {
        Ok(())
    } else {
        Err(Error::other(format!(
            "{} of {} mutants were not killed",
            mutants.len() - killed,
            mutants.len()
        )))
    }
}

fn describe(verdict: &Verdict) -> String {
    match verdict {
        Verdict::Killed(by) => {
            let parts: Vec<String> = by
                .iter()
                .map(|(theorem, error)| format!("`{theorem}` ({error})"))
                .collect();
            format!("killed by {}", parts.join("; "))
        }
        Verdict::Broken(by) => {
            let parts: Vec<String> = by
                .iter()
                .map(|(theorem, error)| format!("`{theorem}` ({error})"))
                .collect();
            format!(
                "not refuted: the mutant names no counterexample, and the proof breaks in {}",
                parts.join("; ")
            )
        }
        Verdict::Survived => "survived: every named theorem's proof still builds".to_owned(),
        Verdict::Invalid(why) => format!("invalid: {why}"),
        Verdict::Inconclusive(why) => format!("inconclusive: {why}"),
    }
}

/// Git's worktree commands, one at a time: concurrent ones race on the
/// repository's worktree list.
static WORKTREES: Mutex<()> = Mutex::new(());

/// A fresh detached worktree of the base commit at `tree`.
fn make_worktree(run: &Run, tree: &Path) -> io::Result<()> {
    remove_worktree(run, tree)?;
    let _turn = WORKTREES.lock().unwrap_or_else(PoisonError::into_inner);
    let path = tree
        .to_str()
        .ok_or_else(|| Error::other("worktree path is not UTF-8"))?;
    git(
        &run.root,
        &["worktree", "add", "--quiet", "--detach", path, &run.base],
        None,
    )
    .map(|_| ())
}

fn remove_worktree(run: &Run, tree: &Path) -> io::Result<()> {
    let _turn = WORKTREES.lock().unwrap_or_else(PoisonError::into_inner);
    if tree.exists() {
        let path = tree
            .to_str()
            .ok_or_else(|| Error::other("worktree path is not UTF-8"))?;
        git(&run.root, &["worktree", "remove", "--force", path], None)?;
    }
    git(&run.root, &["worktree", "prune"], None).map(|_| ())
}

/// Runs a command with its output in `log`; whether it succeeded.
fn logged(command: &mut Command, log: &Path) -> io::Result<bool> {
    let file = fs::File::create(log)?;
    let status = command
        .stdin(Stdio::null())
        .stdout(file.try_clone()?)
        .stderr(file)
        .status()?;
    Ok(status.success())
}

/// `cargo <arguments>` in the tree, through the cargo runner when one is set.
fn cargo(run: &Run, tree: &Path, arguments: &[&str], log: &Path) -> io::Result<bool> {
    let mut command = if let Some(words) = &run.cargo {
        let mut command = Command::new(&words[0]);
        command.args(&words[1..]).arg(tree);
        command
    } else {
        let mut command = Command::new("cargo");
        command
            .current_dir(tree)
            .env("CARGO_TARGET_DIR", run.work.join("target"));
        command
    };
    command.args(arguments);
    logged(&mut command, log)
}

/// Builds the Lean packages in the tree and checks their RFC acceptance
/// files, through the Lake runner when one is set.
fn lake_build(run: &Run, tree: &Path, packages: &[String], log: &Path) -> io::Result<bool> {
    if let Some(words) = &run.lake {
        let mut command = Command::new(&words[0]);
        command.args(&words[1..]).arg(tree).args(packages);
        return logged(&mut command, log);
    }
    let script = format!(
        "set -o pipefail; for p in \"$@\"; do (cd \"$p\" && \"{}\" build --wfail && bash \"$0/tools/lean/acceptance/acceptance.sh\") || exit 1; done",
        lake().display()
    );
    let mut command = Command::new("bash");
    command
        .current_dir(tree)
        .arg("-c")
        .arg(script)
        .arg(tree)
        .args(packages);
    logged(&mut command, log)
}

/// Builds the unmutated tree with a closure report for every theorem named.
fn baseline(run: &Run, tree: &Path, mutants: &[Mutant]) -> io::Result<Baseline> {
    let mut by_package: BTreeMap<&str, BTreeSet<&str>> = BTreeMap::new();
    for mutant in mutants {
        for package in &mutant.packages {
            by_package
                .entry(package)
                .or_default()
                .extend(mutant.theorems.iter().map(String::as_str));
        }
    }
    let probe = fs::read_to_string(run.root.join("tools/lean/mutants/Closure.lean"))?;
    let skip = generated_roots(run)?;
    for (package, theorems) in &by_package {
        add_probe(&tree.join(package), &probe, theorems, &skip)?;
    }
    let packages: Vec<String> = by_package.keys().map(|&p| p.to_owned()).collect();
    let theorems: BTreeSet<&str> = by_package.values().flatten().copied().collect();
    // A build log can come back cut short (it has, through a remote
    // runner); Lake replays the report when it builds again, so a report
    // that is not whole is read again from a second build.
    for attempt in 1..=3 {
        let log = run.logs.join(format!("baseline.lake.{attempt}.log"));
        if !lake_build(run, tree, &packages, &log)? {
            return Err(Error::other(format!(
                "the unmutated tree does not build; see {}",
                log.display()
            )));
        }
        let report = read_report(&fs::read_to_string(&log)?);
        let missing: Vec<&str> = theorems
            .iter()
            .filter(|t| !report.theorems.contains_key(**t))
            .copied()
            .collect();
        if !missing.is_empty() {
            writeln!(
                io::stdout().lock(),
                "mutants: no whole report for {} in {}",
                missing.join(", "),
                log.display()
            )?;
            continue;
        }
        for (theorem, (_, axioms)) in &report.theorems {
            if let Some(axiom) = axioms
                .iter()
                .find(|axiom| !FOUNDATIONS.contains(&axiom.as_str()))
            {
                return Err(Error::other(format!(
                    "{theorem} rests on {axiom} in the unmutated tree"
                )));
            }
        }
        return Ok(report);
    }
    Err(Error::other(
        "three builds of the unmutated tree gave no whole report for every theorem named \
         (a theorem no package the mutants name holds is never reported)",
    ))
}

/// Adds the closure report to a package: the module
/// `MutantsClosure<package>.lean` holding the report's definitions once, and
/// for each theorem a module `MutantsClosure<package><n>.lean` that imports
/// it and reports the theorem, each with a default `lean_lib`. The
/// definitions are written once so that the modules can be imported
/// together (the lemma index imports a package's modules together).
fn add_probe(
    package: &Path,
    probe: &str,
    theorems: &BTreeSet<&str>,
    skip: &[String],
) -> io::Result<()> {
    let lakefile_path = package.join("lakefile.lean");
    let mut lakefile = fs::read_to_string(&lakefile_path)?;
    let name = lakefile
        .lines()
        .find_map(|line| line.strip_prefix("package ")?.split_whitespace().next())
        .ok_or_else(|| Error::other(format!("{} declares no package", lakefile_path.display())))?
        .to_owned();
    let mut imports = String::from("import Lean\n");
    for library in lakefile
        .lines()
        .filter_map(|line| line.split_once("lean_lib ")?.1.split_whitespace().next())
    {
        let _ = writeln!(imports, "import {library}");
    }
    let skip: Vec<String> = skip.iter().map(|root| format!("`{root}")).collect();
    let shared = format!("MutantsClosure{}{}", name[..1].to_uppercase(), &name[1..]);
    fs::write(
        package.join(format!("{shared}.lean")),
        format!("{imports}{probe}"),
    )?;
    let _ = write!(lakefile, "\n@[default_target] lean_lib {shared}\n");
    for (index, theorem) in theorems.iter().enumerate() {
        let lib = format!("{shared}{index}");
        let text = format!(
            "import {shared}\n\n#eval MutantsClosure.report `{theorem} #[{}]\n",
            skip.join(", ")
        );
        fs::write(package.join(format!("{lib}.lean")), text)?;
        let _ = write!(lakefile, "\n@[default_target] lean_lib {lib}\n");
    }
    fs::write(lakefile_path, lakefile)
}

/// The closure report in a build log. A theorem's report counts only when
/// its end line follows it with the number of module lines read.
fn read_report(log: &str) -> Baseline {
    let mut report = Baseline::default();
    let mut open: Option<(String, Head, Vec<Declaration>, usize)> = None;
    for line in log.lines() {
        if let Some(at) = line.find(THEOREM_LINE) {
            let fields: Vec<&str> = line[at + THEOREM_LINE.len()..].split('\t').collect();
            open = match fields[..] {
                [theorem, module, axioms] => {
                    let axioms = axioms
                        .split(',')
                        .filter(|a| !a.is_empty())
                        .map(str::to_owned)
                        .collect();
                    Some((
                        theorem.to_owned(),
                        (module.to_owned(), axioms),
                        Vec::new(),
                        0,
                    ))
                }
                _ => None,
            };
        } else if let Some(at) = line.find(RANGES_LINE) {
            let fields: Vec<&str> = line[at + RANGES_LINE.len()..].split('\t').collect();
            if let Some((theorem, _, closure, modules)) = &mut open
                && let [of, module, spans] = fields[..]
                && of == theorem
            {
                *modules += 1;
                for span in spans.split(',') {
                    if let Some((first, last)) = span.split_once('-')
                        && let (Ok(first), Ok(last)) = (first.parse(), last.parse())
                    {
                        closure.push((module.to_owned(), first, last));
                    }
                }
            }
        } else if let Some(at) = line.find(END_LINE) {
            let fields: Vec<&str> = line[at + END_LINE.len()..].split('\t').collect();
            if let Some((theorem, head, closure, modules)) = open.take()
                && let [of, count] = fields[..]
                && of == theorem
                && count.parse() == Ok(modules)
            {
                report.theorems.insert(theorem.clone(), head);
                report.closure.insert(theorem, closure);
            }
        } else if line.starts_with("info:") || line.starts_with('✔') || line.starts_with('ℹ') {
            open = None;
        }
    }
    report
}

/// What the steps of one mutant left: the first step that failed, or the
/// Lake log of its build.
enum Outcome {
    Stopped(String),
    Built { passed: bool, log: String },
}

/// Applies the patch, compiles, translates, checks the translation, and
/// builds the packages.
fn mutate(run: &Run, mutant: &Mutant, tree: &Path) -> io::Result<Outcome> {
    let log = |step: &str| run.logs.join(format!("{}.{step}.log", mutant.id));
    let patch = mutant
        .patch
        .to_str()
        .ok_or_else(|| Error::other("patch path is not UTF-8"))?;
    if let Err(error) = git(tree, &["apply", patch], None) {
        return Ok(Outcome::Stopped(format!(
            "the patch does not apply: {error}"
        )));
    }
    let package = format!("fictionet-{}", mutant.krate);
    if !cargo(run, tree, &["build", "-p", &package], &log("build"))? {
        return Ok(Outcome::Stopped(format!(
            "does not compile (log {})",
            log("build").display()
        )));
    }
    let mut translate = vec!["xtask", "aeneas", mutant.krate.as_str()];
    translate.extend(mutant.also.iter().map(String::as_str));
    if !cargo(run, tree, &translate, &log("aeneas"))? {
        return Ok(Outcome::Stopped(format!(
            "does not translate (log {})",
            log("aeneas").display()
        )));
    }
    let folders = generated_folders(run, mutant)?;
    let mut changed = false;
    for folder in &folders {
        let folder = folder
            .to_str()
            .ok_or_else(|| Error::other("folder is not UTF-8"))?;
        changed |= !git(tree, &["status", "--porcelain", "--", folder], None)?.is_empty();
        let axioms = count_axioms(&tree.join(folder))?;
        if axioms > 0 {
            return Ok(Outcome::Stopped(format!(
                "its translation declares {axioms} axioms ({folder})"
            )));
        }
    }
    if !changed {
        return Ok(Outcome::Stopped(
            "the translation is unchanged: the patch does not reach the translated code".to_owned(),
        ));
    }
    let passed = lake_build(run, tree, &mutant.packages, &log("lake"))?;
    Ok(Outcome::Built {
        passed,
        log: fs::read_to_string(log("lake"))?,
    })
}

/// The `verification/` folders of the crates the mutant translates.
fn generated_folders(run: &Run, mutant: &Mutant) -> io::Result<Vec<PathBuf>> {
    let all = translations(&run.root)?;
    Ok(all
        .into_iter()
        .filter(|t| t.name == mutant.krate || mutant.also.contains(&t.name))
        .map(|t| {
            let root = module(&t.name);
            t.folder
                .join("verification/generated")
                .join(root.trim_end_matches(".lean"))
        })
        .collect())
}

/// The `axiom` declarations in the Lean files under a folder.
fn count_axioms(folder: &Path) -> io::Result<usize> {
    let mut count = 0;
    let mut stack = vec![folder.to_owned()];
    let lean = folder.with_extension("lean");
    if lean.is_file() {
        count += axioms_in(&fs::read_to_string(&lean)?);
    }
    while let Some(dir) = stack.pop() {
        if !dir.is_dir() {
            continue;
        }
        for entry in fs::read_dir(&dir)? {
            let path = entry?.path();
            if path.is_dir() {
                stack.push(path);
            } else if path.extension().is_some_and(|e| e == "lean") {
                count += axioms_in(&fs::read_to_string(&path)?);
            }
        }
    }
    Ok(count)
}

fn axioms_in(text: &str) -> usize {
    text.lines()
        .filter(|line| {
            let mut words = line.split_whitespace();
            loop {
                match words.next() {
                    Some("private" | "public" | "noncomputable" | "unsafe" | "protected") => {}
                    Some("axiom") => return true,
                    _ => return false,
                }
            }
        })
        .count()
}

/// One Lean error in a Lake log: the module, the line, the message, and
/// whether a linter raised it (a warning made an error by `--wfail`, not a
/// failed proof).
struct LeanError {
    module: String,
    line: u32,
    text: String,
    linter: bool,
}

/// What a Lake log says: the modules built without error, the errors, and
/// the errors of the RFC acceptance files.
#[derive(Default)]
struct LakeLog {
    built: BTreeSet<String>,
    errors: Vec<LeanError>,
    acceptance: Vec<String>,
}

fn read_lake_log(log: &str) -> LakeLog {
    let mut out = LakeLog::default();
    let mut current: Option<String> = None;
    let mut open: Option<LeanError> = None;
    let finish = |open: &mut Option<LeanError>, out: &mut LakeLog| {
        if let Some(mut error) = open.take() {
            error.linter = error.text.contains("This linter can be disabled");
            out.errors.push(error);
        }
    };
    for line in log.lines() {
        if let Some((mark, module)) = job_line(line) {
            finish(&mut open, &mut out);
            if mark == '✖' {
                current = Some(module);
            } else {
                out.built.insert(module);
                current = None;
            }
        } else if let Some(rest) = line.strip_prefix("error: ") {
            finish(&mut open, &mut out);
            if let (Some(module), Some(at)) = (&current, position(rest)) {
                open = Some(LeanError {
                    module: module.clone(),
                    line: at,
                    text: rest.to_owned(),
                    linter: false,
                });
            }
        } else if line.starts_with("Acceptance.lean:") && line.contains(": error:") {
            finish(&mut open, &mut out);
            out.acceptance.push(line.to_owned());
        } else if line.starts_with("warning: ")
            || line.starts_with("info: ")
            || line.starts_with("trace: ")
        {
            finish(&mut open, &mut out);
        } else if let Some(error) = &mut open {
            error.text.push('\n');
            error.text.push_str(line);
        }
    }
    finish(&mut open, &mut out);
    out
}

/// A Lake job line, `✖ [4/9] Building Foo (2s)` or `✔ [5/9] Built Foo`: its
/// mark and module.
fn job_line(line: &str) -> Option<(char, String)> {
    let mark = line.chars().next()?;
    if !matches!(mark, '✔' | 'ℹ' | '⚠' | '✖') {
        return None;
    }
    let (_, rest) = line.split_once("] ")?;
    let rest = rest
        .strip_prefix("Building ")
        .or_else(|| rest.strip_prefix("Built "))
        .or_else(|| rest.strip_prefix("Replayed "))?;
    Some((mark, rest.split_whitespace().next()?.to_owned()))
}

/// The line of `File.lean:12:4: message`.
fn position(text: &str) -> Option<u32> {
    let (_, rest) = text.split_once(".lean:")?;
    rest.split(':').next()?.parse().ok()
}

/// The generated module roots: `FictionetLayerTcp` for every translated crate.
fn generated_roots(run: &Run) -> io::Result<Vec<String>> {
    Ok(translations(&run.root)?
        .into_iter()
        .map(|t| module(&t.name).trim_end_matches(".lean").to_owned())
        .collect())
}

/// Why a theorem failed in a mutant's build: a Lean error, not a linter's,
/// inside its closure, or its RFC acceptance check refused.
fn failure(baseline: &Baseline, log: &LakeLog, theorem: &str) -> Option<String> {
    let closure = baseline
        .closure
        .get(theorem)
        .map(Vec::as_slice)
        .unwrap_or_default();
    let inside = log.errors.iter().filter(|e| !e.linter).find_map(|error| {
        closure
            .iter()
            .find(|(module, first, last)| {
                *module == error.module && (*first..=*last).contains(&error.line)
            })
            .map(|(_, first, last)| (first, last, error))
    });
    if let Some((first, last, error)) = inside {
        let message = error.text.lines().next().unwrap_or_default();
        return Some(format!(
            "{}, in its proof's declaration at lines {first}-{last}: {message}",
            error.module
        ));
    }
    let short = theorem.rsplit('.').next().unwrap_or(theorem);
    log.acceptance
        .iter()
        .find(|line| line.contains(short))
        .map(|line| format!("its RFC acceptance check fails: {line}"))
}

fn judge(run: &Run, mutant: &Mutant, baseline: &Baseline, outcome: &Outcome) -> Verdict {
    let (passed, log) = match outcome {
        Outcome::Stopped(why) => return Verdict::Invalid(why.clone()),
        Outcome::Built { passed, log } => (*passed, read_lake_log(log)),
    };
    let roots = generated_roots(run).unwrap_or_default();
    let generated = |m: &str| {
        roots
            .iter()
            .any(|r| m == r || m.starts_with(&format!("{r}.")))
    };
    if let Some(error) = log.errors.iter().find(|e| generated(&e.module)) {
        return Verdict::Invalid(format!(
            "its translation does not elaborate: {}",
            error.text.lines().next().unwrap_or_default()
        ));
    }
    let mut killed = Vec::new();
    let mut unknown = Vec::new();
    for theorem in &mutant.theorems {
        if let Some(why) = failure(baseline, &log, theorem) {
            killed.push((theorem.clone(), why));
            continue;
        }
        let module = baseline
            .theorems
            .get(theorem)
            .map(|(m, _)| m.as_str())
            .unwrap_or_default();
        let reached = log.built.contains(module) || log.errors.iter().any(|e| e.module == module);
        if !passed && !reached {
            unknown.push(theorem.clone());
        }
    }
    if !killed.is_empty() {
        return if mutant.counterexample.is_some() {
            Verdict::Killed(killed)
        } else {
            Verdict::Broken(killed)
        };
    }
    if unknown.is_empty() {
        return Verdict::Survived;
    }
    let failed: BTreeSet<&str> = log.errors.iter().map(|e| e.module.as_str()).collect();
    Verdict::Inconclusive(format!(
        "{} not built: errors outside their proofs stopped the build first, in {}",
        unknown.join(", "),
        failed.into_iter().collect::<Vec<_>>().join(", ")
    ))
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A Lake log as `lake build` prints it: a module built with an info
    /// message, one failed with a proof error and a linter error.
    const LOG: &str = "\
ℹ [5381/5433] Built TcpLayerAcceptable (4.4s)
info: TcpLayerAcceptable.lean:287:0: 'TcpLayerAcceptable.acceptable_rfc' depends on axioms: [propext]
✖ [5390/5433] Building TcpLayerArrive (24s)
trace: .> LEAN_PATH=/x lean /w/layers/tcp/verification/TcpLayerArrive.lean -o /x.olean
error: TcpLayerArrive.lean:985:4: unsolved goals
case neg
⊢ False
error: TcpLayerArrive.lean:40:2: This simp argument is unused:
  h63

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
Some required targets logged failures:
- TcpLayerArrive
error: build failed
Acceptance.lean:7:0: error: #rfc_acceptance TcpLayerUser.calls_rfc refused
";

    #[test]
    fn reads_jobs_errors_and_linters() {
        let log = read_lake_log(LOG);
        assert!(log.built.contains("TcpLayerAcceptable"));
        assert!(!log.built.contains("TcpLayerArrive"));
        assert_eq!(log.errors.len(), 2);
        assert_eq!(
            (
                log.errors[0].module.as_str(),
                log.errors[0].line,
                log.errors[0].linter
            ),
            ("TcpLayerArrive", 985, false)
        );
        assert!(log.errors[0].text.ends_with("⊢ False"));
        assert_eq!((log.errors[1].line, log.errors[1].linter), (40, true));
        assert_eq!(log.acceptance.len(), 1);
    }

    #[test]
    fn reads_the_closure_report() {
        let report = read_report(
            "info: MutantsClosureLayerTcp.lean:9:0: MUTANTS-THEOREM\tA.top\tA\tpropext,Quot.sound\n\
             MUTANTS-RANGES\tA.top\tA\t7-7\n\
             MUTANTS-RANGES\tA.top\tB\t3-5,9-12\n\
             MUTANTS-END\tA.top\t2\n\
             info: X.lean:1:0: MUTANTS-THEOREM\tC.cut\tC\tpropext\n\
             MUTANTS-RANGES\tC.cut\tC\t1-2\n\
             info: rfcAcceptance: no previous manifest\n",
        );
        assert_eq!(
            report.theorems["A.top"],
            (
                "A".to_owned(),
                vec!["propext".to_owned(), "Quot.sound".to_owned()]
            )
        );
        assert_eq!(report.closure["A.top"].len(), 3);
        assert!(!report.theorems.contains_key("C.cut"));
        assert_eq!(report.closure["A.top"][2], ("B".to_owned(), 9, 12));
    }

    #[test]
    fn counts_axiom_declarations_only() {
        let text = "axiom a : Nat\n  private axiom b : Nat\n-- an axiom in a comment\ndef axiomatic := 1\n";
        assert_eq!(axioms_in(text), 2);
    }
}
