//! The SDK's build driver. `cargo xtask aeneas` translates crates to Lean
//! with Charon and Aeneas, `cargo xtask verify` checks those translations
//! and builds the Lean packages, `cargo xtask rfc-quotes` checks the specs'
//! RFC quotes against the vendored RFC texts, `cargo xtask review-doc`
//! writes the review document of the top theorems, `cargo xtask lemmas` searches
//! the declarations of the built Lean modules, `cargo xtask difftest` runs the
//! differential tests of the TCP/IP stack, `cargo xtask clause-traces`
//! records the clause checker's traces of real runs, and the `ci-` commands
//! run the merge queue.

use std::collections::{BTreeMap, HashMap, HashSet, VecDeque};
use std::env;
use std::ffi::{OsStr, OsString};
use std::fmt::Write as _;
use std::fs;
use std::hash::{DefaultHasher, Hasher};
use std::io::{self, BufRead, BufReader, Error, ErrorKind, Read, Write};
use std::os::unix::ffi::OsStrExt;
use std::os::unix::process::CommandExt;
use std::path::{Component, Path, PathBuf};
use std::process::{Child, ChildStdin, ChildStdout, Command, ExitCode, Stdio};
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
use std::sync::{Condvar, Mutex, PoisonError};
use std::thread;
use std::time::{SystemTime, UNIX_EPOCH};

mod ci;
mod clause_traces;
mod difftest;
mod lemmas;
mod mutants;
mod pz;
mod review_doc;
mod rfc_quotes;
mod split;

fn main() -> ExitCode {
    if env::args()
        .nth(1)
        .is_some_and(|name| name.starts_with("ci-"))
    {
        return ci::main();
    }
    match run() {
        Ok(()) => ExitCode::SUCCESS,
        Err(error) => {
            let _ = writeln!(io::stderr().lock(), "{error}");
            ExitCode::FAILURE
        }
    }
}

fn run() -> io::Result<()> {
    let mut arguments = env::args_os().skip(1);
    let command = arguments.next();
    let root = Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .ok_or_else(|| Error::other("xtask has no workspace parent"))?;
    match command.as_ref().and_then(|s| s.to_str()) {
        None | Some("--help" | "-h") => help(),
        Some("aeneas") => aeneas_command(root, arguments),
        Some("verify") => verify_command(root, arguments),
        Some("mutants") => mutants::command(root, arguments),
        Some("rfc-quotes") => rfc_quotes::command(root, arguments),
        Some("review-doc") => review_doc::command(root, arguments),
        Some("lemmas") => lemmas::command(root, arguments),
        Some("difftest") => difftest::command(root, arguments),
        Some("clause-traces") => clause_traces::command(root, arguments),
        _ => Err(Error::other(
            "expected aeneas, verify, mutants, rfc-quotes, review-doc, lemmas, difftest or clause-traces; use --help for usage",
        )),
    }
}

/// `cargo xtask aeneas`, with the arguments after the subcommand.
fn aeneas_command(root: &Path, arguments: impl Iterator<Item = OsString>) -> io::Result<()> {
    let mut check = false;
    let mut force = false;
    let mut remote = false;
    let mut forwarded = vec![OsString::from("aeneas")];
    let mut chosen = Vec::new();
    for argument in arguments {
        match argument.to_str() {
            Some("--remote") if !remote => remote = true,
            Some("--check") if !check => check = true,
            Some("--force") if !force => force = true,
            Some("--help" | "-h") => return help(),
            _ => chosen.push(argument.clone()),
        }
        if argument != "--remote" {
            forwarded.push(argument);
        }
    }
    let crates = chosen_translations(root, chosen)?;
    if remote {
        run_remotely(root, &target()?, &forwarded)
    } else {
        translate(root, &target()?, check, force, &crates)
    }
}

/// `cargo xtask verify`, with the arguments after the subcommand.
fn verify_command(root: &Path, mut arguments: impl Iterator<Item = OsString>) -> io::Result<()> {
    let mut force = false;
    let mut remote = false;
    let mut chosen = Vec::new();
    let mut since = None;
    while let Some(argument) = arguments.next() {
        match argument.to_str() {
            Some("--remote") if !remote => remote = true,
            Some("--force") if !force => force = true,
            Some("--help" | "-h") => return help(),
            Some("--since") if since.is_none() => {
                let base = arguments
                    .next()
                    .ok_or_else(|| Error::other("--since needs a commit"))?;
                since = Some(base);
            }
            _ => chosen.push(argument.clone()),
        }
    }
    let tooling = chosen.iter().any(|argument| argument == "xtask")
        || tooling_changed(root, since.as_deref())?;
    let (crates, folders) = verification_targets(root, chosen, since.as_deref())?;
    if remote {
        // Remote snapshots have no history; send the already resolved roots.
        let mut forwarded = vec![OsString::from("verify")];
        if force {
            forwarded.push(OsString::from("--force"));
        }
        if tooling {
            forwarded.push(OsString::from("xtask"));
        }
        forwarded.extend(crates.iter().map(|known| OsString::from(&known.name)));
        forwarded.extend(folders.iter().map(|folder| folder.as_os_str().to_owned()));
        run_remotely(root, &target()?, &forwarded)
    } else {
        if tooling {
            verify_xtask(root)?;
        }
        if folders.is_empty() {
            Ok(())
        } else {
            verify(root, &target()?, force, since.as_deref(), &crates, &folders)
        }
    }
}

fn tooling_changed(root: &Path, since: Option<&OsStr>) -> io::Result<bool> {
    let Some(base) = since else {
        return Ok(false);
    };
    let output = Command::new("git")
        .current_dir(root)
        .args(["diff", "--name-only", "-z"])
        .arg(base)
        .arg("HEAD")
        .output()?;
    if !output.status.success() {
        return Err(Error::other("cannot read tooling diff"));
    }
    Ok(output
        .stdout
        .split(|byte| *byte == 0)
        .any(|file| file.starts_with(b"xtask/")))
}

fn verify_xtask(root: &Path) -> io::Result<()> {
    for arguments in [
        &["fmt", "--package", "xtask", "--", "--check"][..],
        &["test", "--package", "xtask"],
        &[
            "clippy",
            "--package",
            "xtask",
            "--all-targets",
            "--",
            "-D",
            "warnings",
        ],
        &["bench", "--package", "xtask"],
        &["doc", "--package", "xtask", "--no-deps"],
    ] {
        let status = Command::new("cargo")
            .current_dir(root)
            .args(arguments)
            .status()?;
        if !status.success() {
            return Err(Error::other(format!(
                "xtask: cargo {}: {status}\nverification failed",
                arguments.join(" ")
            )));
        }
    }
    Ok(())
}

/// A Markdown file outside every crate and Lean package (a lane's HANDOFF.md,
/// README.md, CONTRIBUTING.md). Nothing builds or includes these, so a change to
/// one selects no check.
fn is_documentation(file: &Path) -> bool {
    file.extension().is_some_and(|extension| extension == "md")
}

/// Select checks from explicit targets and the complete candidate diff. Unmapped
/// files require the full gate rather than trusting a request's target list,
/// except Markdown documentation, which no build reads.
fn verification_targets(
    root: &Path,
    chosen: Vec<OsString>,
    since: Option<&OsStr>,
) -> io::Result<(Vec<Translation>, Vec<PathBuf>)> {
    let crates = translations(root)?;
    let packages = packages(root)?;
    let mut names = Vec::new();
    let mut folders = Vec::new();
    let mut all = chosen.is_empty() && since.is_none();
    let mut tooling = false;
    for argument in chosen {
        if argument == "xtask" {
            tooling = true;
        } else if let Some(known) = crates.iter().find(|known| argument == known.name.as_str()) {
            names.push(known.name.clone());
        } else if let Some(known) = packages
            .iter()
            .find(|known| Path::new(&argument) == known.folder)
        {
            folders.push(known.folder.clone());
        } else {
            return Err(Error::other(format!(
                "unknown verification target: {}",
                argument.to_string_lossy()
            )));
        }
    }
    if let Some(base) = since {
        for file in candidate_diff(root, base)? {
            let file = file.as_path();
            for translation in &crates {
                let generated = translation
                    .folder
                    .join("verification")
                    .join(module(&translation.name));
                if file == generated || file.starts_with(generated.with_extension("")) {
                    names.push(translation.name.clone());
                }
            }
            if let Some(package) = packages
                .iter()
                .filter(|package| file.starts_with(&package.folder))
                .max_by_key(|package| package.folder.components().count())
            {
                folders.push(package.folder.clone());
            } else if let Some(translation) =
                crates.iter().find(|known| file.starts_with(&known.folder))
            {
                names.push(translation.name.clone());
            } else if !is_documentation(file) {
                all = true;
            }
        }
    }
    if all {
        folders.extend(packages.iter().map(|package| package.folder.clone()));
    }
    let crates = affected_translations(crates, &names, all);
    folders.extend(
        crates
            .iter()
            .map(|translation| translation.folder.join("verification")),
    );
    folders.sort();
    folders.dedup();
    if folders.is_empty() && !tooling {
        return Err(Error::other("candidate selects no verification checks"));
    }
    Ok((crates, folders))
}

/// The files that differ between `base` and `HEAD`, renames as a deletion
/// and an addition.
fn candidate_diff(root: &Path, base: &OsStr) -> io::Result<Vec<PathBuf>> {
    let output = Command::new("git")
        .current_dir(root)
        .args(["diff", "--name-only", "--no-renames", "-z"])
        .arg(base)
        .args(["HEAD", "--"])
        .output()?;
    if !output.status.success() {
        return Err(Error::other("cannot read candidate diff"));
    }
    Ok(output
        .stdout
        .split(|byte| *byte == 0)
        .filter(|file| !file.is_empty())
        .map(|file| PathBuf::from(OsStr::from_bytes(file)))
        .collect())
}

/// Rust dependencies include macro expansion, so consumers must be translated
/// again even when their own source files did not change.
fn affected_translations(
    crates: Vec<Translation>,
    names: &[String],
    all: bool,
) -> Vec<Translation> {
    crates
        .into_iter()
        .filter(|known| {
            all || names.contains(&known.name) || known.uses.iter().any(|used| names.contains(used))
        })
        .collect()
}

/// The crates named on the command line, or every crate if none is.
fn chosen_translations(root: &Path, chosen: Vec<OsString>) -> io::Result<Vec<Translation>> {
    let mut crates = translations(root)?;
    let mut names = Vec::new();
    for argument in chosen {
        match argument.to_str() {
            Some(name) if crates.iter().any(|known| known.name == name) => {
                names.push(name.to_owned());
            }
            _ => return Err(Error::other("unknown option; use --help for usage")),
        }
    }
    if !names.is_empty() {
        crates.retain(|known| names.contains(&known.name));
    }
    Ok(crates)
}

/// `CARGO_TARGET_DIR`, made absolute and created.
fn target() -> io::Result<PathBuf> {
    let target = env::var_os("CARGO_TARGET_DIR")
        .map(PathBuf::from)
        .ok_or_else(|| Error::other("set CARGO_TARGET_DIR before translating"))?;
    let target = if target.is_absolute() {
        target
    } else {
        env::current_dir()?.join(target)
    };
    fs::create_dir_all(&target)?;
    Ok(target)
}

fn help() -> io::Result<()> {
    writeln!(
        io::stdout().lock(),
        "{USAGE}\n{}\n{}\n{}\n{}",
        review_doc::USAGE,
        lemmas::USAGE,
        difftest::USAGE,
        clause_traces::USAGE
    )
}

/// The text `--help` prints.
const USAGE: &str = "cargo xtask rfc-quotes [--verbose] [--texts <folder>] [--sections <text>] [<folder or file>...]\n\
        Check every verbatim quote of an RFC or Internet-Draft in the Lean files under rfc/ and\n\
        core/verification/rfc-form/ (or the folders named) against the texts in rfc/texts/:\n\
        exact, normalised (whitespace, line and page breaks), elided (\"...\"), passages (each\n\
        paragraph in order), wrong section, or not found, with the nearest RFC text. Fails on\n\
        any quote in the wrong section, not found, without a document or text, or unreadable.\n\
        --verbose also lists the passing quotes and the inline passages not checked.\n\
        --sections <text> prints the section headings found in rfc/texts/<text>.\n\
        \n\
        cargo xtask ci-server\n\
        cargo xtask ci-submit <branch-or-commit> [targets...] [--no-wait]\n\
        cargo xtask ci-status\n\
        cargo xtask ci-release <request> | ci-cancel <request>\n\
        See xtask/README.md for the persistent merge queue.\n\
        \n\
        cargo xtask aeneas [--check] [--force] [core] [codec] [simd] [network] [kdf] [core-examples] [interface-<name>] [proto-<name>] [engine-<name>]...\n\
        Translate core, codec, simd, network, crypto/kdf, core-examples, and every crate under interfaces/, protocols/ and\n\
        engines/, or only the crates named. A crate's Lean imports the modules of the\n\
        crates it uses; nothing is copied. Four crates translate at a time.\n\
        Each translation is an umbrella over <Module>.Groups.<first-declaration>.\n\
        Existing umbrella imports keep working; proofs can import individual groups.\n\
        Groups follow dependencies in source order, stopping near 128 declarations\n\
        and keeping a function with its loops. Small crates keep function groups.\n\
        --check  Regenerate beside the build output and fail on differences.\n\
        --force  Run Charon and Aeneas for every crate, even an unchanged one.\n\
        Charon is skipped, and the LLBC it last wrote used, when that file is unchanged\n\
        and so is everything Charon read for it: the crate's folder and the folders of\n\
        the crates it uses (all files but verification/, hidden folders and target),\n\
        the workspace's Cargo.toml, Cargo.lock and rust-toolchain files, Cargo's\n\
        configuration, the Cargo and rustc environment variables that change flags,\n\
        Charon's arguments, and charon and charon-driver (path, size, modification\n\
        time). Each successful Charon run is recorded in $CARGO_TARGET_DIR/charon-cache/.\n\
        Aeneas is skipped, and its last module used, when the LLBC\n\
        is byte for byte the one it last translated and the Aeneas executable (path,\n\
        size, modification time), its arguments, and the modules of the crates this one\n\
        uses are the same too. Each successful Aeneas run is kept for this in\n\
        $CARGO_TARGET_DIR/aeneas-cache/<crate>/.\n\
        Each successful crate is updated or checked even if another crate fails.\n\
        Failures identify the crate and first diagnostic, including its source span when supplied.\n\
        CHARON defaults to /home/souvik/tools/aeneas-xcrate/bin/charon\n\
        AENEAS defaults to /home/souvik/tools/aeneas-xcrate (installation directory or executable),\n\
        AENEAS_LEAN overrides the Aeneas Lean library directory in Lake packages.\n\
        the build that has -external-crate.\n\
        Set CARGO_TARGET_DIR to the build directory; scratch files and bounded log tails stay there.\n\
        Every translator runs detached in fictionet-build.slice under 8 GB.\n\
        \n\
        cargo xtask verify [--force] [--since <commit>] [<crate-or-Lean-package-dir>]...\n\
        cargo xtask verify xtask  Check the Rust build driver itself.\n\
        The merge bar for the targets named, or for every crate and Lean package.\n\
        --since includes every affected target from the candidate diff, regardless\n\
        of explicitly named targets. Unmapped changes require the full gate.\n\
        Rust reverse dependencies are included in translation checks, including\n\
        consumers of exported macros. Lean package directories can be roots too,\n\
        including spec-only packages and all their transitive consumers.\n\
        It checks each affected crate's translation as aeneas --check does,\n\
        including the translations its Lean packages import, with clean pinned\n\
        translator checkouts. It builds the crate's Lean default targets\n\
        and those of every Lean package that requires one of those verification\n\
        folders, directly or through another package, as the lakefiles' require lines\n\
        say. A package passes only when its required packages pass too.\n\
        Warnings fail a build, so a sorry does too. A package also fails when a Lean\n\
        file in it is neither built by a default lean_lib nor part of a lean_exe, or\n\
        when a required theorem in xtask/required-theorems.txt is missing, or\n\
        when a theorem rests on an assumption outside Lean's foundations, the\n\
        checked translations and Aeneas's Rust models. Proposition-valued axioms\n\
        from the Aeneas library fail the check. Theorems\n\
        that rest on translation axioms are counted on the package's line and\n\
        listed in $CARGO_TARGET_DIR/lake-passed/<package>.axioms. Each run writes\n\
        its commit, tool versions, Rust target and results to\n\
        $CARGO_TARGET_DIR/verify-runs/. Each translation\n\
        and package prints one line; any failure makes the command exit nonzero.\n\
        Cache misses build together in one Lake job graph and one process.\n\
        XTASK_LAKE_JOBS caps Lake worker threads (and concurrent Lean builds).\n\
        It must be a positive integer; unset uses Lake's default concurrency.\n\
        A package is not built again when, since its last passing build, nothing has\n\
        changed in its folder (all files but hidden folders and target), in the folders\n\
        outside the workspace it requires (the Aeneas library: its sources, lakefile,\n\
        lean-toolchain and lake-manifest.json, which fixes Mathlib's revision), in the\n\
        lake command, or in any workspace package it requires, checked the same way.\n\
        Each passing build is recorded in $CARGO_TARGET_DIR/lake-passed/.\n\
        --force  Run Charon, Aeneas and every lake build regardless (Lake still\n\
        reuses its own up-to-date output).\n\
        LAKE defaults to $HOME/.elan/bin/lake. Every build runs in fictionet-build.slice\n\
        under 16 GB, its log tail in $CARGO_TARGET_DIR/lake-logs/.\n\
        \n\
        --remote (aeneas or verify)  Run the same command in a fresh E2B sandbox instead,\n\
        on this checkout as it is: every file git does not ignore, committed or not.\n\
        That tree is committed without history and uploaded directly as a Git bundle.\n\
        No Git push or deploy key is needed, and a tree holding a .env file is refused.\n\
        The sandbox imports the bundle and runs xtask there with\n\
        the output streamed here, and fails when it fails. What it changed in the tree\n\
        (translations aeneas wrote) is applied here as a patch. Every run starts cold\n\
        and shares nothing with other runs, so any number can run at once. The sandbox\n\
        holds the toolchain above at the same paths (xtask/remote/image.mjs), and the\n\
        run is refused when the translators or the Aeneas Lean library here differ\n\
        from the image's. Needs node; the E2B API key is read from E2B_API_KEY or\n\
        $HOME/.config/fictionet/e2b-api-key.\n\
        \n\
        cargo xtask mutants [--base <revision>] [--work <folder>] [--trees <n>] [--keep] [<mutant>...]\n\
        Apply each seeded mutant in xtask/mutants/ (or those named) to a fresh worktree\n\
        of the base (HEAD), compile it, translate it, and build the Lean packages it\n\
        names: each is killed when a theorem it names fails, survived when their\n\
        proofs still build, or invalid when it does not compile or translate, adds\n\
        an axiom, or leaves the translation unchanged. See xtask/mutants/README.md.\n\
        --trees  How many worktrees build mutants at once (default: one per mutant).\n\
        --work   Where the worktrees, logs and results.md go ($CARGO_TARGET_DIR/mutants).\n\
        --keep   Leave the worktrees in place.\n\
        XTASK_MUTANTS_CARGO and XTASK_MUTANTS_LAKE name commands that run cargo and\n\
        the Lean builds (given the worktree first); unset, both run here.";

/// A branch whose code must never leave this machine.
const PRIVATE_BRANCH: &str = "private/modal-sidecar";

/// Runs git in the workspace and returns its output without the final
/// newline, or an error naming the command, with what git printed to stderr,
/// if it fails.
fn git(root: &Path, arguments: &[&str], index: Option<&Path>) -> io::Result<String> {
    let mut command = Command::new("git");
    command.current_dir(root).args(arguments);
    if let Some(index) = index {
        command.env("GIT_INDEX_FILE", index);
    }
    let output = command.output()?;
    if !output.status.success() {
        return Err(Error::other(format!(
            "git {} failed: {}\n{}",
            arguments.join(" "),
            output.status,
            String::from_utf8_lossy(&output.stderr).trim_end()
        )));
    }
    let mut text = String::from_utf8(output.stdout).map_err(Error::other)?;
    text.truncate(text.trim_end_matches('\n').len());
    Ok(text)
}

/// The checkout as `--remote` sends it: a commit without parents whose tree
/// is every file git does not ignore, as it is on disk, with the branch it
/// was taken from. The checkout's own index is left alone.
fn shipped(root: &Path, target: &Path) -> io::Result<(String, String)> {
    let branch = git(root, &["symbolic-ref", "--quiet", "--short", "HEAD"], None)
        .map_err(|_| Error::other("--remote sends the checked-out branch; HEAD is detached"))?;
    if branch == PRIVATE_BRANCH {
        return Err(Error::other(format!("{PRIVATE_BRANCH} is never sent")));
    }
    let index = target.join(format!("remote-index-{}", std::process::id()));
    let tree = git(root, &["read-tree", "HEAD"], Some(&index))
        .and_then(|_| git(root, &["add", "--all"], Some(&index)))
        .and_then(|_| git(root, &["write-tree"], Some(&index)));
    match fs::remove_file(&index) {
        Err(error) if error.kind() != ErrorKind::NotFound => return Err(error),
        _ => {}
    }
    let tree = tree?;
    let files = git(root, &["ls-tree", "-r", "-z", "--name-only", &tree], None)?;
    if let Some(secret) = files.split('\0').find(|path| {
        let name = path.rsplit('/').next().unwrap_or(path);
        name == ".env" || name.starts_with(".env.")
    }) {
        return Err(Error::other(format!("{secret} is never sent")));
    }
    let head = git(root, &["rev-parse", "HEAD"], None)?;
    let message = format!("{branch} at {head}, with the checkout's changes");
    let commit = git(root, &["commit-tree", &tree, "-m", &message], None)?;
    Ok((branch, commit))
}

fn snapshot_bundle(root: &Path, bundle: &Path, commit: &str) -> io::Result<String> {
    let bundle_path = bundle
        .to_str()
        .ok_or_else(|| Error::other("bundle path is not UTF-8"))?;
    let reference = format!("refs/ci/snapshots/{}", std::process::id());
    git(root, &["update-ref", &reference, commit], None)?;
    let created = git(root, &["bundle", "create", bundle_path, &reference], None);
    let deleted = git(root, &["update-ref", "-d", &reference], None);
    created?;
    deleted?;
    Ok(reference)
}

/// `aeneas` or `verify` with `arguments` (the subcommand first, without
/// `--remote`), run in an E2B sandbox by `xtask/remote/run.mjs` on the
/// checkout as `shipped` takes it. What the run changed in the tree comes
/// back as a patch and is applied here, whether it passed or not, as a local
/// run would have left it.
fn run_remotely(root: &Path, target: &Path, arguments: &[OsString]) -> io::Result<()> {
    let (_, commit) = shipped(root, target)?;
    let client = root.join("xtask/remote");
    if !client.join("node_modules").is_dir() {
        let status = Command::new("npm")
            .args(["ci", "--no-audit", "--no-fund", "--prefix"])
            .arg(&client)
            .status()?;
        if !status.success() {
            return Err(Error::other(format!(
                "npm ci in xtask/remote failed: {status}"
            )));
        }
    }
    let patch = target.join(format!("remote-{}.patch", std::process::id()));
    let bundle = target.join(format!("remote-{}.bundle", std::process::id()));
    let reference = snapshot_bundle(root, &bundle, &commit)?;
    let status = Command::new("node")
        .arg(client.join("run.mjs"))
        .arg(&bundle)
        .arg(&reference)
        .arg(&commit)
        .arg(&patch)
        .args(arguments)
        .stdin(Stdio::null())
        .status();
    let deleted = fs::remove_file(bundle);
    let status = status?;
    deleted?;
    let changed = match fs::metadata(&patch) {
        Ok(metadata) => metadata.len() > 0,
        Err(error) if error.kind() == ErrorKind::NotFound => false,
        Err(error) => return Err(error),
    };
    let applied = if changed {
        let patch_path = patch
            .to_str()
            .ok_or_else(|| Error::other("CARGO_TARGET_DIR is not UTF-8"))?;
        git(
            root,
            &["apply", "--binary", "--stat", "--apply", patch_path],
            None,
        )
        .map(|stat| {
            let _ = writeln!(io::stdout().lock(), "remote: applied here\n{stat}");
        })
    } else {
        Ok(())
    };
    match fs::remove_file(&patch) {
        Err(error) if error.kind() != ErrorKind::NotFound => return Err(error),
        _ => {}
    }
    applied?;
    if status.success() {
        Ok(())
    } else {
        Err(Error::other(format!("the remote run failed: {status}")))
    }
}

/// Runs an executable in its own process group, with a memory cap on Linux.
fn scoped(executable: &Path, memory: &str) -> Command {
    if !cfg!(target_os = "linux") {
        let mut command = Command::new(executable);
        command.process_group(0);
        return command;
    }
    let mut command = Command::new("nohup");
    command.args([
        "systemd-run",
        "--user",
        "--scope",
        "--quiet",
        "--slice=fictionet-build.slice",
        "-p",
    ]);
    command.arg(format!("MemoryMax={memory}"));
    if env::var_os("FICTIONET_CI").as_deref() == Some(OsStr::new("1")) {
        command.args(["-p", "CPUWeight=1000"]);
    }
    command.arg(executable).process_group(0);
    command
}

fn diagnostics(mut reader: impl BufRead) -> io::Result<(Vec<u8>, Vec<u8>)> {
    let mut first = Vec::new();
    let mut tail = VecDeque::new();
    let mut capturing = false;
    loop {
        let mut line = Vec::new();
        if reader.by_ref().take(1024).read_until(b'\n', &mut line)? == 0 {
            break;
        }
        if first.is_empty() {
            let text = String::from_utf8_lossy(&line).to_ascii_lowercase();
            capturing = text.contains("error") || text.contains("panicked");
        }
        if capturing {
            let remaining = 4096_usize.saturating_sub(first.len());
            first.extend(line.iter().take(remaining));
        }
        tail.extend(line);
        while tail.len() > 16384 {
            tail.pop_front();
        }
    }
    Ok((first, tail.into_iter().collect()))
}

fn execute(command: &mut Command, log: &Path) -> io::Result<()> {
    let (reader, writer) = io::pipe()?;
    let mut child = command
        .stdin(Stdio::null())
        .stdout(writer.try_clone()?)
        .stderr(writer)
        .spawn()?;
    // Release the command's pipe handles so the reader sees the child's exit.
    command.stdout(Stdio::null()).stderr(Stdio::null());
    let output = diagnostics(BufReader::new(reader));
    let status = child.wait()?;
    let (first, tail) = output?;
    fs::write(log, &tail)?;
    if status.success() {
        return Ok(());
    }
    let diagnostic = if first.is_empty() { &tail } else { &first };
    Err(Error::other(format!(
        "{status}; log tail: {}\n{}",
        log.display(),
        String::from_utf8_lossy(diagnostic).trim_end()
    )))
}

/// One crate's translation. The crates it uses are translated once, in
/// their own runs, and this crate's Lean imports their modules instead of
/// holding a second copy.
struct Translation {
    /// The name on the command line: `core`, `codec`, `proto-tcp`.
    name: String,
    /// The crate's folder under the workspace root. Its translation is
    /// checked in at `<folder>/verification/<Module>.lean`.
    folder: PathBuf,
    /// The names of the translated crates it uses, directly or through
    /// another crate.
    uses: Vec<String>,
}

/// The crate as rustc and Aeneas name it: `fictionet_proto_tcp`.
fn identifier(name: &str) -> String {
    format!("fictionet_{}", name.replace('-', "_"))
}

/// The Lean file Aeneas writes for the crate: `FictionetProtoTcp.lean`.
fn module(name: &str) -> String {
    let mut module = String::new();
    for word in identifier(name).split('_') {
        let mut letters = word.chars();
        module.extend(letters.next().map(|first| first.to_ascii_uppercase()));
        module.extend(letters);
    }
    module + ".lean"
}

/// The translated crates a manifest lists under `[dependencies]`. A
/// `-derive` crate is a procedural macro: it runs at compile time and has
/// no translation, so it is not one.
fn dependencies(manifest: &str) -> Vec<String> {
    manifest
        .lines()
        .skip_while(|line| line.trim() != "[dependencies]")
        .skip(1)
        .take_while(|line| !line.starts_with('['))
        .filter_map(|line| {
            line.strip_prefix("fictionet-")?
                .split_once(" =")
                .map(|(name, _)| name)
        })
        .filter(|name| !name.ends_with("-derive"))
        .map(str::to_owned)
        .collect()
}

/// Core, codec, SIMD, fictionet-pz and its check crate, the network, the key
/// derivations, core's examples, and every crate under
/// `interfaces/`, `protocols/`, `engines/` and `layers/`, each with the crates it uses,
/// read from the manifests. A fixed folder with no manifest (a test fixture) is skipped.
fn translations(root: &Path) -> io::Result<Vec<Translation>> {
    let mut folders: Vec<PathBuf> = [
        "core",
        "codec",
        "simd",
        "pz",
        "pz/check",
        "network",
        "crypto/kdf",
        "core-examples",
        "stack",
    ]
    .map(PathBuf::from)
    .into_iter()
    .filter(|folder| root.join(folder).join("Cargo.toml").is_file())
    .collect();
    for parent in ["interfaces", "protocols", "engines", "layers"] {
        // A tree without the folder has no crates there.
        if !root.join(parent).is_dir() {
            continue;
        }
        let mut children = Vec::new();
        for entry in fs::read_dir(root.join(parent))? {
            let child = Path::new(parent).join(entry?.file_name());
            if root.join(&child).join("Cargo.toml").is_file() {
                children.push(child);
            }
        }
        children.sort();
        folders.extend(children);
    }
    let mut crates = Vec::new();
    for folder in folders {
        let manifest = fs::read_to_string(root.join(&folder).join("Cargo.toml"))?;
        let name = manifest
            .lines()
            .find_map(|line| line.strip_prefix("name = \"fictionet-")?.strip_suffix('"'))
            .ok_or_else(|| Error::other(format!("{} has no fictionet name", folder.display())))?;
        crates.push(Translation {
            name: name.to_owned(),
            folder,
            uses: dependencies(&manifest),
        });
    }
    // A crate also uses whatever the crates it uses do.
    loop {
        let mut grew = false;
        for index in 0..crates.len() {
            let mut reached = Vec::new();
            for used in &crates[index].uses {
                let Some(found) = crates.iter().find(|known| known.name == *used) else {
                    return Err(Error::other(format!(
                        "fictionet-{} uses fictionet-{used}, which is not translated",
                        crates[index].name
                    )));
                };
                reached.extend(found.uses.iter().cloned());
            }
            for used in reached {
                if !crates[index].uses.contains(&used) {
                    crates[index].uses.push(used);
                    grew = true;
                }
            }
        }
        if !grew {
            return Ok(crates);
        }
    }
}

/// What one invocation translates with, shared by the crates' runs.
struct Run<'a> {
    root: &'a Path,
    target: &'a Path,
    charon: PathBuf,
    aeneas: PathBuf,
    force: bool,
    /// The crates this invocation translates.
    crates: &'a [Translation],
    /// The folder of every translated crate, by name, whether this
    /// invocation translates it or not.
    folders: HashMap<String, PathBuf>,
    /// The module each finished crate's run gave, or `None` for a crate
    /// that failed, so a crate can wait for the crates it uses.
    finished: Mutex<HashMap<String, Option<Vec<u8>>>>,
    changed: Condvar,
}

impl Run<'_> {
    fn finish(&self, name: &str, module: Option<Vec<u8>>) {
        self.finished
            .lock()
            .unwrap_or_else(PoisonError::into_inner)
            .insert(name.to_owned(), module);
        self.changed.notify_all();
    }

    /// The module of a crate this one uses: from its run in this invocation
    /// once that finishes, otherwise from its last Aeneas run. `None` if
    /// there is none to be had.
    fn used_module(&self, used: &str) -> io::Result<Option<Vec<u8>>> {
        if !self.crates.iter().any(|known| known.name == used) {
            return optional(fs::read(self.cache(used).join(module(used))));
        }
        let mut finished = self.finished.lock().unwrap_or_else(PoisonError::into_inner);
        loop {
            if let Some(module) = finished.get(used) {
                return Ok(module.clone());
            }
            finished = self
                .changed
                .wait(finished)
                .unwrap_or_else(PoisonError::into_inner);
        }
    }

    fn cache(&self, name: &str) -> PathBuf {
        self.target.join("aeneas-cache").join(name)
    }
}

/// A missing file reads as `None`.
fn optional(read: io::Result<Vec<u8>>) -> io::Result<Option<Vec<u8>>> {
    match read {
        Ok(bytes) => Ok(Some(bytes)),
        Err(error) if error.kind() == ErrorKind::NotFound => Ok(None),
        Err(error) => Err(error),
    }
}

/// A digest of everything a skipped step would have read. Each piece goes in
/// after its length, so two different lists of pieces never feed the same
/// bytes.
struct Digest(DefaultHasher);

impl Digest {
    fn new() -> Self {
        Self(DefaultHasher::new())
    }

    fn bytes(&mut self, bytes: &[u8]) {
        self.0.write_usize(bytes.len());
        self.0.write(bytes);
    }

    fn text(&mut self, text: impl AsRef<OsStr>) {
        self.bytes(text.as_ref().as_encoded_bytes());
    }

    /// A command's executable and arguments; not its environment, which
    /// holds the scratch directory.
    fn command(&mut self, command: &Command) {
        self.text(command.get_program());
        for argument in command.get_args() {
            self.text(argument);
        }
        self.text(command.get_current_dir().unwrap_or_else(|| Path::new("")));
    }

    /// An executable by path, size and modification time, as the Aeneas
    /// cache records it.
    fn executable(&mut self, path: &Path) -> io::Result<()> {
        let metadata = fs::metadata(path)?;
        let modified = metadata
            .modified()?
            .duration_since(UNIX_EPOCH)
            .map_err(Error::other)?;
        self.text(path);
        self.0.write_u64(metadata.len());
        self.0.write_u128(modified.as_nanos());
        Ok(())
    }

    /// A file's path and contents, or its path and that it is missing.
    fn file(&mut self, path: &Path) -> io::Result<()> {
        self.text(path);
        match optional(fs::read(path))? {
            Some(contents) => {
                self.bytes(b"file");
                self.bytes(&contents);
            }
            None => self.bytes(b"missing"),
        }
        Ok(())
    }

    /// Every file under `folder`, by its path from there and its contents,
    /// in sorted order. Hidden folders and `target` are left out (they hold
    /// build output such as `.lake`), and so are the top-level entries named
    /// in `leave_out`.
    fn tree(&mut self, folder: &Path, leave_out: &[&str]) -> io::Result<()> {
        self.text(folder);
        let mut pending = vec![PathBuf::new()];
        while let Some(relative) = pending.pop() {
            let mut entries = Vec::new();
            for entry in fs::read_dir(folder.join(&relative))? {
                entries.push(entry?.file_name());
            }
            entries.sort();
            // Folders are walked after this one's files, in sorted order.
            let mut folders = Vec::new();
            for name in entries {
                let path = relative.join(&name);
                if relative.as_os_str().is_empty()
                    && leave_out.iter().any(|left| OsStr::new(left) == name)
                {
                    continue;
                }
                let metadata = fs::metadata(folder.join(&path))?;
                if metadata.is_dir() {
                    if !name.as_encoded_bytes().starts_with(b".") && name != "target" {
                        folders.push(path);
                    }
                } else {
                    self.text(&path);
                    self.bytes(&fs::read(folder.join(&path))?);
                }
            }
            pending.extend(folders.into_iter().rev());
        }
        Ok(())
    }

    fn finish(&self) -> String {
        format!("{:016x}", self.0.finish())
    }
}

/// Everything besides the LLBC that decides what Aeneas writes for a crate.
#[derive(Debug, PartialEq)]
struct Inputs {
    /// The Aeneas executable's path, size and modification time, then its
    /// arguments without the scratch directory, one per line.
    command: String,
    /// The module of each crate this one uses, `None` when it is unknown
    /// because that crate's translation failed.
    uses: Vec<(String, Option<Vec<u8>>)>,
}

/// Whether Aeneas, given the same LLBC, would write the same module again:
/// every input is the same, and none is unknown.
fn unchanged(stored: &Inputs, new: &Inputs) -> bool {
    stored == new && new.uses.iter().all(|(_, module)| module.is_some())
}

/// A crate's last successful Aeneas run, kept in
/// `$CARGO_TARGET_DIR/aeneas-cache/<crate>/`.
struct Cached {
    llbc: Vec<u8>,
    module: Vec<u8>,
    inputs: Inputs,
}

const INPUTS: &str = "inputs";

impl Cached {
    /// `None` if the cache is missing or incomplete.
    fn load(folder: &Path, translation: &Translation) -> io::Result<Option<Self>> {
        // The inputs file is written last, so with it the rest is there.
        let Some(command) = optional(fs::read(folder.join(INPUTS)))? else {
            return Ok(None);
        };
        let name = &translation.name;
        let Some(llbc) = optional(fs::read(folder.join(format!("{}.llbc", identifier(name)))))?
        else {
            return Ok(None);
        };
        let Some(module) = optional(fs::read(folder.join(module(name))))? else {
            return Ok(None);
        };
        let mut uses = Vec::new();
        for used in &translation.uses {
            let Some(found) = optional(fs::read(folder.join("uses").join(self::module(used))))?
            else {
                return Ok(None);
            };
            uses.push((used.clone(), Some(found)));
        }
        let command = String::from_utf8(command).map_err(Error::other)?;
        Ok(Some(Self {
            llbc,
            module,
            inputs: Inputs { command, uses },
        }))
    }

    /// Replaces the cache with this run, unless an input is unknown.
    fn store(
        folder: &Path,
        name: &str,
        llbc: &[u8],
        module: &[u8],
        inputs: &Inputs,
    ) -> io::Result<()> {
        match fs::remove_dir_all(folder) {
            Err(error) if error.kind() != ErrorKind::NotFound => return Err(error),
            _ => {}
        }
        if !inputs.uses.iter().all(|(_, module)| module.is_some()) {
            return Ok(());
        }
        fs::create_dir_all(folder.join("uses"))?;
        fs::write(folder.join(format!("{}.llbc", identifier(name))), llbc)?;
        fs::write(folder.join(self::module(name)), module)?;
        for (used, found) in &inputs.uses {
            if let Some(found) = found {
                fs::write(folder.join("uses").join(self::module(used)), found)?;
            }
        }
        fs::write(folder.join(INPUTS), &inputs.command)
    }
}

fn translate(
    root: &Path,
    target: &Path,
    check: bool,
    force: bool,
    crates: &[Translation],
) -> io::Result<()> {
    if run_translators(root, target, check, force, crates, translators())?.passed {
        Ok(())
    } else {
        Err(Error::other("one or more crate translations failed"))
    }
}

struct TranslationOutput {
    files: Vec<PathBuf>,
    passed: bool,
}

fn run_translators(
    root: &Path,
    target: &Path,
    check: bool,
    force: bool,
    crates: &[Translation],
    tools: (PathBuf, PathBuf),
) -> io::Result<TranslationOutput> {
    let temporary = target.join(format!("aeneas-{}", std::process::id()));
    fs::create_dir(&temporary)?;
    let result = translate_in(root, target, &temporary, check, force, crates, tools);
    let cleanup = fs::remove_dir_all(&temporary);
    result.and_then(|output| cleanup.map(|()| output))
}

/// The Charon and Aeneas executables: `$CHARON` and `$AENEAS` (the
/// executable or its installation folder), or the default installation.
fn translators() -> (PathBuf, PathBuf) {
    let charon = env::var_os("CHARON").map_or_else(
        || PathBuf::from("/home/souvik/tools/aeneas-xcrate/bin/charon"),
        PathBuf::from,
    );
    let aeneas = env::var_os("AENEAS").map_or_else(
        || PathBuf::from("/home/souvik/tools/aeneas-xcrate"),
        PathBuf::from,
    );
    let aeneas = if aeneas.is_dir() {
        aeneas.join("bin/aeneas")
    } else {
        aeneas
    };
    (charon, aeneas)
}

/// The Rust target every crate is translated for, on every host.
const RUST_TARGET: &str = "x86_64-unknown-linux-gnu";

fn translate_in(
    root: &Path,
    target: &Path,
    temporary: &Path,
    check: bool,
    force: bool,
    crates: &[Translation],
    (charon, aeneas): (PathBuf, PathBuf),
) -> io::Result<TranslationOutput> {
    let run = Run {
        root,
        target,
        charon,
        aeneas,
        force,
        crates,
        folders: translations(root)?
            .into_iter()
            .map(|translation| (translation.name, translation.folder))
            .collect(),
        finished: Mutex::new(HashMap::new()),
        changed: Condvar::new(),
    };
    // The crates translate side by side. Only the decision to skip Aeneas
    // waits for the crates a crate uses, so each is started after them:
    // every crate it uses has fewer uses of its own.
    let mut order: Vec<&Translation> = crates.iter().collect();
    order.sort_by_key(|translation| translation.uses.len());
    let next = AtomicUsize::new(0);
    let failed = AtomicBool::new(false);
    let files = Mutex::new(Vec::new());
    thread::scope(|scope| {
        for _ in 0..4 {
            scope.spawn(|| {
                while let Some(translation) = order.get(next.fetch_add(1, Ordering::Relaxed)) {
                    let name = &translation.name;
                    let result = translate_crate(&run, &temporary.join(name), translation);
                    run.finish(name, result.as_ref().ok().map(|(module, _)| module.clone()));
                    let result = result.and_then(|(module, reused)| {
                        deliver(&run, translation, &module, check).map(|written| {
                            files
                                .lock()
                                .unwrap_or_else(PoisonError::into_inner)
                                .extend(written);
                            reused
                        })
                    });
                    let _ = match result {
                        Ok(reused) => writeln!(
                            io::stdout().lock(),
                            "fictionet-{name}: {}",
                            match reused {
                                Reused::CharonAndAeneas => "unchanged, Charon and Aeneas skipped",
                                Reused::Aeneas => "unchanged, Aeneas skipped",
                                Reused::Nothing if check => "up to date",
                                Reused::Nothing => "generated",
                            }
                        ),
                        Err(error) => {
                            failed.store(true, Ordering::Relaxed);
                            writeln!(io::stderr().lock(), "fictionet-{name}: {error}")
                        }
                    };
                }
            });
        }
    });
    let mut files = files.into_inner().unwrap_or_else(PoisonError::into_inner);
    files.sort();
    Ok(TranslationOutput {
        files,
        passed: !failed.into_inner(),
    })
}

/// Splits the raw module, then writes or checks the umbrella and every group.
/// The translation cache keeps raw output, so a cached run also gets the
/// current grouping without rerunning Aeneas.
fn deliver(
    run: &Run<'_>,
    translation: &Translation,
    generated: &[u8],
    check: bool,
) -> io::Result<Vec<PathBuf>> {
    let folder = run.root.join(&translation.folder).join("verification");
    let module = module(&translation.name);
    let module = module.trim_end_matches(".lean");
    let source = std::str::from_utf8(generated).map_err(Error::other)?;
    let mut imports = split::Imports::new();
    for used in &translation.uses {
        let used_module = crate::module(used);
        let used_module = used_module.trim_end_matches(".lean");
        let files = used_files(run, used, used_module)?;
        imports.insert(used_module.to_owned(), split::exports(&files)?);
    }
    let files = split::split(source, module, &imports)?;
    for (relative, contents) in &files {
        let path = folder.join(relative);
        let old = optional(fs::read(&path))?;
        if old.as_deref() != Some(contents.as_bytes()) {
            if check {
                return Err(Error::other(format!(
                    "{} differs; run cargo xtask aeneas",
                    path.display()
                )));
            }
            fs::create_dir_all(
                path.parent()
                    .ok_or_else(|| Error::other("translation has no parent"))?,
            )?;
            fs::write(path, contents)?;
        }
    }
    let groups = folder.join(module).join("Groups");
    if groups.exists() {
        for entry in fs::read_dir(&groups)? {
            let path = entry?.path();
            let relative = path.strip_prefix(&folder).map_err(Error::other)?;
            if !files.contains_key(&relative.to_string_lossy().into_owned()) {
                if check {
                    return Err(Error::other(format!(
                        "{} is stale; run cargo xtask aeneas",
                        path.display()
                    )));
                }
                fs::remove_file(path)?;
            }
        }
    }
    let mut written: Vec<PathBuf> = files
        .into_keys()
        .map(|relative| folder.join(relative))
        .collect();
    written.extend(pz::deliver(
        &run.root.join(&translation.folder),
        &identifier(&translation.name),
        module,
        source,
        check,
    )?);
    Ok(written)
}

/// The Lean files of a crate this one uses, by path under its verification
/// folder: split from this invocation's module when it translates that
/// crate, otherwise read from the folder, as groups or as one module.
fn used_files(
    run: &Run<'_>,
    used: &str,
    used_module: &str,
) -> io::Result<BTreeMap<String, String>> {
    if run.crates.iter().any(|known| known.name == *used) {
        let source = run
            .used_module(used)?
            .ok_or_else(|| Error::other(format!("fictionet-{used} translation failed")))?;
        let source = std::str::from_utf8(&source).map_err(Error::other)?;
        return split::split(source, used_module, &split::Imports::new());
    }
    let folder = run.root.join(&run.folders[used]).join("verification");
    let mut files = BTreeMap::new();
    let groups = folder.join(used_module).join("Groups");
    if groups.is_dir() {
        for entry in fs::read_dir(groups)? {
            let path = entry?.path();
            let relative = path.strip_prefix(&folder).map_err(Error::other)?;
            files.insert(
                relative.to_string_lossy().into_owned(),
                fs::read_to_string(path)?,
            );
        }
    } else {
        let path = format!("{used_module}.lean");
        files.insert(path.clone(), fs::read_to_string(folder.join(path))?);
    }
    Ok(files)
}

/// The items of a crate that no translation includes. They only format or
/// compare text: Aeneas's library models no `str` or `fmt` operation, so each
/// would translate to axioms that the crate's proofs cannot reason about.
/// No parse or emit path uses them. Every `Debug` and `Display` impl of the
/// crate's types is left out (a `Display` impl may write with `{:?}`), with
/// the `core::error::Error` impls that require both, and in
/// codec the `view::text` module (name and value equality, the text
/// printer) and `ascii::trim_ows_str` (the `str` twin of `trim_ows`). A
/// caller of a left-out item must be left out too: Aeneas stops on a call to
/// an item it does not have.
fn left_out(name: &str) -> Vec<String> {
    let krate = identifier(name);
    let mut items = vec![
        format!("{{impl core::fmt::Debug for {krate}}}"),
        format!("{{impl core::fmt::Display for {krate}}}"),
        format!("{{impl core::error::Error for {krate}}}"),
    ];
    if name == "codec" {
        items.push(format!("{krate}::view::text"));
        items.push(format!("{krate}::ascii::trim_ows_str"));
    }
    items
}

/// The crate's Lean module, and the steps reused to get it.
fn translate_crate(
    run: &Run<'_>,
    output: &Path,
    translation: &Translation,
) -> io::Result<(Vec<u8>, Reused)> {
    let name = &translation.name;
    fs::create_dir(output)?;
    // The LLBC records the path Charon wrote it to, so the path stays the
    // same from run to run for the LLBC to be compared with the cached one.
    let llbc = run.target.join("aeneas-llbc");
    fs::create_dir_all(&llbc)?;
    let llbc = llbc.join(format!("{}.llbc", identifier(name)));
    let mut extract = charon_command(run, output, translation, &llbc);
    let (extracted, charon_skipped) = extract_llbc(run, translation, &mut extract, &llbc)?;
    let crates = aeneas_crates(translation);
    let command = aeneas_record(run, &llbc, &crates)?;
    let inputs = || -> io::Result<Inputs> {
        let mut found = Vec::new();
        for used in &translation.uses {
            found.push((used.clone(), run.used_module(used)?));
        }
        Ok(Inputs {
            command: command.clone(),
            uses: found,
        })
    };
    let cache = run.cache(name);
    let cached = if run.force {
        None
    } else {
        Cached::load(&cache, translation)?
    };
    // Finding the inputs waits for the crates this one uses, so it is done
    // only once the LLBC matches.
    let known = if let Some(cached) = cached.filter(|cached| cached.llbc == extracted) {
        let new = inputs()?;
        if unchanged(&cached.inputs, &new) {
            let reused = if charon_skipped {
                Reused::CharonAndAeneas
            } else {
                Reused::Aeneas
            };
            return Ok((cached.module, reused));
        }
        Some(new)
    } else {
        None
    };
    let generated = run_aeneas(run, output, translation, &llbc, &crates)?;
    let inputs = match known {
        Some(known) => known,
        None => inputs()?,
    };
    Cached::store(&cache, name, &extracted, &generated, &inputs)?;
    Ok((generated, Reused::Nothing))
}

/// The Charon command that extracts the crate's LLBC to `llbc`, with the
/// bodies of the crates it uses and without the items `left_out` names.
fn charon_command(run: &Run<'_>, output: &Path, translation: &Translation, llbc: &Path) -> Command {
    let Translation { name, folder, uses } = translation;
    let mut extract = scoped(&run.charon, "8G");
    let (flags, model_flags) = model_rustflags(|name| env::var_os(name));
    extract
        .env(flags, model_flags)
        .current_dir(run.root.join(folder))
        .env("TMPDIR", output)
        .args([
            "cargo",
            "--preset=aeneas",
            "--error-on-warnings",
            "--include",
            "core::num::_::wrapping_neg",
            "--dest-file",
        ])
        .arg(llbc);
    if !TRANSLATED_AS_CORE.contains(&name.as_str()) {
        extract.args(["--opaque", "core::cmp"]);
    }
    for item in left_out(name) {
        extract.args(["--exclude", &item]);
    }
    // Charon shapes each signature from its body (it drops trait clauses the
    // body never uses), so it reads the bodies of the crates this one uses.
    // Aeneas then keeps only their signatures: `-external-crate` in
    // `aeneas_crates`.
    for used in uses {
        extract.args(["--include", &identifier(used)]);
        for item in left_out(used) {
            extract.args(["--exclude", &item]);
        }
    }
    // Translate the same Rust target on every host, including standard-library MIR.
    extract.args(["--", "--lib", "--target", RUST_TARGET]);
    extract
}

/// The Aeneas options every crate is translated with.
/// `-no-source-lines`: doc comments name the Rust file but not the lines,
/// so a line added in Rust leaves the Lean of later functions unchanged
/// and Lake does not re-check them.
const AENEAS_OPTIONS: [&str; 8] = [
    "-no-source-lines",
    "-backend",
    "lean",
    "-no-progress-bar",
    "-warnings-as-errors",
    "-abort-on-error",
    "-max-recdepth",
    "8192",
];

/// The crates translated as core is: `core::cmp` not opaque, and loops kept
/// as Aeneas's `loop` instead of recursion. Their proofs are written against
/// that form.
const TRANSLATED_AS_CORE: [&str; 6] = [
    "core",
    "network",
    "kdf",
    "core-examples",
    "proto-domain-names",
    "interface-byte-stream",
];

/// The Aeneas arguments that depend on the crate: the crates it uses, whose
/// signatures only are kept, and loops as recursion outside the crates
/// translated as core is.
fn aeneas_crates(translation: &Translation) -> Vec<String> {
    let mut crates = Vec::new();
    for used in &translation.uses {
        crates.extend(["-external-crate".to_owned(), identifier(used)]);
    }
    if !TRANSLATED_AS_CORE.contains(&translation.name.as_str()) {
        crates.push("-loops-to-rec".to_owned());
    }
    crates
}

/// The Aeneas executable and arguments as the cache records them: path,
/// size and modification time, then each argument on its own line, without
/// the scratch directory.
fn aeneas_record(run: &Run<'_>, llbc: &Path, crates: &[String]) -> io::Result<String> {
    let metadata = fs::metadata(&run.aeneas)?;
    let modified = metadata
        .modified()?
        .duration_since(UNIX_EPOCH)
        .map_err(Error::other)?
        .as_nanos();
    let mut command = format!("{}\n{}\n{modified}\n", run.aeneas.display(), metadata.len());
    for argument in AENEAS_OPTIONS {
        command.extend([argument, "\n"]);
    }
    command.extend([llbc.to_string_lossy().as_ref(), "\n"]);
    for argument in crates {
        command.extend([argument.as_str(), "\n"]);
    }
    Ok(command)
}

/// Runs Aeneas on the LLBC into `output` and returns the module it wrote.
fn run_aeneas(
    run: &Run<'_>,
    output: &Path,
    translation: &Translation,
    llbc: &Path,
    crates: &[String],
) -> io::Result<Vec<u8>> {
    let name = &translation.name;
    // 48G, not 8G: the old TCP engine's translation was killed at 8G, at 16G on
    // AWS, and at 24G.
    let mut generate = scoped(&run.aeneas, "48G");
    // A 32 MB minor heap per thread instead of 2 MB: on TLS this cut minor
    // collections 15x, CPU time by about 40%, and the output is unchanged
    // (crm/ideas/aeneas-speed-20261116.md).
    generate
        .current_dir(run.root)
        .env("TMPDIR", output)
        .env("OCAMLRUNPARAM", "s=4M")
        .args(AENEAS_OPTIONS)
        .arg("-dest")
        .arg(output)
        .arg(llbc)
        .args(crates);
    execute(
        &mut generate,
        &run.target.join(format!("{name}-aeneas.log")),
    )
    .map_err(|error| Error::other(format!("Aeneas failed: {error}")))?;
    fs::read(output.join(module(name)))
}

/// The steps a crate's translation reused from an earlier run.
#[derive(Clone, Copy)]
enum Reused {
    Nothing,
    Aeneas,
    CharonAndAeneas,
}

/// The crate's LLBC, and whether Charon was skipped for it: it is, and the
/// LLBC it last wrote is used, when every input `charon_inputs` lists is the
/// same as on that run and the LLBC file is still the one it wrote.
fn extract_llbc(
    run: &Run<'_>,
    translation: &Translation,
    extract: &mut Command,
    llbc: &Path,
) -> io::Result<(Vec<u8>, bool)> {
    let record = run.target.join("charon-cache").join(&translation.name);
    let inputs = charon_inputs(run, translation, extract, &|name| env::var_os(name))?;
    let recorded = |extracted: &[u8]| {
        let mut digest = Digest::new();
        digest.bytes(extracted);
        format!("{inputs}\n{}\n", digest.finish())
    };
    if !run.force
        && let (Some(stored), Some(extracted)) =
            (optional(fs::read(&record))?, optional(fs::read(llbc))?)
        && stored == recorded(&extracted).as_bytes()
    {
        return Ok((extracted, true));
    }
    match fs::remove_file(&record) {
        Err(error) if error.kind() != ErrorKind::NotFound => return Err(error),
        _ => {}
    }
    let name = &translation.name;
    execute(extract, &run.target.join(format!("{name}-charon.log")))
        .map_err(|error| Error::other(format!("Charon failed: {error}")))?;
    let extracted = fs::read(llbc)?;
    fs::create_dir_all(run.target.join("charon-cache"))?;
    fs::write(&record, recorded(&extracted))?;
    Ok((extracted, false))
}

/// Select the plain SIMD bodies in every target crate. Charon applies its
/// `--rustc-arg` only to the selected crate, so pass this through Cargo.
fn model_rustflags(variable: impl Fn(&str) -> Option<OsString>) -> (&'static str, OsString) {
    const MODEL: &str = "--cfg=fictionet_model";
    if let Some(mut flags) = variable("CARGO_ENCODED_RUSTFLAGS") {
        if !flags.is_empty() {
            flags.push("\u{1f}");
        }
        flags.push(MODEL);
        return ("CARGO_ENCODED_RUSTFLAGS", flags);
    }
    let mut flags = variable("RUSTFLAGS")
        .or_else(|| variable("CARGO_BUILD_RUSTFLAGS"))
        .unwrap_or_default();
    if !flags.is_empty() {
        flags.push(" ");
    }
    flags.push(MODEL);
    ("RUSTFLAGS", flags)
}

/// Environment variables through which Cargo or rustc change what Charon
/// compiles.
const CARGO_ENVIRONMENT: [&str; 11] = [
    "CHARON_CACHE_DIR",
    "CHARON_MIRI_SYSROOTS",
    "RUSTFLAGS",
    "CARGO_ENCODED_RUSTFLAGS",
    "CARGO_BUILD_RUSTFLAGS",
    "CARGO_BUILD_TARGET",
    "CARGO_HOME",
    "RUSTC",
    "RUSTC_WRAPPER",
    "RUSTC_WORKSPACE_WRAPPER",
    "RUSTUP_TOOLCHAIN",
];

/// A digest of everything that decides the LLBC Charon writes for a crate:
/// - its command line and working folder, which hold the LLBC's path;
/// - `charon`, and `charon-driver` beside it, by path, size and modification
///   time. The driver links one build of rustc's driver library, so it also
///   fixes the toolchain Charon compiles with;
/// - every file in the crate's folder and in the folder of each crate it
///   uses, except `verification/`, hidden folders and `target`
///   (`a_crate_reads_only_its_folder_and_the_crates_it_uses` checks that no
///   source reaches past them);
/// - the workspace's `Cargo.toml`, `Cargo.lock`, `rust-toolchain.toml` and
///   `rust-toolchain`; Cargo's configuration in `.cargo/` of the crate's
///   folder and every folder above it and in `$CARGO_HOME`; and the
///   environment variables in `CARGO_ENVIRONMENT`.
///
/// Registry crates are fixed by `Cargo.lock`, whose checksums Cargo checks.
/// `variable` reads the environment.
fn charon_inputs(
    run: &Run<'_>,
    translation: &Translation,
    extract: &Command,
    variable: &dyn Fn(&str) -> Option<OsString>,
) -> io::Result<String> {
    let mut digest = Digest::new();
    digest.command(extract);
    digest.executable(&run.charon)?;
    digest.executable(&run.charon.with_file_name("charon-driver"))?;
    digest.tree(&run.root.join(&translation.folder), &["verification"])?;
    for used in &translation.uses {
        let folder = run
            .folders
            .get(used)
            .ok_or_else(|| Error::other(format!("fictionet-{used} is not translated")))?;
        digest.tree(&run.root.join(folder), &["verification"])?;
    }
    for file in [
        "Cargo.toml",
        "Cargo.lock",
        "rust-toolchain.toml",
        "rust-toolchain",
    ] {
        digest.file(&run.root.join(file))?;
    }
    for folder in run.root.join(&translation.folder).ancestors() {
        digest.file(&folder.join(".cargo/config.toml"))?;
        digest.file(&folder.join(".cargo/config"))?;
    }
    let home = variable("HOME").unwrap_or_default();
    let cargo_home =
        variable("CARGO_HOME").map_or_else(|| Path::new(&home).join(".cargo"), PathBuf::from);
    digest.file(&cargo_home.join("config.toml"))?;
    digest.file(&cargo_home.join("config"))?;
    for name in CARGO_ENVIRONMENT {
        digest.text(name);
        let value = extract
            .get_envs()
            .find(|(key, _)| *key == name)
            .map_or_else(
                || variable(name),
                |(_, value)| value.map(OsStr::to_os_string),
            );
        match value {
            Some(value) => {
                digest.bytes(b"set");
                digest.text(value);
            }
            None => digest.bytes(b"unset"),
        }
    }
    Ok(digest.finish())
}

/// A Lean package: a folder in the workspace with a `lakefile.lean`.
struct Package {
    /// The folder, relative to the workspace root.
    folder: PathBuf,
    /// The workspace packages its lakefile requires, by folder.
    requires: Vec<PathBuf>,
    /// The packages outside the workspace it requires, such as the Aeneas
    /// library, by absolute folder.
    outside: Vec<PathBuf>,
}

/// The folders named by a lakefile's `require <name> from "<path>"` lines,
/// for a lakefile in `folder`: those in the workspace relative to `root`,
/// then the others, such as the Aeneas library's, joined to `root`.
fn requires(
    lakefile: &str,
    root: &Path,
    folder: &Path,
    aeneas: Option<&Path>,
) -> (Vec<PathBuf>, Vec<PathBuf>) {
    let mut inside = Vec::new();
    let mut outside = Vec::new();
    for line in lakefile.lines() {
        let Some((name, source)) = line
            .trim_start()
            .strip_prefix("require ")
            .and_then(|rest| rest.split_once(" from "))
        else {
            continue;
        };
        let path = match source.strip_prefix('"') {
            Some(quoted) => quoted.split_once('"').map(|(path, _)| Path::new(path)),
            None if name == "aeneas" && source.contains("IO.getEnv \"AENEAS_LEAN\"") => {
                aeneas.or_else(|| source.rsplit('"').nth(1).map(Path::new))
            }
            None => None,
        };
        let Some(path) = path else {
            continue;
        };
        let path = folder.join(path);
        match normal(&path) {
            Some(path) => inside.push(path),
            None => outside.push(root.join(path)),
        }
    }
    (inside, outside)
}

fn named_requires(lakefile: &str) -> impl Iterator<Item = (&str, &str)> {
    lakefile.lines().filter_map(|line| {
        let (name, path) = line
            .trim_start()
            .strip_prefix("require ")?
            .split_once(" from \"")?;
        Some((name.trim(), path.split_once('"')?.0))
    })
}

/// Check each build's own dependency closure before Lake can shadow a package
/// or module, including on a build cache hit. Return every workspace package
/// the chosen packages can import from.
fn check_lake_names<'a>(
    root: &Path,
    packages: &'a [Package],
    chosen: &[&'a Package],
) -> io::Result<HashSet<&'a Path>> {
    let mut sources = HashMap::new();
    let mut closure = HashSet::new();
    for selected in chosen {
        let mut pending = vec![*selected];
        let mut visited = Vec::new();
        let mut names = HashMap::new();
        let mut modules = HashMap::new();
        while let Some(package) = pending.pop() {
            if visited.contains(&package.folder) {
                continue;
            }
            visited.push(package.folder.clone());
            closure.insert(package.folder.as_path());
            let folder = root.join(&package.folder);
            let lakefile = fs::read_to_string(folder.join("lakefile.lean"))?;
            for (name, path) in named_requires(&lakefile) {
                let path = folder.join(path).canonicalize()?;
                if let Some(previous) = names.insert(path.clone(), name.to_owned())
                    && previous != name
                {
                    return Err(Error::other(format!(
                        "{}: package {} is required as both {previous} and {name}",
                        selected.folder.display(),
                        path.display()
                    )));
                }
            }
            if !sources.contains_key(&package.folder) {
                sources.insert(package.folder.clone(), lean_modules(&folder)?);
            }
            for module in &sources[&package.folder] {
                if let Some(previous) = modules.insert(module.clone(), &package.folder) {
                    return Err(Error::other(format!(
                        "{}: module {module} is provided by both {} and {}",
                        selected.folder.display(),
                        previous.display(),
                        package.folder.display()
                    )));
                }
            }
            for required in &package.requires {
                let dependency = packages
                    .iter()
                    .find(|known| known.folder == *required)
                    .ok_or_else(|| {
                        Error::other(format!("{} has no lakefile.lean", required.display()))
                    })?;
                pending.push(dependency);
            }
        }
    }
    Ok(closure)
}

/// The name each package in the dependency closures of `chosen` is required
/// under, by its canonical folder. Lake tells packages apart by that name.
fn required_names(
    root: &Path,
    packages: &[Package],
    chosen: &[&Package],
) -> io::Result<HashMap<PathBuf, String>> {
    let mut names = HashMap::new();
    let mut pending = chosen.to_vec();
    let mut visited = Vec::new();
    while let Some(package) = pending.pop() {
        if visited.contains(&&package.folder) {
            continue;
        }
        visited.push(&package.folder);
        let folder = root.join(&package.folder);
        let lakefile = fs::read_to_string(folder.join("lakefile.lean"))?;
        for (name, path) in named_requires(&lakefile) {
            names
                .entry(folder.join(path).canonicalize()?)
                .or_insert_with(|| name.to_owned());
        }
        pending.extend(
            packages
                .iter()
                .filter(|known| package.requires.contains(&known.folder)),
        );
    }
    Ok(names)
}

/// Nested packages own their modules; hidden folders and target hold build output.
fn lean_modules(folder: &Path) -> io::Result<Vec<String>> {
    let mut modules = Vec::new();
    let mut pending = vec![PathBuf::new()];
    while let Some(relative) = pending.pop() {
        for entry in fs::read_dir(folder.join(&relative))? {
            let entry = entry?;
            let name = entry.file_name();
            if entry.file_type()?.is_dir() {
                if !name.to_string_lossy().starts_with('.')
                    && name != "target"
                    && !entry.path().join("lakefile.lean").exists()
                    && !entry.path().join("lakefile.toml").exists()
                {
                    pending.push(relative.join(name));
                }
            } else if entry.path().extension().is_some_and(|ext| ext == "lean")
                && name != "lakefile.lean"
            {
                modules.push(
                    relative
                        .join(name)
                        .with_extension("")
                        .components()
                        .map(|part| part.as_os_str().to_string_lossy())
                        .collect::<Vec<_>>()
                        .join("."),
                );
            }
        }
    }
    modules.sort();
    Ok(modules)
}

/// A relative path with `.` and `..` folded away, or `None` if it climbs
/// above where it starts.
fn normal(path: &Path) -> Option<PathBuf> {
    let mut folded = PathBuf::new();
    for component in path.components() {
        match component {
            Component::CurDir => {}
            Component::ParentDir if folded.pop() => {}
            Component::Normal(part) => folded.push(part),
            _ => return None,
        }
    }
    Some(folded)
}

/// Every Lean package in the workspace, outside hidden folders and `target`.
fn packages(root: &Path) -> io::Result<Vec<Package>> {
    let aeneas = env::var_os("AENEAS_LEAN").map(PathBuf::from);
    let mut found = Vec::new();
    let mut pending = vec![PathBuf::new()];
    while let Some(folder) = pending.pop() {
        for entry in fs::read_dir(root.join(&folder))? {
            let entry = entry?;
            let name = entry.file_name();
            if entry.file_type()?.is_dir() {
                if !name.to_string_lossy().starts_with('.') && name != "target" {
                    pending.push(folder.join(name));
                }
            } else if name == "lakefile.lean" {
                let lakefile = fs::read_to_string(entry.path())?;
                let (requires, outside) = requires(&lakefile, root, &folder, aeneas.as_deref());
                found.push(Package {
                    requires,
                    outside,
                    folder: folder.clone(),
                });
            }
        }
    }
    found.sort_by(|one, other| one.folder.cmp(&other.folder));
    Ok(found)
}

/// The crates' own packages, then every package that requires one of them,
/// directly or through another package.
fn dependents<'a>(packages: &'a [Package], folders: &[PathBuf]) -> io::Result<Vec<&'a Package>> {
    let mut chosen = Vec::new();
    for folder in folders {
        let package = packages
            .iter()
            .find(|package| package.folder == *folder)
            .ok_or_else(|| Error::other(format!("{} has no lakefile.lean", folder.display())))?;
        chosen.push(package);
    }
    loop {
        let before = chosen.len();
        for package in packages {
            let required = |chosen: &[&Package]| {
                package
                    .requires
                    .iter()
                    .any(|folder| chosen.iter().any(|known| known.folder == *folder))
            };
            if !chosen.iter().any(|known| known.folder == package.folder) && required(&chosen) {
                chosen.push(package);
            }
        }
        if chosen.len() == before {
            return Ok(chosen);
        }
    }
}

/// The Lake script that builds the requested packages in one workspace and
/// checks what each build claims.
const LAKE_DRIVER: &[u8] = include_bytes!("../Lake.lean");

/// The axiom check the driver runs on each package that builds.
const AXIOM_CHECK: &[u8] = include_bytes!("../Axioms.lean");
const REQUIRED_THEOREMS: &str = include_str!("../required-theorems.txt");

fn required_theorems<'a>(
    manifest: &'a str,
    packages: &'a [Package],
) -> impl Iterator<Item = io::Result<(&'a Path, &'a str)>> {
    manifest
        .lines()
        .filter(|line| !line.is_empty() && !line.starts_with('#'))
        .map(|line| {
            let (folder, theorem) = line
                .split_once(' ')
                .filter(|(_, theorem)| {
                    !theorem.is_empty() && !theorem.contains(char::is_whitespace)
                })
                .ok_or_else(|| Error::other(format!("invalid required theorem entry: {line}")))?;
            let folder = Path::new(folder);
            if !packages.iter().any(|package| package.folder == folder) {
                return Err(Error::other(format!(
                    "required theorem {theorem} belongs to missing package {}",
                    folder.display()
                )));
            }
            Ok((folder, theorem))
        })
}

/// The digests of what each package's `lake build` reads, computed once per
/// package and per folder outside the workspace.
struct LakeInputs<'a> {
    root: &'a Path,
    packages: &'a [Package],
    lake: &'a Path,
    found: HashMap<PathBuf, String>,
    outside: HashMap<PathBuf, String>,
}

impl LakeInputs<'_> {
    /// A digest of everything that decides whether the package in `folder`
    /// builds:
    /// - the Lake executable, build driver, axiom check and the package's folder;
    /// - every file in the package's folder: its Lean files, the checked-in
    ///   translation, `lakefile.lean`, `lean-toolchain` (the toolchain, which
    ///   elan never changes once installed) and `lake-manifest.json`. Hidden
    ///   folders, which hold Lake's output in `.lake`, and `target` are left
    ///   out;
    /// - every file in each folder outside the workspace it requires, hidden
    ///   folders left out: for the Aeneas library, its Lean files,
    ///   `lakefile.lean`, `lean-toolchain`, and `lake-manifest.json`, which
    ///   fixes the revision of each package Lake fetched into its
    ///   `.lake/packages` (Mathlib and the rest);
    /// - the digest of each workspace package it requires, found the same
    ///   way, so a change in any of them changes this one too.
    fn digest(&mut self, folder: &Path) -> io::Result<String> {
        self.digest_within(folder, self.packages.len())
    }

    /// `digest`, giving up after `depth` levels of requires: deeper means a
    /// cycle, which Lake rejects too.
    fn digest_within(&mut self, folder: &Path, depth: usize) -> io::Result<String> {
        if let Some(found) = self.found.get(folder) {
            return Ok(found.clone());
        }
        let package = self
            .packages
            .iter()
            .find(|package| package.folder == folder)
            .ok_or_else(|| Error::other(format!("{} has no lakefile.lean", folder.display())))?;
        let Some(depth) = depth.checked_sub(1) else {
            return Err(Error::other("the lakefiles require each other"));
        };
        let mut digest = Digest::new();
        digest.text(self.lake);
        digest.text(self.root.join(folder));
        digest.bytes(LAKE_DRIVER);
        digest.bytes(AXIOM_CHECK);
        digest.bytes(REQUIRED_THEOREMS.as_bytes());
        digest.tree(&self.root.join(folder), &[])?;
        for outside in &package.outside {
            if !self.outside.contains_key(outside) {
                let mut library = Digest::new();
                library.tree(outside, &[])?;
                self.outside.insert(outside.clone(), library.finish());
            }
            digest.text(outside);
            digest.text(&self.outside[outside]);
        }
        for required in &package.requires {
            digest.text(required);
            digest.text(self.digest_within(required, depth)?);
        }
        let found = digest.finish();
        self.found.insert(folder.to_owned(), found.clone());
        Ok(found)
    }
}

fn lake() -> PathBuf {
    env::var_os("LAKE").map_or_else(
        || {
            let home = env::var_os("HOME").unwrap_or_default();
            Path::new(&home).join(".elan/bin/lake")
        },
        PathBuf::from,
    )
}

const AENEAS_COMMIT: &str = "6a57732d7c974a91de600b952cc8747c474fccc0";
const CHARON_COMMIT: &str = "454586e9b770231e66d2062993e632dfc06463e2";

fn clean_revision(path: &Path, expected: &str) -> io::Result<Checkout> {
    let checkout = Checkout::new(path);
    if checkout.commit != expected {
        return Err(Error::other(format!(
            "{}: expected translator commit {expected}, found {}",
            path.display(),
            checkout.commit
        )));
    }
    if !checkout.changes.is_empty() {
        return Err(Error::other(format!(
            "{}: translator checkout is dirty:\n{}",
            path.display(),
            checkout.changes.join("\n")
        )));
    }
    Ok(checkout)
}

fn git_root(path: &Path) -> io::Result<PathBuf> {
    let root = command_output(
        Command::new("git")
            .arg("-C")
            .arg(path)
            .args(["rev-parse", "--show-toplevel"]),
    );
    PathBuf::from(&root).canonicalize().map_err(|error| {
        Error::other(format!(
            "{}: cannot locate translator Git checkout ({root}): {error}",
            path.display()
        ))
    })
}

fn aeneas_library() -> PathBuf {
    env::var_os("AENEAS_LEAN").map_or_else(
        || PathBuf::from("/home/souvik/tools/aeneas-xcrate/backends/lean"),
        PathBuf::from,
    )
}

/// Use the exact source checkouts and require each executable's embedded
/// revision to agree, including when its location is overridden.
fn pinned_translators(root: &Path) -> io::Result<(Tool, Tool, Checkout, Checkout)> {
    let library = aeneas_library().canonicalize()?;
    let aeneas_root = git_root(&library)?;
    let aeneas_lean = clean_revision(&library, AENEAS_COMMIT)?;
    if library != aeneas_root.join("backends/lean") {
        return Err(Error::other(format!(
            "{}: expected the pinned checkout's backends/lean",
            library.display()
        )));
    }
    let (charon, aeneas) = translators();
    let aeneas = aeneas.canonicalize()?;
    if !aeneas.starts_with(&aeneas_root) {
        return Err(Error::other(format!(
            "{}: expected Aeneas built in {}",
            aeneas.display(),
            aeneas_root.display()
        )));
    }
    let charon = charon.canonicalize()?;
    let charon_root = git_root(
        charon
            .parent()
            .ok_or_else(|| Error::other("Charon has no parent directory"))?,
    )?;
    let charon_source = if charon_root == aeneas_root {
        aeneas_root.join("charon")
    } else {
        charon_root
    };
    let charon_checkout = clean_revision(&charon_source, CHARON_COMMIT)?;
    let driver = charon.with_file_name("charon-driver").canonicalize()?;
    if driver.parent() != charon.parent() {
        return Err(Error::other(
            "charon-driver must be installed with the pinned Charon",
        ));
    }
    let charon = Tool::new(&charon, &["version"], root);
    let aeneas = Tool::new(&aeneas, &["-version"], root);
    if !charon.version.ends_with(&format!(" ({CHARON_COMMIT})")) {
        return Err(Error::other(format!(
            "{}: rebuild Charon at {CHARON_COMMIT}; found {}",
            charon.path.display(),
            charon.version
        )));
    }
    if aeneas.version != format!("aeneas {AENEAS_COMMIT}") {
        return Err(Error::other(format!(
            "{}: rebuild Aeneas with AENEAS_VERSION={AENEAS_COMMIT}; found {}",
            aeneas.path.display(),
            aeneas.version
        )));
    }
    Ok((charon, aeneas, charon_checkout, aeneas_lean))
}

/// The merge bar for the crates: each translation checked, each crate's Lean
/// package built, then every package that requires one of them. A package
/// is not built again when every input its `LakeInputs::digest` covers is
/// the same as on its last passing build; `force` builds every package and
/// translates every crate.
///
/// Each run leaves a record in `$CARGO_TARGET_DIR/verify-runs/`: the
/// commit, the tools and the target it verified with, and what passed
/// (`VerifyRun`).
fn verify(
    root: &Path,
    target: &Path,
    force: bool,
    since: Option<&OsStr>,
    crates: &[Translation],
    folders: &[PathBuf],
) -> io::Result<()> {
    let packages = packages(root)?;
    let chosen = dependents(&packages, folders)?;
    let needed = check_lake_names(root, &packages, &chosen)?;
    for requirement in required_theorems(REQUIRED_THEOREMS, &packages) {
        requirement?;
    }
    // An axiom can originate in a dependency, so verify the output of every
    // translator whose modules the Lake build can load, as well as affected
    // Rust crates and their dependencies.
    let all = translations(root)?;
    let names: HashSet<_> = all
        .iter()
        .filter(|known| {
            crates.iter().any(|krate| krate.name == known.name)
                || needed.contains(known.folder.join("verification").as_path())
        })
        .flat_map(|known| std::iter::once(&known.name).chain(&known.uses))
        .cloned()
        .collect();
    let all: Vec<_> = all
        .into_iter()
        .filter(|known| names.contains(&known.name))
        .collect();
    let lake = lake();
    let mut run = VerifyRun::start(root, since, &lake, &all, &chosen)?;
    // The translations print their own lines.
    let generated = run_translators(
        root,
        target,
        true,
        force,
        &all,
        (run.charon.path.clone(), run.aeneas.path.clone()),
    )?;
    let mut inputs = LakeInputs {
        root,
        packages: &packages,
        lake: &lake,
        found: HashMap::new(),
        outside: HashMap::new(),
    };
    let built = verify_lake_packages(
        &mut inputs,
        target,
        force,
        &chosen,
        &generated.files,
        &run.aeneas_lean.path,
    )
    .is_ok();
    run.finish(&mut inputs, target, &chosen, generated.passed)?;
    let record = run.write(target)?;
    let _ = writeln!(
        io::stdout().lock(),
        "verification record: {}",
        record.display()
    );
    if generated.passed && built {
        Ok(())
    } else {
        Err(Error::other("verification failed"))
    }
}

/// A tool as one verify run used it.
#[derive(serde::Serialize)]
struct Tool {
    path: PathBuf,
    /// What the tool says its version is, or why it could not say.
    version: String,
    /// The executable's size and modification time, which the translation
    /// caches compare.
    size: Option<u64>,
    modified_nanos: Option<u128>,
}

impl Tool {
    fn new(path: &Path, version: &[&str], folder: &Path) -> Self {
        let metadata = fs::metadata(path).ok();
        Self {
            path: path.to_owned(),
            version: command_output(Command::new(path).args(version).current_dir(folder)),
            size: metadata.as_ref().map(fs::Metadata::len),
            modified_nanos: metadata
                .and_then(|metadata| metadata.modified().ok())
                .and_then(|time| time.duration_since(UNIX_EPOCH).ok())
                .map(|time| time.as_nanos()),
        }
    }
}

/// A Git checkout as one verify run used it.
#[derive(serde::Serialize)]
struct Checkout {
    path: PathBuf,
    /// `git rev-parse HEAD`, or why it could not be read.
    commit: String,
    /// `git status --porcelain`: the files that differ from the commit.
    changes: Vec<String>,
}

impl Checkout {
    fn new(path: &Path) -> Self {
        let status = command_output(
            Command::new("git")
                .arg("--no-optional-locks")
                .arg("-C")
                .arg(path)
                .args([
                    "status",
                    "--porcelain",
                    "--untracked-files=all",
                    "--ignore-submodules=none",
                ]),
        );
        Self {
            path: path.to_owned(),
            commit: command_output(
                Command::new("git")
                    .arg("-C")
                    .arg(path)
                    .args(["rev-parse", "HEAD"]),
            ),
            changes: status.lines().map(str::to_owned).collect(),
        }
    }
}

/// A command's trimmed standard output, or why it failed.
fn command_output(command: &mut Command) -> String {
    match command.stdin(Stdio::null()).stderr(Stdio::null()).output() {
        Ok(output) if output.status.success() => String::from_utf8_lossy(&output.stdout)
            .trim_end()
            .to_owned(),
        Ok(output) => format!("unavailable: {}", output.status),
        Err(error) => format!("unavailable: {error}"),
    }
}

/// A package's result in one verify run.
#[derive(serde::Serialize)]
struct PackageResult {
    folder: PathBuf,
    passed: bool,
    /// For a package that passed, the translation axioms its theorems rest on.
    axioms: Option<AxiomReport>,
}

/// What one `cargo xtask verify` checked and with what, so that a claim about
/// the Rust can be reproduced: the commit, Charon, Aeneas, the Aeneas Lean
/// library, Lake and Lean, the Rust target and the Cargo environment, then
/// the result of each translation and package.
#[derive(serde::Serialize)]
struct VerifyRun {
    started_nanos: u128,
    sdk: Checkout,
    since: Option<String>,
    rust_target: &'static str,
    charon: Tool,
    charon_checkout: Checkout,
    aeneas: Tool,
    /// The Aeneas Lean library the lakefiles require (`$AENEAS_LEAN`).
    aeneas_lean: Checkout,
    lake: Tool,
    lean_toolchain: String,
    /// The variables in `CARGO_ENVIRONMENT`, through which Cargo and rustc
    /// change what Charon compiles.
    cargo_environment: Vec<(String, Option<String>)>,
    crates: Vec<String>,
    translations_passed: Option<bool>,
    packages: Vec<PackageResult>,
}

impl VerifyRun {
    fn start(
        root: &Path,
        since: Option<&OsStr>,
        lake: &Path,
        crates: &[Translation],
        chosen: &[&Package],
    ) -> io::Result<Self> {
        let (charon, aeneas, charon_checkout, aeneas_lean) = pinned_translators(root)?;
        // elan picks Lake and Lean from the package's `lean-toolchain`.
        let package = chosen
            .first()
            .map_or_else(|| root.to_owned(), |package| root.join(&package.folder));
        Ok(Self {
            started_nanos: SystemTime::now()
                .duration_since(UNIX_EPOCH)
                .map_err(Error::other)?
                .as_nanos(),
            sdk: Checkout::new(root),
            since: since.map(|base| base.to_string_lossy().into_owned()),
            rust_target: RUST_TARGET,
            charon,
            charon_checkout,
            aeneas,
            aeneas_lean,
            lake: Tool::new(lake, &["--version"], &package),
            lean_toolchain: fs::read_to_string(package.join("lean-toolchain")).map_or_else(
                |error| format!("unavailable: {error}"),
                |text| text.trim().to_owned(),
            ),
            cargo_environment: CARGO_ENVIRONMENT
                .iter()
                .map(|name| {
                    let value = env::var_os(name).map(|value| value.to_string_lossy().into_owned());
                    ((*name).to_owned(), value)
                })
                .collect(),
            crates: crates.iter().map(|known| known.name.clone()).collect(),
            translations_passed: None,
            packages: Vec::new(),
        })
    }

    /// Records the results: a package passed when its passing record holds
    /// the digest of its current inputs.
    fn finish(
        &mut self,
        inputs: &mut LakeInputs<'_>,
        target: &Path,
        chosen: &[&Package],
        translated: bool,
    ) -> io::Result<()> {
        self.translations_passed = Some(translated);
        let passed = target.join("lake-passed");
        for package in chosen {
            let name = package.folder.to_string_lossy().replace('/', "-");
            let digest = inputs.digest(&package.folder)?;
            let stored = optional(fs::read(passed.join(&name)))?;
            let ok = stored.as_deref() == Some(digest.as_bytes());
            self.packages.push(PackageResult {
                folder: package.folder.clone(),
                passed: ok,
                axioms: if ok {
                    Some(AxiomReport::read(&passed.join(name + ".axioms"))?)
                } else {
                    None
                },
            });
        }
        Ok(())
    }

    /// Writes the record to `verify-runs/<start>.json` and returns its path.
    fn write(&self, target: &Path) -> io::Result<PathBuf> {
        let folder = target.join("verify-runs");
        fs::create_dir_all(&folder)?;
        let path = folder.join(format!("{}.json", self.started_nanos));
        fs::write(
            &path,
            serde_json::to_vec_pretty(self).map_err(Error::other)?,
        )?;
        Ok(path)
    }
}

fn verify_lake_packages(
    inputs: &mut LakeInputs<'_>,
    target: &Path,
    force: bool,
    chosen: &[&Package],
    generated: &[PathBuf],
    library: &Path,
) -> io::Result<()> {
    let root = inputs.root;
    let lake = inputs.lake;
    let packages = inputs.packages;
    verify_lake_packages_with(inputs, target, force, chosen, |pending| {
        LakeSession::start(
            root,
            target,
            lake,
            packages,
            chosen,
            ProofInputs {
                generated,
                library: Some(library),
                required: REQUIRED_THEOREMS,
            },
        )?
        .builds(pending)
    })
}

fn verify_lake_packages_with(
    inputs: &mut LakeInputs<'_>,
    target: &Path,
    force: bool,
    chosen: &[&Package],
    build: impl FnOnce(&[(PathBuf, PathBuf)]) -> io::Result<Vec<io::Result<()>>>,
) -> io::Result<()> {
    let mut pending = Vec::new();
    for package in chosen {
        let name = package.folder.to_string_lossy().replace('/', "-");
        let digest = inputs.digest(&package.folder)?;
        let stored = optional(fs::read(target.join("lake-passed").join(&name)))?;
        if force || stored.as_deref() != Some(digest.as_bytes()) {
            pending.push((
                inputs.root.join(&package.folder),
                target.join("lake-logs").join(name + ".log"),
            ));
        }
    }
    let root = inputs.root;
    let mut build = Some(build);
    let mut results = None;
    verify_packages(inputs, target, force, chosen, |folder, _| {
        let results = results.get_or_insert_with(|| {
            build.take().expect("one Lake build")(&pending)
                .map(|results| {
                    pending
                        .iter()
                        .map(|(folder, _)| folder.clone())
                        .zip(results)
                        .collect::<HashMap<_, _>>()
                })
                .map_err(|error| format!("Lake failed; {error}"))
        });
        match results {
            Ok(results) => results
                .remove(&root.join(folder))
                .unwrap_or_else(|| Err(Error::other("Lake omitted a package result"))),
            Err(error) => Err(Error::other(error.as_str())),
        }
    })
}

/// One Lake process, requested only after the first input cache miss.
struct LakeSession {
    child: Child,
    input: Option<ChildStdin>,
    output: BufReader<ChildStdout>,
    startup: PathBuf,
    token: String,
}

#[derive(Clone, Copy, Default)]
struct ProofInputs<'a> {
    generated: &'a [PathBuf],
    library: Option<&'a Path>,
    required: &'a str,
}

/// The Lake workspace for these chosen packages, under `target` by a digest
/// of the root and their folders, with the driver lakefile and the axiom
/// check written into it.
fn lake_workspace(root: &Path, target: &Path, chosen: &[&Package]) -> io::Result<PathBuf> {
    let mut digest = Digest::new();
    digest.text(root);
    for package in chosen {
        digest.text(&package.folder);
    }
    let dir = target.join("lake-workspaces").join(digest.finish());
    fs::create_dir_all(dir.join("aggregate"))?;
    for (file, source) in [("lakefile.lean", LAKE_DRIVER), ("Axioms.lean", AXIOM_CHECK)] {
        let file = dir.join(file);
        if optional(fs::read(&file))?.as_deref() != Some(source) {
            fs::write(&file, source)?;
        }
    }
    Ok(dir)
}

/// Writes the files the driver reads for the proof checks: `generated`, the
/// generated Lean files one per line, and `required`, each required theorem
/// after its package's canonical folder.
fn write_proof_inputs(
    root: &Path,
    dir: &Path,
    packages: &[Package],
    proofs: ProofInputs<'_>,
) -> io::Result<()> {
    let mut generated_files = String::new();
    for file in proofs.generated {
        let file = file
            .to_str()
            .ok_or_else(|| Error::other("generated file path is not UTF-8"))?;
        generated_files.push_str(file);
        generated_files.push('\n');
    }
    fs::write(dir.join("generated"), generated_files)?;
    let mut required = String::new();
    for entry in required_theorems(proofs.required, packages) {
        let (folder, theorem) = entry?;
        writeln!(
            required,
            "{}\t{theorem}",
            root.join(folder).canonicalize()?.display()
        )
        .expect("write to String");
    }
    fs::write(dir.join("required"), required)
}

/// Writes the chosen packages' Lean toolchain into the workspace and its
/// aggregate package. They must all use the same one.
fn write_toolchain(root: &Path, dir: &Path, chosen: &[&Package]) -> io::Result<()> {
    let mut toolchain = None;
    for package in chosen {
        let contents = fs::read(root.join(&package.folder).join("lean-toolchain"))?;
        if toolchain.as_ref().is_some_and(|known| *known != contents) {
            return Err(Error::other(
                "verification packages use different Lean toolchains",
            ));
        }
        toolchain = Some(contents);
    }
    let toolchain = toolchain.ok_or_else(|| Error::other("no verification packages"))?;
    fs::write(dir.join("lean-toolchain"), &toolchain)?;
    fs::write(dir.join("aggregate/lean-toolchain"), &toolchain)
}

/// A digest of every package's Lake configuration and that of the folders
/// outside the workspace it requires. The driver refreshes the aggregate
/// manifest when requirements or their pinned sources change.
fn lake_configuration(root: &Path, packages: &[Package]) -> io::Result<String> {
    let mut configuration = Digest::new();
    for package in packages {
        for folder in
            std::iter::once(root.join(&package.folder)).chain(package.outside.iter().cloned())
        {
            for name in [
                "lakefile.lean",
                "lakefile.toml",
                "lean-toolchain",
                "lake-manifest.json",
            ] {
                configuration.file(&folder.join(name))?;
            }
        }
    }
    Ok(configuration.finish())
}

/// `XTASK_LAKE_JOBS`, the cap on Lake worker threads, if it is set.
fn lake_jobs() -> io::Result<Option<u32>> {
    env::var_os("XTASK_LAKE_JOBS")
        .map(|jobs| {
            jobs.to_str()
                .and_then(|jobs| jobs.parse::<u32>().ok())
                .filter(|jobs| *jobs > 0)
                .ok_or_else(|| Error::other("XTASK_LAKE_JOBS must be a positive integer"))
        })
        .transpose()
}

/// Adds each chosen package to the driver's command, its name then its
/// folder.
fn add_lake_packages(
    command: &mut Command,
    root: &Path,
    packages: &[Package],
    chosen: &[&Package],
) -> io::Result<()> {
    // The workspace requires each package under the name its dependents
    // use. Under another name Lake would load the folder a second time,
    // and two sets of jobs would build into it at once.
    let names = required_names(root, packages, chosen)?;
    for (index, package) in chosen.iter().enumerate() {
        let folder = root.join(&package.folder);
        match names.get(&folder.canonicalize()?) {
            Some(name) => command.arg(name),
            None => command.arg(format!("verificationPackage{index}")),
        };
        command.arg(folder);
    }
    Ok(())
}

impl LakeSession {
    fn start(
        root: &Path,
        target: &Path,
        lake: &Path,
        packages: &[Package],
        chosen: &[&Package],
        proofs: ProofInputs<'_>,
    ) -> io::Result<Self> {
        let dir = lake_workspace(root, target, chosen)?;
        write_proof_inputs(root, &dir, packages, proofs)?;
        write_toolchain(root, &dir, chosen)?;
        let startup = dir.join("startup.log");
        fs::write(&startup, [])?;
        let configuration = lake_configuration(root, packages)?;
        let token = format!(
            "xtask-lake-{}-{:x}",
            std::process::id(),
            SystemTime::now()
                .duration_since(UNIX_EPOCH)
                .map_err(Error::other)?
                .as_nanos()
        );
        let mut command = scoped(lake, "16G");
        if let Some(jobs) = lake_jobs()? {
            command.env("LEAN_NUM_THREADS", jobs.to_string());
        }
        command
            .current_dir(&dir)
            .args(["script", "run", "verify"])
            .arg(&token)
            .arg(dir.join("aggregate"))
            .arg(configuration)
            .arg(proofs.library.unwrap_or_else(|| Path::new("")));
        add_lake_packages(&mut command, root, packages, chosen)?;
        let mut child = command
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(fs::OpenOptions::new().append(true).open(&startup)?)
            .spawn()
            .map_err(|error| {
                Error::new(
                    error.kind(),
                    format!("could not start {}: {error}", lake.display()),
                )
            })?;
        let input = child.stdin.take();
        let output = BufReader::new(
            child
                .stdout
                .take()
                .ok_or_else(|| Error::other("no Lake output"))?,
        );
        let mut session = Self {
            child,
            input,
            output,
            startup,
            token,
        };
        match session.reply(&session.startup.clone())?.as_str() {
            "ready" => {}
            "configuration-error" => return Err(Self::failure(&session.startup)),
            _ => return Err(session.interrupted()),
        }
        Ok(session)
    }

    fn reply(&mut self, log: &Path) -> io::Result<String> {
        let mut output = fs::OpenOptions::new().create(true).append(true).open(log)?;
        let prefix = format!("{}:", self.token);
        loop {
            let mut line = Vec::new();
            if self
                .output
                .by_ref()
                .take(1024)
                .read_until(b'\n', &mut line)?
                == 0
            {
                return Ok(String::new());
            }
            if let Some(reply) = String::from_utf8_lossy(&line).strip_prefix(&prefix) {
                return Ok(reply.trim_end().to_owned());
            }
            // Dependency hooks and custom targets may inherit the process stdout.
            output.write_all(&line)?;
        }
    }

    fn failure(log: &Path) -> Error {
        let output = fs::File::open(log).and_then(|file| diagnostics(BufReader::new(file)));
        let message = match output {
            Ok((first, tail)) => {
                String::from_utf8_lossy(if first.is_empty() { &tail } else { &first }).into_owned()
            }
            Err(error) => error.to_string(),
        };
        Error::other(format!(
            "Lake failed; log: {}\n{}",
            log.display(),
            message.trim_end()
        ))
    }

    fn interrupted(&self) -> Error {
        Error::other(format!(
            "verification infrastructure: Lake did not complete its protocol; {}",
            Self::failure(&self.startup)
        ))
    }

    fn builds(&mut self, requests: &[(PathBuf, PathBuf)]) -> io::Result<Vec<io::Result<()>>> {
        let input = self
            .input
            .as_mut()
            .ok_or_else(|| Error::other("Lake stopped"))?;
        for (folder, log) in requests {
            fs::write(log, [])?;
            for path in [folder, log] {
                let path = path
                    .to_str()
                    .ok_or_else(|| Error::other("Lake path is not UTF-8"))?;
                if path.contains('\n') {
                    return Err(Error::other("Lake path contains a newline"));
                }
                writeln!(input, "{path}")?;
            }
        }
        writeln!(input)?;
        input.flush()?;
        let mut results = Vec::new();
        for (_, log) in requests {
            let result = match self.reply(log)?.as_str() {
                "ok" => Ok(()),
                "error" => Err(Self::failure(log)),
                _ => Err(self.interrupted()),
            };
            let (_, tail) = diagnostics(BufReader::new(fs::File::open(log)?))?;
            fs::write(log, tail)?;
            results.push(result);
        }
        Ok(results)
    }

    #[cfg(test)]
    fn build(&mut self, folder: &Path, log: &Path) -> io::Result<()> {
        self.builds(&[(folder.to_owned(), log.to_owned())])?
            .pop()
            .ok_or_else(|| Error::other("Lake omitted a package result"))?
    }
}

impl Drop for LakeSession {
    fn drop(&mut self) {
        // EOF lets Lake finish before another invocation can write its dependencies.
        self.input.take();
        let _ = self.child.wait();
    }
}

/// A translation axiom: a declaration without a body in a module Aeneas
/// generated or in the Aeneas library.
#[derive(Debug, PartialEq, serde::Deserialize, serde::Serialize)]
struct Assumption {
    axiom: String,
    module: String,
}

/// A theorem of a hand-written module that rests on translation axioms.
#[derive(Debug, PartialEq, serde::Deserialize, serde::Serialize)]
struct AssumingTheorem {
    theorem: String,
    axioms: Vec<Assumption>,
}

/// One line of the axiom check's report.
#[derive(serde::Deserialize)]
#[serde(untagged)]
enum ReportLine {
    Theorem(AssumingTheorem),
    Translation { translation: Assumption },
}

/// What the axiom check (`Axioms.lean`) reported for a package that builds.
/// It fails the build on any other axiom, so a theorem missing here rests
/// only on `propext`, `Classical.choice` and `Quot.sound`.
#[derive(Debug, Default, PartialEq, serde::Serialize)]
struct AxiomReport {
    /// The theorems that rest on translation axioms.
    theorems: Vec<AssumingTheorem>,
    /// The translation axioms the package's generated modules declare.
    translation: Vec<Assumption>,
}

impl AxiomReport {
    /// The report at `path`; empty if there is none, as for a package that
    /// passed before the check existed.
    fn read(path: &Path) -> io::Result<Self> {
        let mut report = Self::default();
        let Some(contents) = optional(fs::read(path))? else {
            return Ok(report);
        };
        for line in contents.split(|byte| *byte == b'\n') {
            if line.is_empty() {
                continue;
            }
            match serde_json::from_slice(line).map_err(Error::other)? {
                ReportLine::Theorem(theorem) => report.theorems.push(theorem),
                ReportLine::Translation { translation } => report.translation.push(translation),
            }
        }
        Ok(report)
    }

    /// The counts for a package's result line, or nothing when both are zero.
    fn summary(&self) -> String {
        if self.theorems.is_empty() && self.translation.is_empty() {
            return String::new();
        }
        format!(
            "; {} theorems rest on translation axioms, and its translation assumes {} \
             declarations without bodies",
            self.theorems.len(),
            self.translation.len()
        )
    }
}

/// Where `verify_packages` keeps its files under the target directory.
struct LakeRecords {
    /// Each package's build log, and the axiom report of its last build.
    logs: PathBuf,
    /// The digest of each package's last passing build, and its axiom report.
    passed: PathBuf,
}

impl LakeRecords {
    fn create(target: &Path) -> io::Result<Self> {
        let records = Self {
            logs: target.join("lake-logs"),
            passed: target.join("lake-passed"),
        };
        fs::create_dir_all(&records.logs)?;
        fs::create_dir_all(&records.passed)?;
        Ok(records)
    }

    /// The name of a package's files: its folder with `-` for `/`.
    fn name(folder: &Path) -> String {
        folder.to_string_lossy().replace('/', "-")
    }

    /// Whether the package's inputs are those of its last passing build.
    /// When they are not, or `force` is set, the record of that build is
    /// removed.
    fn unchanged(&self, folder: &Path, digest: &str, force: bool) -> io::Result<bool> {
        let record = self.passed.join(Self::name(folder));
        let stored = if force {
            None
        } else {
            optional(fs::read(&record))?
        };
        if stored.is_some_and(|stored| stored == digest.as_bytes()) {
            return Ok(true);
        }
        match fs::remove_file(&record) {
            Err(error) if error.kind() != ErrorKind::NotFound => Err(error),
            _ => Ok(false),
        }
    }

    /// Builds the package with `build`, and if it passes records its digest
    /// and keeps its axiom report beside the record.
    fn build(
        &self,
        folder: &Path,
        digest: &str,
        build: &mut impl FnMut(&Path, &Path) -> io::Result<()>,
    ) -> io::Result<()> {
        let name = Self::name(folder);
        build(folder, &self.logs.join(name.clone() + ".log"))?;
        let report = self.passed.join(name.clone() + ".axioms");
        match fs::rename(self.logs.join(name.clone() + ".axioms"), &report) {
            Err(error) if error.kind() == ErrorKind::NotFound => match fs::remove_file(&report) {
                Err(error) if error.kind() != ErrorKind::NotFound => return Err(error),
                _ => {}
            },
            other => other?,
        }
        fs::write(self.passed.join(name), digest)
    }

    /// Prints the package's line: whether it builds, and if it does, what its
    /// theorems assume.
    fn report(&self, folder: &Path, result: &io::Result<bool>) -> io::Result<()> {
        let assumed = match result {
            Ok(_) => {
                let report = self.passed.join(Self::name(folder) + ".axioms");
                AxiomReport::read(&report)?.summary()
            }
            Err(_) => String::new(),
        };
        let _ = match result {
            Ok(true) => writeln!(
                io::stdout().lock(),
                "{}: builds, unchanged since it last built{assumed}",
                folder.display()
            ),
            Ok(false) => writeln!(io::stdout().lock(), "{}: builds{assumed}", folder.display()),
            Err(error) => writeln!(io::stderr().lock(), "{}: {error}", folder.display()),
        };
        Ok(())
    }
}

fn verify_packages(
    inputs: &mut LakeInputs<'_>,
    target: &Path,
    force: bool,
    chosen: &[&Package],
    mut build: impl FnMut(&Path, &Path) -> io::Result<()>,
) -> io::Result<()> {
    let records = LakeRecords::create(target)?;
    let mut failed = false;
    // Each chosen package's folder and whether it built, in build order.
    let mut finished: Vec<(&Path, bool)> = Vec::new();
    while finished.len() < chosen.len() {
        let done = |folder: &Path| finished.iter().any(|(known, _)| *known == folder);
        let ready = chosen.iter().find(|package| {
            !done(&package.folder)
                && package.requires.iter().all(|folder| {
                    done(folder) || !chosen.iter().any(|known| known.folder == *folder)
                })
        });
        let package = ready.ok_or_else(|| Error::other("the lakefiles require each other"))?;
        let folder = package.folder.as_path();
        let broken = package
            .requires
            .iter()
            .find(|required| finished.contains(&(required.as_path(), false)));
        let result = if let Some(required) = broken {
            Err(Error::other(format!(
                "not built, {} failed",
                required.display()
            )))
        } else {
            let digest = inputs.digest(folder)?;
            if records.unchanged(folder, &digest, force)? {
                Ok(true)
            } else {
                records.build(folder, &digest, &mut build).map(|()| false)
            }
        };
        records.report(folder, &result)?;
        failed |= result.is_err();
        finished.push((folder, result.is_ok()));
    }
    if failed {
        Err(Error::other("verification failed"))
    } else {
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn diagnostics_retain_the_first_error_and_bound_the_tail() -> io::Result<()> {
        let error = b"Fatal error: translation failed\nSource: 'source.rs', lines 3:4-5:6\n";
        let noise = b"Called from translation\n".repeat(4096);
        let input = [noise.as_slice(), error, noise.as_slice()].concat();
        let (first, tail) = diagnostics(input.as_slice())?;
        assert!(first.starts_with(error));
        assert!(first.len() <= 4096);
        assert!(tail.len() <= 16384);
        assert!(input.ends_with(&tail));
        Ok(())
    }

    #[test]
    fn a_crate_uses_everything_the_crates_it_uses_do() -> io::Result<()> {
        let root = Path::new(env!("CARGO_MANIFEST_DIR"))
            .parent()
            .ok_or_else(|| Error::other("xtask has no workspace parent"))?;
        let crates = translations(root)?;
        for translation in &crates {
            for used in &translation.uses {
                let found = crates.iter().find(|known| known.name == *used);
                let reached = found.map(|found| found.uses.as_slice());
                assert!(
                    reached.is_some_and(|reached| reached
                        .iter()
                        .all(|below| translation.uses.contains(below))),
                    "{} misses a crate that {used} uses",
                    translation.name
                );
            }
        }
        Ok(())
    }

    #[test]
    fn documentation_outside_packages_selects_no_check() -> io::Result<()> {
        let root = Path::new(env!("CARGO_MANIFEST_DIR"))
            .parent()
            .ok_or_else(|| Error::other("xtask has no workspace parent"))?;
        let crates = translations(root)?;
        let packages = packages(root)?;
        for file in ["HANDOFF.md", "README.md", "CONTRIBUTING.md"] {
            let file = Path::new(file);
            assert!(is_documentation(file));
            assert!(!packages.iter().any(|known| file.starts_with(&known.folder)));
            assert!(!crates.iter().any(|known| file.starts_with(&known.folder)));
        }
        for file in [
            "Cargo.lock",
            "Cargo.toml",
            "rust-toolchain.toml",
            "clippy.toml",
        ] {
            assert!(!is_documentation(Path::new(file)));
        }
        Ok(())
    }

    #[test]
    fn a_manifest_lists_the_translated_crates_it_depends_on() {
        let manifest = "[package]\nname = \"fictionet-proto-x509\"\n\n[dependencies]\n\
            fictionet-codec = { path = \"../../codec\" }\n\
            fictionet-proto-asn1 = { path = \"../asn1\" }\n\n\
            [dev-dependencies]\nfictionet-proto-keys = { path = \"../keys\" }\n";
        assert_eq!(dependencies(manifest), ["codec", "proto-asn1"]);
    }

    #[test]
    fn model_flags_keep_cargos_environment_precedence() {
        let mut environment = HashMap::new();
        let flags = |environment: &HashMap<&str, &str>| {
            model_rustflags(|name| environment.get(name).map(OsString::from))
        };
        let expected = |name: &'static str, value: &str| (name, OsString::from(value));
        assert_eq!(
            flags(&environment),
            expected("RUSTFLAGS", "--cfg=fictionet_model")
        );
        environment.insert("CARGO_BUILD_RUSTFLAGS", "-C opt-level=1");
        assert_eq!(
            flags(&environment),
            expected("RUSTFLAGS", "-C opt-level=1 --cfg=fictionet_model")
        );
        environment.insert("RUSTFLAGS", "-C target-cpu=x86-64-v3");
        assert_eq!(
            flags(&environment),
            expected("RUSTFLAGS", "-C target-cpu=x86-64-v3 --cfg=fictionet_model")
        );
        environment.insert("CARGO_ENCODED_RUSTFLAGS", "-C\u{1f}target-cpu=native");
        assert_eq!(
            flags(&environment),
            expected(
                "CARGO_ENCODED_RUSTFLAGS",
                "-C\u{1f}target-cpu=native\u{1f}--cfg=fictionet_model"
            )
        );
        environment.insert("CARGO_ENCODED_RUSTFLAGS", "");
        assert_eq!(
            flags(&environment),
            expected("CARGO_ENCODED_RUSTFLAGS", "--cfg=fictionet_model")
        );
    }

    #[test]
    fn aeneas_is_skipped_only_when_every_input_matches() {
        let inputs = |command: &str, uses: &[(&str, Option<&[u8]>)]| Inputs {
            command: command.to_owned(),
            uses: uses
                .iter()
                .map(|(name, module)| ((*name).to_owned(), module.map(<[u8]>::to_vec)))
                .collect(),
        };
        let command = "/bin/aeneas\n1024\n7\n-backend\nlean\n";
        let codec: &[u8] = b"def codec := 1";
        let stored = inputs(command, &[("codec", Some(codec))]);
        assert!(unchanged(
            &stored,
            &inputs(command, &[("codec", Some(codec))])
        ));
        // The executable was rebuilt.
        let rebuilt = "/bin/aeneas\n1024\n8\n-backend\nlean\n";
        assert!(!unchanged(
            &stored,
            &inputs(rebuilt, &[("codec", Some(codec))])
        ));
        // An argument changed.
        let other = "/bin/aeneas\n1024\n7\n-backend\nlean\n-loops-to-rec\n";
        assert!(!unchanged(
            &stored,
            &inputs(other, &[("codec", Some(codec))])
        ));
        // A crate it uses translated differently, or failed.
        let changed: &[u8] = b"def codec := 2";
        assert!(!unchanged(
            &stored,
            &inputs(command, &[("codec", Some(changed))])
        ));
        assert!(!unchanged(&stored, &inputs(command, &[("codec", None)])));
        // It uses another crate.
        let more = [("codec", Some(codec)), ("proto-asn1", Some(codec))];
        assert!(!unchanged(&stored, &inputs(command, &more)));
    }

    #[test]
    fn every_required_folder_is_a_workspace_package() -> io::Result<()> {
        let root = Path::new(env!("CARGO_MANIFEST_DIR"))
            .parent()
            .ok_or_else(|| Error::other("xtask has no workspace parent"))?;
        let packages = packages(root)?;
        for package in &packages {
            for required in &package.requires {
                assert!(
                    packages.iter().any(|known| known.folder == *required),
                    "{} requires {}, which has no lakefile.lean",
                    package.folder.display(),
                    required.display()
                );
            }
        }
        Ok(())
    }

    /// `LakeInputs::digest` covers a package's own folder, so no lakefile
    /// may take sources from elsewhere.
    #[test]
    fn a_package_reads_sources_only_from_its_folder() -> io::Result<()> {
        let root = Path::new(env!("CARGO_MANIFEST_DIR"))
            .parent()
            .ok_or_else(|| Error::other("xtask has no workspace parent"))?;
        for package in packages(root)? {
            let lakefile = fs::read_to_string(root.join(&package.folder).join("lakefile.lean"))?;
            assert!(
                !lakefile.contains("srcDir"),
                "{} sets srcDir, which the build cache does not follow",
                package.folder.display()
            );
        }
        Ok(())
    }

    #[test]
    fn aeneas_override_remains_a_tracked_dependency() {
        let lakefile = "require aeneas from (run_io do return System.FilePath.mk \
            ((← IO.getEnv \"AENEAS_LEAN\").getD \"/opt/aeneas/backends/lean\"))";
        for (library, expected) in [
            (None, "/opt/aeneas/backends/lean"),
            (
                Some(Path::new("/Users/build/aeneas")),
                "/Users/build/aeneas",
            ),
        ] {
            assert_eq!(
                requires(lakefile, Path::new("/w"), Path::new("protocols/a"), library),
                (Vec::new(), vec![PathBuf::from(expected)])
            );
        }
    }

    #[test]
    fn dependents_come_through_other_packages() {
        let package = |folder: &str, requires: &[&str]| Package {
            folder: PathBuf::from(folder),
            requires: requires.iter().map(PathBuf::from).collect(),
            outside: Vec::new(),
        };
        let packages = [
            package("codec/verification", &["core/verification"]),
            package("core/verification", &[]),
            package("protocols/a/verification", &["codec/verification"]),
            package("protocols/b/verification", &["protocols/a/verification"]),
            package("protocols/c/verification", &["core/verification"]),
        ];
        let lakefile = "require aeneas from \"/opt/aeneas/backends/lean\"\n\
            require protoA from \"../../a/verification\"\n";
        assert_eq!(
            requires(
                lakefile,
                Path::new("/w"),
                Path::new("protocols/b/verification"),
                None
            ),
            (
                vec![PathBuf::from("protocols/a/verification")],
                vec![PathBuf::from("/opt/aeneas/backends/lean")]
            )
        );
        let mut found: Vec<&Path> = dependents(&packages, &[PathBuf::from("codec/verification")])
            .into_iter()
            .flatten()
            .map(|package| package.folder.as_path())
            .collect();
        found.sort();
        assert_eq!(
            found,
            [
                Path::new("codec/verification"),
                Path::new("protocols/a/verification"),
                Path::new("protocols/b/verification")
            ]
        );
    }

    #[test]
    fn spec_roots_include_their_consumers_without_translating_rust() -> io::Result<()> {
        let root = Path::new(env!("CARGO_MANIFEST_DIR")).parent().unwrap();
        let (crates, folders) = verification_targets(
            root,
            vec![OsString::from("core/verification/byte-stream-spec")],
            None,
        )?;
        assert!(crates.is_empty());
        let packages = packages(root)?;
        let found = dependents(&packages, &folders)?;
        for folder in [
            "core/verification/byte-stream-spec",
            "core/verification",
            "engines/http3/verification",
        ] {
            assert!(
                found
                    .iter()
                    .any(|package| package.folder == Path::new(folder)),
                "{folder} missing"
            );
        }
        assert!(verification_targets(root, vec![OsString::from("missing/package")], None).is_err());
        Ok(())
    }

    fn workspace_fixture(test: &str) -> io::Result<PathBuf> {
        let root = scratch(test)?;
        fs::create_dir_all(root.join("engines"))?;
        write(
            &root.join("Cargo.toml"),
            "[workspace]\nmembers = [\"core\", \"codec\", \"simd\", \"protocols/consumer\"]\nresolver = \"3\"\n",
        )?;
        write(
            &root.join("rust-toolchain.toml"),
            include_str!("../../rust-toolchain.toml"),
        )?;
        for (folder, name, dependencies, source) in [
            ("core", "core", "", "pub fn zero() -> u8 { 0 }\n"),
            ("simd", "simd", "", "pub fn zero() -> u8 { 0 }\n"),
            (
                "codec",
                "codec",
                "",
                "#[macro_export]\nmacro_rules! answer { () => { 1u8 }; }\n",
            ),
            (
                "protocols/consumer",
                "proto-consumer",
                "fictionet-codec = { path = \"../../codec\" }\n",
                "pub fn answer() -> u8 { fictionet_codec::answer!() }\n",
            ),
        ] {
            write(
                &root.join(folder).join("Cargo.toml"),
                &format!(
                    "[package]\nname = \"fictionet-{name}\"\nversion = \"0.1.0\"\nedition = \"2024\"\n[dependencies]\n{dependencies}"
                ),
            )?;
            write(&root.join(folder).join("src/lib.rs"), source)?;
            write(
                &root.join(folder).join("verification/lakefile.lean"),
                "import Lake\nopen Lake DSL\npackage fixture\n",
            )?;
        }
        Ok(root)
    }

    #[test]
    fn candidate_diffs_cannot_be_hidden_by_incomplete_requests() -> io::Result<()> {
        let root = workspace_fixture("candidate-diff")?;
        let message = root.with_extension("message");
        fs::write(&message, "Change fixture sources\n")?;
        let commit = || commit_all(&root, &message);
        fixture_git(&root, &[OsStr::new("init"), OsStr::new("-q")])?;
        write(
            &root.join("codec/verification/spec/lakefile.lean"),
            "package fixture\n",
        )?;
        write(
            &root.join("codec/verification/spec/Spec.lean"),
            "def value := 1\n",
        )?;
        write(
            &root.join("protocols/consumer/verification/lakefile.lean"),
            "require spec from \"../../../codec/verification/spec\"\n",
        )?;
        let base = commit()?;
        write(
            &root.join("codec/verification/spec/Spec.lean"),
            "def value := 2\n",
        )?;
        let spec_commit = commit()?;
        let unrelated = vec![OsString::from("core/verification")];
        let (crates, folders) =
            verification_targets(&root, unrelated.clone(), Some(OsStr::new(&base)))?;
        assert!(crates.is_empty());
        let packages = packages(&root)?;
        let chosen = dependents(&packages, &folders)?;
        assert!(
            chosen
                .iter()
                .any(|package| package.folder == Path::new("protocols/consumer/verification"))
        );
        assert!(verification_targets(&root, Vec::new(), Some(OsStr::new(&spec_commit))).is_err());
        write(
            &root.join("codec/src/lib.rs"),
            "#[macro_export]\nmacro_rules! answer { () => { 2u8 }; }\n",
        )?;
        let rust_commit = commit()?;
        let (crates, _) =
            verification_targets(&root, unrelated.clone(), Some(OsStr::new(&spec_commit)))?;
        assert_eq!(crate_names(&crates), ["codec", "proto-consumer"]);
        write(
            &root.join("protocols/consumer/verification/FictionetProtoConsumer/Groups/answer.lean"),
            "def answer := 2\n",
        )?;
        let generated_commit = commit()?;
        let (crates, _) =
            verification_targets(&root, unrelated.clone(), Some(OsStr::new(&rust_commit)))?;
        assert_eq!(crate_names(&crates), ["proto-consumer"]);
        write(&root.join("xtask/source.rs"), "fn changed() {}\n")?;
        commit()?;
        let (crates, folders) =
            verification_targets(&root, unrelated, Some(OsStr::new(&generated_commit)))?;
        assert_eq!(crates.len(), 4);
        assert_eq!(folders.len(), packages.len());
        assert!(verification_targets(&root, Vec::new(), Some(OsStr::new("missing-ref"))).is_err());
        fs::remove_file(message)?;
        fs::remove_dir_all(root)
    }

    /// Runs git in a test repository as a fixed author and returns its
    /// trimmed output, or an error with what it printed to stderr.
    fn fixture_git(root: &Path, args: &[&OsStr]) -> io::Result<String> {
        let output = Command::new("git")
            .current_dir(root)
            .args([
                "-c",
                "user.name=Fictionet",
                "-c",
                "user.email=tests@example.invalid",
            ])
            .args(args)
            .output()?;
        if !output.status.success() {
            return Err(Error::other(
                String::from_utf8_lossy(&output.stderr).into_owned(),
            ));
        }
        Ok(String::from_utf8_lossy(&output.stdout).trim().to_owned())
    }

    /// Commits every change in a test repository, with the message in the
    /// file `message`, and returns the new commit.
    fn commit_all(root: &Path, message: &Path) -> io::Result<String> {
        fixture_git(root, &[OsStr::new("add"), OsStr::new("--all")])?;
        fixture_git(
            root,
            &[OsStr::new("commit"), OsStr::new("-F"), message.as_os_str()],
        )?;
        fixture_git(root, &[OsStr::new("rev-parse"), OsStr::new("HEAD")])
    }

    /// The names of the translations, in order.
    fn crate_names(crates: &[Translation]) -> Vec<&str> {
        crates.iter().map(|known| known.name.as_str()).collect()
    }

    #[test]
    fn an_exported_macro_change_rejects_a_stale_consumer_translation() -> io::Result<()> {
        let root = workspace_fixture("macro-consumer")?;
        let build = root.join("build");
        fs::create_dir_all(&build)?;
        let selected = || {
            verification_targets(&root, vec![OsString::from("codec")], None)
                .map(|(crates, _)| crates)
        };
        translate(&root, &build, false, false, &selected()?)?;
        let consumer = root.join("protocols/consumer/verification/FictionetProtoConsumer.lean");
        let before = fs::read(&consumer)?;
        write(
            &root.join("codec/src/lib.rs"),
            "#[macro_export]\nmacro_rules! answer { () => { 2u8 }; }\n",
        )?;
        let crates = selected()?;
        assert_eq!(crate_names(&crates), ["codec", "proto-consumer"]);
        assert!(translate(&root, &build, true, false, &crates).is_err());
        assert_eq!(before, fs::read(&consumer)?);
        translate(&root, &build, false, false, &crates)?;
        translate(&root, &build, true, false, &crates)?;
        fs::remove_dir_all(root)
    }

    /// A fresh, empty folder for one test under `$CARGO_TARGET_DIR`.
    fn scratch(test: &str) -> io::Result<PathBuf> {
        let folder = target()?
            .join("xtask-tests")
            .join(format!("{test}-{}", std::process::id()));
        match fs::remove_dir_all(&folder) {
            Err(error) if error.kind() != ErrorKind::NotFound => return Err(error),
            _ => {}
        }
        fs::create_dir_all(&folder)?;
        Ok(folder)
    }

    fn write(path: &Path, contents: &str) -> io::Result<()> {
        fs::create_dir_all(path.parent().ok_or_else(|| Error::other("no parent"))?)?;
        fs::write(path, contents)
    }

    /// The Lean toolchain the SDK's packages pin.
    fn toolchain() -> io::Result<Vec<u8>> {
        fs::read(Path::new(env!("CARGO_MANIFEST_DIR")).join("../core/verification/lean-toolchain"))
    }

    /// Writes a Lean package's lakefile, `config` then a default library
    /// `module`, and its toolchain.
    fn lean_package(
        root: &Path,
        folder: &str,
        config: &str,
        module: &str,
        toolchain: &[u8],
    ) -> io::Result<()> {
        write(
            &root.join(folder).join("lakefile.lean"),
            &format!("import Lake\nopen Lake DSL\n{config}@[default_target] lean_lib {module}\n"),
        )?;
        fs::write(root.join(folder).join("lean-toolchain"), toolchain)
    }

    #[test]
    fn remote_bundles_deliver_dirty_snapshots_without_history_or_a_remote() -> io::Result<()> {
        let root = scratch("snapshot-bundle")?;
        let source = root.join("source");
        let destination = root.join("destination");
        fs::create_dir_all(&source)?;
        fs::create_dir_all(&destination)?;
        git(&source, &["init", "-q", "-b", "main"], None)?;
        git(&source, &["config", "user.name", "Fictionet"], None)?;
        git(
            &source,
            &["config", "user.email", "tests@example.invalid"],
            None,
        )?;
        write(&source.join("content"), "original\n")?;
        write(&root.join("message"), "Create snapshot fixture\n")?;
        git(&source, &["add", "--all"], None)?;
        git(
            &source,
            &["commit", "-q", "-F", root.join("message").to_str().unwrap()],
            None,
        )?;
        let original = git(&source, &["rev-parse", "HEAD"], None)?;
        let index = fs::read(source.join(".git/index"))?;
        write(&source.join("content"), "edited\n")?;
        write(&source.join("added"), "new file\n")?;
        let (_, commit) = shipped(&source, &root)?;
        let bundle = root.join("snapshot.bundle");
        let reference = snapshot_bundle(&source, &bundle, &commit)?;
        assert_eq!(fs::read(source.join(".git/index"))?, index);
        assert_eq!(git(&source, &["rev-parse", "HEAD"], None)?, original);
        assert_eq!(git(&source, &["remote"], None)?, "");
        assert_eq!(
            git(&source, &["for-each-ref", "refs/ci/snapshots"], None)?,
            ""
        );
        git(&destination, &["init", "-q"], None)?;
        git(
            &destination,
            &[
                "fetch",
                "--quiet",
                bundle.to_str().unwrap(),
                &format!("{reference}:refs/remote"),
            ],
            None,
        )?;
        assert_eq!(
            git(&destination, &["rev-parse", "refs/remote"], None)?,
            commit
        );
        assert_eq!(
            git(&destination, &["rev-list", "--count", &commit], None)?,
            "1"
        );
        assert!(git(&destination, &["cat-file", "-e", &original], None).is_err());
        git(&destination, &["checkout", "-q", "--detach", &commit], None)?;
        assert_eq!(fs::read_to_string(destination.join("content"))?, "edited\n");
        assert_eq!(fs::read_to_string(destination.join("added"))?, "new file\n");
        git(&source, &["checkout", "-q", "-b", PRIVATE_BRANCH], None)?;
        assert!(shipped(&source, &root).is_err());
        fs::remove_dir_all(root)
    }

    #[test]
    fn translation_delivery_checks_groups_and_removes_stale_modules() -> io::Result<()> {
        let root = scratch("translation-groups")?;
        let run = Run {
            root: &root,
            target: &root,
            charon: PathBuf::new(),
            aeneas: PathBuf::new(),
            force: false,
            crates: &[],
            folders: HashMap::new(),
            finished: Mutex::new(HashMap::new()),
            changed: Condvar::new(),
        };
        let translation = Translation {
            name: "proto-a".to_owned(),
            folder: PathBuf::from("protocols/a"),
            uses: Vec::new(),
        };
        let source = b"module\npublic import Aeneas\n@[expose] public section\nnamespace fictionet_proto_a\n/-- A function. -/\ndef f : Nat := 1\nend fictionet_proto_a\n".to_vec();
        assert!(deliver(&run, &translation, &source, true).is_err());
        assert!(!root.join("protocols/a").exists());
        deliver(&run, &translation, &source, false)?;
        deliver(&run, &translation, &source, true)?;
        let folder = root.join("protocols/a/verification/FictionetProtoA/Groups");
        let group = folder.join("f.lean");
        let modified = fs::metadata(&group)?.modified()?;
        deliver(&run, &translation, &source, false)?;
        assert_eq!(modified, fs::metadata(&group)?.modified()?);
        fs::write(&group, "changed")?;
        assert!(deliver(&run, &translation, &source, true).is_err());
        assert_eq!(fs::read_to_string(&group)?, "changed");
        deliver(&run, &translation, &source, false)?;
        let stale = folder.join("Removed.lean");
        fs::write(&stale, "module\n")?;
        assert!(deliver(&run, &translation, &source, true).is_err());
        assert!(stale.exists());
        deliver(&run, &translation, &source, false)?;
        assert!(!stale.exists());
        deliver(&run, &translation, &source, true)?;
        fs::remove_dir_all(root)
    }

    #[test]
    fn dependency_groups_come_from_current_sources_instead_of_stale_cache() -> io::Result<()> {
        let root = scratch("dependency-groups")?;
        let target = root.join("target");
        let dependency = |first: &str| {
            format!(
                "module\nnamespace fictionet_core\nmutual\n  def {first} : Nat := 0\n  def value : Nat := 1\nend\nend fictionet_core\n"
            )
        };
        write(
            &target.join("aeneas-cache/core/FictionetCore.lean"),
            &dependency("old"),
        )?;
        write(
            &root.join("core/verification/FictionetCore/Groups/current.lean"),
            &dependency("current"),
        )?;
        let translation = Translation {
            name: "proto-a".to_owned(),
            folder: PathBuf::from("protocols/a"),
            uses: vec!["core".to_owned()],
        };
        let source = b"module\npublic import Aeneas\npublic import FictionetCore\n@[expose] public section\nnamespace fictionet_proto_a\ndef f : Nat := fictionet_core.value\nend fictionet_proto_a\n";
        let mut run = Run {
            root: &root,
            target: &target,
            charon: PathBuf::new(),
            aeneas: PathBuf::new(),
            force: false,
            crates: &[],
            folders: HashMap::from([("core".to_owned(), PathBuf::from("core"))]),
            finished: Mutex::new(HashMap::new()),
            changed: Condvar::new(),
        };
        let path = root.join("protocols/a/verification/FictionetProtoA/Groups/f.lean");
        deliver(&run, &translation, source, false)?;
        let generated = fs::read_to_string(&path)?;
        assert!(generated.contains("public import FictionetCore.Groups.current\n"));
        assert!(!generated.contains("public import FictionetCore.Groups.old\n"));
        assert!(!generated.contains("public import FictionetCore\n"));

        let core = [Translation {
            name: "core".to_owned(),
            folder: PathBuf::from("core"),
            uses: Vec::new(),
        }];
        run.crates = &core;
        run.finish("core", Some(dependency("latest").into_bytes()));
        deliver(&run, &translation, source, false)?;
        let generated = fs::read_to_string(path)?;
        assert!(generated.contains("public import FictionetCore.Groups.latest\n"));
        assert!(!generated.contains("public import FictionetCore.Groups.current\n"));
        assert!(!generated.contains("public import FictionetCore.Groups.old\n"));
        fs::remove_dir_all(root)
    }

    /// Everything Charon reads for proto-a, which uses codec.
    const CHARON_INPUTS: [&str; 16] = [
        "Cargo.toml",
        "Cargo.lock",
        "rust-toolchain.toml",
        "rust-toolchain",
        ".cargo/config.toml",
        "protocols/.cargo/config",
        "protocols/a/Cargo.toml",
        "protocols/a/src/lib.rs",
        "protocols/a/src/inner/mod.rs",
        "protocols/a/data/table.bin",
        "codec/Cargo.toml",
        "codec/src/lib.rs",
        "codec/tests/drive/mod.rs",
        "home/.cargo/config.toml",
        "tools/charon",
        "tools/charon-driver",
    ];

    /// What Charon does not read for proto-a: Lean, build output, a crate it
    /// does not use.
    const CHARON_IGNORES: [&str; 5] = [
        "protocols/a/verification/FictionetProtoA.lean",
        "protocols/a/target/debug/out",
        "protocols/a/.hidden/note",
        "codec/verification/FictionetCodec.lean",
        "protocols/b/src/lib.rs",
    ];

    #[test]
    fn charon_reruns_when_any_input_changes() -> io::Result<()> {
        let root = scratch("charon")?;
        for file in CHARON_INPUTS.iter().chain(&CHARON_IGNORES) {
            write(&root.join(file), "first")?;
        }
        let crates = [Translation {
            name: "proto-a".to_owned(),
            folder: PathBuf::from("protocols/a"),
            uses: vec!["codec".to_owned()],
        }];
        let run = Run {
            root: &root,
            target: &root,
            charon: root.join("tools/charon"),
            aeneas: root.join("tools/aeneas"),
            force: false,
            crates: &crates,
            folders: [("proto-a", "protocols/a"), ("codec", "codec")]
                .map(|(name, folder)| (name.to_owned(), PathBuf::from(folder)))
                .into(),
            finished: Mutex::new(HashMap::new()),
            changed: Condvar::new(),
        };
        let mut environment = HashMap::from([("HOME", root.join("home").into_os_string())]);
        let digest = |argument: &str, environment: &HashMap<&str, OsString>| {
            let mut extract = scoped(&run.charon, "8G");
            extract
                .current_dir(root.join("protocols/a"))
                .args(["cargo", argument]);
            charon_inputs(&run, &crates[0], &extract, &|name| {
                environment.get(name).cloned()
            })
        };
        let mut last = digest("--lib", &environment)?;
        for file in CHARON_IGNORES {
            write(&root.join(file), "second")?;
        }
        assert_eq!(
            digest("--lib", &environment)?,
            last,
            "a file Charon never reads"
        );
        for file in CHARON_INPUTS {
            write(&root.join(file), "second")?;
            let new = digest("--lib", &environment)?;
            assert_ne!(new, last, "{file} changed");
            last = new;
        }
        write(&root.join("protocols/a/src/added.rs"), "")?;
        let added = digest("--lib", &environment)?;
        assert_ne!(added, last, "a file was added");
        fs::rename(
            root.join("protocols/a/src/added.rs"),
            root.join("protocols/a/src/renamed.rs"),
        )?;
        let renamed = digest("--lib", &environment)?;
        assert_ne!(renamed, added, "a file was renamed");
        fs::remove_file(root.join("codec/src/lib.rs"))?;
        let removed = digest("--lib", &environment)?;
        assert_ne!(removed, renamed, "a used crate's file was removed");
        assert_ne!(digest("--bins", &environment)?, removed, "an argument");
        environment.insert("RUSTFLAGS", OsString::new());
        let set = digest("--lib", &environment)?;
        assert_ne!(set, removed, "RUSTFLAGS was set, to nothing");
        environment.insert("RUSTFLAGS", OsString::from("-Copt-level=1"));
        assert_ne!(digest("--lib", &environment)?, set, "RUSTFLAGS changed");
        fs::remove_dir_all(root)
    }

    /// Everything package p's build reads, besides its lakefile.
    const LAKE_INPUTS: [&str; 7] = [
        "p/verification/lean-toolchain",
        "p/verification/lake-manifest.json",
        "p/verification/FictionetP.lean",
        "p/verification/Refines/Proof.lean",
        "p/verification/spec/Spec.lean",
        "q/verification/lakefile.lean",
        "q/verification/Q.lean",
    ];

    /// What p's build reads in the library it requires from outside the
    /// workspace.
    const LAKE_LIBRARY_INPUTS: [&str; 4] = [
        "lakefile.lean",
        "lean-toolchain",
        "lake-manifest.json",
        "Aeneas/Std.lean",
    ];

    /// Lake's own output.
    const LAKE_OUTPUTS: [&str; 2] = [
        "p/verification/.lake/build/lib/P.olean",
        "q/verification/.lake/build/lib/Q.olean",
    ];

    #[test]
    fn a_package_builds_again_when_any_input_changes() -> io::Result<()> {
        let root = scratch("lake")?;
        let library = scratch("lake-library")?;
        let lakefile = format!(
            "require aeneas from \"{}\"\nrequire q from \"../../q/verification\"\n",
            library.display()
        );
        write(&root.join("p/verification/lakefile.lean"), &lakefile)?;
        write(&root.join("q/verification/lakefile.lean"), "")?;
        for file in LAKE_INPUTS.iter().chain(&LAKE_OUTPUTS) {
            write(&root.join(file), "first")?;
        }
        for file in LAKE_LIBRARY_INPUTS {
            write(&library.join(file), "first")?;
        }
        write(
            &library.join(".lake/packages/mathlib/Mathlib.lean"),
            "first",
        )?;
        let packages = packages(&root)?;
        let folder = Path::new("p/verification");
        let digest = |lake: &Path| {
            LakeInputs {
                root: &root,
                packages: &packages,
                lake,
                found: HashMap::new(),
                outside: HashMap::new(),
            }
            .digest(folder)
        };
        let lake = Path::new("/elan/bin/lake");
        let mut last = digest(lake)?;
        for file in LAKE_OUTPUTS {
            write(&root.join(file), "second")?;
        }
        assert_eq!(digest(lake)?, last, "Lake's own output");
        for file in LAKE_INPUTS {
            write(&root.join(file), "second")?;
            let new = digest(lake)?;
            assert_ne!(new, last, "{file} changed");
            last = new;
        }
        write(
            &root.join("p/verification/lakefile.lean"),
            &(lakefile + "\n"),
        )?;
        let new = digest(lake)?;
        assert_ne!(new, last, "the lakefile changed");
        last = new;
        for file in LAKE_LIBRARY_INPUTS {
            write(&library.join(file), "second")?;
            let new = digest(lake)?;
            assert_ne!(new, last, "the library's {file} changed");
            last = new;
        }
        assert_ne!(digest(Path::new("/other/lake"))?, last, "another lake");
        fs::remove_dir_all(root)?;
        fs::remove_dir_all(library)
    }

    /// Packages for one Lake build: `first` and `second` require `shared`,
    /// which warns; `broken` has a false proof and `dependent` requires it;
    /// `good` builds.
    fn lake_batch_fixture(root: &Path) -> io::Result<()> {
        let toolchain = toolchain()?;
        for (folder, config, module, source) in [
            (
                "shared",
                "package shared\n",
                "Shared",
                "import Lean\nrun_cmd Lean.logWarning \"shared warning\"\n",
            ),
            (
                "first",
                "require shared from \"../shared\"\npackage first\n",
                "First",
                "import Shared\n",
            ),
            (
                "second",
                "require shared from \"../shared\"\npackage second\n",
                "Second",
                "import Shared\n",
            ),
            (
                "broken",
                "package broken\n@[default_target] lean_lib Proof\n",
                "Translation",
                "def value := 0\n",
            ),
            (
                "dependent",
                "require broken from \"../broken\"\npackage dependent\n",
                "Dependent",
                "def value := 0\n",
            ),
            (
                "good",
                "package good\n@[default_target] lean_lib Proof\n",
                "Good",
                "def value := 0\n",
            ),
        ] {
            lean_package(root, folder, config, module, &toolchain)?;
            write(&root.join(folder).join(format!("{module}.lean")), source)?;
        }
        write(
            &root.join("broken/Proof.lean"),
            "example : False := missingProof\n",
        )?;
        write(&root.join("good/Good.lean"), "import Proof\n")?;
        write(
            &root.join("good/Proof.lean"),
            "example : True := True.intro\n",
        )
    }

    #[test]
    fn one_lake_build_keeps_package_failures_and_cached_successes() -> io::Result<()> {
        let root = scratch("lake-batch")?;
        lake_batch_fixture(&root)?;
        let packages = packages(&root)?;
        let chosen: Vec<_> = packages
            .iter()
            .filter(|package| package.folder != Path::new("shared"))
            .collect();
        let output = root.join("target");
        let lake = lake();
        let run = |expected: &[&str]| -> io::Result<()> {
            let mut inputs = LakeInputs {
                root: &root,
                packages: &packages,
                lake: &lake,
                found: HashMap::new(),
                outside: HashMap::new(),
            };
            let mut calls = 0;
            let result =
                verify_lake_packages_with(&mut inputs, &output, false, &chosen, |pending| {
                    calls += 1;
                    assert_eq!(
                        pending
                            .iter()
                            .map(|(folder, _)| folder
                                .strip_prefix(&root)
                                .unwrap()
                                .to_str()
                                .unwrap())
                            .collect::<Vec<_>>(),
                        expected
                    );
                    LakeSession::start(
                        &root,
                        &output,
                        &lake,
                        &packages,
                        &chosen,
                        ProofInputs::default(),
                    )?
                    .builds(pending)
                });
            assert_eq!(calls, usize::from(!expected.is_empty()));
            result
        };
        assert!(run(&["broken", "dependent", "first", "good", "second"]).is_err());
        assert!(output.join("lake-passed/good").is_file());
        for folder in ["broken", "dependent", "first", "second"] {
            assert!(!output.join("lake-passed").join(folder).exists());
        }
        for folder in ["first", "second"] {
            assert!(
                fs::read_to_string(output.join("lake-logs").join(format!("{folder}.log")))?
                    .contains("shared warning")
            );
        }
        assert!(fs::read_to_string(output.join("lake-logs/broken.log"))?.contains("missingProof"));
        write(&root.join("shared/Shared.lean"), "def value := 0\n")?;
        write(
            &root.join("broken/Proof.lean"),
            "example : True := True.intro\n",
        )?;
        run(&["broken", "dependent", "first", "second"])?;
        run(&[])?;
        fs::remove_dir_all(root)
    }

    #[test]
    fn a_dependency_cannot_have_two_names_in_one_closure() -> io::Result<()> {
        let root = scratch("dependency-names")?;
        for (folder, config) in [
            ("shared", "package shared\n"),
            (
                "first",
                "require shared from \"../shared\"\npackage first\n",
            ),
            (
                "second",
                "require alias from \"../shared/../shared\"\npackage second\n",
            ),
            (
                "combined",
                "require first from \"../first\"\nrequire second from \"../second\"\npackage combined\n",
            ),
        ] {
            write(&root.join(folder).join("lakefile.lean"), config)?;
        }
        let packages = packages(&root)?;
        let separate: Vec<_> = packages
            .iter()
            .filter(|p| p.folder != Path::new("combined"))
            .collect();
        check_lake_names(&root, &packages, &separate)?;
        let error = verify(
            &root,
            &root.join("target"),
            false,
            None,
            &[],
            &[PathBuf::from("combined")],
        )
        .expect_err("two transitive names must fail verification before Lake runs");
        let message = error.to_string();
        assert!(message.contains("combined"), "{message}");
        assert!(message.contains("required as both"), "{message}");
        assert!(
            message.contains("shared") && message.contains("alias"),
            "{message}"
        );
        write(
            &root.join("second/lakefile.lean"),
            "require shared from \"../shared\"\npackage second\n",
        )?;
        let packages = super::packages(&root)?;
        check_lake_names(&root, &packages, &packages.iter().collect::<Vec<_>>())?;
        fs::remove_dir_all(root)
    }

    #[test]
    fn modules_cannot_be_shared_by_packages_in_one_closure() -> io::Result<()> {
        let root = scratch("module-names")?;
        for (folder, config) in [
            ("first", "package first\nlean_lib First\n"),
            ("second", "package second\nlean_lib Second\n"),
            (
                "combined",
                "require first from \"../first\"\nrequire second from \"../second\"\npackage combined\n",
            ),
        ] {
            write(&root.join(folder).join("lakefile.lean"), config)?;
        }
        for folder in ["first", "second"] {
            write(
                &root.join(folder).join("Shared/Helper.lean"),
                "def value : Nat := 0\n",
            )?;
        }
        let packages = packages(&root)?;
        let separate: Vec<_> = packages
            .iter()
            .filter(|p| p.folder != Path::new("combined"))
            .collect();
        check_lake_names(&root, &packages, &separate)?;
        let error = verify(
            &root,
            &root.join("target"),
            false,
            None,
            &[],
            &[PathBuf::from("combined")],
        )
        .expect_err("a transitive module collision must fail verification before Lake runs");
        let message = error.to_string();
        for expected in ["combined", "Shared.Helper", "first", "second"] {
            assert!(message.contains(expected), "{message}");
        }
        fs::rename(
            root.join("second/Shared/Helper.lean"),
            root.join("second/Shared/Other.lean"),
        )?;
        for ignored in [".lake", "target", "nested"] {
            write(
                &root.join("second").join(ignored).join("Shared/Helper.lean"),
                "",
            )?;
        }
        write(
            &root.join("second/nested/lakefile.lean"),
            "package nested\n",
        )?;
        let packages = super::packages(&root)?;
        check_lake_names(&root, &packages, &packages.iter().collect::<Vec<_>>())?;
        fs::remove_dir_all(root)
    }

    #[test]
    fn equally_named_packages_are_both_loaded_and_built() -> io::Result<()> {
        let root = scratch("package-names")?;
        let toolchain = toolchain()?;
        for (folder, module) in [("first", "First"), ("second", "Second")] {
            write(
                &root.join(folder).join("lakefile.lean"),
                &format!(
                    "import Lake\nopen Lake DSL\npackage same\n@[default_target] lean_lib {module}\n"
                ),
            )?;
            fs::write(root.join(folder).join("lean-toolchain"), &toolchain)?;
            write(
                &root.join(folder).join(format!("{module}.lean")),
                "def value : Nat := 0\n",
            )?;
        }
        let packages = packages(&root)?;
        let chosen: Vec<_> = packages.iter().collect();
        check_lake_names(&root, &packages, &chosen)?;
        let output = root.join("target");
        let mut session = LakeSession::start(
            &root,
            &output,
            &lake(),
            &packages,
            &chosen,
            ProofInputs::default(),
        )?;
        for package in &chosen {
            session.build(
                &root.join(&package.folder),
                &output.join(format!("{}.log", package.folder.display())),
            )?;
        }
        drop(session);
        fs::remove_dir_all(root)
    }

    /// Package `base`, a chain of `steps` modules that each append their name
    /// to the file `elaborated` when elaborated, and package `user`, which
    /// requires and imports it.
    fn elaboration_fixture(root: &Path, elaborated: &Path, steps: usize) -> io::Result<()> {
        let toolchain = toolchain()?;
        for step in 0..steps {
            let import = step.checked_sub(1).map_or_else(String::new, |previous| {
                format!("import Base.Step{previous}\n")
            });
            write(
                &root.join(format!("base/Base/Step{step}.lean")),
                &format!(
                    "{import}#eval show IO Unit from do\n  let file ← IO.FS.Handle.mk {:?} .append\n  file.putStrLn \"Step{step}\"\n",
                    elaborated.display().to_string()
                ),
            )?;
        }
        write(
            &root.join("base/Base.lean"),
            &format!("import Base.Step{}\n", steps - 1),
        )?;
        write(&root.join("user/User.lean"), "import Base\n")?;
        lean_package(root, "base", "package base\n", "Base", &toolchain)?;
        lean_package(
            root,
            "user",
            "require base from \"../base\"\npackage user\n",
            "User",
            &toolchain,
        )
    }

    /// A chosen package that another chosen package requires is one Lake
    /// package, so one set of jobs writes its build folder.
    #[test]
    fn a_chosen_package_required_by_another_is_elaborated_once() -> io::Result<()> {
        let root = scratch("required-and-chosen")?;
        let elaborated = root.join("elaborated");
        let steps = 8_usize;
        elaboration_fixture(&root, &elaborated, steps)?;
        let packages = packages(&root)?;
        let chosen: Vec<_> = packages.iter().collect();
        check_lake_names(&root, &packages, &chosen)?;
        let output = root.join("target");
        fs::create_dir_all(&output)?;
        let requests: Vec<_> = chosen
            .iter()
            .map(|package| {
                (
                    root.join(&package.folder),
                    output.join(format!("{}.log", package.folder.display())),
                )
            })
            .collect();
        let mut session = LakeSession::start(
            &root,
            &output,
            &lake(),
            &packages,
            &chosen,
            ProofInputs::default(),
        )?;
        for result in session.builds(&requests)? {
            result?;
        }
        drop(session);
        let elaborated = fs::read_to_string(&elaborated)?;
        for step in 0..steps {
            let name = format!("Step{step}");
            assert_eq!(
                elaborated.lines().filter(|line| *line == name).count(),
                1,
                "Base.{name} elaborations"
            );
        }
        fs::remove_dir_all(root)
    }
    /// Packages for one Lake session: `shared` warns, `first` requires it and
    /// `second` requires `first`; `proof` has a false proof and `dependent`
    /// requires it; `good` runs a hook that prints, and builds; `extra` is
    /// required by nothing yet.
    fn lake_session_fixture(root: &Path) -> io::Result<()> {
        let toolchain = toolchain()?;
        for (folder, config, source) in [
            (
                "shared",
                "package shared\n@[default_target] lean_lib Shared\n",
                "Shared",
            ),
            (
                "first",
                "require shared from \"../shared\"\npackage first\n@[default_target] lean_lib First\n",
                "First",
            ),
            (
                "extra",
                "package extra\n@[default_target] lean_lib Extra\n",
                "Extra",
            ),
            (
                "second",
                "require first from \"../first\"\npackage second\n@[default_target] lean_lib Second\n",
                "Second",
            ),
            (
                "proof",
                "package proof\n@[default_target] lean_lib Translation\n@[default_target] lean_lib Proof\n",
                "Translation",
            ),
            (
                "dependent",
                "require proof from \"../proof\"\npackage dependent\n@[default_target] lean_lib Dependent\n",
                "Dependent",
            ),
            (
                "good",
                concat!(
                    "package good\n@[default_target] lean_lib Good\n@[default_target] lean_lib Proof\n",
                    "post_update _pkg do\n",
                    "  let child ← IO.Process.spawn {cmd := \"printf\", args := #[\"hook output\\n\"], stdout := .inherit}\n",
                    "  let _ ← child.wait\n",
                    "  pure ()\n",
                ),
                "Good",
            ),
        ] {
            write(
                &root.join(folder).join("lakefile.lean"),
                &format!("import Lake\nopen Lake DSL\n{config}"),
            )?;
            fs::write(root.join(folder).join("lean-toolchain"), &toolchain)?;
            write(
                &root.join(folder).join(format!("{source}.lean")),
                "def value : Nat := 0\n",
            )?;
        }
        write(&root.join("first/First.lean"), "import Shared\n")?;
        write(&root.join("second/Second.lean"), "import First\n")?;
        write(&root.join("good/Good.lean"), "import Proof\n")?;
        write(&root.join("good/Proof.lean"), "def proved : Nat := 0\n")?;
        write(
            &root.join("shared/Shared.lean"),
            "import Lean\nrun_cmd Lean.logWarning \"unused variable\"\n",
        )?;
        write(
            &root.join("proof/Proof.lean"),
            "example : False := falseProof\n",
        )
    }

    #[test]
    fn lake_builds_defaults_rejects_warnings_and_continues_after_failures() -> io::Result<()> {
        let root = scratch("lake-session")?;
        lake_session_fixture(&root)?;
        let packages = packages(&root)?;
        let loaded: Vec<_> = packages
            .iter()
            .filter(|package| {
                ![Path::new("shared"), Path::new("extra")].contains(&package.folder.as_path())
            })
            .collect();
        let chosen: Vec<_> = loaded
            .iter()
            .copied()
            .filter(|package| package.folder != Path::new("second"))
            .collect();
        let output = root.join("target");
        fs::create_dir_all(&output)?;
        let mut session = LakeSession::start(
            &root,
            &output,
            &lake(),
            &packages,
            &loaded,
            ProofInputs::default(),
        )?;
        assert!(fs::read_to_string(&session.startup)?.contains("hook output"));
        check_warnings_fail(&mut session, &root, &output)?;
        let mut inputs = LakeInputs {
            root: &root,
            packages: &packages,
            lake: Path::new("lake"),
            found: HashMap::new(),
            outside: HashMap::new(),
        };
        let mut calls = Vec::new();
        assert!(
            verify_packages(&mut inputs, &output, true, &chosen, |folder, log| {
                calls.push(folder.to_owned());
                session.build(&root.join(folder), log)
            })
            .is_err()
        );
        assert!(!calls.contains(&PathBuf::from("dependent")));
        assert!(output.join("lake-passed/good").is_file());
        for folder in ["first", "proof"] {
            assert!(!output.join("lake-passed").join(folder).exists());
        }
        assert!(
            session
                .build(&root.join("second"), &output.join("lake-logs/second.log"))
                .is_err()
        );
        for folder in ["first", "second"] {
            assert!(
                fs::read_to_string(output.join("lake-logs").join(format!("{folder}.log")))?
                    .contains("unused variable")
            );
        }
        assert!(fs::read_to_string(output.join("lake-logs/proof.log"))?.contains("falseProof"));
        // Replayed warnings must still fail in a fresh Lake process.
        drop(session);
        check_fresh_session(&root, &output, &packages, &loaded)?;
        check_startup_failures(&root, &output, &packages, &chosen)?;
        fs::remove_dir_all(root)
    }

    /// In a session over the `lake_session_fixture` packages, `first` fails
    /// on the warning of `shared`, which it requires, and so does `second`,
    /// which requires `first`.
    fn check_warnings_fail(
        session: &mut LakeSession,
        root: &Path,
        output: &Path,
    ) -> io::Result<()> {
        assert!(
            session
                .build(&root.join("first"), &output.join("first-warning.log"))
                .is_err()
        );
        assert!(
            session
                .build(&root.join("second"), &output.join("second-warning.log"))
                .is_err()
        );
        assert!(fs::read_to_string(output.join("second-warning.log"))?.contains("unused variable"));
        Ok(())
    }

    /// After a new requirement is added, a fresh session over the
    /// `lake_session_fixture` packages refreshes its manifest, and still fails
    /// `first` on its dependency's replayed warning.
    fn check_fresh_session(
        root: &Path,
        output: &Path,
        packages: &[Package],
        loaded: &[&Package],
    ) -> io::Result<()> {
        // A new requirement must refresh the temporary manifest between sessions.
        let config = root.join("good/lakefile.lean");
        write(
            &config,
            &fs::read_to_string(&config)?.replace(
                "open Lake DSL\n",
                "open Lake DSL\nrequire extra from \"../extra\"\n",
            ),
        )?;
        write(&root.join("good/Good.lean"), "import Proof\nimport Extra\n")?;
        let mut session = LakeSession::start(
            root,
            output,
            &lake(),
            packages,
            loaded,
            ProofInputs::default(),
        )?;
        assert!(
            session
                .build(&root.join("first"), &output.join("replayed.log"))
                .is_err()
        );
        assert!(fs::read_to_string(output.join("replayed.log"))?.contains("unused variable"));
        session.build(&root.join("good"), &output.join("good.log"))?;
        drop(session);
        Ok(())
    }

    /// An invalid lakefile in `good`, or a missing Lake, fails the session's
    /// startup with an error naming it.
    fn check_startup_failures(
        root: &Path,
        output: &Path,
        packages: &[Package],
        chosen: &[&Package],
    ) -> io::Result<()> {
        // Invalid package configuration must fail startup before any passing record.
        write(
            &root.join("good/lakefile.lean"),
            "invalid lake configuration\n",
        )?;
        let error = LakeSession::start(
            root,
            output,
            &lake(),
            packages,
            chosen,
            ProofInputs::default(),
        )
        .err()
        .ok_or_else(|| Error::other("invalid configuration started Lake"))?;
        assert!(error.to_string().contains("good/lakefile.lean"));
        assert!(!error.to_string().contains("verification infrastructure:"));
        let missing = root.join("missing-lake");
        let error = LakeSession::start(
            root,
            output,
            &missing,
            packages,
            chosen,
            ProofInputs::default(),
        )
        .err()
        .ok_or_else(|| Error::other("missing executable started Lake"))?;
        assert!(error.to_string().contains("missing-lake"));
        Ok(())
    }

    #[test]
    fn outputs_of_a_renamed_module_do_not_shadow_another_package() -> io::Result<()> {
        let root = scratch("lake-renamed")?;
        let toolchain = toolchain()?;
        // `lower` first names its module `Old`, as `base` does.
        for (folder, config, module, source) in [
            (
                "lower",
                "package lower\n",
                "Old",
                "def Lower.value : Nat := 0\n",
            ),
            (
                "base",
                "package base\n",
                "Old",
                "def Base.value : Nat := 1\n",
            ),
            (
                "upper",
                "require lower from \"../lower\"\nrequire base from \"../base\"\npackage upper\n",
                "Upper",
                "import Moved\nimport Old\ntheorem values : Lower.value < Base.value := by decide\n",
            ),
        ] {
            lean_package(&root, folder, config, module, &toolchain)?;
            write(&root.join(folder).join(format!("{module}.lean")), source)?;
        }
        let output = root.join("target");
        fs::create_dir_all(&output)?;
        let before = packages(&root)?;
        let lower: Vec<_> = before
            .iter()
            .filter(|package| package.folder == Path::new("lower"))
            .collect();
        let mut session = LakeSession::start(
            &root,
            &output,
            &lake(),
            &before,
            &lower,
            ProofInputs::default(),
        )?;
        session.build(&root.join("lower"), &output.join("lower-old.log"))?;
        drop(session);
        let stale = root.join("lower/.lake/build/lib/lean/Old.olean");
        assert!(stale.is_file());
        // The module is renamed; its old outputs stay in `lower`'s build folder.
        fs::rename(root.join("lower/Old.lean"), root.join("lower/Moved.lean"))?;
        let config = root.join("lower/lakefile.lean");
        write(
            &config,
            &fs::read_to_string(&config)?.replace("lean_lib Old", "lean_lib Moved"),
        )?;
        let after = packages(&root)?;
        let chosen: Vec<_> = after.iter().collect();
        let mut session = LakeSession::start(
            &root,
            &output,
            &lake(),
            &after,
            &chosen,
            ProofInputs::default(),
        )?;
        session.build(&root.join("upper"), &output.join("upper.log"))?;
        drop(session);
        assert!(!stale.exists());
        assert!(fs::read_to_string(output.join("upper.log"))?.contains("1 theorems checked"));
        fs::remove_dir_all(root)
    }

    #[test]
    fn package_results_keep_the_cache_and_block_failed_requirements() -> io::Result<()> {
        let root = scratch("package-results")?;
        write(&root.join("a/lakefile.lean"), "")?;
        write(&root.join("b/lakefile.lean"), "require a from \"../a\"\n")?;
        write(&root.join("c/lakefile.lean"), "")?;
        let packages = packages(&root)?;
        let chosen: Vec<_> = packages.iter().collect();
        let output = root.join("target");
        let mut calls = Vec::new();
        let mut run = |force, broken: Option<&Path>| {
            // Hash inputs afresh, as each verify invocation does.
            let mut inputs = LakeInputs {
                root: &root,
                packages: &packages,
                lake: Path::new("lake"),
                found: HashMap::new(),
                outside: HashMap::new(),
            };
            calls.clear();
            let result = verify_packages(&mut inputs, &output, force, &chosen, |folder, _| {
                calls.push(folder.to_owned());
                if Some(folder) == broken {
                    Err(Error::other("build failed"))
                } else {
                    Ok(())
                }
            });
            (result, calls.clone())
        };
        let all = vec![PathBuf::from("a"), PathBuf::from("b"), PathBuf::from("c")];
        let (result, calls) = run(false, None);
        result?;
        assert_eq!(calls, all);
        let (result, calls) = run(false, None);
        result?;
        assert_eq!(calls, [] as [PathBuf; 0]);
        let (result, calls) = run(true, None);
        result?;
        assert_eq!(calls, all);
        // Both a and b have passing records, but a changed and now fails.
        write(&root.join("a/Proof.lean"), "changed")?;
        let (result, calls) = run(false, Some(Path::new("a")));
        assert!(result.is_err());
        assert_eq!(calls, [PathBuf::from("a")]);
        assert!(!output.join("lake-passed/a").exists());
        let (result, calls) = run(false, None);
        result?;
        assert_eq!(calls, [PathBuf::from("a"), PathBuf::from("b")]);
        // Force also bypasses an independent package's passing record.
        let (result, calls) = run(true, Some(Path::new("a")));
        assert!(result.is_err());
        assert_eq!(calls, [PathBuf::from("a"), PathBuf::from("c")]);
        fs::remove_dir_all(root)
    }

    /// One package `proofs` in a fresh scratch folder, with its lakefile body
    /// and modules, and a Lake session over it.
    fn one_package(test: &str, config: &str, modules: &[(&str, &str)]) -> io::Result<PathBuf> {
        let root = scratch(test)?;
        let toolchain = toolchain()?;
        write(
            &root.join("proofs/lakefile.lean"),
            &format!("import Lake\nopen Lake DSL\npackage proofs\n{config}"),
        )?;
        fs::write(root.join("proofs/lean-toolchain"), &toolchain)?;
        for (module, source) in modules {
            write(&root.join("proofs").join(format!("{module}.lean")), source)?;
        }
        Ok(root)
    }

    #[test]
    fn a_package_acceptance_file_is_built_and_checked() -> io::Result<()> {
        // `Acceptance.lean` is no target's module. Once the package builds, it
        // is checked with warnings as errors.
        let root = one_package(
            "acceptance",
            "@[default_target] lean_lib Claims\n",
            &[
                ("Claims", "theorem claimed : True := True.intro\n"),
                ("Acceptance", "import Claims\nexample : True := claimed\n"),
            ],
        )?;
        let packages = packages(&root)?;
        let chosen: Vec<_> = packages.iter().collect();
        let output = root.join("target");
        let log = output.join("proofs.log");
        let mut session = LakeSession::start(
            &root,
            &output,
            &lake(),
            &packages,
            &chosen,
            ProofInputs::default(),
        )?;
        session.build(&root.join("proofs"), &log)?;
        assert!(
            !fs::read_to_string(&log)?.contains("Acceptance.lean: no default target"),
            "{}",
            fs::read_to_string(&log)?
        );
        write(
            &root.join("proofs/Acceptance.lean"),
            "import Claims\ntheorem unproved : 1 = 2 := sorry\n",
        )?;
        assert!(session.build(&root.join("proofs"), &log).is_err());
        let logged = fs::read_to_string(&log)?;
        assert!(
            logged.contains("the RFC acceptance test failed"),
            "{logged}"
        );
        drop(session);
        fs::remove_dir_all(root)
    }

    #[test]
    fn every_module_of_a_package_is_built_by_a_default_target() -> io::Result<()> {
        let root = one_package(
            "default-roots",
            "@[default_target] lean_lib Claims\nlean_exe generate where\n  root := `Generate\n",
            &[
                ("Claims", "import Claims.Imported\n"),
                ("Claims/Imported", "theorem imported : True := True.intro\n"),
                ("Forgotten", "theorem forgotten : True := True.intro\n"),
                ("Nested/Forgotten", "theorem nested : True := True.intro\n"),
                (
                    "Generate",
                    "import Generate.Tables\ndef main : IO Unit := pure ()\n",
                ),
                ("Generate/Tables", "def rows : Nat := 0\n"),
            ],
        )?;
        let packages = packages(&root)?;
        let chosen: Vec<_> = packages.iter().collect();
        let output = root.join("target");
        let log = output.join("proofs.log");
        let mut session = LakeSession::start(
            &root,
            &output,
            &lake(),
            &packages,
            &chosen,
            ProofInputs::default(),
        )?;
        let error = session
            .build(&root.join("proofs"), &log)
            .expect_err("a module no default target builds must fail the package");
        let logged = fs::read_to_string(&log)?;
        for file in ["Forgotten.lean", "Nested/Forgotten.lean"] {
            assert!(
                logged.contains(&format!("{file}: no default target of its package builds")),
                "{logged}"
            );
        }
        // Imported modules count, and so do a `lean_exe` generator's modules.
        for file in ["Imported.lean", "Generate.lean", "Tables.lean"] {
            assert!(
                !logged.contains(&format!("{file}: no default target")),
                "{logged}"
            );
        }
        assert!(error.to_string().contains("no default target"), "{error}");
        drop(session);
        // A glob root covers the nested module; a named root covers the other.
        write(
            &root.join("proofs/lakefile.lean"),
            "import Lake\nopen Lake DSL\npackage proofs\n\
             @[default_target] lean_lib Claims\n\
             @[default_target] lean_lib Forgotten\n\
             @[default_target] lean_lib Nested where\n  globs := #[.submodules `Nested]\n\
             lean_exe generate where\n  root := `Generate\n",
        )?;
        let mut session = LakeSession::start(
            &root,
            &output,
            &lake(),
            &packages,
            &chosen,
            ProofInputs::default(),
        )?;
        session.build(&root.join("proofs"), &log)?;
        drop(session);
        fs::remove_dir_all(root)
    }

    /// Checks the axiom report of a build of the package in
    /// `theorems_rest_only_on_foundations_or_reported_translation_axioms`.
    /// Only the theorem about the assumed function is reported; the
    /// translation's own report lists both of its axioms.
    fn assert_translation_axioms(log: &Path) -> io::Result<()> {
        let mut report = AxiomReport::read(&log.with_extension("axioms"))?;
        report
            .translation
            .sort_by(|one, other| one.axiom.cmp(&other.axiom));
        let assumption = |axiom: &str| Assumption {
            axiom: axiom.to_owned(),
            module: "Translation".to_owned(),
        };
        assert_eq!(
            report,
            AxiomReport {
                theorems: vec![AssumingTheorem {
                    theorem: "assumed".to_owned(),
                    axioms: vec![assumption("from_utf8")],
                }],
                translation: vec![assumption("from_utf8"), assumption("unused_external")],
            }
        );
        Ok(())
    }

    /// Proof modules that fail the package, each with what its log must say:
    /// a missing required theorem, an axiom of a hand-written module, and
    /// `native_decide`.
    const REJECTED_PROOFS: [(&str, &str); 5] = [
        (
            "theorem renamed : True := trivial\n",
            "required theorem assumed is missing",
        ),
        (
            "def assumed : Nat := 0\n",
            "required theorem assumed is missing",
        ),
        (
            "axiom invented : False\ntheorem claimed : 1 = 2 := invented.elim\n",
            "theorem claimed depends on invented",
        ),
        (
            "axiom invented : False\n",
            "invented is an axiom declared by the hand-written module Proof",
        ),
        (
            "theorem computed : 2 + 2 = 4 := by native_decide\n",
            "theorem computed depends on computed._native",
        ),
    ];

    #[test]
    fn theorems_rest_only_on_foundations_or_reported_translation_axioms() -> io::Result<()> {
        let generated = "-- THIS FILE WAS AUTOMATICALLY GENERATED BY AENEAS\n\
                         axiom from_utf8 : Nat → Nat\n\
                         axiom unused_external : Nat\n\
                         noncomputable def emit (n : Nat) : Nat := from_utf8 n\n";
        let root = one_package(
            "axiom-check",
            "@[default_target] lean_lib Translation\n@[default_target] lean_lib Proof\n",
            &[
                ("Translation", generated),
                (
                    "Proof",
                    "import Translation\n\
                     theorem assumed : emit 0 = from_utf8 0 := rfl\n\
                     theorem proved (p q : Prop) (h : p ∧ q) : q ∧ p := ⟨h.2, h.1⟩\n\
                     theorem classical (p : Prop) : p ∨ ¬p := Classical.em p\n",
                ),
            ],
        )?;
        let packages = packages(&root)?;
        let chosen: Vec<_> = packages.iter().collect();
        let output = root.join("target");
        let log = output.join("proofs.log");
        let generated = [root.join("proofs/Translation.lean")];
        let mut session = LakeSession::start(
            &root,
            &output,
            &lake(),
            &packages,
            &chosen,
            ProofInputs {
                generated: &generated,
                required: "proofs assumed\n",
                ..ProofInputs::default()
            },
        )?;
        session.build(&root.join("proofs"), &log)?;
        assert_translation_axioms(&log)?;
        for (proof, expected) in REJECTED_PROOFS {
            write(
                &root.join("proofs/Proof.lean"),
                &format!("import Translation\n{proof}"),
            )?;
            assert!(
                session.build(&root.join("proofs"), &log).is_err(),
                "{proof}"
            );
            let logged = fs::read_to_string(&log)?;
            assert!(logged.contains(expected), "{logged}");
        }
        write(
            &root.join("proofs/Proof.lean"),
            "-- THIS FILE WAS AUTOMATICALLY GENERATED BY AENEAS\ntheorem assumed : True := trivial\n",
        )?;
        assert!(session.build(&root.join("proofs"), &log).is_err());
        assert!(fs::read_to_string(&log)?.contains("absent from the checked translation"));
        drop(session);
        fs::remove_dir_all(root)
    }

    #[test]
    fn a_theorem_declared_by_two_modules_never_imported_together_fails() -> io::Result<()> {
        // Lake builds each default library on its own, so neither build sees
        // both declarations. The package's claim is all its modules at once.
        let root = one_package(
            "duplicate-theorem",
            "@[default_target] lean_lib First\n@[default_target] lean_lib Second\n",
            &[
                ("First", "theorem Shared.same : True := trivial\n"),
                // Lean accepts the same name twice when both are theorems of
                // one statement, so this one states something else.
                ("Second", "theorem Shared.same : 1 = 1 := rfl\n"),
            ],
        )?;
        let packages = packages(&root)?;
        let chosen: Vec<_> = packages.iter().collect();
        let output = root.join("target");
        let log = output.join("proofs.log");
        let mut session = LakeSession::start(
            &root,
            &output,
            &lake(),
            &packages,
            &chosen,
            ProofInputs::default(),
        )?;
        let error = session
            .build(&root.join("proofs"), &log)
            .expect_err("two modules declaring one theorem must fail the package");
        let logged = fs::read_to_string(&log)?;
        assert!(
            logged.contains("environment already contains 'Shared.same'"),
            "{error}\n{logged}"
        );
        write(
            &root.join("proofs/Second.lean"),
            "theorem Shared.other : True := True.intro\n",
        )?;
        session.build(&root.join("proofs"), &log)?;
        drop(session);
        fs::remove_dir_all(root)
    }

    /// Every `#[path]` and `include*!` file a translated crate's Rust names,
    /// as a path from the workspace root, or `None` when it climbs out.
    fn named_files(root: &Path, folder: &Path) -> io::Result<Vec<Option<PathBuf>>> {
        let mut named = Vec::new();
        let mut pending = vec![folder.to_owned()];
        while let Some(current) = pending.pop() {
            for entry in fs::read_dir(root.join(&current))? {
                let entry = entry?;
                let name = entry.file_name();
                let path = current.join(&name);
                if entry.file_type()?.is_dir() {
                    if !name.as_encoded_bytes().starts_with(b".")
                        && name != "target"
                        && path != folder.join("verification")
                    {
                        pending.push(path);
                    }
                } else if name.as_encoded_bytes().ends_with(b".rs") {
                    let source = fs::read_to_string(root.join(&path))?;
                    for marker in [
                        "#[path = \"",
                        "include_str!(\"",
                        "include_bytes!(\"",
                        "include!(\"",
                    ] {
                        for (_, rest) in source
                            .match_indices(marker)
                            .map(|(at, _)| source.split_at(at + marker.len()))
                        {
                            let file = rest.split('"').next().unwrap_or_default();
                            named.push(normal(&current.join(file)));
                        }
                    }
                }
            }
        }
        Ok(named)
    }

    #[test]
    fn a_crate_reads_only_its_folder_and_the_crates_it_uses() -> io::Result<()> {
        let root = Path::new(env!("CARGO_MANIFEST_DIR"))
            .parent()
            .ok_or_else(|| Error::other("xtask has no workspace parent"))?;
        let crates = translations(root)?;
        for translation in &crates {
            let mut folders = vec![translation.folder.clone()];
            for used in &translation.uses {
                let found = crates.iter().find(|known| known.name == *used);
                folders.extend(found.map(|found| found.folder.clone()));
            }
            for file in named_files(root, &translation.folder)? {
                assert!(
                    file.as_ref()
                        .is_some_and(|file| folders.iter().any(|folder| {
                            file.starts_with(folder)
                                && !file.starts_with(folder.join("verification"))
                        })),
                    "fictionet-{} reads {file:?}, which Charon's cache does not cover",
                    translation.name
                );
            }
        }
        Ok(())
    }

    #[test]
    fn diagnostics_bound_lines_without_newlines() -> io::Result<()> {
        let input = vec![b'x'; 131_072];
        let (first, tail) = diagnostics(input.as_slice())?;
        assert_eq!(first, [] as [u8; 0]);
        assert!(tail.len() <= 16384);
        assert!(input.ends_with(&tail));
        Ok(())
    }
}
