//! The SDK's build driver. `cargo xtask aeneas` translates crates to Lean
//! with Charon and Aeneas, `cargo xtask verify` runs every check of the
//! workspace at once (formatting, Clippy, the tests, the Lean build with its
//! acceptance files and release theorems, the environment linters and the Lean sources), `cargo xtask land` lands the worktree's commits on
//! `main` once verify passes on it, `cargo xtask update-pin` sets RFC acceptance pins
//! again for a reason that fits what changed, `cargo xtask rfc-quotes` checks the specs'
//! RFC quotes against the vendored RFC texts, `cargo xtask lemmas` searches the
//! declarations of the built Lean modules, `cargo xtask difftest` runs the
//! differential tests of the TCP/IP stack.

use std::collections::{BTreeMap, HashMap, VecDeque};
use std::env;
use std::ffi::{OsStr, OsString};
use std::fs;
use std::hash::{DefaultHasher, Hasher};
use std::io::{self, BufRead, BufReader, Error, ErrorKind, Read, Write};
use std::path::{Path, PathBuf};
use std::process::{Command, ExitCode, Stdio};
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::{Condvar, Mutex, PoisonError};
use std::thread;

mod counted;
mod design;
mod difftest;
mod land;
mod lemmas;
mod libraries;
mod lint;
mod pins;
mod proofs;
mod pz;
mod rfc_quotes;
mod sources;
mod speed;
mod split;
mod verify;

fn main() -> ExitCode {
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
        .and_then(Path::parent)
        .ok_or_else(|| Error::other("xtask has no workspace parent"))?;
    match command.as_ref().and_then(|s| s.to_str()) {
        None | Some("--help" | "-h") => help(),
        Some("aeneas") => aeneas_command(root, arguments),
        Some("verify") => verify::command(root, arguments),
        Some("design") => design::command(root, arguments),
        Some("update-pin") => pins::command(root, arguments),
        Some("land") => land::command(root, arguments),
        Some("rfc-quotes") => rfc_quotes::command(root, arguments),
        Some("lemmas") => lemmas::command(root, arguments),
        Some("lint") => lint::command(root, arguments),
        Some("lint-report") => lint::report_command(root, arguments),
        Some("difftest") => difftest::command(root, arguments),
        Some("counted") => counted::command(
            root,
            &arguments
                .map(|a| a.to_string_lossy().into_owned())
                .collect::<Vec<_>>(),
        ),
        _ => Err(Error::other(
            "expected aeneas, verify, design, land, update-pin, rfc-quotes, lemmas, lint, lint-report, difftest or counted; use --help for usage",
        )),
    }
}

/// `cargo xtask aeneas`, with the arguments after the subcommand.
fn aeneas_command(root: &Path, arguments: impl Iterator<Item = OsString>) -> io::Result<()> {
    let mut check = false;
    let mut force = false;
    let mut chosen = Vec::new();
    for argument in arguments {
        match argument.to_str() {
            Some("--check") if !check => check = true,
            Some("--force") if !force => force = true,
            Some("--help" | "-h") => return help(),
            _ => chosen.push(argument),
        }
    }
    let crates = chosen_translations(root, chosen)?;
    translate(root, &target()?, check, force, &crates)
}

/// The registered crates named on the command line, or all registrations.
fn chosen_translations(root: &Path, chosen: Vec<OsString>) -> io::Result<Vec<Translation>> {
    let mut crates = translations(root)?;
    let mut names = Vec::new();
    for argument in chosen {
        match argument.to_str() {
            Some(name) if crates.iter().any(|known| known.name == name) => {
                names.push(name.to_owned());
            }
            Some(name) if !name.starts_with('-') => {
                return Err(Error::other(format!(
                    "fictionet-{name} has no registered Lean translation in lakefile.lean"
                )));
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
        .ok_or_else(|| Error::other("set CARGO_TARGET_DIR to the build directory"))?;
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
        "{USAGE}\n{}\n{}\n{}\n{}\n{}\n{}\n{}\n{}\n{}",
        verify::USAGE,
        design::USAGE,
        land::USAGE,
        pins::USAGE,
        lemmas::USAGE,
        lint::USAGE,
        lint::REPORT_USAGE,
        difftest::USAGE,
        counted::USAGE
    )
}

/// The text `--help` prints.
const USAGE: &str = "cargo xtask rfc-quotes [--verbose] [--texts <folder>] [--sections <text>] [<folder or file>...]\n\
        Check every verbatim quote of an RFC or Internet-Draft in the Lean files under rfc/ and\n\
        crates/layers/*/verification/rfc-form/ and in acceptance files (or the paths named)\n\
        against the texts in rfc/texts/:\n\
        exact, normalised (whitespace, line and page breaks), elided (\"...\"), passages (each\n\
        paragraph in order), wrong section, or not found, with the nearest RFC text. Fails on\n\
        any quote in the wrong section, not found, without a document or text, or unreadable.\n\
        --verbose also lists the passing quotes and the inline passages not checked.\n\
        --sections <text> prints the section headings found in rfc/texts/<text>.\n\
        \n\
        cargo xtask aeneas [--check] [--force] [core] [codec] [simd] [wire] [kdf] [core-examples] [interface-<name>] [proto-<name>] [engine-<name>]...\n\
        Translate the crates registered in lakefile.lean, or only the registered crates named.\n\
        A crate's Lean imports the modules of the\n\
        crates it uses; nothing is copied. Every crate translates at once.\n\
        Each translation is an umbrella over <Module>.Groups.<first-declaration>, written to\n\
        <crate>/verification/generated: the library `lean_lib <Module>` of the root lakefile,\n\
        which must declare it with that srcDir.\n\
        Existing umbrella imports keep working; proofs can import individual groups.\n\
        Groups follow dependencies in source order, at most one function in each,\n\
        stopping near 128 declarations\n\
        and keeping a function with its loops. Small crates keep function groups.\n\
        --check  Regenerate beside the build output and fail on differences.\n\
        --force  Run Charon and Aeneas for every crate, even an unchanged one.\n\
        Charon is skipped, and the LLBC it last wrote used, when that file is unchanged\n\
        and so is everything Charon read for it: the crate's folder and the folders of\n\
        the crates it uses (all files but verification/, hidden folders and target),\n\
        the workspace's Cargo.toml, Cargo.lock and rust-toolchain files, Cargo's\n\
        configuration, the Cargo and rustc environment variables that change flags,\n\
        Charon's arguments, the pinned Charon commit, and charon and charon-driver (path\n\
        and contents). Each successful Charon run is recorded in $CARGO_TARGET_DIR/charon-cache/.\n\
        Aeneas is skipped, and its last module used, when the LLBC\n\
        is byte for byte the one it last translated and the pinned Aeneas and Charon\n\
        commits, the Aeneas executable (path and a hash of its contents), its arguments, and the modules of the crates this one\n\
        uses are the same too. Each successful Aeneas run is kept for this in\n\
        $CARGO_TARGET_DIR/aeneas-cache/<crate>/.\n\
        Each successful crate is updated or checked even if another crate fails.\n\
        Failures identify the crate and first diagnostic, including its source span when supplied.\n\
        Charon and Aeneas are built once for each commit the root lakefile pins, in the\n\
        repository's git folder (aeneas/<commit>), which all its worktrees share. The first\n\
        run builds them there with rustup and opam's dune; every later run uses them.\n\
        Set CARGO_TARGET_DIR to the build directory; scratch files and bounded log tails stay there.";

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
/// The module of each crate's translation (`FictionetProtoUdp`), without
/// `.lean`.
fn translation_modules(root: &Path) -> io::Result<Vec<String>> {
    Ok(translations(root)?
        .iter()
        .map(|translation| {
            module(&translation.name)
                .trim_end_matches(".lean")
                .to_owned()
        })
        .collect())
}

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

/// The translations registered in Lake and the dependencies named by their
/// Cargo manifests. A Rust crate can exist without a Lean translation.
fn translations(root: &Path) -> io::Result<Vec<Translation>> {
    let lakefile = fs::read_to_string(root.join("lakefile.lean"))?;
    let mut crates = Vec::new();
    let mut library = None;
    for line in lakefile.lines() {
        if !line.starts_with(char::is_whitespace) {
            library = line
                .trim_start_matches("@[default_target]")
                .trim()
                .strip_prefix("lean_lib ")
                .and_then(|rest| rest.strip_suffix(" where"));
        }
        let Some(folder) = line
            .trim()
            .strip_prefix("srcDir :=")
            .and_then(|rest| rest.split('"').nth(1))
            .and_then(|dir| dir.strip_suffix("/verification/generated"))
        else {
            continue;
        };
        let Some(library) = library.take() else {
            continue;
        };
        let folder = PathBuf::from(folder);
        let manifest_path = root.join(&folder).join("Cargo.toml");
        let manifest = fs::read_to_string(&manifest_path).map_err(|error| {
            Error::other(format!("{library}: {}: {error}", manifest_path.display()))
        })?;
        let name = manifest
            .lines()
            .find_map(|line| line.strip_prefix("name = \"fictionet-")?.strip_suffix('"'))
            .ok_or_else(|| Error::other(format!("{} has no fictionet name", folder.display())))?;
        let expected = module(name);
        let expected = expected.trim_end_matches(".lean");
        if library != expected {
            return Err(Error::other(format!(
                "{}: lakefile.lean names the translation {library}, expected {expected}",
                folder.display()
            )));
        }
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
                        "fictionet-{} depends on fictionet-{used}, which has no registered Lean translation; register {} in lakefile.lean",
                        crates[index].name,
                        module(used).trim_end_matches(".lean")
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

    /// An executable by its path and contents.
    fn executable(&mut self, path: &Path) -> io::Result<()> {
        self.file(path)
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
    /// The pinned Aeneas and Charon commits, the Aeneas executable's path
    /// and a hash of its contents, then its arguments without the scratch
    /// directory, one per line.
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
    ensure_translators(root)?;
    if run_translators(root, target, check, force, crates, translators(root)?)? {
        Ok(())
    } else {
        Err(Error::other("one or more crate translations failed"))
    }
}

fn run_translators(
    root: &Path,
    target: &Path,
    check: bool,
    force: bool,
    crates: &[Translation],
    tools: (PathBuf, PathBuf),
) -> io::Result<bool> {
    let temporary = target.join(format!("aeneas-{}", std::process::id()));
    fs::create_dir(&temporary)?;
    let result = translate_in(root, target, &temporary, check, force, crates, tools);
    let cleanup = fs::remove_dir_all(&temporary);
    result.and_then(|output| cleanup.map(|()| output))
}

/// The Charon and Aeneas executables [`ensure_translators`] built.
fn translators(root: &Path) -> io::Result<(PathBuf, PathBuf)> {
    let checkout = aeneas_checkout(root)?;
    Ok((
        checkout.join("charon/bin/charon"),
        checkout.join("bin/aeneas"),
    ))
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
) -> io::Result<bool> {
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
    // Every crate translates at once. Only the decision to skip Aeneas
    // waits for the crates a crate uses.
    let failed = AtomicBool::new(false);
    thread::scope(|scope| {
        for translation in crates {
            let (run, failed) = (&run, &failed);
            scope.spawn(move || {
                let name = &translation.name;
                let result = translate_crate(run, &temporary.join(name), translation);
                run.finish(name, result.as_ref().ok().map(|(module, _)| module.clone()));
                let result = result.and_then(|(module, reused)| {
                    deliver(run, translation, &module, check).map(|_| reused)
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
            });
        }
    });
    Ok(!failed.into_inner())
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
    let folder = run
        .root
        .join(&translation.folder)
        .join("verification/generated");
    let module = module(&translation.name);
    let module = module.trim_end_matches(".lean");
    let source = std::str::from_utf8(generated).map_err(Error::other)?;
    let mut imports = split::Imports::new();
    for used in &translation.uses {
        let used_module = crate::module(used);
        let used_module = used_module.trim_end_matches(".lean");
        imports.insert(
            used_module.to_owned(),
            used_exports(run, used, used_module)?,
        );
    }
    let files = split::split(source, module, &imports, &models(&translation.name))?;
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
    // Nothing else lives in the generated folder: a file there that this run
    // did not write is stale, or hand-written in a library that does not
    // load the lint plugin.
    let mut pending = vec![folder.clone()];
    while let Some(dir) = pending.pop() {
        for entry in fs::read_dir(&dir)? {
            let path = entry?.path();
            if path.is_dir() {
                pending.push(path);
                continue;
            }
            let relative = path.strip_prefix(&folder).map_err(Error::other)?;
            if !files.contains_key(&relative.to_string_lossy().into_owned()) {
                if check {
                    return Err(Error::other(format!(
                        "{} is not part of the translation; run cargo xtask aeneas, or move \
                         a hand-written file out of the generated folder",
                        path.display()
                    )));
                }
                fs::remove_file(path)?;
            }
        }
    }
    let layouts = pz::deliver(
        &run.root.join(&translation.folder),
        &identifier(&translation.name),
        module,
        source,
        &files,
        check,
    )?;
    let mut written: Vec<PathBuf> = files
        .into_keys()
        .map(|relative| folder.join(relative))
        .collect();
    written.extend(layouts);
    Ok(written)
}

/// Which module declares each item of a crate this one uses: a translated one,
/// or a model written by hand.
fn used_exports(
    run: &Run<'_>,
    used: &str,
    used_module: &str,
) -> io::Result<BTreeMap<String, String>> {
    let mut exports = split::exports(&used_files(run, used, used_module)?)?;
    for (item, model) in models(used) {
        exports.insert(format!("{}.{item}", identifier(used)), model.to_owned());
    }
    Ok(exports)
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
        return split::split(source, used_module, &split::Imports::new(), &models(used));
    }
    let folder = run
        .root
        .join(&run.folders[used])
        .join("verification/generated");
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
///
/// In net, no theorem covers what is left out here, for four reasons:
/// - `Builder::build` and `Builder::build_in`, one line each over `build_from` and `build_on`, with
///   the heaps they hand them, which ask an allocator or cut the octets of a
///   program: no translation has either;
/// - the calls that hand a caller's closure a `&mut` (`send_with` and the
///   others below): Aeneas's `FnOnce` gives back the closure's answer and
///   loses what it wrote;
/// - `phy::Loopback`, alone in its module, keeps its frames in a `VecDeque`, which Aeneas's library
///   does not model: it would translate to axioms;
/// - `Hash`, `Ord` and `PartialOrd` of every type, and `==` of `Route`, call
///   `core`'s own on integers, arrays and options, which would translate to
///   axioms too. The first three of `Address`, `Endpoint` and `Cidr` in core are left out
///   for the same reason.
///
/// `router` leaves out `room::borrowed`, whose calls borrow a borrow to change:
/// Aeneas has no form for it. It also leaves out
/// `rules::function`, a function as a rule, which gives back what it was given
/// to change.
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
    if name == "router" {
        items.push(format!("{krate}::room::borrowed"));
        items.push(format!("{krate}::rules::function"));
    }
    if name == "block" {
        // They ask an allocator for more or cut lent octets: no translation
        // has either.
        items.push(format!("{krate}::region::Region"));
        items.push(format!("{krate}::region::_::_"));
        items.push(format!("{krate}::block::_::cut"));
        items.push(format!("{krate}::table::_::grow"));
        items.push(format!("{{impl core::clone::Clone for {krate}}}"));
    }
    let compared = match name {
        "core" => "fictionet_core::addresses",
        "net" => "fictionet_net",
        _ => return items,
    };
    for of in ["hash::Hash", "cmp::Ord", "cmp::PartialOrd<_>"] {
        items.push(format!("{{impl core::{of} for {compared}}}"));
    }
    if name == "net" {
        left_out_net(&krate, &mut items);
    }
    items
}

/// What `left_out` leaves out of `net` besides the comparisons: the builders,
/// which ask an allocator, the heap, the loopback device, and the sends that
/// take a function.
fn left_out_net(krate: &str, items: &mut Vec<String>) {
    items.push(format!("{krate}::net::builder::_::build_in"));
    items.push(format!("{krate}::net::builder::_::build"));
    items.push(format!("{krate}::iface::heap::HeapOf"));
    items.push(format!(
        "{{impl {krate}::iface::heap::Heap<_> for fictionet_block::region::Region}}"
    ));
    items.push(format!(
        "{{impl {krate}::iface::heap::Heap<_> for {krate}::iface::heap::HeapOf<_>}}"
    ));
    items.push(format!(
        "{{impl core::clone::Clone for {krate}::iface::heap::HeapOf<_>}}"
    ));
    items.push(format!(
        "{{impl core::clone::Clone for {krate}::iface::heap::OnHeap<_, _, _>}}"
    ));
    items.push(format!("{krate}::phy::loopback"));
    let route = "iface::types::Route";
    items.push(format!(
        "{{impl core::cmp::PartialEq<_> for {krate}::{route}}}"
    ));
    items.push(format!("{{impl core::cmp::Eq for {krate}::{route}}}"));
    for call in [
        "_::send_broadcast_with",
        "view::_::send_with",
        "view::_::send_to_with",
        "view::udp_send_with",
    ] {
        items.push(format!("{krate}::net::{call}"));
    }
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
    let mut extract = Command::new(&run.charon);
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
    // These have models written by hand (`MODELED`).
    if name == "block" || uses.iter().any(|used| used == "block") {
        extract.args(["--opaque", "fictionet_block::room"]);
        extract.args(["--opaque", "fictionet_block::allocator::DEFAULT_ALLOCATOR"]);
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
    // An address is made from one of `core::net`, and net's calls, the DHCP
    // engine's and the DNS server's records take those.
    if ["core", "net", "engine-dhcp", "engine-dns"].contains(&name.as_str()) {
        extract.args(["--include", "core::net::ip_addr"]);
    }
    // SSH clones optional state when taking a snapshot. Read Option's
    // clone from Rust so the translation includes its body.
    if name == "engine-ssh" {
        extract.args([
            "--include",
            "{impl core::clone::Clone for core::option::Option}::clone",
        ]);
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
    "wire",
    "kdf",
    "core-examples",
    "proto-domain-names",
    "interface-byte-stream",
];

/// The items a translation takes from a model written by hand, since Aeneas
/// does not take their code: the crate, the item, and the Lean module with
/// the model, in the crate's `verification` folder.
const MODELED: [(&str, &str, &str); 44] = [
    ("block", "room.Room", "BlockModels.Room"),
    ("block", "room.Room.new", "BlockModels.Room"),
    ("block", "room.Room.places", "BlockModels.Room"),
    ("block", "room.Room.len", "BlockModels.Room"),
    ("block", "room.Room.push", "BlockModels.Room"),
    ("block", "room.Room.get", "BlockModels.Room"),
    ("block", "room.Room.get_mut", "BlockModels.Room"),
    ("block", "room.Room.close", "BlockModels.Room"),
    // `One` is a value and not a block of one place: that would be translated to a list, whose
    // length each use has to check, in the code and in the proofs.
    ("block", "room.Room.one", "BlockModels.Room"),
    ("block", "room.One", "BlockModels.Room"),
    ("block", "room.One.get", "BlockModels.Room"),
    ("block", "room.One.get_mut", "BlockModels.Room"),
    ("block", "room.Values", "BlockModels.Room"),
    ("block", "room.Values.get", "BlockModels.Room"),
    ("block", "room.Values.get_mut", "BlockModels.Room"),
    ("block", "room.Values.open", "BlockModels.Room"),
    (
        "block",
        "room.borrowed.Room.octets_for",
        "BlockModels.OctetsFor",
    ),
    (
        "block",
        "allocator.DEFAULT_ALLOCATOR",
        "BlockModels.DefaultAllocator",
    ),
    ("engine-dns", "core.str.Str.as_bytes", "DnsModels.AsBytes"),
    ("core", "core.time.Duration", "CoreModels.Duration"),
    ("core", "core.time.Duration.as_secs", "CoreModels.Duration"),
    (
        "core",
        "core.time.Duration.subsec_nanos",
        "CoreModels.Duration",
    ),
    ("engine-dns", "core.time.Duration", "CoreModels.Duration"),
    (
        "engine-dns",
        "core.time.Duration.as_secs",
        "CoreModels.Duration",
    ),
    (
        "engine-dns",
        "core.time.Duration.subsec_nanos",
        "CoreModels.Duration",
    ),
    (
        "engine-dhcp",
        "core.option.Option.Insts.CoreCloneClone.clone",
        "DhcpModels.OptionClone",
    ),
    ("engine-dhcp", "core.time.Duration", "CoreModels.Duration"),
    (
        "engine-dhcp",
        "core.time.Duration.ZERO",
        "CoreModels.Duration",
    ),
    (
        "engine-dhcp",
        "core.time.Duration.as_secs",
        "CoreModels.Duration",
    ),
    (
        "engine-dhcp",
        "core.time.Duration.subsec_nanos",
        "CoreModels.Duration",
    ),
    (
        "engine-dhcp",
        "core.time.Duration.Insts.CoreCmpPartialEqDuration.eq",
        "CoreModels.Duration",
    ),
    ("engine-ssh", "core.time.Duration", "CoreModels.Duration"),
    (
        "engine-ssh",
        "core.time.Duration.as_secs",
        "CoreModels.Duration",
    ),
    (
        "engine-ssh",
        "core.time.Duration.subsec_nanos",
        "CoreModels.Duration",
    ),
    ("net", "core.time.Duration", "CoreModels.Duration"),
    ("net", "core.time.Duration.as_secs", "CoreModels.Duration"),
    (
        "net",
        "core.time.Duration.from_micros",
        "CoreModels.Duration",
    ),
    (
        "net",
        "core.time.Duration.from_millis",
        "CoreModels.Duration",
    ),
    (
        "net",
        "core.time.Duration.subsec_nanos",
        "CoreModels.Duration",
    ),
    ("stack", "core.time.Duration", "CoreModels.Duration"),
    ("stack", "core.time.Duration.as_secs", "CoreModels.Duration"),
    (
        "stack",
        "core.time.Duration.from_micros",
        "CoreModels.Duration",
    ),
    (
        "stack",
        "core.time.Duration.from_millis",
        "CoreModels.Duration",
    ),
    (
        "stack",
        "core.time.Duration.subsec_nanos",
        "CoreModels.Duration",
    ),
];

/// The modules of a crate's hand-written models, by item.
fn models(name: &str) -> split::Models {
    MODELED
        .iter()
        .filter(|(krate, ..)| *krate == name)
        .map(|&(_, item, module)| (item, module))
        .collect()
}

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
    // Its external items have models, so none makes a file noncomputable.
    if !models(&translation.name).is_empty() {
        crates.push("-all-computable".to_owned());
    }
    crates
}

/// The Aeneas executable and arguments as the cache records them: the
/// pinned Aeneas and Charon commits, the executable's path and a hash of its
/// contents, then each argument on its own line, without the scratch
/// directory.
fn aeneas_record(run: &Run<'_>, llbc: &Path, crates: &[String]) -> io::Result<String> {
    let mut digest = Digest::new();
    digest.executable(&run.aeneas)?;
    let mut command = format!(
        "aeneas {}\ncharon {}\n{}\n{:016x}\n",
        aeneas_pin(run.root)?.1,
        charon_commit(run.root)?,
        run.aeneas.display(),
        digest.0.finish()
    );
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
    let mut generate = Command::new(&run.aeneas);
    // A 32 MB minor heap per thread instead of 2 MB: on TLS this cut minor
    // collections 15x, CPU time by about 40%, and the output is unchanged.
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
/// - the pinned Charon commit, and `charon` and `charon-driver` beside it,
///   by path and contents. The driver links one build of rustc's driver library, so it also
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
    digest.text(charon_commit(run.root)?);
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

/// A git command's output, or why it failed.
fn git(root: &Path, arguments: &[&str]) -> io::Result<String> {
    let output = Command::new("git")
        .current_dir(root)
        .args(arguments)
        .output()?;
    if output.status.success() {
        Ok(String::from_utf8_lossy(&output.stdout)
            .trim_end()
            .to_owned())
    } else {
        Err(Error::other(format!(
            "git {}: {}{}",
            arguments.join(" "),
            output.status,
            String::from_utf8_lossy(&output.stderr)
        )))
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

/// Builds Charon and Aeneas in the shared Aeneas checkout the first time they
/// are needed, with Aeneas's own scripts: `scripts/check-charon-install.sh
/// --force` clones Charon at the commit in `charon-pin` and builds it, and
/// `make build-bin-dir` builds `bin/aeneas`, stamped with the pinned commit.
/// A worktree that asks while another builds waits for that build.
fn ensure_translators(root: &Path) -> io::Result<()> {
    let checkout = aeneas_checkout(root)?;
    let (aeneas_url, aeneas_commit) = aeneas_pin(root)?;
    fs::create_dir_all(&checkout)?;
    let lock = fs::File::create(checkout.with_extension("lock"))?;
    lock.lock()?;
    if !checkout.join("charon-pin").is_file() {
        git(&checkout, &["init", "--quiet"])?;
        git(
            &checkout,
            &["fetch", "--quiet", "--depth=1", &aeneas_url, &aeneas_commit],
        )?;
        git(
            &checkout,
            &["checkout", "--quiet", "--force", "--detach", "FETCH_HEAD"],
        )?;
    }
    let charon_commit = charon_commit(root)?;
    let version = |executable: &Path, argument: &str| {
        Command::new(executable)
            .arg(argument)
            .output()
            .ok()
            .filter(|output| output.status.success())
            .map(|output| String::from_utf8_lossy(&output.stdout).trim().to_owned())
    };
    let run = |command: &mut Command, what: &str| -> io::Result<()> {
        // Charon and Aeneas build with the toolchains their own checkouts pin,
        // not the one rustup and cargo passed down to xtask.
        for variable in [
            "RUSTUP_TOOLCHAIN",
            "RUSTC",
            "RUSTDOC",
            "RUSTC_WRAPPER",
            "RUSTFLAGS",
            "CARGO",
            "CARGO_TARGET_DIR",
            "CARGO_MANIFEST_DIR",
            "CARGO_ENCODED_RUSTFLAGS",
        ] {
            command.env_remove(variable);
        }
        let status = command.current_dir(&checkout).status()?;
        if status.success() {
            Ok(())
        } else {
            Err(Error::other(format!("building {what} failed: {status}")))
        }
    };
    if !version(&checkout.join("charon/bin/charon"), "version")
        .is_some_and(|found| found.ends_with(&format!(" ({charon_commit})")))
    {
        run(
            Command::new("bash").args(["scripts/check-charon-install.sh", "--force"]),
            "Charon",
        )?;
    }
    if version(&checkout.join("bin/aeneas"), "-version") != Some(format!("aeneas {aeneas_commit}"))
    {
        run(
            Command::new("make")
                .arg("build-bin-dir")
                .env("AENEAS_VERSION", &aeneas_commit),
            "Aeneas",
        )?;
    }
    Ok(())
}

/// The checkout of the pinned Aeneas commit in the repository's git folder,
/// one for all its worktrees.
fn aeneas_checkout(root: &Path) -> io::Result<PathBuf> {
    let folder = git(
        root,
        &["rev-parse", "--path-format=absolute", "--git-common-dir"],
    )?;
    Ok(Path::new(&folder).join("aeneas").join(aeneas_pin(root)?.1))
}

/// The Aeneas repository and commit the root `lakefile.lean` pins
/// (`require aeneas from git "<url>" @ "<commit>"`).
fn aeneas_pin(root: &Path) -> io::Result<(String, String)> {
    let lakefile = fs::read_to_string(root.join("lakefile.lean"))?;
    lakefile
        .lines()
        .find_map(|line| {
            let rest = line
                .trim_start()
                .strip_prefix("require aeneas from git \"")?;
            let (url, rest) = rest.split_once("\" @ \"")?;
            Some((url.to_owned(), rest.split_once('"')?.0.to_owned()))
        })
        .ok_or_else(|| Error::other("lakefile.lean: no `require aeneas from git` with a commit"))
}

/// The Charon commit the pinned Aeneas names in its `charon-pin` file.
fn charon_commit(root: &Path) -> io::Result<String> {
    let pin = fs::read_to_string(aeneas_checkout(root)?.join("charon-pin"))?;
    pin.lines()
        .map(str::trim)
        .find(|line| !line.is_empty() && !line.starts_with('#'))
        .map(str::to_owned)
        .ok_or_else(|| Error::other("charon-pin names no commit"))
}
