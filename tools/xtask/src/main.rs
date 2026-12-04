//! The SDK's build driver. `cargo xtask aeneas` translates crates to Lean
//! with Charon and Aeneas, `cargo xtask verify` runs every check of the
//! workspace at once (formatting, Clippy, the tests, the Lean build with its
//! acceptance files and release theorems, the forbidden lines and the Lean sources), `cargo xtask rfc-quotes` checks the specs'
//! RFC quotes against the vendored RFC texts, `cargo xtask lemmas` searches the
//! declarations of the built Lean modules, `cargo xtask difftest` runs the
//! differential tests of the TCP/IP stack, `cargo xtask clause-traces`
//! records the clause checker's traces of real runs.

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
use std::time::UNIX_EPOCH;

mod clause_traces;
mod difftest;
mod lemmas;
mod libraries;
mod lint;
mod proofs;
mod pz;
mod rfc_quotes;
mod sources;
mod split;
mod verify;
#[cfg(test)]
mod verify_tests;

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
        Some("rfc-quotes") => rfc_quotes::command(root, arguments),
        Some("lemmas") => lemmas::command(root, arguments),
        Some("lint") => lint::command(root, arguments),
        Some("difftest") => difftest::command(root, arguments),
        Some("clause-traces") => clause_traces::command(root, arguments),
        _ => Err(Error::other(
            "expected aeneas, verify, rfc-quotes, lemmas, lint, difftest or clause-traces; use --help for usage",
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
        "{USAGE}\n{}\n{}\n{}\n{}\n{}",
        verify::USAGE,
        lemmas::USAGE,
        lint::USAGE,
        difftest::USAGE,
        clause_traces::USAGE
    )
}

/// The text `--help` prints.
const USAGE: &str = "cargo xtask rfc-quotes [--verbose] [--texts <folder>] [--sections <text>] [<folder or file>...]\n\
        Check every verbatim quote of an RFC or Internet-Draft in the Lean files under rfc/ and\n\
        layers/*/verification/rfc-form/ (or the folders named) against the texts in rfc/texts/:\n\
        exact, normalised (whitespace, line and page breaks), elided (\"...\"), passages (each\n\
        paragraph in order), wrong section, or not found, with the nearest RFC text. Fails on\n\
        any quote in the wrong section, not found, without a document or text, or unreadable.\n\
        --verbose also lists the passing quotes and the inline passages not checked.\n\
        --sections <text> prints the section headings found in rfc/texts/<text>.\n\
        \n\
        cargo xtask aeneas [--check] [--force] [core] [codec] [simd] [network] [kdf] [core-examples] [interface-<name>] [proto-<name>] [engine-<name>]...\n\
        Translate core, codec, simd, network, base/crypto/kdf, core-examples, and every crate under interfaces/, protocols/ and\n\
        engines/, or only the crates named. A crate's Lean imports the modules of the\n\
        crates it uses; nothing is copied. Every crate translates at once.\n\
        Each translation is an umbrella over <Module>.Groups.<first-declaration>, written to\n\
        <crate>/verification/generated: the library `lean_lib <Module>` of the root lakefile,\n\
        which must declare it with that srcDir.\n\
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
        Charon and Aeneas are those of the Aeneas checkout Lake cloned for the root\n\
        workspace (.lake/packages/aeneas, the commit the root lakefile pins). The first\n\
        run builds them there, and so does any run that finds another version built.\n\
        CHARON and AENEAS name other executables (AENEAS: the executable or its folder).\n\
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
        "base/core",
        "base/codec",
        "base/simd",
        "base/pz",
        "base/pz/check",
        "wire",
        "base/crypto/kdf",
        "base/core-examples",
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
    let lakefile = fs::read_to_string(root.join("lakefile.lean"))?;
    for translation in crates {
        translation_library(&lakefile, translation)?;
    }
    ensure_translators(root)?;
    if run_translators(root, target, check, force, crates, translators(root))? {
        Ok(())
    } else {
        Err(Error::other("one or more crate translations failed"))
    }
}

/// The library of the root lakefile that holds the crate's translation:
/// `lean_lib <Module>` with its source folder `<crate>/verification/generated`,
/// where `deliver` writes it. A crate without one is an error that names it.
fn translation_library(lakefile: &str, translation: &Translation) -> io::Result<()> {
    let name = module(&translation.name);
    let name = name.trim_end_matches(".lean");
    let folder = translation.folder.join("verification/generated");
    let src_dir = format!("  srcDir := \"{}\"", folder.display());
    let mut lines = lakefile.lines();
    while let Some(line) = lines.next() {
        let declared = line
            .trim_start_matches("@[default_target]")
            .trim()
            .strip_prefix("lean_lib ")
            .and_then(|rest| rest.strip_suffix(" where"));
        if declared == Some(name) && lines.next() == Some(src_dir.as_str()) {
            return Ok(());
        }
    }
    Err(Error::other(format!(
        "fictionet-{}: lakefile.lean has no library for the translation; add\n\
         @[default_target] lean_lib {name} where\n{src_dir}",
        translation.name
    )))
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

/// The Charon and Aeneas executables: `$CHARON` and `$AENEAS` (the
/// executable or its installation folder), or those `cargo xtask setup` built
/// in the workspace's Aeneas checkout.
fn translators(root: &Path) -> (PathBuf, PathBuf) {
    let checkout = aeneas_checkout(root);
    let charon =
        env::var_os("CHARON").map_or_else(|| checkout.join("charon/bin/charon"), PathBuf::from);
    let aeneas = env::var_os("AENEAS").map_or_else(|| checkout.clone(), PathBuf::from);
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
    let mut generate = Command::new(&run.aeneas);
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

fn lake() -> PathBuf {
    env::var_os("LAKE").map_or_else(
        || {
            let home = env::var_os("HOME").unwrap_or_default();
            Path::new(&home).join(".elan/bin/lake")
        },
        PathBuf::from,
    )
}

/// Builds Charon and Aeneas in the workspace's Aeneas checkout the first time
/// they are needed, and again whenever the built version is not the pinned
/// one, with Aeneas's own scripts: `scripts/check-charon-install.sh --force`
/// clones Charon at the commit in `charon-pin` and builds it, and
/// `make build-bin-dir` builds `bin/aeneas`, stamped with the pinned commit.
/// `$CHARON` or `$AENEAS` set means that executable is used as it is.
fn ensure_translators(root: &Path) -> io::Result<()> {
    let checkout = aeneas_checkout(root);
    if !checkout.join("charon-pin").is_file() {
        return Err(Error::other(format!(
            "{}: no Aeneas checkout; run `lake update` at the repository root first",
            checkout.display()
        )));
    }
    let aeneas_commit = aeneas_commit(root)?;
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
    if env::var_os("CHARON").is_none()
        && !version(&checkout.join("charon/bin/charon"), "version")
            .is_some_and(|found| found.ends_with(&format!(" ({charon_commit})")))
    {
        run(
            Command::new("bash").args(["scripts/check-charon-install.sh", "--force"]),
            "Charon",
        )?;
    }
    if env::var_os("AENEAS").is_none()
        && version(&checkout.join("bin/aeneas"), "-version")
            != Some(format!("aeneas {aeneas_commit}"))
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

/// The Aeneas checkout Lake cloned for the root workspace: the repository
/// and commit the root `lakefile.lean` requires.
fn aeneas_checkout(root: &Path) -> PathBuf {
    root.join(".lake/packages/aeneas")
}

/// The Aeneas commit the root `lakefile.lean` pins
/// (`require aeneas from git "<url>" @ "<commit>"`).
fn aeneas_commit(root: &Path) -> io::Result<String> {
    let lakefile = fs::read_to_string(root.join("lakefile.lean"))?;
    lakefile
        .lines()
        .find_map(|line| {
            let rest = line.trim_start().strip_prefix("require aeneas from git ")?;
            let (_, commit) = rest.split_once(" @ \"")?;
            Some(commit.split_once('"')?.0.to_owned())
        })
        .ok_or_else(|| Error::other("lakefile.lean: no `require aeneas from git` with a commit"))
}

/// The Charon commit the pinned Aeneas names in its `charon-pin` file.
fn charon_commit(root: &Path) -> io::Result<String> {
    let pin = fs::read_to_string(aeneas_checkout(root).join("charon-pin"))?;
    pin.lines()
        .map(str::trim)
        .find(|line| !line.is_empty() && !line.starts_with('#'))
        .map(str::to_owned)
        .ok_or_else(|| Error::other("charon-pin names no commit"))
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A relative path with `.` and `..` folded away, or `None` if it climbs
    /// above where it starts.
    fn normal(path: &Path) -> Option<PathBuf> {
        use std::path::Component;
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
            .and_then(Path::parent)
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
    fn every_translation_is_a_library_of_the_package() -> io::Result<()> {
        let root = Path::new(env!("CARGO_MANIFEST_DIR"))
            .parent()
            .and_then(Path::parent)
            .ok_or_else(|| Error::other("xtask has no workspace parent"))?;
        let lakefile = fs::read_to_string(root.join("lakefile.lean"))?;
        for translation in translations(root)? {
            translation_library(&lakefile, &translation)?;
        }
        let missing = Translation {
            name: "proto-missing".to_owned(),
            folder: PathBuf::from("protocols/missing"),
            uses: Vec::new(),
        };
        let error = translation_library(&lakefile, &missing).unwrap_err();
        assert!(error.to_string().contains(
            "lean_lib FictionetProtoMissing where\n  srcDir := \"protocols/missing/verification/generated\""
        ));
        Ok(())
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
        let folder = root.join("protocols/a/verification/generated/FictionetProtoA/Groups");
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
            &root.join("base/core/verification/generated/FictionetCore/Groups/current.lean"),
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
            folders: HashMap::from([("core".to_owned(), PathBuf::from("base/core"))]),
            finished: Mutex::new(HashMap::new()),
            changed: Condvar::new(),
        };
        let path = root.join("protocols/a/verification/generated/FictionetProtoA/Groups/f.lean");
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
        "base/codec/Cargo.toml",
        "base/codec/src/lib.rs",
        "base/codec/tests/drive/mod.rs",
        "home/.cargo/config.toml",
        "tools/charon",
        "tools/charon-driver",
    ];

    /// What Charon does not read for proto-a: Lean, build output, a crate it
    /// does not use.
    const CHARON_IGNORES: [&str; 5] = [
        "protocols/a/verification/generated/FictionetProtoA.lean",
        "protocols/a/target/debug/out",
        "protocols/a/.hidden/note",
        "base/codec/verification/generated/FictionetCodec.lean",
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
            folders: [("proto-a", "protocols/a"), ("codec", "base/codec")]
                .map(|(name, folder)| (name.to_owned(), PathBuf::from(folder)))
                .into(),
            finished: Mutex::new(HashMap::new()),
            changed: Condvar::new(),
        };
        let mut environment = HashMap::from([("HOME", root.join("home").into_os_string())]);
        let digest = |argument: &str, environment: &HashMap<&str, OsString>| {
            let mut extract = Command::new(&run.charon);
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
        fs::remove_file(root.join("base/codec/src/lib.rs"))?;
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
            .and_then(Path::parent)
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
