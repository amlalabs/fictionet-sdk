use std::collections::{HashMap, VecDeque};
use std::env;
use std::ffi::OsString;
use std::fs;
use std::io::{self, BufRead, BufReader, Error, ErrorKind, Read, Write};
use std::os::unix::process::CommandExt;
use std::path::{Component, Path, PathBuf};
use std::process::{Command, ExitCode, Stdio};
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
use std::sync::{Condvar, Mutex, PoisonError};
use std::thread;
use std::time::UNIX_EPOCH;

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
        .ok_or_else(|| Error::other("xtask has no workspace parent"))?;
    match command.as_ref().and_then(|s| s.to_str()) {
        None | Some("--help" | "-h") => help(),
        Some("aeneas") => {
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
        Some("verify") => {
            let mut chosen = Vec::new();
            for argument in arguments {
                match argument.to_str() {
                    Some("--help" | "-h") => return help(),
                    _ => chosen.push(argument),
                }
            }
            let crates = chosen_translations(root, chosen)?;
            verify(root, &target()?, &crates)
        }
        _ => Err(Error::other(
            "expected aeneas or verify; use --help for usage",
        )),
    }
}

/// The crates named on the command line, or every crate if none is.
fn chosen_translations(root: &Path, chosen: Vec<OsString>) -> io::Result<Vec<Translation>> {
    let mut crates = translations(root)?;
    let mut names = Vec::new();
    for argument in chosen {
        match argument.to_str() {
            Some(name) if crates.iter().any(|known| known.name == name) => {
                names.push(name.to_owned())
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
        "cargo xtask aeneas [--check] [--force] [core] [codec] [proto-<name>]...\n\
        Translate fictionet-core, fictionet-codec and every crate under protocols/ whole,\n\
        each once, or only the crates named. A crate's Lean imports the modules of the\n\
        crates it uses; nothing is copied. Four crates translate at a time.\n\
        --check  Regenerate beside the build output and fail on differences.\n\
        --force  Run Aeneas for every crate, even an unchanged one.\n\
        Charon always runs. Aeneas is skipped, and its last module used, when the LLBC\n\
        is byte for byte the one it last translated and the Aeneas executable (path,\n\
        size, modification time), its arguments, and the modules of the crates this one\n\
        uses are the same too. Each successful Aeneas run is kept for this in\n\
        $CARGO_TARGET_DIR/aeneas-cache/<crate>/.\n\
        Each successful crate is updated or checked even if another crate fails.\n\
        Failures identify the crate and first diagnostic, including its source span when supplied.\n\
        CHARON defaults to /home/souvik/Projects/amlalabs/.fictionet-comp-work/guarantees-2-target/charon/release/charon\n\
        AENEAS defaults to /home/souvik/tools/aeneas-xcrate (installation directory or executable),\n\
        the build that has -external-crate.\n\
        Set CARGO_TARGET_DIR to the build directory; scratch files and bounded log tails stay there.\n\
        Every translator runs detached in fictionet-build.slice under 8 GB.\n\
        \n\
        cargo xtask verify [core] [codec] [proto-<name>]...\n\
        The merge bar for the crates named, or for every crate. It checks each crate's\n\
        translation as aeneas --check does, runs lake build --wfail in the crate's\n\
        verification folder, then in every Lean package that requires one of those\n\
        folders, directly or through another package, as the lakefiles' require lines\n\
        say. A package is built after the packages it requires, and is not built when\n\
        one of them failed. Warnings fail a build, so a sorry does too. Each translation\n\
        and package prints one line; any failure makes the command exit nonzero.\n\
        LAKE defaults to $HOME/.elan/bin/lake. Every build runs in fictionet-build.slice\n\
        under 16 GB, its log tail in $CARGO_TARGET_DIR/lake-logs/."
    )
}

/// Runs an executable in fictionet-build.slice under a memory cap, beside
/// other jobs.
fn scoped(executable: &Path, memory: &str) -> Command {
    let mut command = Command::new("nohup");
    command.args([
        "systemd-run",
        "--user",
        "--scope",
        "--quiet",
        "--slice=fictionet-build.slice",
        "-p",
    ]);
    command
        .arg(format!("MemoryMax={memory}"))
        .arg(executable)
        .process_group(0);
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

/// The translated crates a manifest lists under `[dependencies]`.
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
        .map(str::to_owned)
        .collect()
}

/// Core, codec and every crate under `protocols/`, each with the crates it
/// uses, read from the manifests.
fn translations(root: &Path) -> io::Result<Vec<Translation>> {
    let mut folders = vec![PathBuf::from("core"), PathBuf::from("codec")];
    let mut protocols = Vec::new();
    for entry in fs::read_dir(root.join("protocols"))? {
        protocols.push(Path::new("protocols").join(entry?.file_name()));
    }
    protocols.sort();
    folders.extend(protocols);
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
    let temporary = target.join(format!("aeneas-{}", std::process::id()));
    fs::create_dir(&temporary)?;
    let result = translate_in(root, target, &temporary, check, force, crates);
    let cleanup = fs::remove_dir_all(&temporary);
    result.and(cleanup)
}

fn translate_in(
    root: &Path,
    target: &Path,
    temporary: &Path,
    check: bool,
    force: bool,
    crates: &[Translation],
) -> io::Result<()> {
    let charon = env::var_os("CHARON").map_or_else(
        || PathBuf::from("/home/souvik/Projects/amlalabs/.fictionet-comp-work/guarantees-2-target/charon/release/charon"),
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
    let run = Run {
        root,
        target,
        charon,
        aeneas,
        force,
        crates,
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
    thread::scope(|scope| {
        for _ in 0..4 {
            scope.spawn(|| {
                while let Some(translation) = order.get(next.fetch_add(1, Ordering::Relaxed)) {
                    let name = &translation.name;
                    let result = translate_crate(&run, &temporary.join(name), translation);
                    run.finish(name, result.as_ref().ok().map(|(module, _)| module.clone()));
                    let result = result.and_then(|(module, skipped)| {
                        deliver(root, translation, module, check).map(|()| skipped)
                    });
                    let _ = match result {
                        Ok(skipped) => writeln!(
                            io::stdout().lock(),
                            "fictionet-{name}: {}",
                            if skipped {
                                "unchanged, Aeneas skipped"
                            } else if check {
                                "up to date"
                            } else {
                                "generated"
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
    if failed.into_inner() {
        Err(Error::other("one or more crate translations failed"))
    } else {
        Ok(())
    }
}

/// Writes the crate's module to its checked-in copy, or with `check`
/// compares the two.
fn deliver(
    root: &Path,
    translation: &Translation,
    generated: Vec<u8>,
    check: bool,
) -> io::Result<()> {
    let checked_in = root
        .join(&translation.folder)
        .join("verification")
        .join(module(&translation.name));
    if check {
        if generated != fs::read(&checked_in)? {
            return Err(Error::other(format!(
                "{} differs; run cargo xtask aeneas",
                checked_in.display()
            )));
        }
        Ok(())
    } else {
        fs::write(checked_in, generated)
    }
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

/// The crate's Lean module, and whether Aeneas was skipped for it.
fn translate_crate(
    run: &Run,
    output: &Path,
    translation: &Translation,
) -> io::Result<(Vec<u8>, bool)> {
    let Translation { name, folder, uses } = translation;
    let root = run.root;
    fs::create_dir(output)?;
    // The LLBC records the path Charon wrote it to, so the path stays the
    // same from run to run for the LLBC to be compared with the cached one.
    let llbc = run.target.join("aeneas-llbc");
    fs::create_dir_all(&llbc)?;
    let llbc = llbc.join(format!("{}.llbc", identifier(name)));
    let mut extract = scoped(&run.charon, "8G");
    extract
        .current_dir(root.join(folder))
        .env("TMPDIR", output)
        .args([
            "cargo",
            "--preset=aeneas",
            "--error-on-warnings",
            "--include",
            "core::num::_::wrapping_neg",
            "--dest-file",
        ])
        .arg(&llbc);
    if name != "core" {
        extract.args(["--opaque", "core::cmp"]);
    }
    for item in left_out(name) {
        extract.args(["--exclude", &item]);
    }
    // Charon shapes each signature from its body (it drops trait clauses the
    // body never uses), so it reads the bodies of the crates this one uses.
    // Aeneas then keeps only their signatures: `-external-crate` below.
    for used in uses {
        extract.args(["--include", &identifier(used)]);
        for item in left_out(used) {
            extract.args(["--exclude", &item]);
        }
    }
    extract.args(["--", "--lib"]);
    execute(&mut extract, &run.target.join(format!("{name}-charon.log")))
        .map_err(|error| Error::other(format!("Charon failed: {error}")))?;
    // `-no-source-lines`: doc comments name the Rust file but not the lines,
    // so a line added in Rust leaves the Lean of later functions unchanged
    // and Lake does not re-check them.
    let options = [
        "-no-source-lines",
        "-backend",
        "lean",
        "-no-progress-bar",
        "-warnings-as-errors",
        "-abort-on-error",
        "-max-recdepth",
        "8192",
    ];
    let mut crates = Vec::new();
    for used in uses {
        crates.extend(["-external-crate".to_owned(), identifier(used)]);
    }
    if name != "core" {
        crates.push("-loops-to-rec".to_owned());
    }
    // The arguments as the cache records them: without the scratch directory.
    let metadata = fs::metadata(&run.aeneas)?;
    let modified = metadata
        .modified()?
        .duration_since(UNIX_EPOCH)
        .map_err(Error::other)?
        .as_nanos();
    let mut command = format!("{}\n{}\n{modified}\n", run.aeneas.display(), metadata.len());
    for argument in options {
        command.extend([argument, "\n"]);
    }
    command.extend([llbc.to_string_lossy().as_ref(), "\n"]);
    for argument in &crates {
        command.extend([argument.as_str(), "\n"]);
    }
    let inputs = || -> io::Result<Inputs> {
        let mut found = Vec::new();
        for used in uses {
            found.push((used.clone(), run.used_module(used)?));
        }
        Ok(Inputs {
            command: command.clone(),
            uses: found,
        })
    };
    let cache = run.cache(name);
    let extracted = fs::read(&llbc)?;
    let cached = if run.force {
        None
    } else {
        Cached::load(&cache, translation)?
    };
    // Finding the inputs waits for the crates this one uses, so it is done
    // only once the LLBC matches.
    let mut known = None;
    if let Some(cached) = cached.filter(|cached| cached.llbc == extracted) {
        let new = inputs()?;
        if unchanged(&cached.inputs, &new) {
            return Ok((cached.module, true));
        }
        known = Some(new);
    }
    let mut generate = scoped(&run.aeneas, "8G");
    // A 32 MB minor heap per thread instead of 2 MB: on TLS this cut minor
    // collections 15x, CPU time by about 40%, and the output is unchanged
    // (crm/ideas/aeneas-speed-20261116.md).
    generate
        .current_dir(root)
        .env("TMPDIR", output)
        .env("OCAMLRUNPARAM", "s=4M")
        .args(options)
        .arg("-dest")
        .arg(output)
        .arg(&llbc)
        .args(&crates);
    execute(
        &mut generate,
        &run.target.join(format!("{name}-aeneas.log")),
    )
    .map_err(|error| Error::other(format!("Aeneas failed: {error}")))?;
    let generated = fs::read(output.join(module(name)))?;
    let inputs = match known {
        Some(known) => known,
        None => inputs()?,
    };
    Cached::store(&cache, name, &extracted, &generated, &inputs)?;
    Ok((generated, false))
}

/// A Lean package: a folder in the workspace with a `lakefile.lean`.
struct Package {
    /// The folder, relative to the workspace root.
    folder: PathBuf,
    /// The workspace packages its lakefile requires, by folder.
    requires: Vec<PathBuf>,
}

/// The workspace folders named by a lakefile's `require <name> from "<path>"`
/// lines, for a lakefile in `folder`. An absolute path, such as the Aeneas
/// library's, is outside the workspace and left out.
fn requires(lakefile: &str, folder: &Path) -> Vec<PathBuf> {
    lakefile
        .lines()
        .filter_map(|line| {
            let (_, path) = line
                .trim_start()
                .strip_prefix("require ")?
                .split_once(" from \"")?;
            let (path, _) = path.split_once('"')?;
            let path = Path::new(path);
            if path.is_absolute() {
                return None;
            }
            normal(&folder.join(path))
        })
        .collect()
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
                found.push(Package {
                    requires: requires(&lakefile, &folder),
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
fn dependents<'a>(packages: &'a [Package], crates: &[Translation]) -> io::Result<Vec<&'a Package>> {
    let mut chosen = Vec::new();
    for translation in crates {
        let folder = translation.folder.join("verification");
        let package = packages
            .iter()
            .find(|package| package.folder == folder)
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

/// The merge bar for the crates: each translation checked, each crate's Lean
/// package built, then every package that requires one of them.
fn verify(root: &Path, target: &Path, crates: &[Translation]) -> io::Result<()> {
    // The translations print their own lines.
    let mut failed = translate(root, target, true, false, crates).is_err();
    let packages = packages(root)?;
    let chosen = dependents(&packages, crates)?;
    let lake = env::var_os("LAKE").map_or_else(
        || {
            let home = env::var_os("HOME").unwrap_or_default();
            Path::new(&home).join(".elan/bin/lake")
        },
        PathBuf::from,
    );
    let logs = target.join("lake-logs");
    fs::create_dir_all(&logs)?;
    // Each chosen package's folder and whether it built, in build order.
    let mut built: Vec<(&Path, bool)> = Vec::new();
    while built.len() < chosen.len() {
        let done = |folder: &Path| built.iter().any(|(known, _)| *known == folder);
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
            .find(|required| built.contains(&(required.as_path(), false)));
        let result = match broken {
            Some(required) => Err(Error::other(format!(
                "not built, {} failed",
                required.display()
            ))),
            None => {
                let mut build = scoped(&lake, "16G");
                build
                    .current_dir(root.join(folder))
                    .args(["build", "--wfail"]);
                let log = format!("{}.log", folder.to_string_lossy().replace('/', "-"));
                execute(&mut build, &logs.join(log))
            }
        };
        let _ = match &result {
            Ok(()) => writeln!(io::stdout().lock(), "{}: builds", folder.display()),
            Err(error) => writeln!(io::stderr().lock(), "{}: {error}", folder.display()),
        };
        failed |= result.is_err();
        built.push((folder, result.is_ok()));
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
    fn a_manifest_lists_the_translated_crates_it_depends_on() {
        let manifest = "[package]\nname = \"fictionet-proto-x509\"\n\n[dependencies]\n\
            fictionet-codec = { path = \"../../codec\" }\n\
            fictionet-proto-asn1 = { path = \"../asn1\" }\n\n\
            [dev-dependencies]\nfictionet-proto-keys = { path = \"../keys\" }\n";
        assert_eq!(dependencies(manifest), ["codec", "proto-asn1"]);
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

    #[test]
    fn dependents_come_through_other_packages() {
        let package = |folder: &str, requires: &[&str]| Package {
            folder: PathBuf::from(folder),
            requires: requires.iter().map(PathBuf::from).collect(),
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
            requires(lakefile, Path::new("protocols/b/verification")),
            [PathBuf::from("protocols/a/verification")]
        );
        let codec = Translation {
            name: "codec".to_owned(),
            folder: PathBuf::from("codec"),
            uses: vec!["core".to_owned()],
        };
        let mut found: Vec<&Path> = dependents(&packages, &[codec])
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
    fn diagnostics_bound_lines_without_newlines() -> io::Result<()> {
        let input = vec![b'x'; 131072];
        let (first, tail) = diagnostics(input.as_slice())?;
        assert!(first.is_empty());
        assert!(tail.len() <= 16384);
        assert!(input.ends_with(&tail));
        Ok(())
    }
}
