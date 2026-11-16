use std::collections::VecDeque;
use std::env;
use std::fs;
use std::io::{self, BufRead, BufReader, Error, Read, Write};
use std::os::unix::process::CommandExt;
use std::path::{Path, PathBuf};
use std::process::{Command, ExitCode, Stdio};
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
use std::thread;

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
    if command.is_none()
        || matches!(
            command.as_ref().and_then(|s| s.to_str()),
            Some("--help" | "-h")
        )
    {
        return help();
    }
    if command.as_ref().and_then(|s| s.to_str()) != Some("aeneas") {
        return Err(Error::other("expected aeneas; use --help for usage"));
    }
    let root = Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .ok_or_else(|| Error::other("xtask has no workspace parent"))?;
    let mut crates = translations(root)?;
    let mut check = false;
    let mut chosen = Vec::new();
    for argument in arguments {
        match argument.to_str() {
            Some("--check") if !check => check = true,
            Some("--help" | "-h") => return help(),
            Some(name) if crates.iter().any(|known| known.name == name) => {
                chosen.push(name.to_owned())
            }
            _ => return Err(Error::other("unknown option; use --help for usage")),
        }
    }
    if !chosen.is_empty() {
        crates.retain(|known| chosen.contains(&known.name));
    }
    let target = env::var_os("CARGO_TARGET_DIR")
        .map(PathBuf::from)
        .ok_or_else(|| Error::other("set CARGO_TARGET_DIR before translating"))?;
    let target = if target.is_absolute() {
        target
    } else {
        env::current_dir()?.join(target)
    };
    fs::create_dir_all(&target)?;
    let temporary = target.join(format!("aeneas-{}", std::process::id()));
    fs::create_dir(&temporary)?;
    let result = translate(root, &target, &temporary, check, &crates);
    let cleanup = fs::remove_dir_all(&temporary);
    result.and(cleanup)
}

fn help() -> io::Result<()> {
    writeln!(
        io::stdout().lock(),
        "cargo xtask aeneas [--check] [core] [codec] [proto-<name>]...\n\
        Translate fictionet-core, fictionet-codec and every crate under protocols/ whole,\n\
        each once, or only the crates named. A crate's Lean imports the modules of the\n\
        crates it uses; nothing is copied. Four crates translate at a time.\n\
        --check  Regenerate beside the build output and fail on differences.\n\
        Each successful crate is updated or checked even if another crate fails.\n\
        Failures identify the crate and first diagnostic, including its source span when supplied.\n\
        CHARON defaults to /home/souvik/Projects/amlalabs/.fictionet-comp-work/guarantees-2-target/charon/release/charon\n\
        AENEAS defaults to /home/souvik/tools/aeneas-xcrate (installation directory or executable),\n\
        the build that has -external-crate.\n\
        Set CARGO_TARGET_DIR to the build directory; scratch files and bounded log tails stay there.\n\
        Every translator runs detached in fictionet-build.slice under 8 GB."
    )
}

/// Every crate translates in a few GB, so the runs go beside other jobs.
fn scoped(executable: &Path) -> Command {
    let mut command = Command::new("nohup");
    command.args([
        "systemd-run",
        "--user",
        "--scope",
        "--quiet",
        "--slice=fictionet-build.slice",
        "-p",
        "MemoryMax=8G",
    ]);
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

fn translate(
    root: &Path,
    target: &Path,
    temporary: &Path,
    check: bool,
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
    // No run reads another's output, so the crates translate side by side.
    let next = AtomicUsize::new(0);
    let failed = AtomicBool::new(false);
    thread::scope(|scope| {
        for _ in 0..4 {
            scope.spawn(|| {
                while let Some(translation) = crates.get(next.fetch_add(1, Ordering::Relaxed)) {
                    let name = &translation.name;
                    let result = translate_crate(
                        root,
                        target,
                        &temporary.join(name),
                        translation,
                        &charon,
                        &aeneas,
                        check,
                    );
                    let _ = match result {
                        Ok(()) => writeln!(
                            io::stdout().lock(),
                            "fictionet-{name}: {}",
                            if check { "up to date" } else { "generated" }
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

fn translate_crate(
    root: &Path,
    target: &Path,
    output: &Path,
    translation: &Translation,
    charon: &Path,
    aeneas: &Path,
    check: bool,
) -> io::Result<()> {
    let Translation { name, folder, uses } = translation;
    let module = module(name);
    fs::create_dir(output)?;
    let llbc = output.join(format!("{}.llbc", identifier(name)));
    let mut extract = scoped(charon);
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
    // Charon shapes each signature from its body (it drops trait clauses the
    // body never uses), so it reads the bodies of the crates this one uses.
    // Aeneas then keeps only their signatures: `-external-crate` below.
    for used in uses {
        extract.args(["--include", &identifier(used)]);
    }
    extract.args(["--", "--lib"]);
    execute(&mut extract, &target.join(format!("{name}-charon.log")))
        .map_err(|error| Error::other(format!("Charon failed: {error}")))?;
    let mut generate = scoped(aeneas);
    generate
        .current_dir(root)
        .env("TMPDIR", output)
        .args([
            "-backend",
            "lean",
            "-no-progress-bar",
            "-warnings-as-errors",
            "-abort-on-error",
            "-max-recdepth",
            "8192",
            "-dest",
        ])
        .arg(output)
        .arg(&llbc);
    for used in uses {
        generate.args(["-external-crate", &identifier(used)]);
    }
    if name != "core" {
        generate.arg("-loops-to-rec");
    }
    execute(&mut generate, &target.join(format!("{name}-aeneas.log")))
        .map_err(|error| Error::other(format!("Aeneas failed: {error}")))?;
    let checked_in = root.join(folder).join("verification").join(&module);
    let generated = fs::read(output.join(module))?;
    if check {
        if generated != fs::read(&checked_in)? {
            return Err(Error::other(format!(
                "{} differs; run cargo xtask aeneas",
                checked_in.display()
            )));
        }
    } else {
        fs::write(checked_in, generated)?;
    }
    Ok(())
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
    fn diagnostics_bound_lines_without_newlines() -> io::Result<()> {
        let input = vec![b'x'; 131072];
        let (first, tail) = diagnostics(input.as_slice())?;
        assert!(first.is_empty());
        assert!(tail.len() <= 16384);
        assert!(input.ends_with(&tail));
        Ok(())
    }
}
