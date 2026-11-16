use std::collections::VecDeque;
use std::env;
use std::fs;
use std::io::{self, BufRead, BufReader, Error, Read, Write};
use std::os::unix::process::CommandExt;
use std::path::{Path, PathBuf};
use std::process::{Command, ExitCode, Stdio};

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
    let mut check = false;
    let mut chosen = Vec::new();
    for argument in arguments {
        match argument.to_str() {
            Some("--check") if !check => check = true,
            Some("--help" | "-h") => return help(),
            Some(name) if CRATES.iter().any(|known| known.name == name) => {
                chosen.push(name.to_owned())
            }
            _ => return Err(Error::other("unknown option; use --help for usage")),
        }
    }
    let root = Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .ok_or_else(|| Error::other("xtask has no workspace parent"))?;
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
    let result = translate(root, &target, &temporary, check, &chosen);
    let cleanup = fs::remove_dir_all(&temporary);
    result.and(cleanup)
}

fn help() -> io::Result<()> {
    writeln!(
        io::stdout().lock(),
        "cargo xtask aeneas [--check] [core] [codec] [protocols]\n\
        Translate fictionet-core, fictionet-codec and fictionet-protocols whole, each once,\n\
        or only the crates named. A crate's Lean imports the modules of the crates it uses.\n\
        --check  Regenerate beside the build output and fail on differences.\n\
        Each successful crate is updated or checked even if another crate fails.\n\
        Failures identify the crate and first diagnostic, including its source span when supplied.\n\
        CHARON defaults to /home/souvik/Projects/amlalabs/.fictionet-comp-work/guarantees-2-target/charon/release/charon\n\
        AENEAS defaults to /home/souvik/tools/aeneas-xcrate (installation directory or executable),\n\
        the build that has -external-crate.\n\
        Set CARGO_TARGET_DIR to the build directory; scratch files and bounded log tails stay there.\n\
        Every translator runs detached in fictionet-build.slice: core and codec under 8 GB,\n\
        protocols on four CPUs under 40 GB and the shared aeneas.lock."
    )
}

/// Core and codec translate under 1 GB, so they run beside other jobs;
/// protocols takes the shared lock.
fn scoped(executable: &Path, crate_name: &str) -> Command {
    let large = crate_name == "protocols";
    let mut command = Command::new("nohup");
    if large {
        command.args([
            "flock",
            "/home/souvik/Projects/amlalabs/.fictionet-comp-work/aeneas.lock",
        ]);
    }
    let memory = if large {
        "MemoryMax=40G"
    } else {
        "MemoryMax=8G"
    };
    command.args([
        "systemd-run",
        "--user",
        "--scope",
        "--quiet",
        "--slice=fictionet-build.slice",
        "-p",
        memory,
    ]);
    // Aeneas runs one worker per CPU it may use, and each worker holds its
    // own symbolic state: on all 24 cores a whole protocols run passed 40 GB.
    // On four CPUs it peaks near 10 GB and still runs in parallel.
    if large {
        command.args(["taskset", "-c", "0-3"]);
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

/// One crate's translation: its folder, its Lean module, and the workspace
/// crates it uses. Each of those is translated once, in its own run, and this
/// crate's Lean imports that module instead of holding a second copy.
struct Translation {
    name: &'static str,
    module: &'static str,
    uses: &'static [&'static str],
}

/// In dependency order.
const CRATES: [Translation; 3] = [
    Translation {
        name: "core",
        module: "FictionetCore.lean",
        uses: &[],
    },
    Translation {
        name: "codec",
        module: "FictionetCodec.lean",
        uses: &["core"],
    },
    Translation {
        name: "protocols",
        module: "FictionetProtocols.lean",
        uses: &["core", "codec"],
    },
];

fn translate(
    root: &Path,
    target: &Path,
    temporary: &Path,
    check: bool,
    chosen: &[String],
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
    let mut failed = false;
    for translation in &CRATES {
        let crate_name = translation.name;
        if !chosen.is_empty() && !chosen.iter().any(|name| name == crate_name) {
            continue;
        }
        writeln!(io::stdout().lock(), "Translating fictionet-{crate_name}")?;
        let result = translate_crate(
            root,
            target,
            &temporary.join(crate_name),
            translation,
            &charon,
            &aeneas,
            check,
        );
        match result {
            Ok(()) => writeln!(
                io::stdout().lock(),
                "fictionet-{crate_name}: {}",
                if check { "up to date" } else { "generated" }
            )?,
            Err(error) => {
                failed = true;
                writeln!(io::stderr().lock(), "fictionet-{crate_name}: {error}")?;
            }
        }
    }
    if failed {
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
    let Translation {
        name: crate_name,
        module,
        uses,
    } = *translation;
    fs::create_dir(output)?;
    let llbc = output.join(format!("fictionet_{crate_name}.llbc"));
    let mut extract = scoped(charon, crate_name);
    extract
        .current_dir(root.join(crate_name))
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
    if crate_name != "core" {
        extract.args(["--opaque", "core::cmp"]);
    }
    // Charon shapes each signature from its body (it drops trait clauses the
    // body never uses), so it reads the bodies of the crates this one uses.
    // Aeneas then keeps only their signatures: `-external-crate` below.
    for used in uses {
        extract.args(["--include", &format!("fictionet_{used}")]);
    }
    extract.args(["--", "--lib"]);
    execute(
        &mut extract,
        &target.join(format!("{crate_name}-charon.log")),
    )
    .map_err(|error| Error::other(format!("Charon failed: {error}")))?;
    let mut generate = scoped(aeneas, crate_name);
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
        generate.args(["-external-crate", &format!("fictionet_{used}")]);
    }
    if crate_name != "core" {
        generate.arg("-loops-to-rec");
    }
    execute(
        &mut generate,
        &target.join(format!("{crate_name}-aeneas.log")),
    )
    .map_err(|error| Error::other(format!("Aeneas failed: {error}")))?;
    let checked_in = root
        .join("verification/aeneas")
        .join(crate_name)
        .join(module);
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
    fn every_used_crate_is_translated_earlier() {
        for (position, translation) in CRATES.iter().enumerate() {
            for used in translation.uses {
                assert!(
                    CRATES
                        .iter()
                        .take(position)
                        .any(|earlier| earlier.name == *used),
                    "{} uses {used}, which no earlier entry translates",
                    translation.name
                );
            }
        }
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
