use std::env;
use std::fs;
use std::io::{self, Error, Write};
use std::path::{Path, PathBuf};
use std::process::{Command, ExitCode};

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
            command.as_ref().and_then(|value| value.to_str()),
            Some("--help" | "-h")
        )
    {
        help()?;
        return Ok(());
    }
    if command.as_ref().and_then(|value| value.to_str()) != Some("aeneas") {
        return Err(Error::other("expected aeneas; use --help for usage"));
    }
    let mut check = false;
    for argument in arguments {
        match argument.to_str() {
            Some("--check") if !check => check = true,
            Some("--help" | "-h") => {
                help()?;
                return Ok(());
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
    let result = translate(root, &temporary, check);
    let cleanup = fs::remove_dir_all(&temporary);
    result.and(cleanup)
}

fn help() -> io::Result<()> {
    writeln!(
        io::stdout().lock(),
        "cargo xtask aeneas [--check]\n\
         Translate fictionet-core, fictionet-codec, fictionet-protocols and fictionet-engines whole.\n\
         --check  Regenerate in a temporary directory and fail on differences.\n\
         CHARON defaults to /home/souvik/Projects/amlalabs/.fictionet-comp-work/guarantees-2-target/charon/release/charon\n\
         AENEAS defaults to /home/souvik/tools/aeneas (installation directory or executable).\n\
         Set CARGO_TARGET_DIR to the build directory.\n\
         Every translator runs under the shared aeneas.lock and fictionet-build.slice."
    )
}

fn locked(executable: &Path) -> Command {
    let mut command = Command::new("flock");
    command.args([
        "/home/souvik/Projects/amlalabs/.fictionet-comp-work/aeneas.lock",
        "systemd-run",
        "--user",
        "--scope",
        "--quiet",
        "--slice=fictionet-build.slice",
        "-p",
        "MemoryMax=40G",
    ]);
    command.arg(executable);
    command
}

fn execute(command: &mut Command) -> io::Result<()> {
    let status = command.status()?;
    if status.success() {
        Ok(())
    } else {
        Err(Error::other(format!(
            "translation command failed: {status}"
        )))
    }
}

fn translate(root: &Path, temporary: &Path, check: bool) -> io::Result<()> {
    let charon = env::var_os("CHARON").map_or_else(
        || PathBuf::from("/home/souvik/Projects/amlalabs/.fictionet-comp-work/guarantees-2-target/charon/release/charon"),
        PathBuf::from,
    );
    let aeneas = env::var_os("AENEAS")
        .map_or_else(|| PathBuf::from("/home/souvik/tools/aeneas"), PathBuf::from);
    let aeneas = if aeneas.is_dir() {
        aeneas.join("bin/aeneas")
    } else {
        aeneas
    };
    let crates = [
        ("core", "FictionetCore.lean"),
        ("codec", "FictionetCodec.lean"),
        ("protocols", "FictionetProtocols.lean"),
        ("engines", "FictionetEngines.lean"),
    ];
    for (crate_name, _) in crates {
        writeln!(io::stdout().lock(), "Translating fictionet-{crate_name}")?;
        let output = temporary.join(crate_name);
        fs::create_dir(&output)?;
        let llbc = output.join(format!("fictionet_{crate_name}.llbc"));
        let mut extract = locked(&charon);
        extract
            .current_dir(root.join(crate_name))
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
            extract.args(["--opaque", "core::cmp", "--include", "fictionet_core"]);
        }
        if matches!(crate_name, "protocols" | "engines") {
            extract.args(["--include", "fictionet_codec"]);
        }
        if crate_name == "engines" {
            extract.args([
                "--include",
                "fictionet_protocols",
                "--include",
                "fictionet_crypto",
                "--include",
                "fictionet_quic",
            ]);
        }
        extract.args(["--", "--lib"]);
        execute(&mut extract)?;
        let mut generate = locked(&aeneas);
        generate
            .current_dir(root)
            .args([
                "-backend",
                "lean",
                "-sequential",
                "-no-progress-bar",
                "-warnings-as-errors",
                "-abort-on-error",
                "-dest",
            ])
            .arg(&output)
            .arg(&llbc);
        if crate_name != "core" {
            generate.arg("-loops-to-rec");
        }
        execute(&mut generate)?;
    }
    for (crate_name, module) in crates {
        let generated = temporary.join(crate_name).join(module);
        let checked_in = root
            .join("verification/aeneas")
            .join(crate_name)
            .join(module);
        if check {
            if fs::read(&generated)? != fs::read(&checked_in)? {
                return Err(Error::other(format!(
                    "{} differs; run cargo xtask aeneas",
                    checked_in.display()
                )));
            }
        } else {
            fs::copy(&generated, &checked_in)?;
        }
    }
    Ok(())
}
