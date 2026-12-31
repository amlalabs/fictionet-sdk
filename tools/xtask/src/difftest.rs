//! `cargo xtask difftest`: builds the difftest's Linux guest program (for
//! `x86_64-unknown-linux-musl`, so the guest needs no libraries) and runs
//! the differential tests in `difftest/` with it. See `tools/difftest/README.md`.

use std::env;
use std::ffi::OsString;
use std::io::{self, Error};
use std::path::{Path, PathBuf};
use std::process::Command;

const GUEST_TARGET: &str = "x86_64-unknown-linux-musl";

/// The usage line for `--help`.
pub const USAGE: &str = "cargo xtask difftest [difftest arguments...]\n\
        Differential tests of the link, IP, TCP and UDP layers and the DHCP and DNS clients\n\
        (through fictionet-net) against the Linux kernel in a QEMU guest and against smoltcp,\n\
        on the same scenarios. Builds the guest program for x86_64-unknown-linux-musl, then\n\
        runs `difftest --guest <it>` with the arguments given (--sim-only, --linux-only,\n\
        --part tcp|probes|configs|net|router|http, --only <name>, --seeds <n>, --verbose, ...).\n\
        --smoltcp-main runs smoltcp's main branch (the smoltcp-main feature) in place of 0.14.0.\n\
        Needs qemu-system-x86_64, /dev/kvm and the host kernel's modules; see difftest/README.md.\n";

fn cargo() -> OsString {
    env::var_os("CARGO").unwrap_or_else(|| OsString::from("cargo"))
}

fn target_dir(root: &Path) -> PathBuf {
    env::var_os("CARGO_TARGET_DIR").map_or_else(|| root.join("target"), PathBuf::from)
}

fn status(command: &mut Command) -> io::Result<bool> {
    Ok(command.status()?.success())
}

/// Runs the command.
///
/// # Errors
///
/// When a build fails or the tests find a failure.
pub fn command(root: &Path, arguments: impl Iterator<Item = OsString>) -> io::Result<()> {
    let (main, arguments): (Vec<OsString>, Vec<OsString>) =
        arguments.partition(|argument| argument == "--smoltcp-main");
    let sim_only = arguments.iter().any(|argument| argument == "--sim-only");
    let guest_built = status(Command::new(cargo()).current_dir(root).args([
        "build",
        "--release",
        "-p",
        "fictionet-difftest-guest",
        "--target",
        GUEST_TARGET,
    ]))?;
    let mut run = Command::new(cargo());
    run.current_dir(root).args([
        "run",
        "--release",
        "-p",
        "fictionet-difftest",
        "--bin",
        "difftest",
    ]);
    if !main.is_empty() {
        run.args(["--features", "smoltcp-main"]);
    }
    run.arg("--");
    if guest_built {
        let guest = target_dir(root)
            .join(GUEST_TARGET)
            .join("release")
            .join("difftest-guest");
        run.arg("--guest").arg(guest);
    } else if !sim_only {
        // Without the guest there is no Linux to compare with.
        return Err(Error::other(format!(
            "difftest: the guest did not build (rustup target add {GUEST_TARGET}?)"
        )));
    }
    run.arg("--out").arg(target_dir(root).join("difftest"));
    run.args(arguments);
    if status(&mut run)? {
        Ok(())
    } else {
        Err(Error::other(
            "difftest: no pass (the last line above says why)",
        ))
    }
}
