//! `fictionet-build.slice`, the systemd slice every heavy verification step
//! runs in, each in its own scope with a memory cap and no swap.

use std::ffi::OsStr;
use std::fmt;
use std::process::Command;

/// A memory cap in whole GiB.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Gib(pub u64);

impl Gib {
    pub fn bytes(self) -> u64 {
        self.0 << 30
    }
}

/// systemd's form, such as `14G`.
impl fmt::Display for Gib {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}G", self.0)
    }
}

/// `program` in its own scope of the work slice, with at most `memory` and
/// no swap, and the caller's `PATH`.
pub fn scoped(program: impl AsRef<OsStr>, memory: Gib) -> Command {
    let mut command = Command::new("systemd-run");
    command.args([
        "--user",
        "--scope",
        "-q",
        "--slice=fictionet-build.slice",
        "-p",
        &format!("MemoryMax={}", Gib(memory.0.min(16))),
        "-p",
        "MemorySwapMax=0",
        "--setenv=PATH",
    ]);
    command.arg(program);
    command
}
