//! What every verify command shares: the report of each step, and the
//! commands it runs. Each command runs in its own systemd scope in
//! `fictionet-work.slice`, with a memory cap and no swap, so a runaway
//! proof or generator stops there.

use std::path::Path;
use std::process::Command;

use crate::Result;

/// What one step found: a line per check, and whether every check passed.
pub struct Report {
    pub step: &'static str,
    pub lines: Vec<String>,
    pub failures: usize,
}

impl Report {
    pub fn new(step: &'static str) -> Report {
        Report {
            step,
            lines: Vec::new(),
            failures: 0,
        }
    }

    pub fn pass(&mut self, line: String) {
        self.lines.push(line);
    }

    pub fn fail(&mut self, line: String) {
        self.lines.push(format!("FAILED: {line}"));
        self.failures += 1;
    }

    /// Takes in the lines and failures of another run of the same step.
    pub fn absorb(&mut self, other: Report) {
        self.lines.extend(other.lines);
        self.failures += other.failures;
    }

    /// The step, and whether it passed.
    pub fn heading(&self) -> String {
        if self.failures == 0 {
            format!("{}: passed", self.step)
        } else {
            format!("{}: {} failed", self.step, self.failures)
        }
    }

    pub fn print(&self) {
        for line in &self.lines {
            println!("{line}");
        }
        println!("{}", self.heading());
    }

    pub fn result(&self, command: &str) -> Result {
        if self.failures == 0 {
            Ok(())
        } else {
            Err(format!("{command} {}: {} failed", self.step, self.failures).into())
        }
    }
}

/// Runs `command`, writing what it prints to `log` as it prints it, and gives
/// that text and whether it exited successfully.
pub fn logged(command: &mut Command, log: &Path) -> Result<(String, bool)> {
    if let Some(dir) = log.parent() {
        std::fs::create_dir_all(dir)?;
    }
    let file = std::fs::File::create(log)?;
    let status = command
        .stdout(file.try_clone()?)
        .stderr(file)
        .status()
        .map_err(|e| format!("{:?}: {e}", command.get_program()))?;
    Ok((std::fs::read_to_string(log)?, status.success()))
}

/// `program` in its own scope of `fictionet-work.slice`, at most `memory`.
pub fn scoped(program: impl AsRef<std::ffi::OsStr>, memory: &str) -> Command {
    let mut command = Command::new("systemd-run");
    command.args([
        "--user",
        "--scope",
        "-q",
        "--slice=fictionet-work.slice",
        "-p",
        &format!("MemoryMax={memory}"),
        "-p",
        "MemorySwapMax=0",
        "--setenv=PATH",
    ]);
    command.arg(program);
    command
}
