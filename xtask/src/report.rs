//! What every verify command shares: the report of each step, and the
//! log of each command it runs. The commands run in the work slice
//! (`crate::work_slice`).

use std::path::Path;
use std::process::Command;

use crate::Result;

/// What one step found: a line per check, whether every check passed, and
/// the checks known to be open, which neither pass nor fail it.
pub struct Report {
    pub step: &'static str,
    pub lines: Vec<String>,
    pub failures: usize,
    pub open: usize,
}

impl Report {
    pub fn new(step: &'static str) -> Report {
        Report {
            step,
            lines: Vec::new(),
            failures: 0,
            open: 0,
        }
    }

    pub fn pass(&mut self, line: String) {
        self.lines.push(line);
    }

    pub fn fail(&mut self, line: String) {
        self.lines.push(format!("FAILED: {line}"));
        self.failures += 1;
    }

    /// A check recorded as open, with why, that did not pass this run.
    pub fn open(&mut self, line: String) {
        self.lines.push(format!("OPEN: {line}"));
        self.open += 1;
    }

    /// Takes in the lines, failures and open checks of another run of the
    /// same step.
    pub fn absorb(&mut self, other: Report) {
        self.lines.extend(other.lines);
        self.failures += other.failures;
        self.open += other.open;
    }

    /// The step, whether it passed, and how many checks are open.
    pub fn heading(&self) -> String {
        let verdict = if self.failures == 0 {
            format!("{}: passed", self.step)
        } else {
            format!("{}: {} failed", self.step, self.failures)
        };
        match self.open {
            0 => verdict,
            open => format!("{verdict}, {open} open"),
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
