//! `cargo xtask explore [runners | lab-clock]...`: the explorations of the
//! real code in `fictionet-explore`, each with the verdict it expects.
//!
//! | Exploration | Explores | Expects |
//! | --- | --- | --- |
//! | `runners` | the datagram and stream runners over a family of layers, some of which do nothing for a due timer | every one holds: no cycle keeps the clock still, and each run ends as its layer calls for |
//! | `lab-clock` | a lab beside a task that wakes itself on every poll, and beside one that sleeps | the first keeps the clock still (a control), the second holds |
//!
//! With no names it runs them all. It prints each report, with the path to
//! anything found, and fails if any exploration found other than what it
//! expects. A failing path is a list of choices that
//! `fictionet_explore::replay` runs again.

use std::path::Path;
use std::process::Command;

use crate::Result;

pub fn run(args: &[String]) -> Result {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .ok_or("xtask lives in the repository")?;
    let cargo = std::env::var_os("CARGO").unwrap_or_else(|| "cargo".into());
    let status = Command::new(cargo)
        .current_dir(root)
        .args(["run", "--quiet", "--package", "fictionet-explore", "--"])
        .args(args)
        .status()?;
    if status.success() {
        Ok(())
    } else {
        Err("an exploration did not find what it should".into())
    }
}
