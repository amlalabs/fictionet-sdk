//! `cargo xtask explore [arena | runners | lab-clock]...`: the
//! explorations of the real code in `fictionet-explore`, each with the
//! verdict it expects.
//!
//! | Exploration | Explores | Expects |
//! | --- | --- | --- |
//! | `arena` | the real `Arena` from empty through every order of seven inserts and removes | holds: a removed id resolves to nothing, every other id to its own value, and the count and order match lowest-first placement |
//! | `runners` | the datagram and stream runners over a family of layers, some of which do nothing for a due timer, and over a layer that never declares its timer | every one of the family holds: no cycle keeps the clock still, the lab never stalls while a timer is armed, and each run ends as its layer calls for; the last is a deadlock (a control) |
//! | `lab-clock` | a lab beside a task that wakes itself on every poll, beside one that waits for nothing, and beside one that sleeps | the first keeps the clock still and the second is a deadlock (both controls), the third holds |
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
