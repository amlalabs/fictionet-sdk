//! Source design checks run by `cargo xtask design`.
//!
//! 1. every hand-written Lean module is reached from the accepted theorems
//!    (`lean`);
//! 2. no unused Rust code: `dead_code` and `unused` denied in every crate,
//!    and no allow or expect of them anywhere (`rust`);
//! 3. no twins: no two functions of a crate whose names differ only by a
//!    second-version suffix (`twins`);
//! 4. `net/src` under its line budget (`rust`);
//! 5. no review or lane IDs in identifiers or comments (`ids`);
//! 6. new and growing hand-written Lean files stay under 1,000 lines (`lean`);
//! 7. TCP has one receive path (`receive`).

mod ids;
mod lean;
mod receive;
mod rust;
mod text;
mod twins;

use std::io::{self, Write};
use std::path::{Path, PathBuf};

/// The text `--help` prints.
pub const USAGE: &str = "cargo xtask design [<tree>]\n\
        Check source design requirements:\n\
        every hand-written Lean module reached from the accepted theorems (acceptance files,\n\
        Top/ and Required/ theorems, work bounds, specs, witnesses); dead_code and unused\n\
        denied in every crate with no allow or expect of them; no twin functions (names\n\
        differing only by _with_*, _fast, _general, _predicted, _rare, _v2, _old, _new);\n\
        net/src under its line budget; no review IDs in identifiers or\n\
        comments; no new or growing hand-written Lean file over 1,000 lines; and TCP's\n\
        receive updates (take_text, take_window, text_taken, after_ack) at their general and\n\
        proved prediction call sites. Fails naming each violation.";

/// One check: its name and what runs it.
type Check<W> = fn(&Path, &mut W) -> io::Result<bool>;

/// Runs every check and writes what each found to `out`; whether all held.
pub fn check<W: Write>(root: &Path, out: &mut W) -> io::Result<bool> {
    let checks: [Check<W>; 7] = [
        lean::check_reachable,
        rust::check_unused,
        twins::check,
        rust::check_net_budget,
        ids::check,
        lean::check_sizes,
        receive::check,
    ];
    let mut held = true;
    for check in checks {
        held &= check(root, out)?;
    }
    Ok(held)
}

/// `cargo xtask design [<tree>]`: this tree, or the checkout at `<tree>`.
pub fn command(
    root: &Path,
    mut arguments: impl Iterator<Item = std::ffi::OsString>,
) -> io::Result<()> {
    let tree = arguments
        .next()
        .map_or_else(|| root.to_owned(), PathBuf::from);
    let mut out = io::stdout().lock();
    if check(&tree, &mut out)? {
        Ok(())
    } else {
        Err(io::Error::other("the design does not hold"))
    }
}
