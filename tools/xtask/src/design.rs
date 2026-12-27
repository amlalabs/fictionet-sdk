//! Source design checks run by `cargo xtask design`.
//!
//! 1. every hand-written Lean module is reached from the accepted theorems
//!    (`lean`);
//! 2. no unused Rust code: `dead_code` and `unused` denied in every crate,
//!    and no allow or expect of them anywhere (`rust`);
//! 3. no new or changed suffix-name collisions (`twins`);
//! 4. `crates/net/src` under its line budget (`rust`);
//! 5. no review or lane IDs in identifiers or comments (`ids`);
//! 6. new and growing hand-written Lean files stay under 1,000 lines (`lean`);
//! 7. TCP has one receive path (`receive`);
//! 8. no global state in Rust: no `static mut`, and no `static` of an
//!    atomic, a lock, a cell or a lazy value (`statics`).

mod ids;
mod lean;
mod receive;
mod rust;
mod statics;
mod text;
mod twins;

use std::io::{self, Write};
use std::path::{Path, PathBuf};
use std::process::{Command, Output};

/// The verified tree at the start of the cleanup queue.
const CLEANUP_BASE: &str = "b89ba23c89dece3aac6d5a6ffd63b8caf9725764";

/// The folders that were at the root at `CLEANUP_BASE` and are under
/// `crates/` now.
const MOVED: [&str; 12] = [
    "base",
    "engines",
    "fictionet",
    "fictionet-c",
    "interfaces",
    "layers",
    "net",
    "protocols",
    "router",
    "stack",
    "tls-rustls",
    "wire",
];

/// The path a file of today's tree had at `CLEANUP_BASE`, which is older than
/// the move of the crates under `crates/` and of their claims and proofs
/// into `verification/acceptance` and `verification/proofs`.
fn at_base(file: &str) -> String {
    match file.strip_prefix("crates/") {
        Some(old) if MOVED.contains(&old.split('/').next().unwrap_or(old)) => old
            .replacen("/verification/acceptance/", "/verification/", 1)
            .replacen("/verification/proofs/", "/verification/", 1),
        _ => file.to_owned(),
    }
}

fn git(root: &Path, args: &[&str]) -> io::Result<Output> {
    let output = Command::new("git").current_dir(root).args(args).output()?;
    if !output.status.success() {
        return Err(io::Error::other(format!(
            "design baseline: git {}: {}",
            args.join(" "),
            String::from_utf8_lossy(&output.stderr).trim()
        )));
    }
    Ok(output)
}

/// The text `--help` prints.
pub const USAGE: &str = "cargo xtask design [<tree>]\n\
        Check source design requirements:\n\
        every hand-written Lean module reached from the accepted theorems (acceptance files,\n\
        Top/ and Required/ theorems, work bounds, specs, witnesses); dead_code and unused\n\
        denied in every crate with no allow or expect of them; no new or changed twin functions (names\n\
        differing only by _with_*, _fast, _general, _predicted, _rare, _v2, _old, _new);\n\
        crates/net/src under its line budget; no review IDs in identifiers or\n\
        comments; no new or growing hand-written Lean file over 1,000 lines; and TCP's\n\
        receive updates (take_text, take_window, text_taken, after_ack) at their general and\n\
        proved prediction call sites; and no static mut or static whose type names an Atomic type,\n\
        Mutex, RwLock, Cell, RefCell, OnceLock, LazyLock or OnceCell. Fails naming each violation.";

/// One check: its name and what runs it.
type Check<W> = fn(&Path, &mut W) -> io::Result<bool>;

/// Runs every check and writes what each found to `out`; whether all held.
pub fn check<W: Write>(root: &Path, out: &mut W) -> io::Result<bool> {
    let checks: [Check<W>; 8] = [
        lean::check_reachable,
        rust::check_unused,
        twins::check,
        rust::check_net_budget,
        ids::check,
        lean::check_sizes,
        receive::check,
        statics::check,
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
