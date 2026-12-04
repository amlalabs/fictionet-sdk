//! `cargo xtask land`: the one way a commit lands. It rebases the worktree's
//! commits onto `rel/main-candidate`, runs `cargo xtask verify` on the
//! result, and only when every check passes moves `rel/main-candidate` and
//! `main` to it, both at once, each only if it is still where it was read
//! (compare and swap). If either moved meanwhile, it rebases and verifies
//! again. It never pushes.

use std::env;
use std::ffi::OsString;
use std::io::{self, Error, Write};
use std::path::Path;
use std::process::{Command, Stdio};

use crate::pins::git;

/// The text `--help` prints.
pub const USAGE: &str = "cargo xtask land\n\
        Land the worktree's commits, the one way anything lands: rebase them onto\n\
        rel/main-candidate (or main, if main is ahead of it), run cargo xtask verify on the\n\
        result, and only if every check passes move rel/main-candidate and main to it, together,\n\
        each only if it has not moved since it was read; if either moved, rebase and verify\n\
        again. A failed check lands nothing and leaves the worktree on the rebased commits; a\n\
        rebase conflict lands nothing and leaves the worktree as it was. It never pushes. The\n\
        worktree must have no uncommitted changes to tracked files. Verify runs here, or, when XTASK_REMOTE names a program, as\n\
        `$XTASK_REMOTE <worktree> cargo xtask verify`, which runs it for the worktree's commit\n\
        on the build machine (the build server's wrapper sets it).";

/// The branches a landing moves.
const CANDIDATE: &str = "refs/heads/rel/main-candidate";
const MAIN: &str = "refs/heads/main";

/// `cargo xtask land`, with the arguments after the subcommand.
pub fn command(root: &Path, arguments: impl Iterator<Item = OsString>) -> io::Result<()> {
    if let Some(argument) = arguments.into_iter().next() {
        return match argument.to_str() {
            Some("--help" | "-h") => writeln!(io::stdout().lock(), "{USAGE}"),
            _ => Err(Error::other(format!(
                "cargo xtask land takes no arguments, not {}",
                argument.to_string_lossy()
            ))),
        };
    }
    if !git(root, &["status", "--porcelain", "--untracked-files=no"])?.is_empty() {
        return Err(Error::other(
            "the worktree has uncommitted changes; commit them, then land",
        ));
    }
    loop {
        let candidate = git(root, &["rev-parse", CANDIDATE])?;
        let main = git(root, &["rev-parse", MAIN])?;
        let base = if ancestor(root, &main, &candidate)? {
            candidate.clone()
        } else if ancestor(root, &candidate, &main)? {
            main.clone()
        } else {
            return Err(Error::other(
                "rel/main-candidate and main have diverged; neither contains the other",
            ));
        };
        rebase(root, &base)?;
        let head = git(root, &["rev-parse", "HEAD"])?;
        if head == base {
            return Err(Error::other(format!(
                "nothing to land: the worktree is at {}",
                short(&base)
            )));
        }
        say(&format!("verifying {} on {}", short(&head), short(&base)))?;
        verify(root)?;
        if swap(root, &head, &candidate, &main)? {
            return say(&format!(
                "landed {}: rel/main-candidate and main moved from {} and {}",
                short(&head),
                short(&candidate),
                short(&main)
            ));
        }
        say("rel/main-candidate or main moved while verifying; rebasing and verifying again")?;
    }
}

fn say(line: &str) -> io::Result<()> {
    writeln!(io::stdout().lock(), "land: {line}")
}

fn short(commit: &str) -> &str {
    commit.get(..10).unwrap_or(commit)
}

/// Whether `older` is an ancestor of (or is) `newer`.
fn ancestor(root: &Path, older: &str, newer: &str) -> io::Result<bool> {
    let status = Command::new("git")
        .current_dir(root)
        .args(["merge-base", "--is-ancestor", older, newer])
        .status()?;
    match status.code() {
        Some(0) => Ok(true),
        Some(1) => Ok(false),
        _ => Err(Error::other(format!(
            "git merge-base --is-ancestor {older} {newer}: {status}"
        ))),
    }
}

/// Rebases the worktree's commits onto `base`, unless it already contains
/// it; on a conflict, puts the worktree back and fails.
fn rebase(root: &Path, base: &str) -> io::Result<()> {
    if ancestor(root, base, "HEAD")? {
        return Ok(());
    }
    say(&format!("rebasing onto {}", short(base)))?;
    let output = Command::new("git")
        .current_dir(root)
        .args(["rebase", "--quiet", base])
        .stdin(Stdio::null())
        .output()?;
    if output.status.success() {
        return Ok(());
    }
    let _ = Command::new("git")
        .current_dir(root)
        .args(["rebase", "--abort"])
        .status();
    Err(Error::other(format!(
        "the rebase onto {} stopped; nothing landed and the worktree is as it was:\n{}{}",
        short(base),
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    )))
}

/// `cargo xtask verify` on the worktree's commit: here, or through
/// `XTASK_REMOTE`.
fn verify(root: &Path) -> io::Result<()> {
    let status = if let Some(remote) = env::var_os("XTASK_REMOTE").filter(|value| !value.is_empty())
    {
        Command::new(remote)
            .arg(root)
            .args(["cargo", "xtask", "verify"])
            .stdin(Stdio::null())
            .status()?
    } else {
        Command::new(env::current_exe()?)
            .current_dir(root)
            .arg("verify")
            .stdin(Stdio::null())
            .status()?
    };
    if status.success() {
        Ok(())
    } else {
        Err(Error::other(format!(
            "verify failed ({status}); nothing landed"
        )))
    }
}

/// Moves both branches to `head` in one transaction, each only if it is
/// still at the commit read before verifying. False if either moved.
fn swap(root: &Path, head: &str, candidate: &str, main: &str) -> io::Result<bool> {
    let mut child = Command::new("git")
        .current_dir(root)
        .args(["update-ref", "--stdin"])
        .stdin(Stdio::piped())
        .stdout(Stdio::null())
        .stderr(Stdio::piped())
        .spawn()?;
    child
        .stdin
        .take()
        .ok_or_else(|| Error::other("git update-ref has no input"))?
        .write_all(
            format!(
                "start\nupdate {CANDIDATE} {head} {candidate}\nupdate {MAIN} {head} {main}\nprepare\ncommit\n"
            )
            .as_bytes(),
        )?;
    let output = child.wait_with_output()?;
    if output.status.success() {
        return Ok(true);
    }
    let moved = git(root, &["rev-parse", CANDIDATE])? != candidate
        || git(root, &["rev-parse", MAIN])? != main;
    if moved {
        Ok(false)
    } else {
        Err(Error::other(format!(
            "git update-ref failed: {}",
            String::from_utf8_lossy(&output.stderr)
        )))
    }
}
