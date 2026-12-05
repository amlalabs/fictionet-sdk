//! `cargo xtask land`: the one way a commit lands. It rebases the worktree's
//! commits onto `rel/main-candidate`, runs `cargo xtask verify` on the
//! result, and only when every check passes moves `rel/main-candidate` and
//! `main` to it, both at once, each only if it is still where it was read
//! (compare and swap). If either moved meanwhile, it rebases and verifies
//! again. It never pushes.
//!
//! Queued, it lands every waiting request in one batch: the requests are
//! rebased one on another in queue order, verify runs once on the combined
//! tip, and a failing batch is split in halves until each failure is alone.

use std::env;
use std::ffi::OsString;
use std::fs::{self, File};
use std::io::{self, Error, Read, Write};
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::time::{SystemTime, UNIX_EPOCH};

use crate::git;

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
        on the build machine (the build server's wrapper sets it).\n\
        \n\
        Queued: when LAND_REQUEST names a request file (three lines: the worktree, its HEAD,\n\
        the pid that waits for the answer), the worktree to land is the request's, and the\n\
        caller holds the queue's lock. If the request already has its answer\n\
        (<request>.result: the exit code, then the message), it prints that and exits with it.\n\
        Otherwise it lands every request waiting in the request's directory as one batch:\n\
        each is rebased onto the one before it in queue order (one that conflicts fails\n\
        alone), verify runs once on the last, and if it passes both branches move to it and\n\
        every request lands. If it fails, the batch is split in halves and each half is\n\
        verified and landed in order, down to single requests, so each failing one gets the\n\
        output of its own failing verify (kept in logs/ beside the requests). Requests whose\n\
        waiting pid has exited are dropped.";

/// The branches a landing moves.
const CANDIDATE: &str = "refs/heads/rel/main-candidate";
const MAIN: &str = "refs/heads/main";

/// The lines of a failing verify's log that its answer repeats.
const LOG_TAIL: usize = 80;

/// One worktree to land, and its answer once it has one.
struct Request {
    /// The request file, when queued.
    file: Option<PathBuf>,
    worktree: PathBuf,
    /// The worktree's HEAD when it asked.
    head: String,
    outcome: Option<Result<String, String>>,
}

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
    let Some(file) = env::var_os("LAND_REQUEST")
        .filter(|value| !value.is_empty())
        .map(PathBuf::from)
    else {
        let mut batch = [Request {
            file: None,
            worktree: root.to_path_buf(),
            head: git(root, &["rev-parse", "HEAD"])?,
            outcome: None,
        }];
        land(root, &mut batch, None);
        return answer(batch[0].outcome.take());
    };
    let result = file.with_extension("result");
    if !result.exists() {
        serve(root, &file)?;
    }
    let text = fs::read_to_string(&result)?;
    fs::remove_file(&result)?;
    let (code, message) = text.split_once('\n').unwrap_or((&text, ""));
    answer(Some(if code == "0" {
        Ok(message.to_owned())
    } else {
        Err(message.to_owned())
    }))
}

/// Lands every request waiting beside `file` as one batch and writes each
/// its answer.
fn serve(root: &Path, file: &Path) -> io::Result<()> {
    let queue = file
        .parent()
        .ok_or_else(|| Error::other("LAND_REQUEST has no directory"))?;
    let mut batch = waiting(queue)?;
    if !batch
        .iter()
        .any(|request| request.file.as_deref() == Some(file))
    {
        return Err(Error::other(format!(
            "the request {} is not in the queue and has no answer",
            file.display()
        )));
    }
    let names: Vec<_> = batch
        .iter()
        .map(|request| request.worktree.display().to_string())
        .collect();
    say(&format!(
        "landing a batch of {}: {}",
        batch.len(),
        names.join(", ")
    ))?;
    land(root, &mut batch, Some(&queue.join("logs")));
    for request in &mut batch {
        let Some(file) = &request.file else { continue };
        let (code, message) = match request.outcome.take() {
            Some(Ok(message)) => (0, message),
            Some(Err(message)) => (1, message),
            None => (1, "the lander gave no answer".to_owned()),
        };
        say(&format!(
            "{}: {}",
            request.worktree.display(),
            first_line(&message)
        ))?;
        let temporary = file.with_extension("result.tmp");
        fs::write(&temporary, format!("{code}\n{message}"))?;
        fs::rename(&temporary, file.with_extension("result"))?;
        fs::remove_file(file)?;
    }
    Ok(())
}

fn answer(outcome: Option<Result<String, String>>) -> io::Result<()> {
    match outcome {
        Some(Ok(message)) => say(&message),
        Some(Err(message)) => Err(Error::other(message)),
        None => Err(Error::other("the lander gave no answer")),
    }
}

fn say(line: &str) -> io::Result<()> {
    writeln!(io::stdout().lock(), "land: {line}")
}

fn short(commit: &str) -> &str {
    commit.get(..10).unwrap_or(commit)
}

fn first_line(text: &str) -> &str {
    text.lines().next().unwrap_or_default()
}

/// The requests in `queue`, oldest first; those whose waiter has exited are
/// removed.
fn waiting(queue: &Path) -> io::Result<Vec<Request>> {
    let mut files = Vec::new();
    for entry in fs::read_dir(queue)? {
        let path = entry?.path();
        if path
            .extension()
            .is_some_and(|extension| extension == "request")
        {
            files.push(path);
        }
    }
    files.sort();
    let mut batch = Vec::new();
    for file in files {
        let text = fs::read_to_string(&file)?;
        let mut lines = text.lines();
        let (Some(worktree), Some(head), Some(pid)) = (lines.next(), lines.next(), lines.next())
        else {
            return Err(Error::other(format!(
                "{}: expected the worktree, its HEAD and the waiting pid",
                file.display()
            )));
        };
        if !Path::new("/proc").join(pid).exists() {
            say(&format!(
                "dropping the request of {worktree}: its waiter {pid} has exited"
            ))?;
            fs::remove_file(&file)?;
            continue;
        }
        batch.push(Request {
            file: Some(file.clone()),
            worktree: PathBuf::from(worktree),
            head: head.to_owned(),
            outcome: None,
        });
    }
    Ok(batch)
}

/// Lands what it can of `batch`, in order, and gives every request its
/// answer.
fn land(root: &Path, batch: &mut [Request], logs: Option<&Path>) {
    let mut ready = Vec::new();
    for (index, request) in batch.iter_mut().enumerate() {
        match git(
            &request.worktree,
            &["status", "--porcelain", "--untracked-files=no"],
        ) {
            Ok(changes) if !changes.is_empty() => {
                request.outcome = Some(Err(
                    "the worktree has uncommitted changes; commit them, then land".to_owned(),
                ));
            }
            Ok(_) => match git(&request.worktree, &["rev-parse", "HEAD"]) {
                Ok(head) if head == request.head => ready.push(index),
                Ok(head) => {
                    request.outcome = Some(Err(format!(
                        "the worktree moved from {} to {} after it asked to land; nothing landed",
                        short(&request.head),
                        short(&head)
                    )));
                }
                Err(error) => request.outcome = Some(Err(error.to_string())),
            },
            Err(error) => request.outcome = Some(Err(error.to_string())),
        }
    }
    if let Err(error) = settle(root, batch, ready, logs, &mut Vec::new()) {
        for request in batch.iter_mut().filter(|request| request.outcome.is_none()) {
            request.outcome = Some(Err(format!("{error}; nothing landed")));
        }
    }
}

/// Rebases the requests `chosen` of `batch` one on another onto the branches,
/// verifies the tip and moves the branches to it; on a failing verify, does
/// the same for each half. `failed` holds the trees whose verify failed and
/// how; a tip with one of those trees fails the same way without a verify.
fn settle(
    root: &Path,
    batch: &mut [Request],
    mut chosen: Vec<usize>,
    logs: Option<&Path>,
    failed: &mut Vec<(String, String)>,
) -> io::Result<()> {
    loop {
        let (candidate, main, base) = branches(root)?;
        let mut tip = base.clone();
        let mut chain = Vec::new();
        for &index in &chosen {
            let request = &mut batch[index];
            match rebase(request, &tip)? {
                Ok(head) if head == tip => {
                    request.outcome = Some(Err(format!(
                        "nothing to land: the worktree is at {}",
                        short(&tip)
                    )));
                }
                Ok(head) => {
                    tip.clone_from(&head);
                    chain.push((index, head));
                }
                Err(conflict) => request.outcome = Some(Err(conflict)),
            }
        }
        let Some(&(last, _)) = chain.last() else {
            return Ok(());
        };
        say(&format!(
            "{} requests rebased to {} on {}",
            chain.len(),
            short(&tip),
            short(&base)
        ))?;
        let verified = check(root, &batch[last].worktree, &tip, logs, failed)?;
        if let Err(failure) = verified {
            chosen = chain.iter().map(|&(index, _)| index).collect();
            if let [index] = chosen[..] {
                batch[index].outcome = Some(Err(format!(
                    "{failure}\nnothing landed; the worktree is on the rebased commits, at {} on {}",
                    short(&tip),
                    short(&base)
                )));
                return Ok(());
            }
            let later = chosen.split_off(chosen.len() / 2);
            say(&format!(
                "verify failed; verifying the first {} and the last {} apart",
                chosen.len(),
                later.len()
            ))?;
            settle(root, batch, chosen, logs, failed)?;
            return settle(root, batch, later, logs, failed);
        }
        if swap(root, &tip, &candidate, &main)? {
            for (index, head) in &chain {
                batch[*index].outcome = Some(Ok(format!(
                    "landed {} in a batch of {} at {}: rel/main-candidate and main moved from {} and {}",
                    short(head),
                    chain.len(),
                    short(&tip),
                    short(&candidate),
                    short(&main)
                )));
            }
            return Ok(());
        }
        say("rel/main-candidate or main moved while verifying; rebasing and verifying again")?;
        chosen = chain.iter().map(|&(index, _)| index).collect();
    }
}

/// Verifies `tip`, in `worktree`, unless its tree already failed; records a
/// failure in `failed`.
fn check(
    root: &Path,
    worktree: &Path,
    tip: &str,
    logs: Option<&Path>,
    failed: &mut Vec<(String, String)>,
) -> io::Result<Result<(), String>> {
    let tree = git(root, &["rev-parse", &format!("{tip}^{{tree}}")])?;
    if let Some((_, failure)) = failed.iter().find(|(known, _)| *known == tree) {
        say(&format!(
            "not verifying {}: a tip with its tree failed verify",
            short(tip)
        ))?;
        return Ok(Err(failure.clone()));
    }
    say(&format!("verifying {}", short(tip)))?;
    let verified = verify(worktree, tip, logs)?;
    if let Err(failure) = &verified {
        failed.push((tree, failure.clone()));
    }
    Ok(verified)
}

/// Where `rel/main-candidate` and `main` are, and the later of the two,
/// which a landing builds on.
fn branches(root: &Path) -> io::Result<(String, String, String)> {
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
    Ok((candidate, main, base))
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

/// Puts the worktree at the commits it asked to land, rebased onto `base`
/// unless they already contain it, and gives the new HEAD. On a conflict,
/// puts the worktree back and gives the conflict.
fn rebase(request: &Request, base: &str) -> io::Result<Result<String, String>> {
    let worktree = &request.worktree;
    git(worktree, &["reset", "--quiet", "--hard", &request.head])?;
    if !ancestor(worktree, base, "HEAD")? {
        say(&format!(
            "rebasing {} onto {}",
            worktree.display(),
            short(base)
        ))?;
        let output = Command::new("git")
            .current_dir(worktree)
            .args(["rebase", "--quiet", base])
            .stdin(Stdio::null())
            .output()?;
        if !output.status.success() {
            let _ = Command::new("git")
                .current_dir(worktree)
                .args(["rebase", "--abort"])
                .status();
            git(worktree, &["reset", "--quiet", "--hard", &request.head])?;
            return Ok(Err(format!(
                "the rebase onto {} stopped; nothing landed and the worktree is as it was:\n{}{}",
                short(base),
                String::from_utf8_lossy(&output.stdout),
                String::from_utf8_lossy(&output.stderr)
            )));
        }
    }
    Ok(Ok(git(worktree, &["rev-parse", "HEAD"])?))
}

/// `cargo xtask verify` on the worktree's commit `head`: here, or through
/// `XTASK_REMOTE`. With `logs`, its output also goes to a log there, whose
/// end a failure repeats.
fn verify(worktree: &Path, head: &str, logs: Option<&Path>) -> io::Result<Result<(), String>> {
    let mut command =
        if let Some(remote) = env::var_os("XTASK_REMOTE").filter(|value| !value.is_empty()) {
            let mut command = Command::new(remote);
            command.arg(worktree).arg("cargo");
            command
        } else {
            let mut command = Command::new("cargo");
            command.current_dir(worktree);
            command
        };
    command.args(["xtask", "verify"]).stdin(Stdio::null());
    let Some(logs) = logs else {
        let status = command.status()?;
        return Ok(if status.success() {
            Ok(())
        } else {
            Err(format!("verify failed ({status})"))
        });
    };
    fs::create_dir_all(logs)?;
    let seconds = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .map_err(Error::other)?
        .as_secs();
    let path = logs.join(format!("{seconds}-{}.log", short(head)));
    let mut log = File::create(&path)?;
    let (mut reader, writer) = io::pipe()?;
    command.stdout(writer.try_clone()?).stderr(writer);
    let mut child = command.spawn()?;
    drop(command);
    let mut buffer = [0; 8192];
    loop {
        let read = reader.read(&mut buffer)?;
        if read == 0 {
            break;
        }
        log.write_all(&buffer[..read])?;
        let _ = io::stdout().lock().write_all(&buffer[..read]);
    }
    let status = child.wait()?;
    if status.success() {
        return Ok(Ok(()));
    }
    let text = fs::read_to_string(&path)?;
    let lines: Vec<_> = text.lines().collect();
    Ok(Err(format!(
        "verify of {} failed ({status}); its log is {}, which ends:\n{}",
        short(head),
        path.display(),
        lines[lines.len().saturating_sub(LOG_TAIL)..].join("\n")
    )))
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
