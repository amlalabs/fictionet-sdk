//! `cargo xtask land`: the one way a commit lands. It rebases the worktree's
//! commits onto `rel/main-candidate`, runs `cargo xtask verify` on the
//! result, and only when every check passes moves `rel/main-candidate` and
//! `main` to it, both at once, each only if it is still where it was read
//! (compare and swap). If either moved meanwhile, it rebases and verifies
//! again. It never pushes, and it never changes a lane's worktree: it reads
//! the worktree's HEAD and rebases those commits in a checkout of its own.
//!
//! Queued, it lands the waiting requests in rounds: each is rebased onto the
//! one before it in queue order, every stacked commit (A, A+B, A+B+C, ...)
//! is verified at the same time, and the branches move to the last commit
//! of the longest run that passed from the start.

use std::env;
use std::ffi::OsString;
use std::fs;
use std::io::{self, Error, Write};
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::thread;
use std::time::{Duration, Instant, SystemTime, UNIX_EPOCH};

use crate::git;

/// The text `--help` prints.
pub const USAGE: &str = "cargo xtask land\n\
        Land the worktree's commits, the one way anything lands: rebase them onto\n\
        rel/main-candidate (or main, if main is ahead of it), run cargo xtask verify on the\n\
        result, and only if every check passes move rel/main-candidate and main to it, together,\n\
        each only if it has not moved since it was read; if either moved, rebase and verify\n\
        again. It never pushes, and never changes the worktree: the rebase runs in a checkout\n\
        of the lander's own (rebase, beside the land slots), and the worktree stays at the HEAD\n\
        it asked to land from, whether the commits land, fail or conflict. A request from a\n\
        worktree with uncommitted changes or untracked files is refused before anything is\n\
        touched. Verify runs on the exact commit\n\
        that lands, in a checkout of the lander's own (land-slot-<n>, under slots/ beside the\n\
        requests, or target/land-slots), never in a lane's worktree, and the commit lands only if\n\
        that checkout is still at it, unchanged, when verify ends. Verify runs here, or, when\n\
        XTASK_REMOTE names a program, as `$XTASK_REMOTE <checkout> cargo xtask verify`, which runs\n\
        it for the checkout's commit on the build machine (the build server's wrapper sets it).\n\
        \n\
        Queued: when LAND_REQUEST names a request file (three lines: the worktree, its HEAD,\n\
        the pid that waits for the answer), the worktree to land is the request's, and the\n\
        caller holds the queue's lock. If the request already has its answer\n\
        (<request>.result: the exit code, then the message), it prints that and exits with it.\n\
        Otherwise it lands the requests waiting in the request's directory in rounds until its\n\
        own has an answer. A round rebases each request onto the one before it, in queue order\n\
        (one that conflicts fails alone), up to LAND_VERIFIES requests (default 1); verifies\n\
        every one of those stacked commits at the same time; moves both branches to the last\n\
        commit of the longest run of passes from the first; and fails the first request whose\n\
        verify failed, with the log of that verify (in logs/ beside the requests). A failure is\n\
        final: that HEAD is never verified again. The requests\n\
        after it wait for the next round. A verify that gave no verdict (killed by a signal, or\n\
        $XTASK_REMOTE exited 2, 75 or 255: the build machine or its connection; the checkout\n\
        changed; or its checkout or run could not be made) answers no one:\n\
        that request and those after it wait for the next round. A request whose verify gave no\n\
        verdict in 2 rounds (counted in <request>.noverdict) is held as stuck: it is answered\n\
        with exit code 1, nothing landed, and LAND_STUCK_<worktree name> goes on the board. An\n\
        error of the round itself (git or a file) answers no one it has not answered (a pass or a\n\
        failure it gave stands): the other requests wait for the next round, and the error\n\
        goes on the board as LAND_ROUND_ERROR, once while it repeats round after round. A request\n\
        for the same worktree and HEAD as an\n\
        earlier waiting one is not landed again: it gets that one's answer. Requests whose\n\
        waiting pid has exited are dropped; one that does not read as a request is set aside\n\
        as <request>.bad and reported. The board is the file LAND_BOARD names, appended to\n\
        under its .lock.";

/// The branches a landing moves.
const CANDIDATE: &str = "refs/heads/rel/main-candidate";
const MAIN: &str = "refs/heads/main";

/// The lines of a failing verify's log that its answer repeats.
const LOG_TAIL: usize = 80;

/// How a verify of one stacked commit ended.
enum Verdict {
    Passed,
    /// Its checks failed: the log's end.
    Failed(String),
    /// It never gave a verdict (the build machine could not be reached or
    /// the connection dropped, or the checkout changed): why. The request
    /// waits for the next round.
    NotRun(String),
}

/// The exit codes of `$XTASK_REMOTE` that mean verify gave no verdict: ssh's
/// own failure (255), the wrapper's (2: the commit could not be sent or
/// checked out; 75: the server could not be started). A verify killed by a
/// signal gave none either.
const NOT_RUN: [i32; 3] = [2, 75, 255];

/// After this many rounds whose verify gave no verdict, a request is held
/// as stuck.
const STUCK_ROUNDS: usize = 2;

/// One worktree to land, and its answer once it has one.
struct Request {
    /// The request file, when queued.
    file: Option<PathBuf>,
    worktree: PathBuf,
    /// The worktree's HEAD when it asked.
    head: String,
    /// Why each round's verify of it gave no verdict, so far.
    stalls: Vec<String>,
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
            stalls: Vec::new(),
            outcome: None,
        }];
        while batch[0].outcome.is_none() {
            if let Err(error) = land(root, &mut batch, None, 1)
                && batch[0].outcome.is_none()
            {
                return Err(Error::other(format!(
                    "{error}; nothing landed and the worktree is as it was"
                )));
            }
        }
        return answer(batch[0].outcome.take());
    };
    let result = file.with_extension("result");
    while !result.exists() {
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

/// Runs one round over the requests waiting beside `file` and writes the
/// answers it gives.
fn serve(root: &Path, file: &Path) -> io::Result<()> {
    let queue = file
        .parent()
        .ok_or_else(|| Error::other("LAND_REQUEST has no directory"))?;
    let verifies = env::var("LAND_VERIFIES")
        .ok()
        .and_then(|value| value.parse().ok())
        .unwrap_or(1usize)
        .max(1);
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
        "{} waiting, up to {verifies} verified at once: {}",
        batch.len(),
        names.join(", ")
    ))?;
    let mut twins = twins(&mut batch);
    // The round errors posted since the last round that had none.
    let posted = queue.join("round-errors");
    match land(root, &mut batch, Some(&queue.join("logs")), verifies) {
        Ok(()) => remove(&posted)?,
        Err(error) => {
            let error = error.to_string();
            let line = format!(
                "the round failed, so it answers no one it had not answered; the other requests wait for the next round: {error}"
            );
            let before = fs::read_to_string(&posted).unwrap_or_default();
            if before.split('\0').any(|text| text == error) {
                say(&line)?;
            } else {
                post("LAND_ROUND_ERROR", &line)?;
                fs::write(&posted, format!("{before}{error}\0"))?;
            }
        }
    }
    for (twin, first) in &mut twins {
        twin.outcome.clone_from(&batch[*first].outcome);
    }
    if batch.iter().all(|request| request.outcome.is_none()) {
        // No verdict this round (the build machine unreachable): wait a
        // little before the next, rather than retrying at once.
        say("no request answered this round; the next starts in 30 s")?;
        thread::sleep(Duration::from_secs(30));
    }
    write_answers(
        batch
            .iter_mut()
            .chain(twins.iter_mut().map(|(twin, _)| twin)),
    )
}

/// Takes out of `batch` each request for the worktree and HEAD of an earlier
/// one, with the index of that one, whose answer it gets.
fn twins(batch: &mut Vec<Request>) -> Vec<(Request, usize)> {
    let mut twins = Vec::new();
    let mut index = 0;
    while index < batch.len() {
        let request = &batch[index];
        if let Some(first) = batch[..index].iter().position(|earlier| {
            earlier.worktree == request.worktree && earlier.head == request.head
        }) {
            twins.push((batch.remove(index), first));
        } else {
            index += 1;
        }
    }
    twins
}

/// Writes the answer of each request that has one, for its waiter.
fn write_answers<'a>(requests: impl Iterator<Item = &'a mut Request>) -> io::Result<()> {
    for request in requests {
        let (Some(file), Some(outcome)) = (&request.file, request.outcome.take()) else {
            continue;
        };
        let (code, message) = match outcome {
            Ok(message) => (0, message),
            Err(message) => (1, message),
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
        remove(&file.with_extension("noverdict"))?;
    }
    Ok(())
}

/// Removes `file` if it is there.
fn remove(file: &Path) -> io::Result<()> {
    match fs::remove_file(file) {
        Err(error) if error.kind() != io::ErrorKind::NotFound => Err(error),
        _ => Ok(()),
    }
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
        let text = fs::read_to_string(&file).unwrap_or_default();
        let mut lines = text.lines();
        let (Some(worktree), Some(head), Some(pid)) = (lines.next(), lines.next(), lines.next())
        else {
            skip(&file)?;
            continue;
        };
        if !Path::new("/proc").join(pid).exists() {
            say(&format!(
                "dropping the request of {worktree}: its waiter {pid} has exited"
            ))?;
            fs::remove_file(&file)?;
            remove(&file.with_extension("noverdict"))?;
            continue;
        }
        let stalls = fs::read_to_string(file.with_extension("noverdict")).unwrap_or_default();
        batch.push(Request {
            file: Some(file.clone()),
            worktree: PathBuf::from(worktree),
            head: head.to_owned(),
            stalls: stalls.lines().map(str::to_owned).collect(),
            outcome: None,
        });
    }
    Ok(batch)
}

/// Sets aside a request file that does not read as one (`<file>.bad`), and
/// says so here and on the board (`LAND_BOARD`), so it holds up no one else.
fn skip(file: &Path) -> io::Result<()> {
    let bad = file.with_extension("bad");
    fs::rename(file, &bad)?;
    post(
        "LAND_BAD_REQUEST",
        &format!(
            "{} is not a request (the worktree, its HEAD and the waiting pid, one a line); set aside as {}",
            file.display(),
            bad.display()
        ),
    )
}

/// Says `text` here and appends it, as a post of type `kind`, to the board
/// `LAND_BOARD` names, if any, holding the board's lock.
fn post(kind: &str, text: &str) -> io::Result<()> {
    say(text)?;
    if let Some(board) = env::var_os("LAND_BOARD").filter(|value| !value.is_empty()) {
        let board = PathBuf::from(board);
        let lock = fs::File::create(board.with_extension("lock"))?;
        lock.lock()?;
        fs::OpenOptions::new()
            .append(true)
            .create(true)
            .open(&board)?
            .write_all(format!("\n[LANDER] TYPE: {kind}\n{text}\n").as_bytes())?;
    }
    Ok(())
}

/// Notes, for each request of `chain` whose verify this round gave no
/// verdict, why; after `STUCK_ROUNDS` such rounds, holds it as stuck: answers
/// it, and says so on the board.
fn stall(batch: &mut [Request], chain: &[(usize, String)], verdicts: &[Verdict]) -> io::Result<()> {
    for ((index, _), verdict) in chain.iter().zip(verdicts) {
        let Verdict::NotRun(why) = verdict else {
            continue;
        };
        let request = &mut batch[*index];
        request.stalls.push(first_line(why).to_owned());
        if let Some(file) = &request.file {
            fs::write(file.with_extension("noverdict"), request.stalls.join("\n"))?;
        }
        if request.stalls.len() < STUCK_ROUNDS {
            continue;
        }
        let name = request
            .worktree
            .file_name()
            .unwrap_or(request.worktree.as_os_str())
            .to_string_lossy();
        let message = format!(
            "held as stuck: the verify of {} at {} gave no verdict in {} rounds, so it is not tried again:\n{}\nnothing landed; the worktree is untouched at {}",
            request.worktree.display(),
            short(&request.head),
            request.stalls.len(),
            request.stalls.join("\n"),
            short(&request.head)
        );
        post(&format!("LAND_STUCK_{name}"), &message)?;
        request.outcome = Some(Err(message));
    }
    Ok(())
}

/// One round over `batch`: answers the requests it lands or fails; the
/// others wait for the next round. An
/// error of the round itself answers no one it has not answered. A lane's
/// worktree is only read, never changed.
fn land(
    root: &Path,
    batch: &mut [Request],
    logs: Option<&Path>,
    verifies: usize,
) -> io::Result<()> {
    let mut ready = Vec::new();
    for (index, request) in batch.iter_mut().enumerate() {
        match git(&request.worktree, &["status", "--porcelain"]) {
            Ok(changes) if !changes.is_empty() => {
                request.outcome = Some(Err(format!(
                    "the worktree has uncommitted changes or untracked files; commit or remove them, then land; nothing landed and nothing was touched:\n{changes}"
                )));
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
    // A pass or a failure the round gave stands, even when the round then
    // errs: a failing HEAD is never verified again, so a flaky check cannot
    // pass it on a retry. The rest wait for the next round.
    round(root, batch, &ready, logs, verifies)
}

/// Stacks up to `verifies` of the requests `ready` onto the branches,
/// verifies every stacked commit at once and lands the longest passing run
/// from the first.
fn round(
    root: &Path,
    batch: &mut [Request],
    ready: &[usize],
    logs: Option<&Path>,
    verifies: usize,
) -> io::Result<()> {
    let (candidate, main, base) = branches(root)?;
    let slots = logs.map_or_else(
        || root.join("target/land-slots"),
        |logs| logs.with_file_name("slots"),
    );
    let chain = stack(root, &slots.join("rebase"), batch, ready, &base, verifies)?;
    if chain.is_empty() {
        return Ok(());
    }
    let heads: Vec<&str> = chain.iter().map(|(_, head)| short(head)).collect();
    say(&format!(
        "verifying {} stacked on {} at once: {}",
        chain.len(),
        short(&base),
        heads.join(", ")
    ))?;
    let verdicts = verify_all(root, &slots, &chain, logs);
    let passed = verdicts
        .iter()
        .take_while(|verdict| matches!(verdict, Verdict::Passed))
        .count();
    if passed > 0 {
        let top = &chain[passed - 1].1;
        if !swap(root, top, &candidate, &main)? {
            return say(
                "rel/main-candidate or main moved while verifying; the requests wait for the next round",
            );
        }
        for (index, head) in &chain[..passed] {
            batch[*index].outcome = Some(Ok(format!(
                "landed {} (rebased from {}; the worktree is untouched there) with {} of {} verified at once: rel/main-candidate and main moved from {} and {} to {}",
                short(head),
                short(&batch[*index].head),
                passed,
                chain.len(),
                short(&candidate),
                short(&main),
                short(top)
            )));
        }
    }
    if let Some((index, head)) = chain.get(passed) {
        let below = passed.checked_sub(1).map_or(&base, |last| &chain[last].1);
        match &verdicts[passed] {
            Verdict::Failed(failure) => {
                batch[*index].outcome = Some(Err(format!(
                    "{failure}\nnothing landed; the failing commit is {}, rebased onto {}; the worktree is untouched at {}",
                    short(head),
                    short(below),
                    short(&batch[*index].head)
                )));
                say(&format!(
                    "{} requests after it wait for the next round",
                    chain.len() - passed - 1
                ))?;
            }
            Verdict::NotRun(why) => {
                say(&format!(
                    "the verify of {} gave no verdict ({why}); it and the {} after it wait for the next round",
                    short(head),
                    chain.len() - passed - 1
                ))?;
            }
            Verdict::Passed => {}
        }
    }
    stall(batch, &chain[passed..], &verdicts[passed..])
}

/// Rebases up to `verifies` of the requests `ready` each onto the one before,
/// from `base`, and gives them with their stacked commits.
fn stack(
    root: &Path,
    slot: &Path,
    batch: &mut [Request],
    ready: &[usize],
    base: &str,
    verifies: usize,
) -> io::Result<Vec<(usize, String)>> {
    let mut tip = base.to_owned();
    let mut chain: Vec<(usize, String)> = Vec::new();
    for &index in ready {
        if chain.len() == verifies {
            break;
        }
        let request = &mut batch[index];
        match rebase(root, slot, request, &tip)? {
            Ok(head) if head == tip => {
                request.outcome = Some(Err(format!(
                    "nothing to land: {} is already on {}",
                    short(&request.head),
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
    Ok(chain)
}

/// Verifies every stacked commit of `chain` at the same time. A commit whose
/// checkout or verify run could not be made gave no verdict, like one whose
/// build machine could not be reached: it waits for the next round, and is
/// held as stuck after `STUCK_ROUNDS` of them.
fn verify_all(
    root: &Path,
    slots: &Path,
    chain: &[(usize, String)],
    logs: Option<&Path>,
) -> Vec<Verdict> {
    let mut checkouts = Vec::new();
    for (number, (_, head)) in chain.iter().enumerate() {
        let slot = slots.join(format!("land-slot-{}", number + 1));
        let made = checkout(root, &slot, head).map_err(|error| error.to_string());
        checkouts.push((slot, head, made));
    }
    thread::scope(|scope| {
        let mut runs = Vec::new();
        for (slot, head, made) in &checkouts {
            runs.push(scope.spawn(move || {
                if let Err(error) = made {
                    return Verdict::NotRun(format!(
                        "its checkout {} could not be made: {error}",
                        slot.display()
                    ));
                }
                let verdict = match verify(slot, head, logs) {
                    Ok(verdict) => verdict,
                    Err(error) => return Verdict::NotRun(format!("verify could not run: {error}")),
                };
                match at(slot, head) {
                    Ok(()) => verdict,
                    Err(changed) => Verdict::NotRun(format!("{changed} while it was verified")),
                }
            }));
        }
        runs.into_iter()
            .map(|run| {
                run.join()
                    .unwrap_or_else(|_| Verdict::NotRun("its verify thread panicked".to_owned()))
            })
            .collect()
    })
}

/// Puts the lander's own checkout `slot` (made if missing) at exactly
/// `head`, the commit to verify: never a lane's worktree, which its lane may
/// change while verify runs.
fn checkout(root: &Path, slot: &Path, head: &str) -> io::Result<()> {
    if slot.join(".git").exists() {
        git(slot, &["reset", "--quiet", "--hard", head])?;
    } else {
        fs::create_dir_all(slot.parent().unwrap_or(slot))?;
        let _ = git(root, &["worktree", "prune"]);
        git(
            root,
            &[
                "worktree",
                "add",
                "--quiet",
                "--detach",
                &slot.to_string_lossy(),
                head,
            ],
        )?;
    }
    at(slot, head).map_err(Error::other)
}

/// Whether the checkout `slot` is at `head` with no changes to tracked
/// files; if not, what differs.
fn at(slot: &Path, head: &str) -> Result<(), String> {
    let now = git(slot, &["rev-parse", "HEAD"]).map_err(|error| error.to_string())?;
    if now != head {
        return Err(format!(
            "{} is at {}, not {}",
            slot.display(),
            short(&now),
            short(head)
        ));
    }
    let changes = git(slot, &["status", "--porcelain", "--untracked-files=no"])
        .map_err(|error| error.to_string())?;
    if changes.is_empty() {
        Ok(())
    } else {
        Err(format!("{} has changes:\n{changes}", slot.display()))
    }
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

/// Rebases the commits the request asked to land onto `base` in the
/// lander's own checkout `slot`, never in the lane's worktree, and gives the
/// rebased HEAD (the request's own HEAD if it already contains `base`). On a
/// conflict, gives the conflict.
fn rebase(
    root: &Path,
    slot: &Path,
    request: &Request,
    base: &str,
) -> io::Result<Result<String, String>> {
    if ancestor(root, base, &request.head)? {
        return Ok(Ok(request.head.clone()));
    }
    say(&format!(
        "rebasing {} ({}) onto {}",
        request.worktree.display(),
        short(&request.head),
        short(base)
    ))?;
    if slot.join(".git").exists() {
        // A rebase a stopped lander left half done.
        let _ = Command::new("git")
            .current_dir(slot)
            .args(["rebase", "--abort"])
            .stderr(Stdio::null())
            .status();
        git(slot, &["clean", "--quiet", "-fd"])?;
    }
    checkout(root, slot, &request.head)?;
    let output = Command::new("git")
        .current_dir(slot)
        .args(["rebase", "--quiet", base])
        .stdin(Stdio::null())
        .output()?;
    if !output.status.success() {
        let _ = Command::new("git")
            .current_dir(slot)
            .args(["rebase", "--abort"])
            .status();
        return Ok(Err(format!(
            "the rebase of {} onto {} stopped; nothing landed and the worktree is untouched:\n{}{}",
            short(&request.head),
            short(base),
            String::from_utf8_lossy(&output.stdout),
            String::from_utf8_lossy(&output.stderr)
        )));
    }
    Ok(Ok(git(slot, &["rev-parse", "HEAD"])?))
}

/// `cargo xtask verify` on the worktree's commit `head`: here, or through
/// `XTASK_REMOTE`. With `logs`, its output goes to a log there, whose end a
/// failure repeats; without, to this command's output.
fn verify(worktree: &Path, head: &str, logs: Option<&Path>) -> io::Result<Verdict> {
    let remote = env::var_os("XTASK_REMOTE").filter(|value| !value.is_empty());
    let not_run = |status: std::process::ExitStatus| {
        status
            .code()
            .is_none_or(|code| remote.is_some() && NOT_RUN.contains(&code))
    };
    let mut command = verify_command(worktree, remote.as_deref());
    let Some(logs) = logs else {
        let status = command.status()?;
        return Ok(if status.success() {
            Verdict::Passed
        } else if not_run(status) {
            Verdict::NotRun(format!(
                "{} exited {status}",
                remote.unwrap_or_default().display()
            ))
        } else {
            Verdict::Failed(format!("verify failed ({status})"))
        });
    };
    fs::create_dir_all(logs)?;
    let seconds = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .map_err(Error::other)?
        .as_secs();
    let path = logs.join(format!("{seconds}-{}.log", short(head)));
    let log = fs::File::create(&path)?;
    let clock = Instant::now();
    let status = command.stdout(log.try_clone()?).stderr(log).status()?;
    let minutes = clock.elapsed().as_secs() / 60;
    if status.success() {
        say(&format!(
            "verify of {} passed in {minutes} min; log {}",
            short(head),
            path.display()
        ))?;
        return Ok(Verdict::Passed);
    }
    if not_run(status) {
        say(&format!(
            "verify of {} gave no verdict ({status}) after {minutes} min; log {}",
            short(head),
            path.display()
        ))?;
        return Ok(Verdict::NotRun(format!(
            "{status}, the build machine's connection or the wrapper; log {}",
            path.display()
        )));
    }
    say(&format!(
        "verify of {} failed in {minutes} min; log {}",
        short(head),
        path.display()
    ))?;
    // Bytes, read lossily: a log that is not UTF-8 still fails its request.
    let text = fs::read(&path).map_or_else(
        |error| format!("(the log could not be read: {error})"),
        |bytes| String::from_utf8_lossy(&bytes).into_owned(),
    );
    let lines: Vec<_> = text.lines().collect();
    Ok(Verdict::Failed(format!(
        "verify of {} failed ({status}); its log is {}, which ends:\n{}",
        short(head),
        path.display(),
        lines[lines.len().saturating_sub(LOG_TAIL)..].join("\n")
    )))
}

/// `cargo xtask verify` in `worktree`, here or through `remote`.
fn verify_command(worktree: &Path, remote: Option<&std::ffi::OsStr>) -> Command {
    let mut command = if let Some(remote) = remote {
        let mut command = Command::new(remote);
        command.arg(worktree).arg("cargo");
        command
    } else {
        let mut command = Command::new("cargo");
        command.current_dir(worktree);
        command
    };
    command.args(["xtask", "verify"]).stdin(Stdio::null());
    command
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
