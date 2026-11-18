use super::{
    Attempt, Commit, Machine, Package, Receipt, RequestState, Result, Store, Verification, git,
    lock, now, read_json, resolve, valid_target, write_json,
};
use std::collections::BTreeSet;
use std::env;
use std::fs::{self, File, OpenOptions};
use std::io::Error;
use std::os::unix::process::CommandExt;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::thread;
use std::time::{Duration, Instant};

struct VerificationChild {
    child: std::process::Child,
    finished: bool,
}

impl Drop for VerificationChild {
    fn drop(&mut self) {
        if !self.finished {
            let _ = stop_tree(self.child.id());
            let _ = self.child.wait();
        }
    }
}

pub(super) trait Backend {
    fn main(&mut self, store: &Store) -> Result<Commit>;
    fn land(&mut self, store: &Store, candidate: &Commit) -> Result<()>;
    fn verify(&mut self, store: &Store, attempt: &Attempt) -> Result<Receipt>;
    fn lease(&mut self, _file: File) {}
}

#[derive(Default)]
pub(super) struct Runner {
    lease: Option<File>,
}

struct Run<'a> {
    store: &'a Store,
    attempt: &'a Attempt,
    checkout: &'a Path,
    candidate: &'a Commit,
    log: &'a Path,
    lease: Option<&'a File>,
}

trait Verifier {
    fn verify(&self, run: &Run<'_>) -> Result<Option<i32>>;
}

struct Local;
struct Mac;
struct E2b;

impl Verifier for Local {
    fn verify(&self, run: &Run<'_>) -> Result<Option<i32>> {
        cargo(run, false)
    }
}

impl Verifier for E2b {
    fn verify(&self, run: &Run<'_>) -> Result<Option<i32>> {
        cargo(run, true)
    }
}

impl Verifier for Mac {
    fn verify(&self, run: &Run<'_>) -> Result<Option<i32>> {
        mac(run.store, run.attempt, run.candidate, run.log, run.lease)
    }
}

fn cargo(run: &Run<'_>, remote: bool) -> Result<Option<i32>> {
    let work = run.store.directory.parent().expect("work directory");
    let target = if remote {
        work.join(format!("ci-{}-target", run.attempt.machine.name()))
    } else {
        work.join("land-batch-target")
    };
    fs::create_dir_all(target.join("temp"))?;
    let mut command = Command::new("systemd-run");
    command.args([
        "--user",
        "--scope",
        "--quiet",
        "--slice=fictionet-build.slice",
        "-p",
        "MemoryMax=16G",
        "-p",
        "CPUWeight=1000",
        "cargo",
        "xtask",
        "verify",
    ]);
    if remote {
        command.arg("--remote");
    }
    command
        .args(["--since", &run.attempt.base.0])
        .args(&run.attempt.targets)
        .current_dir(run.checkout)
        .env("CARGO_TARGET_DIR", &target)
        .env("TMPDIR", target.join("temp"))
        .env("CARGO_INCREMENTAL", "0");
    command.env("FICTIONET_CI", "1");
    if let Some(lease) = run.lease {
        command.stdin(lease.try_clone()?);
    }
    run_logged(&mut command, run.log)
}

impl Backend for Runner {
    fn lease(&mut self, file: File) {
        self.lease = Some(file);
    }
    fn main(&mut self, store: &Store) -> Result<Commit> {
        resolve(&store.repository, "main")
    }

    fn land(&mut self, store: &Store, candidate: &Commit) -> Result<()> {
        git(&store.repository, &["merge", "--ff-only", &candidate.0])?;
        Ok(())
    }

    fn verify(&mut self, store: &Store, attempt: &Attempt) -> Result<Receipt> {
        let started = Instant::now();
        let checkout = prepare_checkout(store, attempt)?;
        if let Some(id) = merge(store, attempt, &checkout)? {
            return Ok(Receipt {
                candidate: None,
                result: Verification::Conflict(id),
                seconds: started.elapsed().as_secs_f64(),
            });
        }
        let candidate = resolve(&checkout, "HEAD")?;
        git(
            &checkout,
            &[
                "update-ref",
                &format!("refs/ci/candidates/{}", attempt.number),
                &candidate.0,
            ],
        )?;
        let log = store.attempt_path(attempt.number, "verify.log");
        let verifier: &dyn Verifier = match attempt.machine {
            Machine::Mac => &Mac,
            Machine::Local => &Local,
            Machine::E2b(_) => &E2b,
        };
        let status = verifier.verify(&Run {
            store,
            attempt,
            checkout: &checkout,
            candidate: &candidate,
            log: &log,
            lease: self.lease.as_ref(),
        })?;
        let text = fs::read_to_string(&log)?;
        let result = classify(status, &text, attempt.machine);
        if result == Verification::Passed {
            git(&checkout, &["diff", "--exit-code"])?;
            git(&checkout, &["diff", "--cached", "--exit-code"])?;
        }
        Ok(Receipt {
            candidate: Some(candidate),
            result,
            seconds: started.elapsed().as_secs_f64(),
        })
    }
}

/// The machine's warm checkout, created as a worktree on first use, reset
/// clean to the attempt's starting commit on the machine's `ci/` branch:
/// the earlier candidate when re-verifying, otherwise the base.
fn prepare_checkout(store: &Store, attempt: &Attempt) -> Result<PathBuf> {
    let work = store.directory.parent().expect("work directory");
    let checkout = match attempt.machine {
        Machine::Local => work.join("land-batch"),
        machine => work.join(format!("ci-{}", machine.name())),
    };
    let branch = format!("ci/{}", attempt.machine.name());
    if !checkout.exists() {
        git(
            &store.repository,
            &[
                "worktree",
                "add",
                "-b",
                &branch,
                path(&checkout)?,
                &attempt.base.0,
            ],
        )?;
    }
    let start = attempt.candidate.as_ref().unwrap_or(&attempt.base);
    git(&checkout, &["reset", "--hard", &start.0])?;
    git(&checkout, &["clean", "-fd", "-e", ".lake", "-e", "target"])?;
    git(&checkout, &["checkout", "-B", &branch, &start.0])?;
    Ok(checkout)
}

/// Merges the attempt's commits into the checkout, or the base alone when
/// re-verifying a candidate. On a conflict, resets the checkout to its start
/// and returns the request that conflicted.
fn merge(store: &Store, attempt: &Attempt, checkout: &Path) -> Result<Option<String>> {
    let start = attempt.candidate.as_ref().unwrap_or(&attempt.base);
    let merges = if attempt.candidate.is_some() {
        vec![attempt.base.clone()]
    } else {
        attempt.commits.clone()
    };
    for commit in merges {
        if let Err(error) = git(checkout, &["merge", "--no-edit", &commit.0]) {
            let unmerged = git(checkout, &["ls-files", "--unmerged"])?;
            if unmerged.is_empty() {
                return Err(error);
            }
            let state = store.load()?;
            let id = state.requests.iter().find(|request| attempt.commits.contains(&request.commit) && request.commit == commit)
                .or_else(|| state.requests.iter().find(|request| matches!(request.state, RequestState::Running(batch) if batch == attempt.batch)))
                .ok_or_else(|| Error::other("conflict has no request"))?.id.clone();
            git(checkout, &["reset", "--hard", &start.0])?;
            return Ok(Some(id));
        }
    }
    Ok(None)
}

fn path(path: &Path) -> Result<&str> {
    path.to_str().ok_or_else(|| Error::other("non UTF-8 path"))
}

pub(super) fn worker(store: &Store, number: u64) -> Result<()> {
    perform(store, number, &mut Runner::default())
}

fn perform(store: &Store, number: u64, backend: &mut impl Backend) -> Result<()> {
    let _attempt = lock(&store.attempt_path(number, "lock"), true)?;
    let result = store.attempt_path(number, "result");
    if result.exists() {
        return Ok(());
    }
    let attempt: Attempt = read_json(&store.attempt_path(number, "json"))?;
    let machine_lease = lock(
        &store
            .directory
            .join(format!("ci/{}.lock", attempt.machine.name())),
        true,
    )?
    .inherit();
    backend.lease(machine_lease.try_clone()?);
    write_json(&store.attempt_path(number, "begun"), &now())?;
    store.log(format!(
        "verification begins, batch {} attempt {number} on {}",
        attempt.batch,
        attempt.machine.name()
    ))?;
    let started = Instant::now();
    let receipt = match backend.verify(store, &attempt) {
        Ok(receipt) => receipt,
        Err(error) => Receipt {
            candidate: None,
            result: Verification::Infrastructure(error.to_string()),
            seconds: started.elapsed().as_secs_f64(),
        },
    };
    write_json(&result, &receipt)?;
    store.log(format!(
        "verification ends, batch {} attempt {number} on {} after {:.2}s: {:?}",
        attempt.batch,
        attempt.machine.name(),
        receipt.seconds,
        receipt.result
    ))
}

fn run_logged(command: &mut Command, log: &Path) -> Result<Option<i32>> {
    let file = OpenOptions::new().append(true).create(true).open(log)?;
    let status = command.stdout(file.try_clone()?).stderr(file).status()?;
    Ok(status.code())
}

/// Text in a verification log, lowercased, that means the machine or its
/// tools failed rather than the code.
const INFRASTRUCTURE_MARKERS: [&str; 31] = [
    "verification infrastructure:",
    "failed to connect to bus",
    "failed to start transient scope",
    "failed to create bus connection",
    "no medium found",
    "transport endpoint is not connected",
    "broken pipe",
    "no space left",
    "resource exhausted",
    "command not found",
    "no such file",
    "input/output error",
    "cannot allocate memory",
    "out of memory",
    "lake stopped",
    "signal:",
    "sigkill",
    "sigterm",
    "connection refused",
    "connection closed",
    "connection timed out",
    "disk reserve",
    "sysroot is unavailable",
    "could not start",
    "failed to download",
    "failed to get",
    "failed to resolve address",
    "linker `cc` not found",
    "not installed",
    "no such command",
    "could not execute process",
];

fn classify(status: Option<i32>, text: &str, machine: Machine) -> Verification {
    if status == Some(0) {
        return Verification::Passed;
    }
    let lower = text.to_ascii_lowercase();
    if INFRASTRUCTURE_MARKERS
        .iter()
        .any(|marker| lower.contains(marker))
    {
        return Verification::Infrastructure(format!(
            "launcher status {status:?}; see verification log"
        ));
    }
    if status == Some(101) && lower.contains("could not compile") {
        return Verification::Failed(BTreeSet::new());
    }
    if status != Some(1) {
        return Verification::Infrastructure(format!(
            "launcher status {status:?}; see verification log"
        ));
    }
    let complete = match machine {
        Machine::Local => true,
        Machine::Mac => text.lines().any(|line| line == "mac: xtask exited 1"),
        Machine::E2b(_) => text
            .lines()
            .any(|line| line.starts_with("remote: xtask exited 1 after ")),
    };
    let invalid_target = text
        .lines()
        .any(|line| line.starts_with("unknown verification target:"));
    if !complete || (!invalid_target && !text.lines().any(|line| line == "verification failed")) {
        return Verification::Infrastructure(
            "verification did not establish a completed code failure".into(),
        );
    }
    let failed = text
        .lines()
        .filter_map(|line| {
            let (folder, error) = line.split_once(": ")?;
            if !valid_target(folder) || error.starts_with("builds") {
                return None;
            }
            Some(Package(PathBuf::from(folder)))
        })
        .collect();
    Verification::Failed(failed)
}

fn quote(value: &str) -> String {
    format!("'{}'", value.replace('\'', "'\\''"))
}

fn ssh(arguments: &[String], log: &Path) -> Result<Option<i32>> {
    run_logged(
        Command::new("ssh").arg("-oBatchMode=yes").arg("mac").arg(
            arguments
                .iter()
                .map(|argument| quote(argument))
                .collect::<Vec<_>>()
                .join(" "),
        ),
        log,
    )
}

fn checked_ssh(arguments: &[String], log: &Path) -> Result<()> {
    if ssh(arguments, log)? == Some(0) {
        Ok(())
    } else {
        Err(Error::other("Mac transport or preparation failed"))
    }
}

fn mac(
    store: &Store,
    attempt: &Attempt,
    candidate: &Commit,
    log: &Path,
    lease: Option<&File>,
) -> Result<Option<i32>> {
    let legacy = store
        .repository
        .parent()
        .expect("repository parent")
        .join(".fictionet-comp-work/mac-build/mac-verify.lock");
    let _legacy = if legacy.exists() {
        Some(lock(&legacy, false)?)
    } else {
        None
    };
    let root = mac_root()?;
    send_candidate(store, attempt, &root, log)?;
    mount_workspace(&root, log)?;
    // Compile the supervisor away from the warm checkout. The supervisor takes
    // its remote lease before touching that checkout, including after SSH loss.
    let driver = root.join(format!("workspace/ci-driver-{}", attempt.number));
    checked_ssh(
        &[
            "git".into(),
            "-C".into(),
            path(&root.join("sdk.git"))?.into(),
            "worktree".into(),
            "add".into(),
            "--detach".into(),
            path(&driver)?.into(),
            candidate.0.clone(),
        ],
        log,
    )?;
    let mut remote = Command::new("ssh");
    remote.arg("-oBatchMode=yes").arg("mac").arg(
        driver_command(&root, &driver, attempt, candidate)?
            .iter()
            .map(|argument| quote(argument))
            .collect::<Vec<_>>()
            .join(" "),
    );
    if let Some(lease) = lease {
        remote.stdin(lease.try_clone()?);
    }
    let status = run_logged(&mut remote, log);
    let removed = checked_ssh(
        &[
            "git".into(),
            "-C".into(),
            path(&root.join("sdk.git"))?.into(),
            "worktree".into(),
            "remove".into(),
            "--force".into(),
            path(&driver)?.into(),
        ],
        log,
    );
    let status = status?;
    removed?;
    Ok(status)
}

/// The Mac's build root, `fictionet-build` in its home folder.
fn mac_root() -> Result<PathBuf> {
    let home = Command::new("ssh")
        .args([
            "-oBatchMode=yes",
            "-oConnectTimeout=10",
            "mac",
            "printenv HOME",
        ])
        .output()?;
    if !home.status.success() {
        return Err(Error::other("Mac is unreachable"));
    }
    Ok(
        PathBuf::from(String::from_utf8(home.stdout).map_err(Error::other)?.trim())
            .join("fictionet-build"),
    )
}

/// Sends the attempt's candidate to the Mac's bare repository as the
/// `ci-candidate` branch. A bundle transfers only the pinned history and
/// needs no remote push.
fn send_candidate(store: &Store, attempt: &Attempt, root: &Path, log: &Path) -> Result<()> {
    let reference = format!("refs/ci/candidates/{}", attempt.number);
    let bundle = store.attempt_path(attempt.number, "bundle");
    git(
        &store.repository,
        &["bundle", "create", path(&bundle)?, &reference],
    )?;
    if run_logged(
        Command::new("scp")
            .arg("-q")
            .arg(&bundle)
            .arg(format!("mac:{}/ci.bundle", root.display())),
        log,
    )? != Some(0)
    {
        return Err(Error::other("Mac bundle transfer failed"));
    }
    fs::remove_file(bundle)?;
    let remote_bundle = root.join("ci.bundle");
    checked_ssh(
        &[
            "git".into(),
            "-C".into(),
            path(&root.join("sdk.git"))?.into(),
            "fetch".into(),
            path(&remote_bundle)?.into(),
            format!("+{reference}:refs/heads/ci-candidate"),
        ],
        log,
    )?;
    checked_ssh(&["rm".into(), path(&remote_bundle)?.into()], log)
}

/// Attaches the Mac's workspace image unless its SDK checkout is already
/// there.
fn mount_workspace(root: &Path, log: &Path) -> Result<()> {
    let sdk = root.join("workspace/sdk");
    if ssh(
        &["test".into(), "-f".into(), path(&sdk.join(".git"))?.into()],
        log,
    )? == Some(0)
    {
        return Ok(());
    }
    checked_ssh(
        &[
            "hdiutil".into(),
            "attach".into(),
            path(&root.join("workspace.sparsebundle"))?.into(),
            "-mountpoint".into(),
            path(&root.join("workspace"))?.into(),
            "-nobrowse".into(),
        ],
        log,
    )
}

/// The command that runs `ci-mac-verify` from the driver worktree on the
/// Mac, with the toolchain environment under the build root.
fn driver_command(
    root: &Path,
    driver: &Path,
    attempt: &Attempt,
    candidate: &Commit,
) -> Result<Vec<String>> {
    let remote_home = root.parent().expect("home");
    let mut command = vec![
        "env".into(),
        format!(
            "PATH={}/elan/bin:{}/.cargo/bin:/usr/bin:/bin:/usr/sbin:/sbin",
            root.display(),
            remote_home.display()
        ),
        format!("ELAN_HOME={}/elan", root.display()),
        format!("RUSTUP_HOME={}/rustup", root.display()),
        format!("CARGO_HOME={}/cargo", root.display()),
        "RUSTUP_TOOLCHAIN=nightly-2026-09-17".into(),
        format!("TMPDIR={}/tmp", root.display()),
        format!("XDG_CACHE_HOME={}/cache", root.display()),
        format!("CARGO_TARGET_DIR={}/ci-driver-target", root.display()),
        "CARGO_INCREMENTAL=0".into(),
        format!("AENEAS={}/aeneas-xcrate", root.display()),
        format!("CHARON={}/aeneas-xcrate/bin/charon", root.display()),
        format!("AENEAS_LEAN={}/aeneas-xcrate/backends/lean", root.display()),
        format!("CHARON_CACHE_DIR={}/cache/charon", root.display()),
        format!(
            "CHARON_MIRI_SYSROOTS={}/cache/charon/miri-sysroot/nightly-2026-09-17",
            root.display()
        ),
        format!("LAKE={}/elan/bin/lake", root.display()),
        "cargo".into(),
        "run".into(),
        "--manifest-path".into(),
        path(&driver.join("xtask/Cargo.toml"))?.into(),
        "--".into(),
        "ci-mac-verify".into(),
        attempt.base.0.clone(),
        candidate.0.clone(),
    ];
    command.extend(attempt.targets.iter().cloned());
    Ok(command)
}

struct Disk {
    free: u64,
    used: u64,
}

fn disk(root: &Path) -> Result<Disk> {
    let free = Command::new("df").args(["-Pk", "/"]).output()?;
    let used = Command::new("du").arg("-skx").arg(root).output()?;
    if !free.status.success() || !used.status.success() {
        return Err(Error::other("cannot measure Mac disk"));
    }
    let free = String::from_utf8_lossy(&free.stdout)
        .lines()
        .nth(1)
        .and_then(|line| line.split_whitespace().nth(3))
        .and_then(|value| value.parse::<u64>().ok());
    let used = String::from_utf8_lossy(&used.stdout)
        .split_whitespace()
        .next()
        .and_then(|value| value.parse::<u64>().ok());
    match (free, used) {
        (Some(free), Some(used)) => {
            println!("Mac disk: {free} KiB free, {used} KiB installed");
            Ok(Disk { free, used })
        }
        _ => Err(Error::other("invalid Mac disk measurement")),
    }
}

impl Disk {
    const fn available(&self) -> bool {
        self.free >= 17 * 1024 * 1024 && self.used < 150 * 1024 * 1024
    }
}

fn compact(root: &Path) -> Result<()> {
    if disk(root)?.used < 150 * 1024 * 1024 {
        return Ok(());
    }
    let workspace = root.join("workspace");
    let detached = Command::new("hdiutil")
        .arg("detach")
        .arg(&workspace)
        .status()?;
    if !detached.success() {
        return Err(Error::other("cannot detach Mac build image"));
    }
    let compacted = Command::new("hdiutil")
        .arg("compact")
        .arg(root.join("workspace.sparsebundle"))
        .status();
    let attached = Command::new("hdiutil")
        .arg("attach")
        .arg(root.join("workspace.sparsebundle"))
        .arg("-mountpoint")
        .arg(&workspace)
        .arg("-nobrowse")
        .status()?;
    if !compacted?.success() || !attached.success() {
        return Err(Error::other("cannot compact or attach Mac build image"));
    }
    Ok(())
}

pub(super) fn mac_verify() -> Result<u8> {
    let root = PathBuf::from(env::var_os("HOME").ok_or_else(|| Error::other("no HOME"))?)
        .join("fictionet-build");
    let lease = lock(&root.join("ci-mac.lock"), true)?.inherit();
    let sysroot = env::var_os("CHARON_MIRI_SYSROOTS")
        .ok_or_else(|| Error::other("Miri sysroot is unavailable"))?;
    if !Path::new(&sysroot)
        .join("lib/rustlib/x86_64-unknown-linux-gnu")
        .is_dir()
    {
        return Err(Error::other("Miri sysroot is unavailable"));
    }
    compact(&root)?;
    if !disk(&root)?.available() {
        return Err(Error::other("Mac disk reserve reached"));
    }
    let sdk = root.join("workspace/sdk");
    let mut arguments: Vec<_> = env::args().skip(2).collect();
    if arguments.len() < 2 {
        return Err(Error::other("Mac verification requires base and candidate"));
    }
    let candidate: Commit = arguments.remove(1).try_into().map_err(Error::other)?;
    git(&sdk, &["reset", "--hard", &candidate.0])?;
    git(&sdk, &["clean", "-fd", "-e", ".lake", "-e", "target"])?;
    if disk(&root)?.used >= 22 * 1024 * 1024 {
        let status = Command::new("cargo")
            .args(["clean", "--release"])
            .env("CARGO_TARGET_DIR", root.join("target"))
            .current_dir(&sdk)
            .status()?;
        if !status.success() {
            return Err(Error::other("cannot clean Mac release artifacts"));
        }
    }
    let child = Command::new("cargo")
        .args(["xtask", "verify", "--since"])
        .args(arguments)
        .env("CARGO_TARGET_DIR", root.join("target"))
        .current_dir(&sdk)
        .stdin(lease.try_clone()?)
        .process_group(0)
        .spawn()?;
    let mut running = VerificationChild {
        child,
        finished: false,
    };
    loop {
        if let Some(status) = running.child.try_wait()? {
            running.finished = true;
            compact(&root)?;
            if !disk(&root)?.available() {
                return Err(Error::other("Mac disk reserve reached"));
            }
            git(&sdk, &["diff", "--exit-code"])?;
            git(&sdk, &["diff", "--cached", "--exit-code"])?;
            let code = match status.code() {
                Some(0) => 0,
                Some(1) => 1,
                _ => 2,
            };
            println!("mac: xtask exited {code}");
            return Ok(code);
        }
        if !disk(&root)?.available() {
            return Err(Error::other("Mac disk reserve reached"));
        }
        thread::sleep(Duration::from_secs(2));
    }
}

fn stop_tree(pid: u32) -> Result<()> {
    Command::new("kill")
        .args(["-STOP", &pid.to_string()])
        .status()?;
    let processes = Command::new("ps").args(["-axo", "pid=,ppid="]).output()?;
    for line in String::from_utf8_lossy(&processes.stdout).lines() {
        let mut fields = line.split_whitespace();
        if let (Some(child), Some(parent)) = (fields.next(), fields.next())
            && parent.parse::<u32>().ok() == Some(pid)
        {
            stop_tree(child.parse().map_err(Error::other)?)?;
        }
    }
    Command::new("kill")
        .args(["-TERM", &pid.to_string()])
        .status()?;
    Command::new("kill")
        .args(["-CONT", &pid.to_string()])
        .status()?;
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::super::tests::{Fake, Fixture, commit, state};
    use super::super::{BatchState, complete};
    use super::*;

    #[test]
    fn mac_disk_reserves_allow_the_existing_warm_toolchain() {
        assert!(
            Disk {
                free: 200 * 1024 * 1024,
                used: 33 * 1024 * 1024,
            }
            .available()
        );
        assert!(
            !Disk {
                free: 16 * 1024 * 1024,
                used: 33 * 1024 * 1024,
            }
            .available()
        );
        assert!(
            !Disk {
                free: 200 * 1024 * 1024,
                used: 150 * 1024 * 1024,
            }
            .available()
        );
    }

    #[test]
    fn a_durable_receipt_prevents_a_restarted_worker_from_verifying_twice() -> Result<()> {
        let fixture = Fixture::new()?;
        let state = state(3);
        fixture.store.save(&state)?;
        let BatchState::Running(attempt) = &state.batches[0].state else {
            panic!("running");
        };
        write_json(&fixture.store.attempt_path(attempt.number, "json"), attempt)?;
        let mut backend = Fake {
            head: commit(1),
            calls: 0,
            verification: Verification::Passed,
            landed: Vec::new(),
        };
        perform(&fixture.store, attempt.number, &mut backend)?;
        perform(&fixture.store, attempt.number, &mut backend)?;
        assert_eq!(backend.calls, 1);
        let receipt: Receipt = read_json(&fixture.store.attempt_path(attempt.number, "result"))?;
        assert_eq!(receipt.result, Verification::Passed);
        assert_eq!(backend.landed, [] as [Commit; 0]);
        Ok(())
    }

    #[test]
    fn missing_tools_and_remote_transport_errors_are_machine_failures() {
        for (machine, status, text) in [
            (
                Machine::Local,
                Some(1),
                "verification failed\nNo such file or directory",
            ),
            (
                Machine::Local,
                Some(1),
                "verification failed\nNo space left on device",
            ),
            (Machine::Mac, Some(255), "connection closed"),
            (
                Machine::E2b(0),
                Some(1),
                "verification failed\nE2B request failed",
            ),
            (Machine::Local, None, "verification failed"),
            (
                Machine::Local,
                Some(101),
                "error: could not compile `xtask`\nlinker `cc` not found",
            ),
        ] {
            assert!(matches!(
                classify(status, text, machine),
                Verification::Infrastructure(_)
            ));
        }
        assert!(matches!(
            classify(
                Some(101),
                "error[E0308]: mismatched types\nerror: could not compile `xtask`",
                Machine::Local
            ),
            Verification::Failed(_)
        ));
        for (machine, text) in [
            (
                Machine::Local,
                "protocols/udp/verification: error: theorem failed\nverification failed\n",
            ),
            (
                Machine::Mac,
                "protocols/udp/verification: error: theorem failed\nverification failed\nmac: xtask exited 1\n",
            ),
            (
                Machine::E2b(0),
                "protocols/udp/verification: error: theorem failed\nverification failed\nremote: xtask exited 1 after 12 s\n",
            ),
        ] {
            assert!(
                matches!(classify(Some(1), text, machine), Verification::Failed(packages) if packages.contains(&Package(PathBuf::from("protocols/udp/verification"))))
            );
        }
    }

    #[test]
    fn a_lake_launch_failure_keeps_the_request_for_another_backend() -> Result<()> {
        for diagnostic in [
            "Failed to connect to bus: No medium found",
            "verification infrastructure: Lake did not complete its protocol",
            "Failed to start transient scope unit: Connection reset by peer",
        ] {
            let text = format!(
                "protocols/udp/verification: Lake failed; {diagnostic}\nverification failed\n"
            );
            let receipt = Receipt {
                candidate: Some(commit(30)),
                result: classify(Some(1), &text, Machine::Local),
                seconds: 1.0,
            };
            assert!(matches!(receipt.result, Verification::Infrastructure(_)));
            let mut state = state(1);
            let BatchState::Running(attempt) = &mut state.batches[0].state else {
                panic!("running");
            };
            attempt.machine = Machine::Local;
            complete(&mut state, 0, receipt, now())?;
            assert!(matches!(state.requests[0].state, RequestState::Running(_)));
            assert!(matches!(state.batches[0].state, BatchState::Waiting));
            assert!(state.batches[0].avoid.contains(&Machine::Local));
        }
        Ok(())
    }
}
