//! The durable merge queue. Workers verify; only the server advances main.
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};
use std::env;
use std::fs::{self, File, OpenOptions};
use std::io::{self, Error, Write};
use std::os::unix::process::CommandExt;
use std::path::{Path, PathBuf};
use std::process::{Command, ExitCode, Stdio};
use std::thread;
use std::time::{Duration, SystemTime, UNIX_EPOCH};

mod runner;
use runner::{Backend, Runner};

type Result<T> = io::Result<T>;

#[derive(Clone, Debug, Deserialize, Serialize, PartialEq, Eq, PartialOrd, Ord)]
#[serde(try_from = "String")]
struct Commit(String);

impl TryFrom<String> for Commit {
    type Error = String;
    fn try_from(value: String) -> std::result::Result<Self, Self::Error> {
        if value.len() == 40 && value.bytes().all(|byte| byte.is_ascii_hexdigit()) {
            Ok(Self(value))
        } else {
            Err("expected an immutable commit".into())
        }
    }
}

#[derive(Clone, Debug, Deserialize, Serialize, PartialEq, Eq, PartialOrd, Ord)]
struct Package(PathBuf);

#[derive(Clone, Debug, Deserialize, Serialize, PartialEq, Eq)]
enum RequestState {
    Held,
    Queued,
    Running(u64),
    Finished { outcome: Outcome, message: String },
}

#[derive(Clone, Copy, Debug, Deserialize, Serialize, PartialEq, Eq)]
enum Outcome {
    Landed,
    Failed,
    Conflict,
    Cancelled,
}

impl Outcome {
    const fn label(self) -> &'static str {
        match self {
            Self::Landed => "LANDED",
            Self::Failed => "FAILED",
            Self::Conflict => "CONFLICT",
            Self::Cancelled => "CANCELLED",
        }
    }
}

#[derive(Clone, Debug, Deserialize, Serialize)]
struct Request {
    id: String,
    commit: Commit,
    reference: String,
    targets: BTreeSet<String>,
    submitted: u128,
    state: RequestState,
    legacy: Option<PathBuf>,
    observed_main: Option<Commit>,
}

#[derive(Clone, Copy, Debug, Deserialize, Serialize, PartialEq, Eq, PartialOrd, Ord)]
enum Machine {
    Mac,
    Local,
    E2b(u8),
}

impl Machine {
    fn name(self) -> String {
        match self {
            Self::Mac => "mac".into(),
            Self::Local => "local".into(),
            Self::E2b(slot) => format!("e2b-{slot}"),
        }
    }
}

#[derive(Clone, Debug, Deserialize, Serialize, PartialEq, Eq)]
enum Verification {
    Passed,
    Failed(BTreeSet<Package>),
    Infrastructure(String),
    Conflict(String),
}

#[derive(Clone, Debug, Deserialize, Serialize)]
struct Receipt {
    candidate: Option<Commit>,
    result: Verification,
    seconds: f64,
}

#[derive(Clone, Debug, Deserialize, Serialize)]
struct Attempt {
    number: u64,
    batch: u64,
    machine: Machine,
    base: Commit,
    commits: Vec<Commit>,
    targets: BTreeSet<String>,
    candidate: Option<Commit>,
    started: u128,
}

#[derive(Clone, Debug, Deserialize, Serialize)]
enum BatchState {
    Waiting,
    Reverify { candidate: Commit, machine: Machine },
    Running(Attempt),
    Verified { candidate: Commit, machine: Machine },
}

#[derive(Clone, Debug, Deserialize, Serialize)]
struct Batch {
    number: u64,
    requests: Vec<String>,
    ownership: BTreeMap<String, BTreeSet<Package>>,
    impact: BTreeMap<String, BTreeSet<Package>>,
    footprint: usize,
    base: Commit,
    state: BatchState,
    avoid: BTreeSet<Machine>,
}

#[derive(Clone, Debug, Deserialize, Serialize)]
struct Performance {
    machine: Machine,
    seconds_per_package: f64,
    budget: f64,
    retry_after: u128,
}

#[derive(Default, Debug, Deserialize, Serialize)]
struct State {
    requests: Vec<Request>,
    batches: Vec<Batch>,
    history: Vec<Performance>,
    sequence: u64,
}

impl State {
    const fn next(&mut self) -> u64 {
        self.sequence += 1;
        self.sequence
    }

    fn request(&self, id: &str) -> &Request {
        self.requests
            .iter()
            .find(|request| request.id == id)
            .expect("batch request")
    }

    fn finish(&mut self, ids: &[String], outcome: Outcome, message: &str) {
        for request in &mut self.requests {
            if ids.contains(&request.id) {
                request.state = RequestState::Finished {
                    outcome,
                    message: message.into(),
                };
            }
        }
    }

    fn performance(&mut self, machine: Machine, packages: usize) -> &mut Performance {
        if !self
            .history
            .iter()
            .any(|performance| performance.machine == machine)
        {
            self.history.push(Performance {
                machine,
                seconds_per_package: match machine {
                    Machine::Mac => 2.0,
                    Machine::Local => 8.0,
                    Machine::E2b(_) => 20.0,
                },
                budget: count(packages).sqrt().max(1.0),
                retry_after: 0,
            });
        }
        self.history
            .iter_mut()
            .find(|performance| performance.machine == machine)
            .expect("performance")
    }
}

/// A count of packages as a float, for the scheduler's budgets and
/// per-package times.
#[allow(
    clippy::cast_precision_loss,
    reason = "package counts stay far below 2^53, below which every integer is exact in f64"
)]
const fn count(packages: usize) -> f64 {
    packages as f64
}

#[derive(Clone)]
struct Store {
    directory: PathBuf,
    repository: PathBuf,
}

fn now() -> u128 {
    SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .expect("system clock")
        .as_millis()
}

struct Lease(Option<File>);

impl Lease {
    // Backend leases deliberately survive a supervisor through child stdin.
    fn inherit(mut self) -> File {
        self.0.take().expect("lease file")
    }
}

impl Drop for Lease {
    fn drop(&mut self) {
        if let Some(file) = &self.0 {
            let _ = file.unlock();
        }
    }
}

fn lock(path: &Path, wait: bool) -> Result<Lease> {
    let file = OpenOptions::new()
        .read(true)
        .write(true)
        .create(true)
        .truncate(false)
        .open(path)?;
    if wait {
        file.lock()?;
    } else {
        file.try_lock().map_err(|error| match error {
            fs::TryLockError::WouldBlock => Error::from(io::ErrorKind::WouldBlock),
            fs::TryLockError::Error(error) => error,
        })?;
    }
    Ok(Lease(Some(file)))
}

fn write_json(path: &Path, value: &impl Serialize) -> Result<()> {
    let temporary = path.with_extension(format!("writing-{}", std::process::id()));
    let mut file = OpenOptions::new()
        .write(true)
        .create(true)
        .truncate(true)
        .open(&temporary)?;
    serde_json::to_writer(&mut file, value).map_err(Error::other)?;
    file.write_all(b"\n")?;
    file.sync_all()?;
    fs::rename(&temporary, path)?;
    File::open(path.parent().ok_or_else(|| Error::other("no parent"))?)?.sync_all()
}

fn read_json<T: serde::de::DeserializeOwned>(path: &Path) -> Result<T> {
    serde_json::from_reader(File::open(path)?).map_err(Error::other)
}

impl Store {
    fn discover() -> Result<Self> {
        let checkout = Path::new(env!("CARGO_MANIFEST_DIR"))
            .parent()
            .expect("workspace");
        let common = git(
            checkout,
            &["rev-parse", "--path-format=absolute", "--git-common-dir"],
        )?;
        let repository = PathBuf::from(common.trim())
            .parent()
            .ok_or_else(|| Error::other("no repository"))?
            .to_owned();
        let directory = env::var_os("FICTIONET_CI_DIR").map_or_else(
            || {
                repository
                    .parent()
                    .expect("repository parent")
                    .join(".fictionet-comp-work/land")
            },
            PathBuf::from,
        );
        fs::create_dir_all(directory.join("ci/attempts"))?;
        fs::create_dir_all(directory.join("done"))?;
        Ok(Self {
            directory,
            repository,
        })
    }

    fn load(&self) -> Result<State> {
        match read_json(&self.directory.join("ci/state.json")) {
            Err(error) if error.kind() == io::ErrorKind::NotFound => Ok(State::default()),
            result => result,
        }
    }

    fn save(&self, state: &State) -> Result<()> {
        write_json(&self.directory.join("ci/state.json"), state)
    }

    fn transaction(&self) -> Result<Lease> {
        lock(&self.directory.join("ci/state.lock"), true)
    }

    fn log(&self, message: impl AsRef<str>) -> Result<()> {
        let _guard = lock(&self.directory.join("ci/log.lock"), true)?;
        let mut log = OpenOptions::new()
            .append(true)
            .create(true)
            .open(self.directory.join("lander.log"))?;
        writeln!(log, "{} ci: {}", now(), message.as_ref())?;
        log.sync_data()
    }

    fn attempt_path(&self, number: u64, extension: &str) -> PathBuf {
        self.directory
            .join("ci/attempts")
            .join(format!("{number}.{extension}"))
    }

    fn acknowledge(&self, state: &State) -> Result<()> {
        for request in &state.requests {
            if let RequestState::Finished { outcome, message } = &request.state {
                let path = self
                    .directory
                    .join("done")
                    .join(format!("{}.result", request.id));
                if !path.exists() {
                    let temporary = path.with_extension("pending");
                    let mut file = File::create(&temporary)?;
                    writeln!(
                        file,
                        "{}\nrequested commit {}; {}",
                        outcome.label(),
                        request.commit.0,
                        message
                    )?;
                    file.sync_all()?;
                    fs::rename(temporary, path)?;
                    File::open(self.directory.join("done"))?.sync_all()?;
                }
                if let Some(legacy) = &request.legacy {
                    match fs::remove_file(legacy) {
                        Err(error) if error.kind() != io::ErrorKind::NotFound => return Err(error),
                        _ => {}
                    }
                }
            }
        }
        Ok(())
    }
}

fn git(root: &Path, arguments: &[&str]) -> Result<String> {
    let output = Command::new("git")
        .current_dir(root)
        .args(arguments)
        .output()?;
    if !output.status.success() {
        return Err(Error::other(format!(
            "git {}: {}",
            arguments.join(" "),
            String::from_utf8_lossy(&output.stderr)
        )));
    }
    String::from_utf8(output.stdout).map_err(Error::other)
}

fn resolve(root: &Path, reference: &str) -> Result<Commit> {
    git(
        root,
        &[
            "rev-parse",
            "--verify",
            "--end-of-options",
            &format!("{reference}^{{commit}}"),
        ],
    )?
    .trim()
    .to_owned()
    .try_into()
    .map_err(Error::other)
}

fn ancestor(root: &Path, commit: &Commit, base: &Commit) -> Result<bool> {
    let status = Command::new("git")
        .current_dir(root)
        .args(["merge-base", "--is-ancestor", &commit.0, &base.0])
        .status()?;
    match status.code() {
        Some(0) => Ok(true),
        Some(1) => Ok(false),
        _ => Err(Error::other("cannot establish ancestry")),
    }
}

fn valid_target(target: &str) -> bool {
    !target.is_empty()
        && !target.starts_with(['-', '/'])
        && target
            .bytes()
            .all(|byte| byte.is_ascii_alphanumeric() || b"_./-".contains(&byte))
        && !Path::new(target)
            .components()
            .any(|part| part == std::path::Component::ParentDir)
}

pub fn main() -> ExitCode {
    match command() {
        Ok(code) => ExitCode::from(code),
        Err(error) => {
            eprintln!("{error}");
            ExitCode::from(2)
        }
    }
}

fn command() -> Result<u8> {
    if env::args().nth(1).as_deref() == Some("ci-mac-verify") {
        return runner::mac_verify();
    }
    let store = Store::discover()?;
    let mut args = env::args().skip(1);
    match args.next().as_deref() {
        Some("ci-server") if args.next().is_none() => server(&store),
        Some("ci-submit") => submit(&store, args.collect()),
        Some("ci-status") if args.next().is_none() => status(&store),
        Some("ci-release" | "ci-cancel") => {
            let action = env::args().nth(1).expect("command");
            let id = args
                .next()
                .ok_or_else(|| Error::other("expected request name"))?;
            if args.next().is_some() {
                return Err(Error::other("expected one request name"));
            }
            let _guard = store.transaction()?;
            let mut state = store.load()?;
            let request = state
                .requests
                .iter_mut()
                .find(|request| request.id == id)
                .ok_or_else(|| Error::other("unknown request"))?;
            match (&request.state, action.as_str()) {
                (RequestState::Held, "ci-release") => request.state = RequestState::Queued,
                (RequestState::Held | RequestState::Queued, "ci-cancel") => {
                    request.state = RequestState::Finished {
                        outcome: Outcome::Cancelled,
                        message: "cancelled before verification".into(),
                    }
                }
                _ => {
                    return Err(Error::other(
                        "request is not eligible; running requests cannot be cancelled",
                    ));
                }
            }
            store.log(format!("{action} {id}"))?;
            store.save(&state)?;
            store.acknowledge(&state)?;
            Ok(0)
        }
        Some("ci-worker") => {
            let number = args
                .next()
                .ok_or_else(|| Error::other("expected attempt"))?
                .parse::<u64>()
                .map_err(Error::other)?;
            runner::worker(&store, number)?;
            Ok(0)
        }
        _ => Err(Error::other(
            "usage: cargo xtask ci-server | ci-submit <ref> [targets...] [--no-wait] | ci-status | ci-release <request> | ci-cancel <request>",
        )),
    }
}

fn submit(store: &Store, mut args: Vec<String>) -> Result<u8> {
    let wait = !args.iter().any(|arg| arg == "--no-wait");
    args.retain(|arg| arg != "--no-wait");
    if args.is_empty() {
        return Err(Error::other("ci-submit needs a branch or commit"));
    }
    let reference = args.remove(0);
    if !args.iter().all(|arg| valid_target(arg)) {
        return Err(Error::other("invalid target"));
    }
    let commit = resolve(&store.repository, &reference)?;
    let id;
    {
        let _guard = store.transaction()?;
        let mut state = store.load()?;
        id = format!("ci-{}-{}", now(), state.next());
        git(
            &store.repository,
            &["update-ref", &format!("refs/ci/requests/{id}"), &commit.0],
        )?;
        state.requests.push(Request {
            id: id.clone(),
            commit,
            reference,
            targets: args.into_iter().collect(),
            submitted: now(),
            state: RequestState::Queued,
            legacy: None,
            observed_main: None,
        });
        store.save(&state)?;
        store.log(format!("submitted {id}"))?;
    }
    println!("queued {id}");
    if !wait {
        return Ok(0);
    }
    loop {
        let state = store.load()?;
        if let RequestState::Finished { outcome, message } = &state.request(&id).state {
            println!("{}: {message}", outcome.label());
            return Ok(u8::from(*outcome != Outcome::Landed));
        }
        // A stopped server retains the pinned request and can be restarted.
        if lock(&store.directory.join("lander.lock"), false).is_ok() {
            return Err(Error::other(format!(
                "server is stopped; {id} remains queued"
            )));
        }
        thread::sleep(Duration::from_secs(1));
    }
}

fn status(store: &Store) -> Result<u8> {
    let state = store.load()?;
    println!(
        "server: {}",
        if lock(&store.directory.join("lander.lock"), false).is_ok() {
            "stopped"
        } else {
            "running"
        }
    );
    for machine in [
        Machine::Mac,
        Machine::Local,
        Machine::E2b(0),
        Machine::E2b(1),
    ] {
        let running = state.batches.iter().find_map(|batch| match &batch.state {
            BatchState::Running(attempt) if attempt.machine == machine => Some(attempt),
            _ => None,
        });
        match running {
            Some(attempt) => println!(
                "{}: batch {} attempt {}, {}s, log {}",
                machine.name(),
                attempt.batch,
                attempt.number,
                (now() - attempt.started) / 1000,
                store.attempt_path(attempt.number, "verify.log").display()
            ),
            None => println!("{}: idle", machine.name()),
        }
    }
    for request in state
        .requests
        .iter()
        .filter(|request| !matches!(request.state, RequestState::Finished { .. }))
    {
        println!(
            "{} {} {} {:?}",
            request.id, request.commit.0, request.reference, request.state
        );
    }
    for request in state
        .requests
        .iter()
        .rev()
        .filter(|request| matches!(request.state, RequestState::Finished { .. }))
        .take(20)
    {
        println!("{} {} {:?}", request.id, request.commit.0, request.state);
    }
    Ok(0)
}

fn import(store: &Store, state: &mut State) -> Result<()> {
    let queue = store.directory.join("queue");
    if !queue.exists() {
        return Ok(());
    }
    for entry in fs::read_dir(queue)? {
        let entry = entry?;
        let name = entry.file_name().to_string_lossy().into_owned();
        let extension = Path::new(&name)
            .extension()
            .and_then(|extension| extension.to_str());
        let held = extension == Some("hold");
        if !matches!(extension, Some("hold" | "req" | "solo")) {
            continue;
        }
        let id = name
            .trim_end_matches(".solo")
            .trim_end_matches(".req")
            .trim_end_matches(".hold")
            .to_owned();
        if state.requests.iter().any(|request| request.id == id) {
            continue;
        }
        let contents = fs::read_to_string(entry.path())?;
        let field = |key: &str| contents.lines().find_map(|line| line.strip_prefix(key));
        let reference = field("ref=").ok_or_else(|| Error::other("legacy request has no ref"))?;
        let sha =
            field("sha=").ok_or_else(|| Error::other("legacy request has no pinned commit"))?;
        let commit = resolve(&store.repository, sha)?;
        if commit.0 != sha {
            return Err(Error::other("legacy commit is not immutable"));
        }
        let targets: BTreeSet<_> = field("crates=")
            .unwrap_or("")
            .split_whitespace()
            .chain(field("lake=").unwrap_or("").split_whitespace())
            .map(str::to_owned)
            .collect();
        if !targets.iter().all(|target| valid_target(target)) {
            return Err(Error::other("invalid legacy targets"));
        }
        git(
            &store.repository,
            &["update-ref", &format!("refs/ci/requests/{id}"), &commit.0],
        )?;
        let submitted = entry
            .metadata()?
            .modified()?
            .duration_since(UNIX_EPOCH)
            .map_err(Error::other)?
            .as_millis();
        store.log(format!("imported {id}, parked {held}, commit {}", commit.0))?;
        let imported_state = legacy_state(store, &id, held)?;
        state.requests.push(Request {
            id,
            reference: reference.into(),
            commit,
            targets,
            submitted,
            state: imported_state,
            legacy: Some(entry.path()),
            observed_main: None,
        });
    }
    state
        .requests
        .sort_by(|one, other| (one.submitted, &one.id).cmp(&(other.submitted, &other.id)));
    Ok(())
}

/// The state of an imported legacy request: finished if the shell lander
/// left a result file for it, otherwise parked or queued.
fn legacy_state(store: &Store, id: &str, held: bool) -> Result<RequestState> {
    let result = store.directory.join("done").join(format!("{id}.result"));
    if !result.exists() {
        return Ok(if held {
            RequestState::Held
        } else {
            RequestState::Queued
        });
    }
    let message = fs::read_to_string(result)?;
    let outcome = match message.lines().next() {
        Some("LANDED") => Outcome::Landed,
        Some("FAILED") => Outcome::Failed,
        Some("CONFLICT") => Outcome::Conflict,
        Some("CANCELLED") => Outcome::Cancelled,
        _ => return Err(Error::other("unrecognized legacy result")),
    };
    Ok(RequestState::Finished { outcome, message })
}

#[derive(Default)]
struct Graph {
    roots: BTreeSet<Package>,
    downstream: BTreeMap<Package, BTreeSet<Package>>,
}

#[derive(Deserialize)]
struct Workspace {
    packages: Vec<Crate>,
}

#[derive(Deserialize)]
struct Crate {
    manifest_path: PathBuf,
    dependencies: Vec<Dependency>,
}

#[derive(Deserialize)]
struct Dependency {
    path: Option<PathBuf>,
}

impl Workspace {
    /// The workspace's crates and their dependencies, from `cargo metadata`.
    fn read(root: &Path) -> Result<Self> {
        let output = Command::new("cargo")
            .current_dir(root)
            .args([
                "metadata",
                "--no-deps",
                "--locked",
                "--offline",
                "--format-version",
                "1",
            ])
            .output()?;
        if !output.status.success() {
            return Err(Error::other(format!(
                "cannot inspect Rust rebuild graph: {}",
                String::from_utf8_lossy(&output.stderr)
            )));
        }
        serde_json::from_slice(&output.stdout).map_err(Error::other)
    }
}

/// Extends each package's downstream set with the downstream sets of the
/// packages in it, until nothing changes.
fn close(downstream: &mut BTreeMap<Package, BTreeSet<Package>>) {
    loop {
        let previous = downstream.clone();
        for reached in downstream.values_mut() {
            for package in reached.clone() {
                if let Some(more) = previous.get(&package) {
                    reached.extend(more.iter().cloned());
                }
            }
        }
        if previous == *downstream {
            break;
        }
    }
}

impl Graph {
    fn read(root: &Path, commit: &Commit) -> Result<Self> {
        let files = git(root, &["ls-tree", "-r", "--name-only", &commit.0])?;
        let roots: BTreeSet<_> = files
            .lines()
            .filter_map(|file| {
                let path = Path::new(file);
                matches!(path.file_name()?.to_str()?, "Cargo.toml" | "lakefile.lean")
                    .then(|| Package(path.parent().expect("manifest parent").to_owned()))
            })
            .collect();
        let mut downstream: BTreeMap<_, BTreeSet<_>> = roots
            .iter()
            .map(|root| (root.clone(), BTreeSet::from([root.clone()])))
            .collect();
        // Lake's workspace dependencies are resolved by the same parser as verify.
        for package in &roots {
            let path = package.0.join("lakefile.lean");
            if files.lines().any(|file| Path::new(file) == path) {
                let source = git(root, &["show", &format!("{}:{}", commit.0, path.display())])?;
                let (requires, _) = super::requires(&source, root, &package.0, None);
                for required in requires {
                    downstream
                        .entry(Package(required))
                        .or_default()
                        .insert(package.clone());
                }
            }
        }
        for krate in Workspace::read(root)?.packages {
            let folder = krate
                .manifest_path
                .parent()
                .expect("manifest parent")
                .strip_prefix(root)
                .map_err(Error::other)?;
            let package = Package(folder.to_owned());
            for dependency in krate.dependencies {
                if let Some(path) = dependency
                    .path
                    .and_then(|path| path.strip_prefix(root).ok().map(Path::to_owned))
                {
                    downstream
                        .entry(Package(path))
                        .or_default()
                        .insert(package.clone());
                }
            }
            let verification = Package(folder.join("verification"));
            if roots.contains(&verification) {
                downstream.entry(package).or_default().insert(verification);
            }
        }
        close(&mut downstream);
        Ok(Self { roots, downstream })
    }

    fn ownership(&self, root: &Path, base: &Commit, commit: &Commit) -> Result<BTreeSet<Package>> {
        let files = git(
            root,
            &[
                "diff",
                "--name-only",
                "--no-renames",
                "-z",
                &format!("{}...{}", base.0, commit.0),
            ],
        )?;
        // Include added or deleted package boundaries at either end of the diff.
        let tree = git(root, &["ls-tree", "-r", "--name-only", &commit.0])?;
        let mut roots = self.roots.clone();
        for file in tree.lines() {
            let path = Path::new(file);
            if matches!(
                path.file_name().and_then(|name| name.to_str()),
                Some("Cargo.toml" | "lakefile.lean")
            ) {
                roots.insert(Package(path.parent().expect("manifest parent").to_owned()));
            }
        }
        Ok(files
            .split('\0')
            .filter(|file| !file.is_empty())
            .map(|file| {
                roots
                    .iter()
                    .filter(|package| Path::new(file).starts_with(&package.0))
                    .max_by_key(|package| package.0.components().count())
                    .cloned()
                    .unwrap_or(Package(PathBuf::new()))
            })
            .collect())
    }

    fn footprint(&self, ownership: &BTreeSet<Package>) -> BTreeSet<Package> {
        if ownership
            .iter()
            .any(|package| package.0.as_os_str().is_empty())
        {
            return self.roots.clone();
        }
        ownership
            .iter()
            .flat_map(|package| {
                self.downstream
                    .get(package)
                    .cloned()
                    .unwrap_or_else(|| BTreeSet::from([package.clone()]))
            })
            .collect()
    }
}

fn overlaps(one: &BTreeSet<Package>, other: &BTreeSet<Package>) -> bool {
    one.iter()
        .chain(other)
        .any(|package| package.0.as_os_str().is_empty())
        || !one.is_disjoint(other)
}

fn select(
    state: &State,
    graph: &Graph,
    ownership: &BTreeMap<String, BTreeSet<Package>>,
    budget: f64,
) -> Vec<String> {
    let mut selected = Vec::new();
    let mut claimed = BTreeSet::new();
    let mut footprint = BTreeSet::new();
    let mut anchor = None;
    for request in &state.requests {
        if request.state != RequestState::Queued {
            continue;
        }
        let owned = &ownership[&request.id];
        if !selected.is_empty() && overlaps(owned, &claimed) {
            continue;
        }
        let cost = graph.footprint(owned);
        let first = *anchor.get_or_insert_with(|| cost.len().max(1));
        let merged: BTreeSet<_> = footprint.union(&cost).cloned().collect();
        if !selected.is_empty()
            && (cost.len() > first * 2
                || cost.len() * 2 < first
                || count(merged.len()) > budget.max(count(first)))
        {
            continue;
        }
        selected.push(request.id.clone());
        claimed.extend(owned.iter().cloned());
        footprint = merged;
    }
    selected
}

fn split(batch: &Batch, failed: &BTreeSet<Package>) -> (Vec<String>, Vec<String>) {
    let mut implicated = Vec::new();
    let mut other = Vec::new();
    for id in &batch.requests {
        if batch.impact[id].iter().any(|owned| {
            failed
                .iter()
                .any(|broken| broken.0.starts_with(&owned.0) || owned.0.starts_with(&broken.0))
        }) {
            implicated.push(id.clone());
        } else {
            other.push(id.clone());
        }
    }
    if implicated.is_empty() || other.is_empty() {
        let middle = batch.requests.len() / 2;
        (
            batch.requests[..middle].to_vec(),
            batch.requests[middle..].to_vec(),
        )
    } else if other.first() == batch.requests.first() {
        (other, implicated)
    } else {
        (implicated, other)
    }
}

fn partition(state: &mut State, index: usize, batch: &Batch, failed: &BTreeSet<Package>) {
    let (one, two) = split(batch, failed);
    // Each half goes in at the same index, so the first half goes in last.
    for requests in [two, one] {
        let number = state.next();
        for request in &mut state.requests {
            if requests.contains(&request.id) {
                request.state = RequestState::Running(number);
            }
        }
        let ownership = batch
            .ownership
            .iter()
            .filter(|(id, _)| requests.contains(id))
            .map(|(id, owned)| (id.clone(), owned.clone()))
            .collect();
        let impact: BTreeMap<_, _> = batch
            .impact
            .iter()
            .filter(|(id, _)| requests.contains(id))
            .map(|(id, owned)| (id.clone(), owned.clone()))
            .collect();
        let footprint: BTreeSet<_> = impact
            .values()
            .flat_map(|packages| packages.iter().cloned())
            .collect();
        state.batches.insert(
            index,
            Batch {
                number,
                requests,
                ownership,
                impact,
                footprint: footprint.len().max(1),
                state: BatchState::Waiting,
                avoid: BTreeSet::new(),
                ..batch.clone()
            },
        );
    }
}

fn complete(state: &mut State, index: usize, receipt: Receipt, timestamp: u128) -> Result<String> {
    let batch = state.batches[index].clone();
    let BatchState::Running(attempt) = &batch.state else {
        return Err(Error::other("batch is not running"));
    };
    let performance = state.performance(attempt.machine, batch.footprint);
    let message = format!(
        "batch {} on {} after {:.2}s: {:?}",
        batch.number,
        attempt.machine.name(),
        receipt.seconds,
        receipt.result
    );
    if batch.requests.is_empty() {
        state.batches.remove(index);
        return Ok(message);
    }
    match receipt.result {
        Verification::Passed => {
            let per_package = receipt.seconds / count(batch.footprint.max(1));
            performance.seconds_per_package =
                per_package.mul_add(0.3, performance.seconds_per_package * 0.7);
            performance.budget += count(batch.footprint).sqrt();
            state.batches[index].state = BatchState::Verified {
                candidate: receipt
                    .candidate
                    .ok_or_else(|| Error::other("passing result has no candidate"))?,
                machine: attempt.machine,
            };
        }
        Verification::Infrastructure(_) => {
            performance.retry_after = timestamp + 30_000;
            state.batches[index].avoid.insert(attempt.machine);
            if state.batches[index].avoid.len() == 4 {
                state.batches[index].avoid.clear();
            }
            state.batches[index].state = BatchState::Waiting;
        }
        Verification::Failed(failed) => {
            performance.budget = (performance.budget / 2.0).max(1.0);
            state.batches.remove(index);
            if batch.requests.len() == 1 {
                state.finish(&batch.requests, Outcome::Failed, &message);
            } else {
                partition(state, index, &batch, &failed);
            }
        }
        Verification::Conflict(id) => {
            state.batches.remove(index);
            if batch.requests.len() == 1 {
                state.finish(&batch.requests, Outcome::Conflict, &message);
            } else {
                let failed = batch.ownership.get(&id).cloned().unwrap_or_default();
                partition(state, index, &batch, &failed);
            }
        }
    }
    Ok(message)
}

fn worker_executable() -> Result<PathBuf> {
    if cfg!(target_os = "linux") {
        Ok(PathBuf::from("/proc/self/exe"))
    } else {
        env::current_exe()
    }
}

fn launch(store: &Store, attempt: &Attempt) -> Result<()> {
    let path = store.attempt_path(attempt.number, "json");
    if !path.exists() {
        write_json(&path, attempt)?;
    }
    let log = OpenOptions::new()
        .append(true)
        .create(true)
        .open(store.attempt_path(attempt.number, "log"))?;
    let mut child = Command::new(worker_executable()?)
        .arg("ci-worker")
        .arg(attempt.number.to_string())
        .env("FICTIONET_CI_DIR", &store.directory)
        .stdin(Stdio::null())
        .stdout(log.try_clone()?)
        .stderr(log)
        .process_group(0)
        .spawn()?;
    thread::spawn(move || {
        let _ = child.wait();
    });
    Ok(())
}

fn resume(store: &Store, attempt: &Attempt) -> Result<()> {
    if store.attempt_path(attempt.number, "result").exists() {
        return Ok(());
    }
    let lease = match lock(&store.attempt_path(attempt.number, "lock"), false) {
        Ok(lease) => lease,
        Err(error) if error.kind() == io::ErrorKind::WouldBlock => return Ok(()),
        Err(error) => return Err(error),
    };
    if store.attempt_path(attempt.number, "begun").exists() {
        write_json(
            &store.attempt_path(attempt.number, "result"),
            &Receipt {
                candidate: None,
                result: Verification::Infrastructure(
                    "worker exited without a receipt; verification interruption recorded".into(),
                ),
                seconds: Duration::from_millis(
                    u64::try_from(now() - attempt.started).map_err(Error::other)?,
                )
                .as_secs_f64(),
            },
        )?;
        store.log(format!(
            "recover interrupted attempt {}, retaining its requests",
            attempt.number
        ))?;
        return Ok(());
    }
    drop(lease);
    launch(store, attempt)
}

fn server(store: &Store) -> Result<u8> {
    let _server = lock(&store.directory.join("lander.lock"), false)?;
    store.log(format!("server started, pid {}", std::process::id()))?;
    {
        let _guard = store.transaction()?;
        let state = store.load()?;
        // A duplicate worker waits on the attempt lease and consumes its durable
        // receipt. Existing verification is never interrupted on server restart.
        for batch in &state.batches {
            if let BatchState::Running(attempt) = &batch.state {
                resume(store, attempt)?;
            }
        }
    }
    let mut graph = None;
    loop {
        let tick = tick(store, &mut graph);
        if let Err(error) = tick {
            store.log(format!("server infrastructure: {error}; state retained"))?;
        }
        thread::sleep(Duration::from_secs(1));
    }
}

fn tick(store: &Store, cache: &mut Option<(Commit, Graph)>) -> Result<()> {
    let _guard = store.transaction()?;
    let mut state = store.load()?;
    import(store, &mut state)?;
    let base = resolve(&store.repository, "main")?;
    recover(store, &mut state, &base)?;
    for index in (0..state.batches.len()).rev() {
        if let BatchState::Running(attempt) = &state.batches[index].state {
            resume(store, attempt)?;
            let path = store.attempt_path(attempt.number, "result");
            if path.exists() {
                let message = complete(&mut state, index, read_json(&path)?, now())?;
                store.log(message)?;
            }
        }
    }
    store.save(&state)?;
    store.acknowledge(&state)?;
    land(store, &mut state, &mut Runner::default())?;
    schedule(store, &mut state, cache)
}

fn recover(store: &Store, state: &mut State, base: &Commit) -> Result<()> {
    // Recover the acknowledgement gap after a successful fast forward.
    for request in &mut state.requests {
        if matches!(
            request.state,
            RequestState::Held | RequestState::Finished { .. }
        ) || request.observed_main.as_ref() == Some(base)
        {
            continue;
        }
        if ancestor(&store.repository, &request.commit, base)? {
            request.state = RequestState::Finished {
                outcome: Outcome::Landed,
                message: format!("already on main at {}", base.0),
            };
        }
        request.observed_main = Some(base.clone());
    }
    for batch in &mut state.batches {
        batch.requests.retain(|id| {
            !state.requests.iter().any(|request| {
                request.id == *id && matches!(request.state, RequestState::Finished { .. })
            })
        });
    }
    // Keep running leases even when an externally landed commit is recovered.
    state.batches.retain(|batch| {
        !batch.requests.is_empty() || matches!(batch.state, BatchState::Running(_))
    });
    Ok(())
}

fn schedule(store: &Store, state: &mut State, cache: &mut Option<(Commit, Graph)>) -> Result<()> {
    let base = resolve(&store.repository, "main")?;
    if !has_work(state) {
        return store.save(state);
    }
    let mut machines = free_machines(state);
    if machines.is_empty() {
        return store.save(state);
    }
    if cache.as_ref().is_none_or(|(known, _)| *known != base) {
        *cache = Some((base.clone(), Graph::read(&store.repository, &base)?));
    }
    let graph = &cache.as_ref().expect("graph").1;
    let mut ownership = BTreeMap::new();
    for request in &state.requests {
        if request.state == RequestState::Queued {
            ownership.insert(
                request.id.clone(),
                graph.ownership(&store.repository, &base, &request.commit)?,
            );
        }
    }
    machines.sort_by(|one, two| {
        let one = state
            .performance(*one, graph.roots.len())
            .seconds_per_package;
        let two = state
            .performance(*two, graph.roots.len())
            .seconds_per_package;
        one.total_cmp(&two)
    });
    for machine in machines {
        if state.performance(machine, graph.roots.len()).retry_after > now() {
            continue;
        }
        let waiting = state.batches.iter().position(|batch| {
            matches!(batch.state, BatchState::Waiting) && !batch.avoid.contains(&machine)
                || matches!(batch.state, BatchState::Reverify { machine: preferred, .. } if preferred == machine)
        });
        let Some(index) = waiting.or_else(|| form_batch(state, graph, &ownership, &base, machine))
        else {
            continue;
        };
        dispatch(store, state, index, machine)?;
    }
    store.save(state)
}

/// Whether a request is queued or a batch waits to be verified.
fn has_work(state: &State) -> bool {
    state
        .requests
        .iter()
        .any(|request| request.state == RequestState::Queued)
        || state.batches.iter().any(|batch| {
            matches!(
                batch.state,
                BatchState::Waiting | BatchState::Reverify { .. }
            )
        })
}

/// The machines that run no attempt now.
fn free_machines(state: &State) -> Vec<Machine> {
    let mut machines = vec![
        Machine::Mac,
        Machine::Local,
        Machine::E2b(0),
        Machine::E2b(1),
    ];
    machines.retain(|machine| !state.batches.iter().any(|batch| matches!(&batch.state, BatchState::Running(attempt) if attempt.machine == *machine)));
    machines
}

/// Forms a new waiting batch from the queued requests that `select` picks
/// within the machine's budget, and returns its index. `None` if it picks
/// none.
fn form_batch(
    state: &mut State,
    graph: &Graph,
    ownership: &BTreeMap<String, BTreeSet<Package>>,
    base: &Commit,
    machine: Machine,
) -> Option<usize> {
    let budget = state.performance(machine, graph.roots.len()).budget;
    let ids = select(state, graph, ownership, budget);
    if ids.is_empty() {
        return None;
    }
    let number = state.next();
    let mut owned = BTreeMap::new();
    let mut impact = BTreeMap::new();
    let mut footprint = BTreeSet::new();
    for request in &mut state.requests {
        if ids.contains(&request.id) {
            request.state = RequestState::Running(number);
            footprint.extend(graph.footprint(&ownership[&request.id]));
            impact.insert(request.id.clone(), graph.footprint(&ownership[&request.id]));
            owned.insert(request.id.clone(), ownership[&request.id].clone());
        }
    }
    state.batches.push(Batch {
        number,
        requests: ids,
        ownership: owned,
        impact,
        footprint: footprint.len().max(1),
        base: base.clone(),
        state: BatchState::Waiting,
        avoid: BTreeSet::new(),
    });
    Some(state.batches.len() - 1)
}

/// Starts a new attempt at the batch on the machine. The attempt is saved
/// before its worker starts; a worker that cannot start leaves an
/// infrastructure receipt.
fn dispatch(store: &Store, state: &mut State, index: usize, machine: Machine) -> Result<()> {
    let number = state.next();
    let batch = &state.batches[index];
    let candidate = match &batch.state {
        BatchState::Reverify { candidate, .. } => Some(candidate.clone()),
        _ => None,
    };
    let attempt = Attempt {
        number,
        batch: batch.number,
        machine,
        base: batch.base.clone(),
        commits: batch
            .requests
            .iter()
            .map(|id| state.request(id).commit.clone())
            .collect(),
        targets: batch
            .requests
            .iter()
            .flat_map(|id| state.request(id).targets.iter().cloned())
            .collect(),
        candidate,
        started: now(),
    };
    state.batches[index].state = BatchState::Running(attempt.clone());
    store.save(state)?;
    store.log(format!(
        "dispatch batch {} attempt {number} on {}, {} requests footprint {}",
        state.batches[index].number,
        machine.name(),
        state.batches[index].requests.len(),
        state.batches[index].footprint
    ))?;
    if let Err(error) = launch(store, &attempt) {
        write_json(
            &store.attempt_path(number, "result"),
            &Receipt {
                candidate: None,
                result: Verification::Infrastructure(error.to_string()),
                seconds: 0.0,
            },
        )?;
    }
    Ok(())
}

fn land(store: &Store, state: &mut State, backend: &mut impl Backend) -> Result<()> {
    loop {
        let Some(batch) = state.batches.first().cloned() else {
            return Ok(());
        };
        let BatchState::Verified { candidate, machine } = &batch.state else {
            return Ok(());
        };
        let _landing = lock(
            &store
                .directory
                .parent()
                .expect("work directory")
                .join("main.lock"),
            true,
        )?;
        let main = backend.main(store)?;
        if main != batch.base {
            let warm = match machine {
                Machine::E2b(_) => Machine::Mac,
                other => *other,
            };
            state.batches[0].base = main;
            // Keep the candidate for the same warm backend; it merges new main.
            state.batches[0].state = BatchState::Reverify {
                candidate: candidate.clone(),
                machine: warm,
            };
            store.save(state)?;
            store.log(format!(
                "main moved; batch {} merges main and re-verifies warm on {}",
                batch.number,
                warm.name()
            ))?;
            return Ok(());
        }
        backend.land(store, candidate)?;
        let message = format!(
            "landed batch {} at {} on {}",
            batch.number,
            candidate.0,
            machine.name()
        );
        state.finish(&batch.requests, Outcome::Landed, &message);
        state.batches.remove(0);
        store.save(state)?;
        store.acknowledge(state)?;
        store.log(message)?;
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    pub(super) struct Fixture {
        pub(super) store: Store,
        root: PathBuf,
    }

    impl Fixture {
        pub(super) fn new() -> Result<Self> {
            static NEXT: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);
            let target = env::var_os("CARGO_TARGET_DIR").map_or_else(
                || PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../target"),
                PathBuf::from,
            );
            let root = target.join(format!(
                "ci-test-{}-{}-{}",
                std::process::id(),
                now(),
                NEXT.fetch_add(1, std::sync::atomic::Ordering::Relaxed)
            ));
            fs::create_dir(&root)?;
            let store = Store {
                directory: root.join("land"),
                repository: root.join("repository"),
            };
            fs::create_dir_all(store.directory.join("ci/attempts"))?;
            fs::create_dir_all(store.directory.join("done"))?;
            fs::create_dir_all(&store.repository)?;
            Ok(Self { store, root })
        }

        fn initialize(&self) -> Result<()> {
            git(&self.store.repository, &["init", "-q", "-b", "main"])?;
            git(
                &self.store.repository,
                &["config", "user.name", "Fictionet"],
            )?;
            git(
                &self.store.repository,
                &["config", "user.email", "tests@example.invalid"],
            )?;
            Ok(())
        }

        fn write(&self, file: &str, contents: &str) -> Result<()> {
            let path = self.store.repository.join(file);
            fs::create_dir_all(path.parent().expect("parent"))?;
            fs::write(path, contents)
        }

        fn commit(&self) -> Result<Commit> {
            let message = self.root.join("commit-message");
            fs::write(&message, "Change fixture sources\n")?;
            git(&self.store.repository, &["add", "--all"])?;
            git(
                &self.store.repository,
                &["commit", "-q", "-F", message.to_str().expect("path")],
            )?;
            resolve(&self.store.repository, "HEAD")
        }
    }

    impl Drop for Fixture {
        fn drop(&mut self) {
            let _ = fs::remove_dir_all(&self.root);
        }
    }

    pub(super) fn commit(value: usize) -> Commit {
        Commit(format!("{value:040x}"))
    }

    #[test]
    fn an_interrupted_atomic_write_can_be_retried() -> Result<()> {
        let fixture = Fixture::new()?;
        let path = fixture.store.directory.join("ci/state.json");
        fs::create_dir(&path)?;
        fs::write(path.join("occupied"), "retained")?;
        assert!(fixture.store.save(&State::default()).is_err());
        assert_eq!(fs::read_to_string(path.join("occupied"))?, "retained");
        fs::remove_dir_all(&path)?;
        let state = state(2);
        fixture.store.save(&state)?;
        assert_eq!(fixture.store.load()?.requests.len(), 2);
        Ok(())
    }

    #[test]
    #[cfg(target_os = "linux")]
    fn workers_still_start_after_the_cargo_binary_is_replaced() -> Result<()> {
        if env::var_os("FICTIONET_CI_TEST_EXECUTABLE").is_some() {
            fs::remove_file(env::current_exe()?)?;
            assert!(
                Command::new(worker_executable()?)
                    .arg("--list")
                    .status()?
                    .success()
            );
            return Ok(());
        }
        let fixture = Fixture::new()?;
        let executable = fixture.root.join("xtask");
        fs::hard_link(env::current_exe()?, &executable)?;
        let output = Command::new(executable)
            .args([
                "--exact",
                "ci::tests::workers_still_start_after_the_cargo_binary_is_replaced",
            ])
            .env("FICTIONET_CI_TEST_EXECUTABLE", "1")
            .output()?;
        assert!(
            output.status.success(),
            "{}{}",
            String::from_utf8_lossy(&output.stdout),
            String::from_utf8_lossy(&output.stderr)
        );
        Ok(())
    }
    fn package(value: usize) -> Package {
        Package(PathBuf::from(format!("package-{value}")))
    }

    pub(super) fn state(count: usize) -> State {
        let requests: Vec<_> = (0..count)
            .map(|index| Request {
                id: format!("request-{index}"),
                commit: commit(index + 10),
                reference: format!("branch-{index}"),
                targets: BTreeSet::new(),
                submitted: index as u128,
                state: RequestState::Running(1),
                legacy: None,
                observed_main: None,
            })
            .collect();
        let batch = Batch {
            number: 1,
            requests: requests.iter().map(|request| request.id.clone()).collect(),
            ownership: requests
                .iter()
                .enumerate()
                .map(|(index, request)| (request.id.clone(), BTreeSet::from([package(index)])))
                .collect(),
            impact: requests
                .iter()
                .enumerate()
                .map(|(index, request)| (request.id.clone(), BTreeSet::from([package(index)])))
                .collect(),
            footprint: count,
            base: commit(1),
            avoid: BTreeSet::new(),
            state: BatchState::Running(Attempt {
                number: 2,
                batch: 1,
                machine: Machine::Mac,
                base: commit(1),
                commits: requests
                    .iter()
                    .map(|request| request.commit.clone())
                    .collect(),
                targets: BTreeSet::new(),
                candidate: None,
                started: now(),
            }),
        };
        State {
            requests,
            batches: vec![batch],
            sequence: 2,
            history: Vec::new(),
        }
    }

    pub(super) struct Fake {
        pub(super) head: Commit,
        pub(super) calls: usize,
        pub(super) verification: Verification,
        pub(super) landed: Vec<Commit>,
    }

    impl Backend for Fake {
        fn main(&mut self, _: &Store) -> Result<Commit> {
            Ok(self.head.clone())
        }
        fn land(&mut self, _: &Store, candidate: &Commit) -> Result<()> {
            self.head = candidate.clone();
            self.landed.push(candidate.clone());
            Ok(())
        }
        fn verify(&mut self, _: &Store, _: &Attempt) -> Result<Receipt> {
            self.calls += 1;
            Ok(Receipt {
                candidate: Some(commit(100 + self.calls)),
                result: self.verification.clone(),
                seconds: 2.0,
            })
        }
    }

    fn pass(state: &mut State, index: usize, candidate: Commit) -> Result<()> {
        complete(
            state,
            index,
            Receipt {
                candidate: Some(candidate),
                result: Verification::Passed,
                seconds: 4.0,
            },
            now(),
        )?;
        Ok(())
    }

    #[test]
    fn a_middle_failure_splits_by_package_and_preserves_the_other_requests() -> Result<()> {
        let mut state = state(6);
        let fixture = Fixture::new()?;
        let mut backend = Fake {
            head: commit(1),
            calls: 0,
            verification: Verification::Failed(BTreeSet::from([package(3)])),
            landed: Vec::new(),
        };
        let BatchState::Running(attempt) = &state.batches[0].state else {
            panic!("running");
        };
        let receipt = backend.verify(&fixture.store, attempt)?;
        complete(&mut state, 0, receipt, now())?;
        assert_eq!(state.batches.len(), 2);
        assert_eq!(state.batches[1].requests, ["request-3"]);
        assert_eq!(state.batches[0].requests.len(), 5);
        assert_eq!(state.batches[0].requests[0], "request-0");
        assert!(
            state
                .requests
                .iter()
                .all(|request| matches!(request.state, RequestState::Running(_)))
        );
        assert!(
            state
                .batches
                .iter()
                .all(|batch| matches!(batch.state, BatchState::Waiting))
        );
        Ok(())
    }

    #[test]
    fn an_unattributed_failure_bisects_instead_of_making_a_solo_queue() -> Result<()> {
        let mut state = state(8);
        complete(
            &mut state,
            0,
            Receipt {
                candidate: None,
                result: Verification::Failed(BTreeSet::new()),
                seconds: 1.0,
            },
            now(),
        )?;
        assert_eq!(
            state
                .batches
                .iter()
                .map(|batch| batch.requests.len())
                .collect::<Vec<_>>(),
            [4, 4]
        );
        assert!(
            state
                .batches
                .iter()
                .all(|batch| matches!(batch.state, BatchState::Waiting))
        );
        Ok(())
    }

    #[test]
    fn machine_failure_keeps_requests_and_changes_the_backend() -> Result<()> {
        let mut state = state(3);
        complete(
            &mut state,
            0,
            Receipt {
                candidate: None,
                result: Verification::Infrastructure("disk full".into()),
                seconds: 1.0,
            },
            100,
        )?;
        assert!(matches!(state.batches[0].state, BatchState::Waiting));
        assert_eq!(state.batches[0].avoid, BTreeSet::from([Machine::Mac]));
        assert!(
            state
                .requests
                .iter()
                .all(|request| matches!(request.state, RequestState::Running(_)))
        );
        assert_eq!(state.history[0].retry_after, 30_100);
        Ok(())
    }

    #[test]
    fn an_active_verification_survives_server_recovery() -> Result<()> {
        let fixture = Fixture::new()?;
        let state = state(2);
        fixture.store.save(&state)?;
        let BatchState::Running(attempt) = &state.batches[0].state else {
            panic!("running");
        };
        write_json(&fixture.store.attempt_path(attempt.number, "json"), attempt)?;
        write_json(&fixture.store.attempt_path(attempt.number, "begun"), &now())?;
        let lease = lock(&fixture.store.attempt_path(attempt.number, "lock"), false)?;
        let restarted = fixture.store.load()?;
        let BatchState::Running(adopted) = &restarted.batches[0].state else {
            panic!("running");
        };
        resume(&fixture.store, adopted)?;
        assert!(
            !fixture
                .store
                .attempt_path(adopted.number, "result")
                .exists()
        );
        drop(lease);
        resume(&fixture.store, adopted)?;
        let receipt: Receipt = read_json(&fixture.store.attempt_path(adopted.number, "result"))?;
        assert!(matches!(receipt.result, Verification::Infrastructure(_)));
        assert_eq!(fixture.store.load()?.requests.len(), 2);
        Ok(())
    }

    #[test]
    fn main_moving_requires_a_warm_merge_and_another_verification() -> Result<()> {
        let fixture = Fixture::new()?;
        let mut state = state(2);
        pass(&mut state, 0, commit(30))?;
        let mut backend = Fake {
            head: commit(2),
            calls: 0,
            verification: Verification::Passed,
            landed: Vec::new(),
        };
        land(&fixture.store, &mut state, &mut backend)?;
        assert_eq!(backend.landed, [] as [Commit; 0]);
        assert_eq!(state.batches[0].base, commit(2));
        assert!(
            matches!(&state.batches[0].state, BatchState::Reverify { candidate, machine: Machine::Mac } if *candidate == commit(30))
        );
        assert!(
            state
                .requests
                .iter()
                .all(|request| matches!(request.state, RequestState::Running(_)))
        );
        Ok(())
    }

    #[test]
    fn verified_batches_wait_for_their_predecessor_and_land_only_once() -> Result<()> {
        let fixture = Fixture::new()?;
        let mut state = state(4);
        complete(
            &mut state,
            0,
            Receipt {
                candidate: None,
                result: Verification::Failed(BTreeSet::new()),
                seconds: 1.0,
            },
            now(),
        )?;
        let mut backend = Fake {
            head: commit(1),
            calls: 0,
            verification: Verification::Passed,
            landed: Vec::new(),
        };
        state.batches[1].state = BatchState::Verified {
            candidate: commit(31),
            machine: Machine::E2b(0),
        };
        land(&fixture.store, &mut state, &mut backend)?;
        assert_eq!(backend.landed, [] as [Commit; 0]);
        state.batches[0].state = BatchState::Verified {
            candidate: commit(30),
            machine: Machine::Mac,
        };
        land(&fixture.store, &mut state, &mut backend)?;
        assert_eq!(backend.landed, [commit(30)]);
        assert!(matches!(
            state.batches[0].state,
            BatchState::Reverify { .. }
        ));
        let mut recovered = fixture.store.load()?;
        land(&fixture.store, &mut recovered, &mut backend)?;
        assert_eq!(backend.landed, [commit(30)]);
        assert_eq!(
            fs::read_to_string(fixture.store.directory.join("done/request-0.result"))?
                .lines()
                .next(),
            Some("LANDED")
        );
        Ok(())
    }

    #[test]
    fn batch_size_grows_without_a_request_cap_and_separates_heavy_rebuilds() {
        let mut state = state(40);
        for request in &mut state.requests {
            request.state = RequestState::Queued;
        }
        let ownership = state.batches[0].ownership.clone();
        let roots: BTreeSet<_> = (0..40).map(package).collect();
        let mut graph = Graph {
            roots: roots.clone(),
            downstream: roots
                .iter()
                .map(|package| (package.clone(), BTreeSet::from([package.clone()])))
                .collect(),
        };
        assert_eq!(select(&state, &graph, &ownership, 1000.0).len(), 40);
        graph.downstream.insert(package(1), roots);
        let selected = select(&state, &graph, &ownership, 1000.0);
        assert_eq!(selected.len(), 39);
        assert!(!selected.contains(&"request-1".into()));
        assert_eq!(selected[0], "request-0");
        state.requests.remove(0);
        assert_eq!(select(&state, &graph, &ownership, 1000.0), ["request-1"]);
    }

    #[test]
    fn packages_in_one_batch_are_disjoint_and_global_changes_are_exclusive() {
        let mut state = state(4);
        for request in &mut state.requests {
            request.state = RequestState::Queued;
        }
        let mut ownership = state.batches[0].ownership.clone();
        ownership.insert("request-1".into(), BTreeSet::from([package(0)]));
        ownership.insert(
            "request-2".into(),
            BTreeSet::from([Package(PathBuf::new())]),
        );
        assert_eq!(
            select(&state, &Graph::default(), &ownership, 1000.0),
            ["request-0", "request-3"]
        );
    }

    #[test]
    fn successful_batches_increase_the_budget_and_failures_reduce_it() -> Result<()> {
        let mut state = state(4);
        let initial = state.performance(Machine::Mac, 4).budget;
        pass(&mut state, 0, commit(30))?;
        assert!(state.history[0].budget > initial);
        let grown = state.history[0].budget;
        let mut failed = self::state(4);
        failed.history = state.history;
        complete(
            &mut failed,
            0,
            Receipt {
                candidate: None,
                result: Verification::Failed(BTreeSet::new()),
                seconds: 2.0,
            },
            now(),
        )?;
        assert!(failed.history[0].budget < grown);
        Ok(())
    }

    #[test]
    fn ownership_uses_the_three_dot_diff_and_the_deepest_manifest() -> Result<()> {
        let fixture = Fixture::new()?;
        fixture.initialize()?;
        for (file, contents) in [
            ("alpha/Cargo.toml", "[package]\nname = \"alpha\"\n"),
            ("alpha/proofs/lakefile.lean", "package Alpha\n"),
            ("alpha/proofs/Spec.lean", "def value := 1\n"),
            ("beta/Cargo.toml", "[package]\nname = \"beta\"\n"),
            ("beta/src/lib.rs", "pub fn value() {}\n"),
        ] {
            fixture.write(file, contents)?;
        }
        let base = fixture.commit()?;
        git(
            &fixture.store.repository,
            &["checkout", "-q", "-b", "candidate"],
        )?;
        fixture.write("alpha/proofs/Spec.lean", "def value := 2\n")?;
        fixture.write("alpha/proofs/nested/lakefile.lean", "package Nested\n")?;
        fixture.write("alpha/proofs/nested/New.lean", "def value := 3\n")?;
        let candidate = fixture.commit()?;
        git(&fixture.store.repository, &["checkout", "-q", "main"])?;
        fixture.write("beta/src/lib.rs", "pub fn value() { assert!(true); }\n")?;
        let main = fixture.commit()?;
        let graph = Graph {
            roots: ["alpha", "alpha/proofs", "beta"]
                .into_iter()
                .map(|folder| Package(PathBuf::from(folder)))
                .collect(),
            downstream: BTreeMap::new(),
        };
        let owned = graph.ownership(&fixture.store.repository, &main, &candidate)?;
        assert_eq!(
            owned,
            ["alpha/proofs", "alpha/proofs/nested"]
                .into_iter()
                .map(|folder| Package(PathBuf::from(folder)))
                .collect()
        );
        assert!(ancestor(&fixture.store.repository, &base, &candidate)?);
        Ok(())
    }

    #[test]
    fn legacy_requests_are_pinned_imported_once_and_kept_parked() -> Result<()> {
        let fixture = Fixture::new()?;
        fixture.initialize()?;
        fixture.write("source.rs", "pub fn value() {}\n")?;
        let commit = fixture.commit()?;
        fs::create_dir_all(fixture.store.directory.join("queue"))?;
        for name in ["request-active.req", "request-parked.hold"] {
            fs::write(
                fixture.store.directory.join("queue").join(name),
                format!("ref=main\nsha={}\ncrates=xtask\nlake=\n", commit.0),
            )?;
        }
        let mut state = State::default();
        import(&fixture.store, &mut state)?;
        fixture.store.save(&state)?;
        let mut restarted = fixture.store.load()?;
        import(&fixture.store, &mut restarted)?;
        assert_eq!(restarted.requests.len(), 2);
        assert_eq!(
            restarted.request("request-parked").state,
            RequestState::Held
        );
        recover(&fixture.store, &mut restarted, &commit)?;
        assert!(matches!(
            restarted.request("request-active").state,
            RequestState::Finished {
                outcome: Outcome::Landed,
                ..
            }
        ));
        assert_eq!(
            restarted.request("request-parked").state,
            RequestState::Held
        );
        fixture.store.save(&restarted)?;
        fixture.store.acknowledge(&restarted)?;
        assert!(
            !fixture
                .store
                .directory
                .join("queue/request-active.req")
                .exists()
        );
        assert!(
            fixture
                .store
                .directory
                .join("queue/request-parked.hold")
                .exists()
        );
        assert_eq!(
            resolve(&fixture.store.repository, "refs/ci/requests/request-parked")?,
            commit
        );
        Ok(())
    }

    #[test]
    fn landing_before_a_crash_is_acknowledged_without_landing_again() -> Result<()> {
        let fixture = Fixture::new()?;
        fixture.initialize()?;
        fixture.write("source.rs", "pub fn value() {}\n")?;
        let main = fixture.commit()?;
        let mut state = state(1);
        state.requests[0].commit = main.clone();
        fixture.store.save(&state)?;
        let mut restarted = fixture.store.load()?;
        recover(&fixture.store, &mut restarted, &main)?;
        fixture.store.save(&restarted)?;
        fixture.store.acknowledge(&restarted)?;
        complete(
            &mut restarted,
            0,
            Receipt {
                candidate: None,
                result: Verification::Failed(BTreeSet::new()),
                seconds: 1.0,
            },
            now(),
        )?;
        assert!(restarted.batches.is_empty());
        assert!(matches!(
            restarted.requests[0].state,
            RequestState::Finished {
                outcome: Outcome::Landed,
                ..
            }
        ));
        Ok(())
    }

    #[test]
    fn failed_downstream_packages_identify_the_requests_that_rebuild_them() {
        let mut state = state(4);
        let consumer = Package(PathBuf::from("consumer/verification"));
        state.batches[0]
            .impact
            .get_mut("request-2")
            .expect("request")
            .insert(consumer.clone());
        let (one, two) = split(&state.batches[0], &BTreeSet::from([consumer]));
        assert_eq!(one, ["request-0", "request-1", "request-3"]);
        assert_eq!(two, ["request-2"]);
    }

    #[test]
    fn rebuild_cost_includes_rust_and_lean_consumers_in_the_workspace() -> Result<()> {
        let root = Path::new(env!("CARGO_MANIFEST_DIR"))
            .parent()
            .expect("workspace");
        let graph = Graph::read(root, &resolve(root, "HEAD")?)?;
        let reached = graph.footprint(&BTreeSet::from([Package(PathBuf::from("core"))]));
        for folder in [
            "codec",
            "protocols/udp",
            "protocols/udp/verification",
            "engines/udp/verification",
        ] {
            assert!(
                reached.contains(&Package(PathBuf::from(folder))),
                "missing rebuild consumer {folder}"
            );
        }
        assert_eq!(
            graph.footprint(&BTreeSet::from([Package(PathBuf::from("xtask"))])),
            BTreeSet::from([Package(PathBuf::from("xtask"))])
        );
        Ok(())
    }

    #[test]
    fn an_existing_legacy_failure_is_not_resubmitted_during_import() -> Result<()> {
        let fixture = Fixture::new()?;
        fixture.initialize()?;
        fixture.write("source.rs", "pub fn value() {}\n")?;
        let commit = fixture.commit()?;
        fs::create_dir_all(fixture.store.directory.join("queue"))?;
        fs::write(
            fixture.store.directory.join("queue/request-completed.req"),
            format!("ref=main\nsha={}\ncrates=xtask\nlake=\n", commit.0),
        )?;
        fs::write(
            fixture
                .store
                .directory
                .join("done/request-completed.result"),
            "FAILED\ncompleted before the previous lander stopped\n",
        )?;
        let mut state = State::default();
        import(&fixture.store, &mut state)?;
        recover(&fixture.store, &mut state, &commit)?;
        assert!(matches!(
            state.request("request-completed").state,
            RequestState::Finished {
                outcome: Outcome::Failed,
                ..
            }
        ));
        Ok(())
    }

    #[test]
    #[cfg(target_os = "linux")]
    fn the_server_lock_excludes_the_legacy_lander_too() -> Result<()> {
        let fixture = Fixture::new()?;
        let path = fixture.store.directory.join("lander.lock");
        let lease = lock(&path, false)?;
        assert!(
            !Command::new("flock")
                .arg("-n")
                .arg(&path)
                .arg("true")
                .status()?
                .success()
        );
        assert!(lock(&path, false).is_err());
        drop(lease);
        assert!(
            Command::new("flock")
                .arg("-n")
                .arg(&path)
                .arg("true")
                .status()?
                .success()
        );
        Ok(())
    }
}
