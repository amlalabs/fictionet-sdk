//! `cargo xtask update-pin`: sets the pins of RFC acceptance theorems again,
//! when the reason given fits what changed, and commits them.
//!
//! `#rfc_acceptance` refuses a theorem whose pin is not the hash of its
//! current section in the acceptance file's manifest (`<Module>.pins`, see
//! `tools/lean/acceptance/RfcPins.lean`), naming the constants that changed.
//! This command builds the package with `RFC_ACCEPTANCE_RECORD` set, so each
//! refused pin is written down with its current section and what changed,
//! checks the reason against each change it is asked for, then rewrites the
//! pins and the manifests and commits them, the changes in the message.

use std::collections::{BTreeMap, BTreeSet};
use std::ffi::OsString;
use std::fmt::Write as _;
use std::fs;
use std::io::{self, Error, ErrorKind, Write};
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};

use serde::Deserialize;

/// The text `--help` prints.
pub const USAGE: &str = "cargo xtask update-pin <theorem|library>... --reason <ruling:#N|refactor|native> [--refactor-base <worktree>]\n\
        Set the pins of RFC acceptance theorems again: each theorem named (its full name or its\n\
        last components), or every refused pin of a library's acceptance files, one per root (the library or\n\
        its <library>Acceptance). It builds the package, then, for each refused pin, checks that the\n\
        reason fits what changed since the manifest's section: ruling:#N (an owner ruling, issue\n\
        N) fits any change; native (a fix of the Rust) refuses a change to an RFC spec constant;\n\
        refactor refuses that and a change to the statement. With --refactor-base, it also compares\n\
        compiler-generated match auxiliaries against the accepted pins from a clean, built ancestor\n\
        using the same checker and toolchain. A pin with no recorded section to\n\
        compare with is refused for all but ruling:#N, unless it is new ((pin := 0)). Only when\n\
        every one fits does it rewrite the pins and the manifests (<Module>.pins beside each\n\
        acceptance file) and commit them, with what changed in the message. For a library, it\n\
        also drops each manifest section whose theorem its acceptance file no longer checks\n\
        (a stale section fails the build until then). The worktree must\n\
        have no uncommitted changes to tracked files. Needs CARGO_TARGET_DIR; its build log is\n\
        $CARGO_TARGET_DIR/update-pin/lake-build.log.";

/// Why a pin is set again.
#[derive(Clone, Debug)]
enum Reason {
    /// A decision, by the number of the issue that records it: any change.
    Ruling(u64),
    /// A refactor: neither the statement nor an RFC spec constant changed.
    Refactor,
    /// A fix of the Rust: no RFC spec constant changed.
    Native,
}

impl Reason {
    fn parse(text: &str) -> Option<Self> {
        match text {
            "refactor" => Some(Self::Refactor),
            "native" => Some(Self::Native),
            _ => text
                .strip_prefix("ruling:#")
                .filter(|number| !number.is_empty() && number.bytes().all(|b| b.is_ascii_digit()))
                .and_then(|number| number.parse().ok())
                .map(Self::Ruling),
        }
    }

    fn shown(&self) -> String {
        match self {
            Self::Ruling(number) => format!("ruling:#{number}"),
            Self::Refactor => "refactor".to_owned(),
            Self::Native => "native".to_owned(),
        }
    }

    /// Why this reason does not fit a change, if it does not.
    const fn misfit(&self, change: Change) -> Option<&'static str> {
        match (self, change) {
            (Self::Ruling(_), _)
            | (_, Change::New | Change::Other)
            | (Self::Native, Change::Statement) => None,
            (_, Change::Unknown) => Some(
                "what changed is unknown (no recorded section matches the pin); only ruling:#N fits",
            ),
            (_, Change::Spec) => Some("an RFC spec constant changed, which only a ruling does"),
            (Self::Refactor, Change::Statement) => {
                Some("the statement changed, which a refactor does not")
            }
        }
    }
}

/// The largest change under a refused pin, as `#rfc_acceptance` judged it
/// against the manifest's section (`RfcPins.examine`).
#[derive(Clone, Copy, Debug, Deserialize)]
#[serde(rename_all = "snake_case")]
enum Change {
    /// No pin yet: `(pin := 0)` and no section recorded.
    New,
    /// No recorded section is the one pinned, so what changed is unknown.
    Unknown,
    /// An RFC spec constant was added, removed or changed.
    Spec,
    /// The statement changed, and no RFC spec constant.
    Statement,
    /// Only the framework's constants or where constants live, or only the
    /// manifest.
    Other,
}

/// What `#rfc_acceptance` wrote about one refused pin (`RfcPins.record`).
#[derive(Debug, Deserialize)]
struct Finding {
    theorem: String,
    /// The acceptance file (real path).
    file: PathBuf,
    /// The byte range of the pinned number in the file.
    pin_start: usize,
    pin_stop: usize,
    pinned: u64,
    pin: u64,
    section: String,
    changes: Vec<String>,
    change: Change,
    comparison: Option<String>,
}

#[derive(Deserialize)]
struct RefactorSnapshot {
    theorem: String,
    pin: u64,
    section: String,
    comparison: String,
}

struct PinRequest {
    targets: Vec<String>,
    reason: Reason,
    refactor_base: Option<PathBuf>,
}

/// The targets and the reason of the command line.
fn arguments(arguments: impl Iterator<Item = OsString>) -> io::Result<Option<PinRequest>> {
    let mut targets = Vec::new();
    let mut reason = None;
    let mut refactor_base = None;
    let mut arguments = arguments;
    while let Some(argument) = arguments.next() {
        match argument.to_str() {
            Some("--help" | "-h") => return Ok(None),
            Some("--reason") if reason.is_none() => {
                let text = arguments.next().unwrap_or_default();
                let text = text.to_string_lossy();
                reason = Some(Reason::parse(&text).ok_or_else(|| {
                    Error::other(format!(
                        "--reason {text}: expected ruling:#N, refactor or native"
                    ))
                })?);
            }
            Some("--refactor-base") if refactor_base.is_none() => {
                refactor_base =
                    Some(PathBuf::from(arguments.next().ok_or_else(|| {
                        Error::other("--refactor-base requires a worktree path")
                    })?));
            }
            Some(target) if !target.starts_with('-') => targets.push(target.to_owned()),
            _ => {
                return Err(Error::other(format!(
                    "unexpected {}; use --help for usage",
                    argument.to_string_lossy()
                )));
            }
        }
    }
    let reason =
        reason.ok_or_else(|| Error::other("--reason <ruling:#N|refactor|native> is required"))?;
    if targets.is_empty() {
        return Err(Error::other(
            "name a theorem or a library; use --help for usage",
        ));
    }
    if refactor_base.is_some() && !matches!(reason, Reason::Refactor) {
        return Err(Error::other("--refactor-base requires --reason refactor"));
    }
    Ok(Some(PinRequest {
        targets,
        reason,
        refactor_base,
    }))
}

/// `cargo xtask update-pin`, with the arguments after the subcommand.
pub fn command(root: &Path, arguments: impl Iterator<Item = OsString>) -> io::Result<()> {
    let Some(PinRequest {
        targets,
        reason,
        refactor_base,
    }) = self::arguments(arguments)?
    else {
        return writeln!(io::stdout().lock(), "{USAGE}");
    };
    if !crate::git(root, &["status", "--porcelain", "--untracked-files=no"])?.is_empty() {
        return Err(Error::other(
            "the worktree has uncommitted changes; update-pin commits only the pins it sets",
        ));
    }
    let root = fs::canonicalize(root)?;
    let baseline = refactor_base
        .map(|path| RefactorBase::new(&root, &path))
        .transpose()?;
    let folder = fresh_records_dir()?;
    // Lean stops a file at 100 errors, so a file with more refused pins
    // takes more than one round; each round sets what the last one found.
    let mut done: Vec<Finding> = Vec::new();
    let mut written = BTreeSet::new();
    let mut matched = vec![false; targets.len()];
    let mut stale: Stale = BTreeMap::new();
    for round in 1.. {
        let records = folder.join(format!("records-{round}"));
        let log = folder.join(format!("lake-build-{round}.log"));
        build(&root, &records, &log, baseline.is_some())?;
        choose_stale(
            &root,
            &targets,
            &read_stale(&records)?,
            &mut matched,
            &mut stale,
        )?;
        let mut found = choose(&root, &targets, read_findings(&records)?, &mut matched)?;
        if found.is_empty() {
            break;
        }
        if let Some(base) = &baseline
            && let Err(error) = base.compare(&root, &folder, &mut found)
        {
            restore(&root, &written)?;
            return Err(error);
        }
        if let Some(failure) = refusal(&reason, &found, &done, &log) {
            restore(&root, &written)?;
            return Err(Error::other(format!("{failure}\nnothing was changed")));
        }
        written.extend(rewrite(&root, &found)?);
        done.extend(found);
    }
    let unmatched: Vec<&str> = targets
        .iter()
        .zip(&matched)
        .filter_map(|(target, matched)| (!matched).then_some(target.as_str()))
        .collect();
    if !unmatched.is_empty() {
        restore(&root, &written)?;
        return Err(Error::other(format!(
            "no refused pin for {}: its pins and sections are current, or its acceptance file \
             failed before the pin, or stopped at Lean's 100 errors before it (build logs: {}); \
             nothing was changed",
            unmatched.join(", "),
            folder.display()
        )));
    }
    written.extend(drop_stale(&root, &stale)?);
    commit(&root, &targets, &reason, &done, &stale, &written)
}

fn fresh_records_dir() -> io::Result<PathBuf> {
    let folder = crate::target()?.join("update-pin");
    match fs::remove_dir_all(&folder) {
        Err(error) if error.kind() != ErrorKind::NotFound => Err(error),
        _ => Ok(folder),
    }
}

/// The manifest sections the build found stale, by acceptance file (real
/// path).
type Stale = BTreeMap<PathBuf, BTreeSet<String>>;

/// What `RfcPinsStale` wrote: per acceptance file, the sections of its
/// manifest whose theorem it no longer checks.
#[derive(Deserialize)]
struct StaleRecord {
    file: PathBuf,
    stale: Vec<String>,
}

/// Every stale record the build wrote.
fn read_stale(records: &Path) -> io::Result<Vec<StaleRecord>> {
    let mut found = Vec::new();
    for entry in fs::read_dir(records)? {
        let path = entry?.path();
        if path
            .file_name()
            .is_some_and(|name| name.to_string_lossy().starts_with("stale-"))
        {
            let text = fs::read_to_string(&path)?;
            found.push(
                serde_json::from_str(&text)
                    .map_err(|error| Error::other(format!("{}: {error}", path.display())))?,
            );
        }
    }
    Ok(found)
}

/// Adds to `stale` the stale sections of the acceptance files the library
/// targets name, and marks those targets matched.
fn choose_stale(
    root: &Path,
    targets: &[String],
    records: &[StaleRecord],
    matched: &mut [bool],
    stale: &mut Stale,
) -> io::Result<()> {
    for (target, matched) in targets.iter().zip(matched) {
        let files = target_files(root, target)?;
        for record in records {
            if files.contains(&record.file) && !record.stale.is_empty() {
                *matched = true;
                stale
                    .entry(record.file.clone())
                    .or_default()
                    .extend(record.stale.iter().cloned());
            }
        }
    }
    Ok(())
}

/// Removes the stale sections from their manifests; returns the files
/// written, relative to the root.
fn drop_stale(root: &Path, stale: &Stale) -> io::Result<Vec<PathBuf>> {
    let mut written = Vec::new();
    for (file, names) in stale {
        let manifest = file.with_extension("pins");
        let mut sections = read_manifest(&manifest)?;
        sections.retain(|theorem, _| !names.contains(theorem));
        fs::write(
            &manifest,
            sections.into_values().collect::<Vec<_>>().join("\n\n") + "\n",
        )?;
        written.push(
            manifest
                .strip_prefix(root)
                .map_err(|_| {
                    Error::other(format!(
                        "{} is outside {}",
                        manifest.display(),
                        root.display()
                    ))
                })?
                .to_owned(),
        );
    }
    Ok(written)
}

/// The pinned terms must be read from the old Lean environment. A raw
/// manifest hash cannot supply the normalized form of an old term.
struct RefactorBase {
    path: PathBuf,
    revision: String,
}

impl RefactorBase {
    fn new(root: &Path, path: &Path) -> io::Result<Self> {
        let path = fs::canonicalize(path)?;
        let revision = crate::git(&path, &["rev-parse", "HEAD"])?;
        crate::git(root, &["merge-base", "--is-ancestor", &revision, "HEAD"])?;
        if !crate::git(
            root,
            &[
                "diff",
                "--name-only",
                &revision,
                "HEAD",
                "--",
                "tools/lean/acceptance",
                "lean-toolchain",
                "lake-manifest.json",
            ],
        )?
        .is_empty()
        {
            return Err(Error::other(
                "the refactor base must use the same checker and Lean dependencies",
            ));
        }
        let base = Self { path, revision };
        base.check()?;
        Ok(base)
    }

    fn check(&self) -> io::Result<()> {
        if crate::git(&self.path, &["rev-parse", "HEAD"])? != self.revision
            || !crate::git(
                &self.path,
                &["status", "--porcelain", "--untracked-files=no"],
            )?
            .is_empty()
        {
            return Err(Error::other(
                "the refactor base must stay at its clean commit",
            ));
        }
        Ok(())
    }

    fn compare(&self, root: &Path, folder: &Path, found: &mut [Finding]) -> io::Result<()> {
        let files = found
            .iter()
            .filter(|item| matches!(item.change, Change::Spec))
            .map(|item| item.file.as_path())
            .collect::<BTreeSet<_>>();
        if files.is_empty() {
            return Ok(());
        }
        self.check()?;
        let snapshots_dir = folder.join("refactor-base");
        for file in files {
            let relative = file.strip_prefix(root).map_err(Error::other)?;
            let output = Command::new(crate::lake())
                .current_dir(&self.path)
                .args(["env", "lean"])
                .arg(relative)
                .env_remove("RFC_ACCEPTANCE_RECORD")
                .env_remove("RFC_ACCEPTANCE_REFACTOR_COMPARE")
                .env("RFC_ACCEPTANCE_REFACTOR_BASE", &snapshots_dir)
                .output()?;
            if !output.status.success() {
                let log = folder.join("refactor-base.log");
                let mut writer = fs::File::create(&log)?;
                writer.write_all(&output.stdout)?;
                writer.write_all(&output.stderr)?;
                return Err(Error::other(format!(
                    "refactor base failed to check {} (see {})",
                    relative.display(),
                    log.display()
                )));
            }
        }
        self.check()?;
        let mut snapshots = BTreeMap::new();
        for entry in fs::read_dir(snapshots_dir)? {
            let snapshot: RefactorSnapshot =
                serde_json::from_slice(&fs::read(entry?.path())?).map_err(Error::other)?;
            snapshots.insert(snapshot.theorem.clone(), snapshot);
        }
        for item in found
            .iter_mut()
            .filter(|item| matches!(item.change, Change::Spec))
        {
            let Some(old) = snapshots.get(&item.theorem) else {
                continue;
            };
            let recorded = read_manifest(&item.file.with_extension("pins"))?;
            if old.pin == item.pinned
                && recorded.get(&item.theorem) == Some(&old.section)
                && item.comparison.as_ref() == Some(&old.comparison)
            {
                item.change = Change::Other;
                item.changes.insert(0, "refactor: statement and meaning agree after unfolding generated match auxiliaries".to_owned());
            }
        }
        Ok(())
    }
}

/// Why the pins found in a round cannot be set: one was set in an earlier
/// round and is refused again, or the reason does not fit a change.
fn refusal(reason: &Reason, found: &[Finding], done: &[Finding], log: &Path) -> Option<String> {
    if let Some(finding) = found
        .iter()
        .find(|finding| done.iter().any(|set| set.theorem == finding.theorem))
    {
        return Some(format!(
            "{} is refused again after its pin was set (build log: {})",
            finding.theorem,
            log.display()
        ));
    }
    let misfits: Vec<String> = found
        .iter()
        .filter_map(|finding| {
            reason.misfit(finding.change).map(|why| {
                format!(
                    "{}: {why}:\n    {}",
                    finding.theorem,
                    finding.changes.join("\n    ")
                )
            })
        })
        .collect();
    (!misfits.is_empty()).then(|| {
        format!(
            "--reason {} does not fit:\n{}",
            reason.shown(),
            misfits.join("\n")
        )
    })
}

/// `lake build` with `RFC_ACCEPTANCE_RECORD` set to `records`, its output to
/// `log`. The build fails while a pin is refused; what matters is what it
/// records.
fn build(root: &Path, records: &Path, log: &Path, compare: bool) -> io::Result<()> {
    fs::create_dir_all(records)?;
    writeln!(
        io::stdout().lock(),
        "update-pin: lake build, recording refused pins; log: {}",
        log.display()
    )?;
    let file = fs::File::create(log)?;
    let mut command = Command::new(crate::lake());
    command
        .current_dir(root)
        .arg("build")
        .env("RFC_ACCEPTANCE_RECORD", records)
        .env_remove("RFC_ACCEPTANCE_REFACTOR_BASE")
        .env_remove("RFC_ACCEPTANCE_REFACTOR_COMPARE");
    if compare {
        command.env("RFC_ACCEPTANCE_REFACTOR_COMPARE", "1");
    }
    command
        .stdin(Stdio::null())
        .stdout(file.try_clone()?)
        .stderr(file)
        .status()?;
    Ok(())
}

/// Puts the files written back as committed.
fn restore(root: &Path, written: &BTreeSet<PathBuf>) -> io::Result<()> {
    if written.is_empty() {
        return Ok(());
    }
    let mut arguments = vec!["checkout".to_owned(), "--".to_owned()];
    arguments.extend(
        written
            .iter()
            .map(|path| path.to_string_lossy().into_owned()),
    );
    crate::git(
        root,
        &arguments.iter().map(String::as_str).collect::<Vec<_>>(),
    )
    .map(drop)
}

/// Every finding the build recorded.
fn read_findings(records: &Path) -> io::Result<Vec<Finding>> {
    let mut findings = Vec::new();
    for entry in fs::read_dir(records)? {
        let path = entry?.path();
        if path
            .file_name()
            .is_some_and(|name| name.to_string_lossy().starts_with("stale-"))
        {
            continue;
        }
        let text = fs::read_to_string(&path)?;
        findings.push(
            serde_json::from_str(&text)
                .map_err(|error| Error::other(format!("{}: {error}", path.display())))?,
        );
    }
    findings.sort_by(|a: &Finding, b| a.theorem.cmp(&b.theorem));
    Ok(findings)
}

/// The acceptance files a target names when it is a library: the library's
/// own, or its `<library>Acceptance`'s (none for a theorem).
fn target_files(root: &Path, target: &str) -> io::Result<Vec<PathBuf>> {
    Ok(crate::libraries::read(root)?
        .iter()
        .filter(|library| library.name == target || library.name == format!("{target}Acceptance"))
        .flat_map(|library| {
            library.roots.iter().filter_map(|module| {
                fs::canonicalize(root.join(&library.src_dir).join(format!("{module}.lean"))).ok()
            })
        })
        .collect())
}

/// The findings the targets name: a theorem by its full name or its last
/// components, or every refused pin of a library, by its name or its
/// acceptance library's. Marks in `matched` each target that names one.
fn choose(
    root: &Path,
    targets: &[String],
    findings: Vec<Finding>,
    matched: &mut [bool],
) -> io::Result<Vec<Finding>> {
    let mut chosen = vec![false; findings.len()];
    for (target, matched) in targets.iter().zip(matched) {
        let files = target_files(root, target)?;
        let suffix = format!(".{target}");
        let named: Vec<usize> = (0..findings.len())
            .filter(|&index| {
                let finding = &findings[index];
                if files.is_empty() {
                    finding.theorem == *target || finding.theorem.ends_with(&suffix)
                } else {
                    files.contains(&finding.file)
                }
            })
            .collect();
        if files.is_empty() && named.len() > 1 {
            return Err(Error::other(format!(
                "{target} names {} theorems; give the full name of one: {}",
                named.len(),
                named
                    .iter()
                    .map(|&index| findings[index].theorem.as_str())
                    .collect::<Vec<_>>()
                    .join(", ")
            )));
        }
        *matched |= !named.is_empty();
        for index in named {
            chosen[index] = true;
        }
    }
    Ok(findings
        .into_iter()
        .zip(chosen)
        .filter_map(|(finding, chosen)| chosen.then_some(finding))
        .collect())
}

/// Writes the new pins into the acceptance files and the sections into their
/// manifests; returns the files written, relative to the root.
fn rewrite(root: &Path, chosen: &[Finding]) -> io::Result<Vec<PathBuf>> {
    let mut by_file: BTreeMap<&Path, Vec<&Finding>> = BTreeMap::new();
    for finding in chosen {
        by_file.entry(&finding.file).or_default().push(finding);
    }
    let mut written = Vec::new();
    for (file, mut findings) in by_file {
        let mut text = fs::read_to_string(file)?;
        findings.sort_by_key(|finding| std::cmp::Reverse(finding.pin_start));
        for finding in &findings {
            let pinned = finding.pinned.to_string();
            if text.get(finding.pin_start..finding.pin_stop) != Some(pinned.as_str()) {
                return Err(Error::other(format!(
                    "{}: the pin of {} is not {pinned} at bytes {}..{}; nothing was changed",
                    file.display(),
                    finding.theorem,
                    finding.pin_start,
                    finding.pin_stop
                )));
            }
            text.replace_range(
                finding.pin_start..finding.pin_stop,
                &finding.pin.to_string(),
            );
        }
        let manifest = file.with_extension("pins");
        let mut sections = read_manifest(&manifest)?;
        for finding in &findings {
            sections.insert(finding.theorem.clone(), finding.section.clone());
        }
        fs::write(file, text)?;
        fs::write(
            &manifest,
            sections.into_values().collect::<Vec<_>>().join("\n\n") + "\n",
        )?;
        for path in [file, manifest.as_path()] {
            written.push(
                path.strip_prefix(root)
                    .map_err(|_| {
                        Error::other(format!("{} is outside {}", path.display(), root.display()))
                    })?
                    .to_owned(),
            );
        }
    }
    Ok(written)
}

/// A manifest's sections by theorem; none if it does not exist.
fn read_manifest(manifest: &Path) -> io::Result<BTreeMap<String, String>> {
    let text = match fs::read_to_string(manifest) {
        Ok(text) => text,
        Err(error) if error.kind() == ErrorKind::NotFound => String::new(),
        Err(error) => return Err(error),
    };
    let mut sections = BTreeMap::new();
    for block in text
        .split("\n\n")
        .map(str::trim)
        .filter(|block| !block.is_empty())
    {
        let theorem = block
            .lines()
            .next()
            .and_then(|line| line.strip_prefix("theorem "))
            .ok_or_else(|| {
                Error::other(format!(
                    "{}: a section must start with `theorem`",
                    manifest.display()
                ))
            })?;
        sections.insert(theorem.to_owned(), block.to_owned());
    }
    Ok(sections)
}

/// The commit message: what was set and dropped, and each change.
fn message(
    root: &Path,
    targets: &[String],
    reason: &Reason,
    chosen: &[Finding],
    stale: &Stale,
) -> String {
    let dropped: usize = stale.values().map(BTreeSet::len).sum();
    let mut what = Vec::new();
    if !chosen.is_empty() {
        what.push(format!(
            "{} pin{} set again",
            chosen.len(),
            if chosen.len() == 1 { "" } else { "s" }
        ));
    }
    if dropped > 0 {
        what.push(format!(
            "{dropped} stale section{} dropped",
            if dropped == 1 { "" } else { "s" }
        ));
    }
    let mut message = format!(
        "pins: {} ({})\n\n`cargo xtask update-pin {} --reason {}`.\n",
        what.join(", "),
        reason.shown(),
        targets.join(" "),
        reason.shown(),
    );
    for (file, names) in stale {
        let file = file.strip_prefix(root).unwrap_or(file);
        for name in names {
            let _ = writeln!(
                message,
                "\n{name} ({}): stale section dropped; the file no longer checks it",
                file.display()
            );
        }
    }
    for finding in chosen {
        let file = finding.file.strip_prefix(root).unwrap_or(&finding.file);
        let _ = write!(
            message,
            "\n{} ({}): pin {} -> {}\n",
            finding.theorem,
            file.display(),
            finding.pinned,
            finding.pin
        );
        for change in &finding.changes {
            let _ = writeln!(message, "    {change}");
        }
    }
    message
}

/// Commits the files written, with each pin's change in the message.
fn commit(
    root: &Path,
    targets: &[String],
    reason: &Reason,
    chosen: &[Finding],
    stale: &Stale,
    paths: &BTreeSet<PathBuf>,
) -> io::Result<()> {
    let message = message(root, targets, reason, chosen, stale);
    let mut add = vec!["add", "--"];
    let shown: Vec<String> = paths
        .iter()
        .map(|path| path.to_string_lossy().into_owned())
        .collect();
    add.extend(shown.iter().map(String::as_str));
    crate::git(root, &add)?;
    let mut child = Command::new("git")
        .current_dir(root)
        .args(["commit", "--quiet", "--file", "-"])
        .stdin(Stdio::piped())
        .spawn()?;
    child
        .stdin
        .take()
        .ok_or_else(|| Error::other("git commit has no input"))?
        .write_all(message.as_bytes())?;
    if !child.wait()?.success() {
        return Err(Error::other("git commit failed"));
    }
    writeln!(
        io::stdout().lock(),
        "update-pin: committed {}: {}",
        crate::git(root, &["rev-parse", "--short=10", "HEAD"])?,
        message.lines().next().unwrap_or_default()
    )
}
