//! `cargo xtask lint-fix`: rewrite the positional reads and builds of wide
//! propositions in one library to read and build them by name.
//!
//! The rewrite pass (`tools/lean/lint/FragileFix.lean`, a Lean plugin) runs
//! on each module and writes what to change: each rewrite, the named views
//! (structures with `of` and `to` lemmas) the rewrites use, and the reads and
//! builds it leaves, with why. This command chooses the field names, writes
//! each view next to the declaration it names (or, for a declaration of
//! another library, in `<root>/Record/Views/` of this one), applies the
//! rewrites, and builds. A rewrite or view that fails to build is dropped and
//! the rest built again; a file that still fails is left as it was. It counts
//! the lint's refused sites before and after, and writes a report per file.

use std::collections::{BTreeMap, BTreeSet};
use std::ffi::OsString;
use std::fmt::Write as _;
use std::fs;
use std::io::{self, Error, Write};
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::sync::{Mutex, PoisonError};
use std::thread;

use serde::Deserialize;

use crate::libraries::{self, Library};

mod records;
mod report;
mod source;
mod write;

/// The text `--help` prints.
pub const USAGE: &str = "cargo xtask lint-fix <library> [<file>...]\n\
        Rewrite the positional reads and builds of wide propositions in <library> (or in the\n\
        given files of it) to use named views: `obtain ⟨a, b, c, d, e⟩ := h` becomes\n\
        `have h := View.of h` and `have a := h.field`, `h.2.2.1` becomes `(View.of h).field`,\n\
        `⟨a, b, c, d, e⟩` becomes `View.to { field := a, … }`. Each view is a structure with the\n\
        proposition's facts as fields, in order, and lemmas `of` and `to`, written next to the\n\
        definition or theorem it names, or in <root>/Record/Views/ for one of another library.\n\
        Statements do not change. It builds the result, drops each rewrite or view that does\n\
        not build, and leaves a file that still fails as it was. It prints the lint's refused\n\
        sites before and after and writes, to $CARGO_TARGET_DIR/lint-fix/<library>.txt, per\n\
        file: the rewrites made, the refused sites left and why, and the translated functions\n\
        unfolded outside Effect/ (they need effect lemmas, not this tool).";

/// The most build rounds: each drops what failed in the one before.
const ROUNDS: usize = 6;

/// `cargo xtask lint-fix`, with the arguments after the subcommand.
pub fn command(root: &Path, arguments: impl Iterator<Item = OsString>) -> io::Result<()> {
    let arguments: Vec<String> = arguments
        .map(|a| {
            a.into_string()
                .map_err(|_| Error::other("arguments must be UTF-8"))
        })
        .collect::<io::Result<_>>()?;
    let Some((name, files)) = arguments.split_first() else {
        return writeln!(io::stdout().lock(), "{USAGE}");
    };
    if name == "--help" || name == "-h" {
        return writeln!(io::stdout().lock(), "{USAGE}");
    }
    // The libraries' description, which `lake build libraries` writes.
    let status = Command::new(crate::lake())
        .current_dir(root)
        .args(["build", "libraries"])
        .status()?;
    if !status.success() {
        return Err(Error::other("lake build libraries failed"));
    }
    let libraries = libraries::read(root)?;
    let library = libraries
        .iter()
        .find(|l| &l.name == name)
        .ok_or_else(|| Error::other(format!("no library {name}")))?;
    let mut modules = libraries::modules(root, &libraries, library)?;
    modules.retain(|(module, path)| {
        !module.starts_with("Fictionet")
            && (files.is_empty()
                || files
                    .iter()
                    .any(|f| Path::new(f) == library.src_dir.join(path)))
    });
    let out = crate::target()?.join("lint-fix");
    fs::create_dir_all(&out)?;
    Fixer::new(root, &libraries, library, modules, out)?.run()
}

/// What the rewrite pass writes, one JSON object per line.
#[derive(Debug, Deserialize)]
#[serde(tag = "kind", rename_all = "lowercase")]
enum Record {
    Edit(EditRecord),
    View(ViewRecord),
    Name {
        view: String,
        field: usize,
        name: String,
    },
    Left {
        line: usize,
        what: String,
        why: String,
    },
}

/// A rewrite, as the pass writes it.
#[derive(Debug, Deserialize)]
struct EditRecord {
    start: usize,
    stop: usize,
    text: String,
    views: Vec<String>,
    what: String,
    line: usize,
    cmd_start: usize,
    cmd_end: usize,
}

/// A view, as the pass writes it: the declaration it goes next to
/// (`place`, in `module`, at those lines and columns).
#[derive(Debug, Deserialize)]
struct ViewRecord {
    id: String,
    name: String,
    place: String,
    before: bool,
    module: String,
    line: usize,
    col: usize,
    end_line: usize,
    end_col: usize,
    text: String,
    words: Vec<String>,
    types: Vec<String>,
    body: String,
    witnesses: usize,
}

/// One rewrite, in the file it belongs to.
#[derive(Debug, Clone)]
struct Rewrite {
    file: PathBuf,
    start: usize,
    stop: usize,
    text: String,
    views: Vec<String>,
    what: String,
    line: usize,
    command: (usize, usize),
}

/// One view, with where it goes.
#[derive(Debug, Clone)]
struct View {
    id: String,
    /// The file it is written in, and where: a byte of that file (before or
    /// after the declaration it names), or none for a `Record/Views/` file.
    file: PathBuf,
    at: Option<usize>,
    /// The module to import it from, for a `Record/Views/` file.
    import: Option<String>,
    /// The module that declares what it names.
    from: String,
    /// The name it is declared with there.
    declared: String,
    text: String,
    /// The text of each field's type, and of the proposition its lemmas
    /// state: the source's own when it splits into the fields, else printed.
    types: Vec<String>,
    body: String,
    fields: Vec<String>,
}

/// A refused site of the lint.
#[derive(Debug, Deserialize)]
struct Site {
    file: String,
    line: usize,
    rule: String,
    shape: String,
    name: String,
    refused: bool,
}

struct Fixer<'a> {
    root: &'a Path,
    libraries: &'a [Library],
    library: &'a Library,
    /// The modules worked on, with their paths below the library's source folder.
    modules: Vec<(String, PathBuf)>,
    out: PathBuf,
    lean: PathBuf,
    lean_path: String,
    lib_dir: PathBuf,
}

impl<'a> Fixer<'a> {
    fn new(
        root: &'a Path,
        libraries: &'a [Library],
        library: &'a Library,
        modules: Vec<(String, PathBuf)>,
        out: PathBuf,
    ) -> io::Result<Self> {
        let lake = |args: &[&str]| -> io::Result<String> {
            let output = Command::new(crate::lake())
                .current_dir(root)
                .args(args)
                .output()?;
            let text = String::from_utf8_lossy(&output.stdout).into_owned();
            if output.status.success() {
                Ok(text)
            } else {
                Err(Error::other(format!(
                    "lake {} failed:\n{text}{}",
                    args.join(" "),
                    String::from_utf8_lossy(&output.stderr)
                )))
            }
        };
        lake(&["build", "FragileLint:shared"])?;
        lake(&["build", "FragileFix:shared", &library.name])?;
        let env = lake(&["env", "printenv", "LEAN_PATH", "LEAN_SYSROOT"])?;
        let mut lines = env.lines();
        let lean_path = lines.next().unwrap_or_default().to_owned();
        let lean = Path::new(lines.next().unwrap_or_default()).join("bin/lean");
        Ok(Self {
            root,
            libraries,
            library,
            modules,
            out,
            lean,
            lean_path,
            lib_dir: root.join(".lake/build/lib"),
        })
    }

    fn plugin(&self, name: &str) -> String {
        format!(
            "--plugin={}",
            self.lib_dir
                .join(format!("libfictionet_{name}.so"))
                .display()
        )
    }

    /// Runs `lean` on every module with the plugins and option given, each
    /// module writing to its own folder below `folder`; the JSON lines they
    /// wrote, with each module's file.
    fn run_lean(
        &self,
        plugins: &[&str],
        option: &str,
        folder: &Path,
    ) -> io::Result<Vec<(PathBuf, String)>> {
        if folder.exists() {
            fs::remove_dir_all(folder)?;
        }
        let next = Mutex::new(self.modules.iter().enumerate());
        let jobs = thread::available_parallelism().map_or(4, |n| (usize::from(n) / 2).max(1));
        let plugins: Vec<String> = plugins.iter().map(|p| self.plugin(p)).collect();
        let dir = self.root.join(&self.library.src_dir);
        thread::scope(|scope| {
            for _ in 0..jobs {
                scope.spawn(|| {
                    loop {
                        let item = next.lock().unwrap_or_else(PoisonError::into_inner).next();
                        let Some((i, (_, path))) = item else { break };
                        let target = folder.join(i.to_string());
                        if fs::create_dir_all(&target).is_err() {
                            continue;
                        }
                        let _ = Command::new(&self.lean)
                            .current_dir(&dir)
                            .env("LEAN_PATH", &self.lean_path)
                            .args(&plugins)
                            .args(&self.library.options)
                            .arg(format!("-D{option}={}", target.display()))
                            .arg(format!("--root={}", dir.display()))
                            .arg(path)
                            .stdin(Stdio::null())
                            .stdout(Stdio::null())
                            .stderr(Stdio::null())
                            .status();
                    }
                });
            }
        });
        let mut lines = Vec::new();
        for (i, (_, path)) in self.modules.iter().enumerate() {
            let target = folder.join(i.to_string());
            let mut parts: Vec<PathBuf> = fs::read_dir(&target)?
                .filter_map(Result::ok)
                .map(|e| e.path())
                .collect();
            parts.sort();
            for part in parts {
                for line in fs::read_to_string(part)?.lines() {
                    lines.push((self.library.src_dir.join(path), line.to_owned()));
                }
            }
        }
        Ok(lines)
    }

    /// The lint's refused sites in the modules worked on, one per position
    /// and rule.
    fn refused(&self, folder: &str) -> io::Result<Vec<Site>> {
        let lines = self.run_lean(
            &["FragileLint"],
            "weak.fragile.sites",
            &self.out.join(folder),
        )?;
        let mut seen = BTreeSet::new();
        let mut sites = Vec::new();
        for (file, line) in lines {
            let mut site: Site = serde_json::from_str(&line).map_err(Error::other)?;
            if !site.refused {
                continue;
            }
            site.file = file.display().to_string();
            if seen.insert((site.file.clone(), site.line, line)) {
                sites.push(site);
            }
        }
        Ok(sites)
    }

    fn run(&self) -> io::Result<()> {
        let mut stdout = io::stdout().lock();
        let before = self.refused("before")?;
        writeln!(
            stdout,
            "lint-fix {}: {} modules, {} refused sites before",
            self.library.name,
            self.modules.len(),
            before.len()
        )?;
        let records = self.run_lean(
            &["FragileLint", "FragileFix"],
            "weak.fragile.fix",
            &self.out.join("pass"),
        )?;
        let (rewrites, views, lefts) = self.gather(records)?;
        writeln!(
            stdout,
            "{} rewrites using {} views; {} wide reads and builds left by the pass",
            rewrites.len(),
            views.len(),
            lefts.len()
        )?;
        let originals = self.originals(&rewrites, &views);
        let kept = self.rounds(&originals, &rewrites, &views, &mut stdout)?;
        let after = self.refused("after")?;
        writeln!(stdout, "{} refused sites after", after.len())?;
        let report = self.report(&before, &after, &rewrites, &lefts, &kept);
        let path = self.out.join(format!("{}.txt", self.library.name));
        fs::write(&path, report)?;
        writeln!(stdout, "report: {}", path.display())
    }
}

/// What the build rounds kept, and what failed.
struct Kept {
    rewrites: Vec<bool>,
    failed: BTreeSet<PathBuf>,
    log: String,
}

impl Fixer<'_> {
    /// Writes the rewrites and views and builds, dropping what fails, for
    /// at most `ROUNDS` rounds; a file that still fails is left as it was.
    fn rounds(
        &self,
        originals: &BTreeMap<PathBuf, String>,
        rewrites: &[Rewrite],
        views: &BTreeMap<String, View>,
        out: &mut impl Write,
    ) -> io::Result<Kept> {
        let mut kept_rewrites: Vec<bool> = vec![true; rewrites.len()];
        let mut kept_views: BTreeMap<String, bool> =
            views.keys().map(|id| (id.clone(), true)).collect();
        let mut failed_files: BTreeSet<PathBuf> = BTreeSet::new();
        let mut log = String::new();
        for round in 1..=ROUNDS {
            // A rewrite stands only with every view it uses.
            for (i, r) in rewrites.iter().enumerate() {
                if r.views
                    .iter()
                    .any(|v| !kept_views.get(v).copied().unwrap_or(false))
                    || failed_files.contains(&r.file)
                {
                    kept_rewrites[i] = false;
                }
            }
            let placed = self.write(originals, rewrites, &kept_rewrites, views, &kept_views)?;
            let errors = self.build()?;
            writeln!(
                out,
                "round {round}: {} rewrites, {} views, {} errors",
                kept_rewrites.iter().filter(|k| **k).count(),
                kept_views.values().filter(|k| **k).count(),
                errors.len()
            )?;
            if errors.is_empty() {
                break;
            }
            for (file, line, message) in &errors {
                let _ = writeln!(log, "round {round}: {}:{line}: {message}", file.display());
                if !Self::drop_for(
                    file,
                    *line,
                    &placed,
                    rewrites,
                    &mut kept_rewrites,
                    &mut kept_views,
                ) {
                    failed_files.insert(file.clone());
                    for (id, view) in views {
                        if &view.file == file {
                            kept_views.insert(id.clone(), false);
                        }
                    }
                }
            }
            if round == ROUNDS {
                // What still fails is left as it was.
                for (file, _, _) in &errors {
                    if let Some(text) = originals.get(file) {
                        fs::write(self.root.join(file), text)?;
                    }
                }
            }
        }
        Ok(Kept {
            rewrites: kept_rewrites,
            failed: failed_files,
            log,
        })
    }
}
