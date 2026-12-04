//! `cargo xtask review-doc`: the review document of the top theorems, made
//! from the tree.
//!
//! For each top theorem (UDP, link, IP, TCP's assembly statement and the
//! stack form), one static HTML page lists every hand-written definition the
//! theorem's statement reaches, ordered by RFC and section: each rule with
//! the RFC text it quotes (read and checked as `cargo xtask rfc-quotes`
//! does), its Lean source beside it, its positive and negative witness
//! theorems, and which top theorems reach it. It flags rules with no
//! quote, reached definitions that are not rules (helpers), and the rows of
//! the requirement map (`tools/lean/requirements`) listed as
//! missing. An index page gives the counts.
//!
//! The reachability walk runs in Lean (`tools/lean/review-doc`, `review-walk`):
//! the command builds the theorems' modules and the walker with Lake, runs
//! it, then builds the packages holding what it reached and runs the
//! walker's witness search over their modules. `--walk <folder>` reads an
//! earlier run's output instead, and `--tree <folder>` reads sources, texts
//! and the map from another checkout (the one the walk was made in).

mod html;
mod model;
pub mod packages;
mod quotes;
mod requirements;
#[cfg(test)]
mod tests;
mod walk;

use std::ffi::OsString;
use std::fmt::Write as _;
use std::fs;
use std::io::{self, Error, Write as _};
use std::path::{Path, PathBuf};
use std::process::Command;

use model::{Inputs, Top};
use walk::Walk;

/// The top theorems: page label, page file name, module, full name.
const ROOTS: [(&str, &str, &str, &str); 5] = [
    ("UDP", "udp", "UdpLayerTop", "UdpLayerTop.udp_meets_rfc"),
    (
        "Link",
        "link",
        "LinkLayer.Top.Nd.Bridge",
        "LinkLayerNdBridge.link_meets_rfc",
    ),
    ("IP", "ip", "IpLayerTop", "IpLayerTop.ip_meets_rfc"),
    (
        "TCP",
        "tcp",
        "TcpLayer.Top.Assembly",
        "TcpLayerTopAssembly.tcp_meets_rfc_of_phases",
    ),
    (
        "Stack",
        "stack",
        "StackForm",
        "Machines.Calls.stack_meets_rfc",
    ),
];

/// The walk's file in its folder.
const WALK: &str = "walk.json";

/// The witness search's file in the walk's folder.
const WITNESSES: &str = "witnesses.json";

/// The text `--help` prints.
pub const USAGE: &str = "cargo xtask review-doc [--walk <folder>] [--tree <folder>] <output folder>\n\
        Write the review document of the top theorems (UDP, link, IP, TCP's assembly statement,\n\
        the stack form) to <output folder>: one HTML page per theorem and index.html. Each page\n\
        lists every hand-written definition the theorem's statement reaches, by RFC and section,\n\
        with its RFC quote (checked as rfc-quotes checks it), its Lean source, its witnesses and\n\
        the theorems that reach it, and flags rules with no quote, helpers, and requirement-map\n\
        rows listed as missing. It builds the theorems' modules and the walker (tools/lean/review-doc)\n\
        in the root workspace with LAKE (default $HOME/.elan/bin/lake) and runs the walker, then builds the packages\n\
        holding what it reached and searches their modules for witnesses. Both write to\n\
        $CARGO_TARGET_DIR/review-doc (walk.json, witnesses.json). --walk reads that folder from an\n\
        earlier run instead; --tree reads the sources, rfc/texts and the requirement map from the\n\
        checkout the walk was made in.\n";

/// `cargo xtask review-doc`.
pub fn command(root: &Path, arguments: impl Iterator<Item = OsString>) -> io::Result<()> {
    let mut walk_dir: Option<PathBuf> = None;
    let mut tree = root.to_owned();
    let mut out: Option<PathBuf> = None;
    let mut arguments = arguments;
    while let Some(argument) = arguments.next() {
        match argument.to_str() {
            Some("--walk") => walk_dir = arguments.next().map(PathBuf::from),
            Some("--tree") => tree = arguments.next().map(PathBuf::from).unwrap_or(tree),
            Some("--help" | "-h") => return writeln!(io::stdout().lock(), "{USAGE}"),
            _ if out.is_none() => out = Some(PathBuf::from(argument)),
            _ => {
                return Err(Error::other(format!(
                    "unexpected argument; usage:\n{USAGE}"
                )));
            }
        }
    }
    let out = out.ok_or_else(|| Error::other(format!("no output folder; usage:\n{USAGE}")))?;
    let tree = fs::canonicalize(&tree)?;
    let walk_dir = match walk_dir {
        Some(dir) => dir,
        None => run_walk(&tree)?,
    };
    let walk_file = walk_dir.join(WALK);
    let mut walk: Walk = read_json(&walk_file)?;
    walk.witnesses = read_json(&walk_dir.join(WITNESSES))?;
    if walk.roots.len() != ROOTS.len() {
        return Err(Error::other(format!(
            "{} has {} roots, expected {}",
            walk_file.display(),
            walk.roots.len(),
            ROOTS.len()
        )));
    }
    write(&tree, &walk, &out)
}

/// A JSON file, read.
fn read_json<T: serde::de::DeserializeOwned>(file: &Path) -> io::Result<T> {
    serde_json::from_slice(&fs::read(file)?)
        .map_err(|e| Error::other(format!("{}: {e}", file.display())))
}

/// Builds and runs the walker in `tree`, then the witness search over the
/// packages the walk reaches; returns the folder of what they wrote.
fn run_walk(tree: &Path) -> io::Result<PathBuf> {
    let target = std::env::var_os("CARGO_TARGET_DIR")
        .map_or_else(|| tree.join("target"), PathBuf::from)
        .join("review-doc");
    fs::create_dir_all(&target)?;
    // Everything runs in the tree's root workspace, which requires the walker
    // (`tools/lean/review-doc`) and every package, and resolves Aeneas.
    let lake = |args: &[String], what: &str| {
        run(
            Command::new(crate::lake()).current_dir(tree).args(args),
            what,
        )
    };
    let mut build = vec![
        "build".to_owned(),
        "--wfail".to_owned(),
        "toolsReviewDoc/review-walk".to_owned(),
    ];
    build.extend(ROOTS.iter().map(|(_, _, module, _)| format!("+{module}")));
    lake(&build, "lake build")?;
    let mut exe = vec![
        "exe".to_owned(),
        "review-walk".to_owned(),
        target.join(WALK).display().to_string(),
    ];
    exe.extend(
        ROOTS
            .iter()
            .map(|(_, _, module, name)| format!("{module}:{name}")),
    );
    lake(&exe, "review-walk")?;
    let walk: Walk = read_json(&target.join(WALK))?;
    let found = packages::of(tree, &walk)?;
    let mut build = vec!["build".to_owned(), "--wfail".to_owned()];
    build.extend(found.iter().map(|p| format!("@{}", p.name)));
    lake(&build, "lake build")?;
    let mut modules = String::new();
    for p in &found {
        for module in packages::modules(&p.dir)? {
            let _ = writeln!(modules, "{module}");
        }
    }
    let mut names = String::new();
    for node in walk.nodes.iter().filter(|n| n.counted()) {
        let _ = writeln!(names, "{}", node.n);
    }
    fs::write(target.join("names.txt"), names)?;
    fs::write(target.join("modules.txt"), modules)?;
    let witnesses = [
        "exe",
        "review-walk",
        "--witnesses",
        &target.join(WITNESSES).display().to_string(),
        &target.join("names.txt").display().to_string(),
        &target.join("modules.txt").display().to_string(),
    ]
    .map(str::to_owned);
    lake(&witnesses, "review-walk --witnesses")?;
    Ok(target)
}

/// Runs a command; fails when it fails.
fn run(command: &mut Command, what: &str) -> io::Result<()> {
    let status = command.status()?;
    if status.success() {
        Ok(())
    } else {
        Err(Error::other(format!("{what} failed ({status})")))
    }
}

/// Writes the pages and the index for `walk`, made in `tree`, to `out`.
fn write(tree: &Path, walk: &Walk, out: &Path) -> io::Result<()> {
    for ((_, _, _, name), root) in ROOTS.iter().zip(&walk.roots) {
        if root.name != *name {
            return Err(Error::other(format!(
                "the walk's root {} is not {name}",
                root.name
            )));
        }
    }
    let rows = requirements::read(tree)?;
    let tops: Vec<Top<'_>> = ROOTS
        .iter()
        .map(|&(label, slug, _, _)| Top { label, slug })
        .collect();
    let inputs = Inputs {
        top: tree,
        walk,
        rows: &rows,
    };
    let pages = model::pages(&inputs, &tops, &tree.join(crate::rfc_quotes::TEXTS))?;
    let ctx = html::Context {
        top: tree,
        walk,
        rows: &rows,
        pages: pages
            .iter()
            .map(|p| (p.label.clone(), p.slug.clone()))
            .collect(),
        commit: commit(tree),
    };
    fs::create_dir_all(out)?;
    let mut summary = String::from(
        "page\trules\tquoted\tunquoted\thelpers\tmissing\twitnessed\tfailing quotes\tunits\tlines shown\trfc decls\trfc lines\tform decls\tform lines\n",
    );
    for (i, page) in pages.iter().enumerate() {
        let c = html::Counts::of(page);
        let s = page.surface;
        if c.lines != s.a_lines + s.b_lines {
            return Err(Error::other(format!(
                "{}: {} lines shown, but the measure counts {} + {}",
                page.label, c.lines, s.a_lines, s.b_lines
            )));
        }
        fs::write(
            out.join(format!("{}.html", page.slug)),
            html::page(&ctx, i, page),
        )?;
        summary_line(&mut summary, &page.label, &c, &s);
    }
    let union = walk::surface(&walk.nodes, 0..walk.nodes.len());
    let unassigned = model::place_missing(walk, &rows).unplaced;
    fs::write(
        out.join("index.html"),
        html::index(&ctx, &pages, &union, &unassigned),
    )?;
    let _ = writeln!(
        summary,
        "union\t\t\t\t\t\t\t\t\t\t{}\t{}\t{}\t{}",
        union.a_decls, union.a_lines, union.b_decls, union.b_lines
    );
    io::stdout().lock().write_all(summary.as_bytes())
}

/// One page's line of the summary printed at the end.
fn summary_line(summary: &mut String, label: &str, c: &html::Counts, s: &walk::Surface) {
    let _ = writeln!(
        summary,
        "{label}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}",
        c.rules,
        c.quoted,
        c.unquoted,
        c.helpers,
        c.missing,
        c.witnessed,
        c.failing,
        c.units,
        c.lines,
        s.a_decls,
        s.a_lines,
        s.b_decls,
        s.b_lines
    );
}

/// The tree's commit, with a note when it has changes not committed.
fn commit(tree: &Path) -> String {
    let git = |args: &[&str]| {
        Command::new("git")
            .arg("-C")
            .arg(tree)
            .args(args)
            .output()
            .ok()
            .filter(|o| o.status.success())
            .map(|o| String::from_utf8_lossy(&o.stdout).trim().to_owned())
    };
    let Some(head) = git(&["rev-parse", "--short=10", "HEAD"]) else {
        return String::new();
    };
    let dirty =
        git(&["status", "--porcelain", "--untracked-files=no"]).is_some_and(|s| !s.is_empty());
    if dirty {
        format!("{head} (with changes not committed)")
    } else {
        head
    }
}
