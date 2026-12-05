//! Building the result, blaming each error on what was written there, and
//! the report.

use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::io;
use std::path::{Path, PathBuf};
use std::process::Command;

use super::source::{Mark, Placed};
use super::*;

impl Fixer<'_> {
    /// `lake build` of every default target: the errors it reports, by file
    /// (from the root) and line.
    pub(super) fn build(&self) -> io::Result<Vec<(PathBuf, usize, String)>> {
        let output = Command::new(crate::lake())
            .current_dir(self.root)
            .arg("build")
            .output()?;
        let text = String::from_utf8_lossy(&output.stdout).into_owned()
            + &String::from_utf8_lossy(&output.stderr);
        let mut errors = Vec::new();
        for line in text.lines() {
            let Some(rest) = line.strip_prefix("error: ") else {
                continue;
            };
            let parts: Vec<&str> = rest.splitn(4, ':').collect();
            if parts.len() < 4
                || !Path::new(parts[0])
                    .extension()
                    .is_some_and(|e| e.eq_ignore_ascii_case("lean"))
            {
                continue;
            }
            let path = Path::new(parts[0]);
            let path = path.strip_prefix(self.root).unwrap_or(path).to_path_buf();
            errors.push((
                path,
                parts[1].trim().parse().unwrap_or(0),
                parts[3].trim().to_owned(),
            ));
        }
        if errors.is_empty() && !output.status.success() {
            errors.push((
                PathBuf::from("lakefile.lean"),
                0,
                text.lines().rev().take(5).collect::<Vec<_>>().join(" | "),
            ));
        }
        Ok(errors)
    }

    /// Drops what an error at `line` of `file` comes from: the innermost
    /// part written there, else the last rewrite before it in its command.
    /// False when nothing written there can be blamed.
    pub(super) fn drop_for(
        file: &Path,
        line: usize,
        placed: &HashMap<PathBuf, Placed>,
        rewrites: &[Rewrite],
        kept_rewrites: &mut [bool],
        kept_views: &mut BTreeMap<String, bool>,
    ) -> bool {
        let Some(p) = placed.get(file) else {
            return false;
        };
        let blame = p
            .marks
            .iter()
            .filter(|(a, b, _)| *a <= line && line <= *b)
            .min_by_key(|(a, b, _)| b - a)
            .or_else(|| {
                p.marks
                    .iter()
                    .filter(|(a, _, m)| {
                        *a <= line
                            && match m {
                                Mark::Rewrite(i) => {
                                    p.command_ends.get(i).is_some_and(|end| line <= *end)
                                }
                                Mark::View(_) => false,
                            }
                    })
                    .max_by_key(|(a, _, _)| *a)
            });
        match blame.map(|(_, _, m)| m) {
            Some(Mark::Rewrite(i)) => {
                kept_rewrites[*i] = false;
                let _ = &rewrites[*i];
                true
            }
            Some(Mark::View(id)) => {
                kept_views.insert(id.clone(), false);
                true
            }
            None => false,
        }
    }

    /// The report's lines for `file`.
    pub(super) fn report_file(
        text: &mut String,
        file: &str,
        before: &[Site],
        after: &[Site],
        rewrites: &[Rewrite],
        kept: &Kept,
        lefts: &[(PathBuf, usize, String, String)],
    ) {
        let count = |sites: &[Site]| {
            let mut by: BTreeMap<String, usize> = BTreeMap::new();
            for s in sites.iter().filter(|s| s.file == file) {
                *by.entry(format!("{}/{}", s.rule, s.shape)).or_default() += 1;
            }
            by
        };
        let mut made: BTreeMap<&str, usize> = BTreeMap::new();
        let mut dropped = Vec::new();
        for (r, k) in rewrites
            .iter()
            .zip(&kept.rewrites)
            .filter(|(r, _)| r.file.display().to_string() == *file)
        {
            if *k {
                *made.entry(&r.what).or_default() += 1;
            } else {
                dropped.push(r.line);
            }
        }
        let _ = writeln!(
            text,
            "{file}: rewrites {made:?}{}{}",
            if dropped.is_empty() {
                String::new()
            } else {
                format!(", dropped (did not build) at lines {dropped:?}")
            },
            if kept.failed.contains(Path::new(file)) {
                ", file left as it was (does not build)"
            } else {
                ""
            }
        );
        let _ = writeln!(
            text,
            "  before: {:?}\n  after:  {:?}",
            count(before),
            count(after)
        );
        let mut why: BTreeMap<&str, Vec<usize>> = BTreeMap::new();
        for (f, line, what, reason) in lefts {
            if f.display().to_string() == *file {
                why.entry(reason).or_default().push(*line);
                let _ = what;
            }
        }
        for (reason, lines) in why {
            let _ = writeln!(text, "  left ({reason}): lines {lines:?}");
        }
    }

    /// The report: per file, the refused sites before and after by rule,
    /// the rewrites made, what the pass left and why; then the translated
    /// functions unfolded outside Effect/.
    #[allow(clippy::too_many_arguments)]
    pub(super) fn report(
        &self,
        before: &[Site],
        after: &[Site],
        rewrites: &[Rewrite],
        lefts: &[(PathBuf, usize, String, String)],
        kept: &Kept,
    ) -> String {
        let mut files: BTreeSet<String> = before.iter().map(|s| s.file.clone()).collect();
        files.extend(after.iter().map(|s| s.file.clone()));
        let mut text = format!(
            "lint-fix {}: refused sites {} before, {} after; {} rewrites made of {}\n\n",
            self.library.name,
            before.len(),
            after.len(),
            kept.rewrites.iter().filter(|k| **k).count(),
            rewrites.len()
        );
        for file in &files {
            Self::report_file(&mut text, file, before, after, rewrites, kept, lefts);
        }
        let mut unfolds: BTreeMap<&str, Vec<String>> = BTreeMap::new();
        for s in after
            .iter()
            .filter(|s| s.rule == "unfold" || s.rule == "loop")
        {
            unfolds
                .entry(&s.name)
                .or_default()
                .push(format!("{}:{} ({})", s.file, s.line, s.shape));
        }
        let _ = writeln!(
            text,
            "\nTranslated functions unfolded outside Effect/ (each needs its effect lemma; not rewritten here): {}",
            unfolds.len()
        );
        for (name, sites) in unfolds {
            let _ = writeln!(text, "{name}: {} sites: {}", sites.len(), sites.join(", "));
        }
        let _ = writeln!(text, "\nBuild rounds:\n{}", kept.log);
        text
    }
}
