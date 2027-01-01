//! Line changes between two snapshots.

use super::{Error, File, Git, Oid};
use alloc::{
    collections::BTreeSet,
    format,
    string::{String, ToString},
    vec::Vec,
};
use core::fmt;

/// One changed path. A rename appears as a removal and an addition.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Diff {
    /// Path from the root of the tree.
    pub path: String,
    /// Old entry, absent for a new file.
    pub before: Option<File>,
    /// New entry, absent for a deletion.
    pub after: Option<File>,
    /// Unified diff hunks. None for binary content.
    pub patch: Option<String>,
    /// Number of lines added.
    pub additions: usize,
    /// Number of lines deleted.
    pub deletions: usize,
}

impl Git {
    /// Compares two commits. Use None to compare against an empty tree.
    ///
    /// # Errors
    /// Both commits and their trees must be readable.
    pub fn diff(&self, before: Option<Oid>, after: Oid) -> Result<Vec<Diff>, Error> {
        let base = before
            .map(|id| self.files(id))
            .transpose()?
            .unwrap_or_default();
        let head = self.files(after)?;
        let paths: BTreeSet<_> = base.keys().chain(head.keys()).collect();
        let bytes = |file: Option<File>| {
            file.and_then(|f| self.object(f.id))
                .map_or(&[][..], |o| o.data.as_ref())
        };
        let mut changes = Vec::new();
        for path in paths {
            let (before, after) = (base.get(path).copied(), head.get(path).copied());
            if before == after {
                continue;
            }
            let (old, new) = (bytes(before), bytes(after));
            let mut patch = None;
            let (mut additions, mut deletions) = (0, 0);
            if !old.contains(&0)
                && !new.contains(&0)
                && let (Ok(old), Ok(new)) = (str::from_utf8(old), str::from_utf8(new))
            {
                let diff = diffy::create_patch(old, new).to_string();
                let lines: Vec<_> = diff.lines().skip(2).collect();
                additions = lines.iter().filter(|l| l.starts_with('+')).count();
                deletions = lines.iter().filter(|l| l.starts_with('-')).count();
                patch = Some(lines.join("\n"));
            }
            changes.push(Diff {
                path: path.clone(),
                before,
                after,
                patch,
                additions,
                deletions,
            });
        }
        Ok(changes)
    }
}

fn label(prefix: &str, path: &str) -> String {
    let name = format!("{prefix}/{path}");
    if path.contains(['\n', '\r', '\t', '\\', '"']) {
        format!("{name:?}")
    } else {
        name
    }
}

impl fmt::Display for Diff {
    fn fmt(&self, out: &mut fmt::Formatter<'_>) -> fmt::Result {
        let mut left = label("a", &self.path);
        let mut right = label("b", &self.path);
        writeln!(out, "diff --git {left} {right}")?;
        match (self.before, self.after) {
            (None, Some(b)) => {
                writeln!(out, "new file mode {:06o}", b.mode)?;
                left = "/dev/null".into();
            }
            (Some(a), None) => {
                writeln!(out, "deleted file mode {:06o}", a.mode)?;
                right = "/dev/null".into();
            }
            (Some(a), Some(b)) if a.mode != b.mode => {
                writeln!(out, "old mode {:06o}\nnew mode {:06o}", a.mode, b.mode)?;
            }
            _ => {}
        }
        match self.patch.as_deref() {
            None => writeln!(out, "Binary files {left} and {right} differ"),
            Some("") => Ok(()),
            Some(patch) => writeln!(out, "--- {left}\n+++ {right}\n{patch}"),
        }
    }
}
