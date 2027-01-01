//! Editing, history and three-way merges.

use super::{
    BTreeMap, BTreeSet, Error, File, Files, Git, Kind, MAX_FILE, Oid, String, Vec, format,
};
use alloc::{borrow::ToOwned, vec};
use core::fmt::Write;
use serde::{Deserialize, Serialize};

/// The result a pull request should leave on the target branch.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "lowercase")]
pub enum Merge {
    /// Record both parents, even on a fast forward.
    #[default]
    Merge,
    /// Record one new commit on the base.
    Squash,
    /// Replay non-merge commits with their original authors.
    Rebase,
}

/// The caller supplies the identity and time. New commits use UTC.
#[derive(Clone, Copy, Debug)]
pub struct Signature<'a> {
    /// Display name.
    pub name: &'a str,
    /// Email address.
    pub email: &'a str,
    /// Seconds since the Unix epoch.
    pub time: i64,
}

impl Signature<'_> {
    fn line(self) -> Result<String, Error> {
        if [self.name, self.email]
            .iter()
            .any(|s| s.is_empty() || s.contains(['<', '>', '\r', '\n', '\0']))
        {
            return Err(Error::Invalid);
        }
        Ok(format!(
            "{} <{}> {} +0000",
            self.name, self.email, self.time
        ))
    }
}

/// Checks a full ref name as in `git check-ref-format`.
#[must_use]
pub fn valid_ref(name: &str) -> bool {
    name.starts_with("refs/")
        && !name.ends_with('.')
        && !name.contains("..")
        && !name.contains("@{")
        && !name
            .bytes()
            .any(|b| b <= 32 || b == 127 || b"~^:?*[\\".contains(&b))
        && name.split('/').all(|part| {
            !part.is_empty() && !part.starts_with('.') && part.strip_suffix(".lock").is_none()
        })
}

impl Git {
    /// Creates one commit with the given file replacements and deletions.
    /// No ref moves until the caller publishes it with [`Self::update`].
    ///
    /// # Errors
    /// Rejects missing parents, invalid paths, missing deletions and large files.
    pub fn edit(
        &mut self,
        parent: Option<Oid>,
        changes: &BTreeMap<String, Option<Vec<u8>>>,
        who: Signature<'_>,
        message: &str,
    ) -> Result<Oid, Error> {
        let author = who.line()?;
        let mut files = parent
            .map(|id| self.files(id))
            .transpose()?
            .unwrap_or_default();
        for (path, change) in changes {
            if !path
                .split('/')
                .all(|part| super::valid_component(part.as_bytes()))
            {
                return Err(Error::Invalid);
            }
            if let Some(data) = change {
                if data.len() > MAX_FILE {
                    return Err(Error::Large);
                }
                let mode = files
                    .get(path)
                    .filter(|f| f.mode == 0o100_755)
                    .map_or(0o100_644, |f| f.mode);
                files.insert(
                    path.clone(),
                    File {
                        mode,
                        id: self.store(Kind::Blob, data.as_slice()),
                    },
                );
            } else {
                files.remove(path).ok_or(Error::Missing)?;
            }
        }
        self.snapshot(
            &files,
            parent.as_slice(),
            &author,
            &author,
            message.as_bytes(),
        )
    }

    fn snapshot(
        &mut self,
        files: &Files,
        parents: &[Oid],
        author: &str,
        committer: &str,
        message: &[u8],
    ) -> Result<Oid, Error> {
        let tree = self.tree(files)?;
        let mut data = format!("tree {tree}\n");
        for parent in parents {
            let _ = writeln!(data, "parent {parent}");
        }
        let _ = writeln!(data, "author {author}\ncommitter {committer}\n");
        let mut bytes = data.into_bytes();
        bytes.extend(message);
        if !bytes.ends_with(b"\n") {
            bytes.push(b'\n');
        }
        Ok(self.store(Kind::Commit, bytes))
    }

    pub(crate) fn tree(&mut self, files: &Files) -> Result<Oid, Error> {
        // A directory sorts as if its name had a trailing slash.
        let mut dirs: BTreeMap<&str, Files> = BTreeMap::new();
        dirs.entry("").or_default();
        for (path, file) in files {
            if !path
                .split('/')
                .all(|part| super::valid_component(part.as_bytes()))
            {
                return Err(Error::Invalid);
            }
            let (mut dir, name) = path.rsplit_once('/').unwrap_or(("", path));
            dirs.entry(dir).or_default().insert(name.to_owned(), *file);
            while !dir.is_empty() {
                if files.contains_key(dir) {
                    return Err(Error::Invalid);
                }
                dir = dir.rsplit_once('/').map_or("", |(parent, _)| parent);
                dirs.entry(dir).or_default();
            }
        }
        while let Some((dir, children)) = dirs.pop_last() {
            let mut data = Vec::new();
            for (name, file) in children {
                data.extend(format!("{:o} {}\0", file.mode, name.trim_end_matches('/')).bytes());
                data.extend(file.id.0);
            }
            let id = self.store(Kind::Tree, data);
            if dir.is_empty() {
                return Ok(id);
            }
            let (parent, name) = dir.rsplit_once('/').unwrap_or(("", dir));
            dirs.entry(parent).or_default().insert(
                format!("{name}/"),
                File {
                    mode: 0o040_000,
                    id,
                },
            );
        }
        Err(Error::Invalid)
    }

    /// Creates, moves or deletes one reference if its old value still matches.
    ///
    /// # Errors
    /// Rejects invalid names, stale values, unknown objects and non-commit branches.
    pub fn update(&mut self, name: &str, old: Option<Oid>, new: Option<Oid>) -> Result<(), Error> {
        if !valid_ref(name) || old.is_none() && new.is_none() {
            return Err(Error::Invalid);
        }
        if old != self.refs.get(name).copied() {
            return Err(Error::Stale);
        }
        if let Some(id) = new {
            let object = self.object(id).ok_or(Error::Missing)?;
            if name.starts_with("refs/heads/") && object.kind != Kind::Commit {
                return Err(Error::Invalid);
            }
            if self.refs.keys().any(|other| {
                other.starts_with(&format!("{name}/")) || name.starts_with(&format!("{other}/"))
            }) {
                return Err(Error::Invalid);
            }
            if !self.loose.is_empty() {
                let sent = self.reachable([id])?;
                self.loose.retain(|id| !sent.contains(id));
            }
            self.refs.insert(name.to_owned(), id);
        } else {
            self.refs.remove(name);
        }
        Ok(())
    }

    /// Walks reachable commits once, children before parents.
    ///
    /// # Errors
    /// Returns an error for missing commits.
    pub fn history(&self, tip: Oid) -> Result<Vec<Oid>, Error> {
        let mut todo = vec![(tip, false)];
        let mut seen = BTreeSet::new();
        let mut result = Vec::new();
        while let Some((id, done)) = todo.pop() {
            if done {
                result.push(id);
            } else if seen.insert(id) {
                todo.push((id, true));
                todo.extend(
                    self.commit(id)?
                        .parents
                        .into_iter()
                        .map(|parent| (parent, false)),
                );
            }
        }
        result.reverse();
        Ok(result)
    }

    /// Finds a best common ancestor. In a criss-cross history the first in
    /// the head's topological order wins.
    ///
    /// # Errors
    /// Returns an error for unrelated or missing commits.
    pub fn merge_base(&self, base: Oid, head: Oid) -> Result<Oid, Error> {
        let ancestors: BTreeSet<_> = self.history(base)?.into_iter().collect();
        self.history(head)?
            .into_iter()
            .find(|id| ancestors.contains(id))
            .ok_or(Error::Unrelated)
    }

    /// Builds a merge without moving a ref. Rebase takes the original messages.
    /// Three-way text merges use Myers diffs. A rename with unchanged contents
    /// carries edits on the other side to the new path.
    ///
    /// # Errors
    /// Reports unrelated histories and paths that require manual resolution.
    pub fn merge(
        &mut self,
        base: Oid,
        head: Oid,
        method: Merge,
        who: Signature<'_>,
        message: &str,
    ) -> Result<Oid, Error> {
        let common = self.merge_base(base, head)?;
        if common == head {
            return Err(Error::Stale);
        }
        let by = who.line()?;
        if method == Merge::Rebase {
            return self.rebase(base, head, &by);
        }
        let files = self.combine(common, base, head)?;
        let parents = if method == Merge::Squash {
            &[base][..]
        } else {
            &[base, head][..]
        };
        let author = if method == Merge::Squash {
            self.commit(head)?.author.to_owned()
        } else {
            by.clone()
        };
        self.snapshot(&files, parents, &author, &by, message.as_bytes())
    }

    fn rebase(&mut self, mut base: Oid, head: Oid, by: &str) -> Result<Oid, Error> {
        let old: BTreeSet<_> = self.history(base)?.into_iter().collect();
        for id in self
            .history(head)?
            .into_iter()
            .rev()
            .filter(|id| !old.contains(id))
        {
            let commit = self.commit(id)?;
            let [parent] = commit.parents[..] else {
                continue;
            };
            let author = commit.author.to_owned();
            let message = commit.message.to_vec();
            let files = self.combine(parent, base, id)?;
            base = self.snapshot(&files, &[base], &author, by, &message)?;
        }
        Ok(base)
    }

    fn combine(&mut self, ancestor: Oid, base: Oid, head: Oid) -> Result<Files, Error> {
        let mut old = self.files(ancestor)?;
        let mut left = self.files(base)?;
        let mut right = self.files(head)?;
        let mut conflicts = Vec::new();
        renames(&mut old, &left, &mut right, &mut conflicts);
        renames(&mut old, &right, &mut left, &mut conflicts);
        let paths: BTreeSet<_> = old.keys().chain(left.keys()).chain(right.keys()).collect();
        let mut files = Files::new();
        for path in paths {
            let (before, a, b) = (old.get(path), left.get(path), right.get(path));
            let result = if a == b || b == before {
                a.copied()
            } else if a == before {
                b.copied()
            } else if let Some(file) = self.merge_file(before, a, b) {
                Some(file)
            } else {
                conflicts.push(path.clone());
                continue;
            };
            if let Some(file) = result {
                if path
                    .match_indices('/')
                    .any(|(at, _)| files.contains_key(&path[..at]))
                {
                    conflicts.push(path.clone());
                }
                files.insert(path.clone(), file);
            }
        }
        if conflicts.is_empty() {
            Ok(files)
        } else {
            Err(Error::Conflicts(conflicts))
        }
    }

    fn merge_file(
        &mut self,
        old: Option<&File>,
        a: Option<&File>,
        b: Option<&File>,
    ) -> Option<File> {
        let (old, a, b) = (old?, a?, b?);
        if [old, a, b]
            .iter()
            .any(|f| !matches!(f.mode, 0o100_644 | 0o100_755))
        {
            return None;
        }
        let mode = if old.mode == a.mode { b.mode } else { a.mode };
        let bytes = |f: &File| self.object(f.id).map(|o| o.data.as_ref());
        let (before, left, right) = (bytes(old)?, bytes(a)?, bytes(b)?);
        if [before, left, right]
            .iter()
            .any(|s| s.iter().take(8000).any(|b| *b == 0))
        {
            return None;
        }
        let data = diffy::merge_bytes(before, left, right).ok()?;
        Some(File {
            mode,
            id: self.store(Kind::Blob, data),
        })
    }
}

fn renames(old: &mut Files, side: &Files, other: &mut Files, conflicts: &mut Vec<String>) {
    let mut added = BTreeMap::new();
    for (path, file) in side.iter().rev() {
        if !old.contains_key(path) {
            added.entry(file.id).or_insert_with(Vec::new).push(path);
        }
    }
    let moved: Vec<_> = old
        .iter()
        .filter(|(p, _)| !side.contains_key(*p))
        .filter_map(|(p, f)| Some((p.clone(), *f, added.get_mut(&f.id)?.pop()?)))
        .collect();
    for (from, file, to) in moved {
        if other.contains_key(to) && !other.contains_key(&from) {
            old.remove(&from);
            old.insert(to.clone(), file);
            continue;
        }
        if !other.contains_key(&from) || other.contains_key(to) {
            conflicts.push(from);
            continue;
        }
        if let Some(value) = other.remove(&from) {
            other.insert(to.clone(), value);
            old.remove(&from);
            old.insert(to.clone(), file);
        }
    }
}

impl Git {
    pub(crate) fn can_merge(&self, base: Oid, head: Oid) -> bool {
        self.merge_base(base, head)
            .is_ok_and(|common| common != head && self.clone().combine(common, base, head).is_ok())
    }
}
