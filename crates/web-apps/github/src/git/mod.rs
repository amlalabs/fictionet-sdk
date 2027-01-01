//! Git objects, references and smart HTTP.
//!
//! Objects keep their exact bytes, including signatures and unknown headers.
//! Paths for editing and merging must be UTF-8. Transfer preserves other paths.
//! See the [pack format](https://git-scm.com/docs/gitformat-pack) and
//! [protocol](https://git-scm.com/docs/gitprotocol-v2).

use alloc::collections::{BTreeMap, BTreeSet};
use alloc::format;
use alloc::string::{String, ToString};
use alloc::sync::Arc;
use alloc::vec::Vec;
use core::{fmt, str::FromStr};
use serde::{Deserialize, Serialize};
use sha1::{Digest, Sha1};

/// A Git SHA-1 object name.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
#[serde(try_from = "String", into = "String")]
pub struct Oid([u8; 20]);

impl Oid {
    /// The absent side of a ref creation or deletion.
    pub const ZERO: Self = Self([0; 20]);
}

impl fmt::Display for Oid {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        for byte in self.0 {
            write!(f, "{byte:02x}")?;
        }
        Ok(())
    }
}

impl fmt::Debug for Oid {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Display::fmt(self, f)
    }
}

impl FromStr for Oid {
    type Err = Error;
    fn from_str(value: &str) -> Result<Self, Error> {
        if value.len() != 40 || !value.bytes().all(|b| b.is_ascii_hexdigit()) {
            return Err(Error::Invalid);
        }
        let mut bytes = [0; 20];
        for (i, byte) in bytes.iter_mut().enumerate() {
            *byte = u8::from_str_radix(&value[2 * i..2 * i + 2], 16).map_err(|_| Error::Invalid)?;
        }
        Ok(Self(bytes))
    }
}

impl TryFrom<String> for Oid {
    type Error = Error;
    fn try_from(s: String) -> Result<Self, Error> {
        s.parse()
    }
}

impl From<Oid> for String {
    fn from(id: Oid) -> Self {
        id.to_string()
    }
}

/// Why a Git operation failed.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Error {
    /// Invalid Git data, path or ref name.
    Invalid,
    /// A pack is corrupt or incomplete.
    Pack,
    /// An object or reference is missing.
    Missing,
    /// A reference moved since the caller read it.
    Stale,
    /// This branch requires a pull request.
    Protected,
    /// A file exceeds the hosting limit.
    Large,
    /// The two histories have no common ancestor.
    Unrelated,
    /// Paths with conflicting edits.
    Conflicts(Vec<String>),
}

impl fmt::Display for Error {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            Self::Invalid => "invalid object, path or reference",
            Self::Pack => "invalid pack",
            Self::Missing => "missing object or reference",
            Self::Stale => "stale info",
            Self::Protected => "protected branch hook declined",
            Self::Large => "file exceeds the 100 MiB limit",
            Self::Unrelated => "unrelated histories",
            Self::Conflicts(paths) => return write!(f, "merge conflicts in {}", paths.join(", ")),
        })
    }
}
impl core::error::Error for Error {}

/// The four kinds of objects stored by Git.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "lowercase")]
#[repr(u8)]
pub enum Kind {
    /// A snapshot and its history.
    Commit = 1,
    /// A directory.
    Tree = 2,
    /// File contents.
    Blob = 3,
    /// An annotated tag.
    Tag = 4,
}

impl Kind {
    /// The Git type name.
    #[must_use]
    pub const fn name(self) -> &'static str {
        match self {
            Self::Commit => "commit",
            Self::Tree => "tree",
            Self::Blob => "blob",
            Self::Tag => "tag",
        }
    }
}

/// One immutable, uncompressed Git object.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct Object {
    /// Object type.
    pub kind: Kind,
    /// Contents without the loose object header.
    pub data: Arc<[u8]>,
}

impl Object {
    /// The name of this object in any repository.
    #[must_use]
    pub fn id(&self) -> Oid {
        let mut hash = Sha1::new();
        hash.update(format!("{} {}\0", self.kind.name(), self.data.len()));
        hash.update(&self.data);
        Oid(hash.finalize().into())
    }

    fn links(&self) -> Result<Vec<(Oid, Kind)>, Error> {
        let mut links = Vec::new();
        match self.kind {
            Kind::Blob => {}
            Kind::Tree => {
                for (file, _) in entries(&self.data)? {
                    match file.mode {
                        0o040_000 => links.push((file.id, Kind::Tree)),
                        0o160_000 => {}
                        _ => links.push((file.id, Kind::Blob)),
                    }
                }
            }
            Kind::Commit => {
                let commit = Commit::parse(&self.data)?;
                links.push((commit.tree, Kind::Tree));
                links.extend(commit.parents.into_iter().map(|p| (p, Kind::Commit)));
            }
            Kind::Tag => {
                let head = headers(&self.data)?;
                let name = field(head, "type ")?;
                let kind = [Kind::Blob, Kind::Commit, Kind::Tree, Kind::Tag]
                    .into_iter()
                    .find(|kind| kind.name() == name)
                    .ok_or(Error::Invalid)?;
                field(head, "tag ")?;
                links.push((field(head, "object ")?.parse()?, kind));
            }
        }
        Ok(links)
    }
}

pub(crate) fn headers(data: &[u8]) -> Result<&str, Error> {
    let end = data
        .windows(2)
        .position(|w| w == b"\n\n")
        .ok_or(Error::Invalid)?;
    str::from_utf8(&data[..end]).map_err(|_| Error::Invalid)
}

pub(crate) fn field<'a>(head: &'a str, key: &str) -> Result<&'a str, Error> {
    head.lines()
        .find_map(|line| line.strip_prefix(key))
        .ok_or(Error::Invalid)
}

/// A commit read from a repository.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Commit<'a> {
    /// Root directory.
    pub tree: Oid,
    /// Parents, first parent first.
    pub parents: Vec<Oid>,
    /// Author including time and zone.
    pub author: &'a str,
    /// Committer including time and zone.
    pub committer: &'a str,
    /// Exact message bytes.
    pub message: &'a [u8],
}

impl<'a> Commit<'a> {
    fn parse(data: &'a [u8]) -> Result<Self, Error> {
        let head = headers(data)?;
        let parents = head
            .lines()
            .filter_map(|line| line.strip_prefix("parent "))
            .map(str::parse)
            .collect::<Result<_, _>>()?;
        Ok(Self {
            tree: field(head, "tree ")?.parse()?,
            parents,
            author: field(head, "author ")?,
            committer: field(head, "committer ")?,
            message: &data[head.len() + 2..],
        })
    }
}

/// A file, symbolic link or submodule in a snapshot.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct File {
    /// Git mode, in octal as in `0o100_644`.
    pub mode: u32,
    /// Blob or submodule commit.
    pub id: Oid,
}

/// Paths relative to the root of one commit.
pub type Files = BTreeMap<String, File>;

pub(crate) fn entries(mut data: &[u8]) -> Result<Vec<(File, &[u8])>, Error> {
    let mut files = Vec::new();
    let mut names = BTreeSet::new();
    while !data.is_empty() {
        let end = data.iter().position(|b| *b == 0).ok_or(Error::Invalid)?;
        let (entry, rest) = data.split_at(end);
        let space = entry
            .iter()
            .position(|b| *b == b' ')
            .ok_or(Error::Invalid)?;
        let mode = str::from_utf8(&entry[..space])
            .ok()
            .and_then(|s| u32::from_str_radix(s, 8).ok())
            .ok_or(Error::Invalid)?;
        let name = &entry[space + 1..];
        if !matches!(
            mode,
            0o040_000 | 0o100_644 | 0o100_755 | 0o120_000 | 0o160_000
        ) || !valid_component(name)
            || !names.insert(name)
        {
            return Err(Error::Invalid);
        }
        let (bytes, tail) = rest[1..].split_at_checked(20).ok_or(Error::Invalid)?;
        files.push((
            File {
                mode,
                id: Oid(bytes.try_into().map_err(|_| Error::Invalid)?),
            },
            name,
        ));
        data = tail;
    }
    Ok(files)
}

fn valid_component(name: &[u8]) -> bool {
    !matches!(name, b"" | b"." | b"..")
        && !name.eq_ignore_ascii_case(b".git")
        && !name.contains(&0)
        && !name.contains(&b'/')
}

/// A Git database. Clones share immutable object bytes.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Git {
    objects: BTreeMap<Oid, Object>,
    refs: BTreeMap<String, Oid>,
    loose: BTreeSet<Oid>,
}

impl Git {
    /// All direct refs. HEAD is supplied by the hosting repository.
    #[must_use]
    pub const fn refs(&self) -> &BTreeMap<String, Oid> {
        &self.refs
    }

    /// Reads an object, including one no longer named by any ref.
    #[must_use]
    pub fn object(&self, id: Oid) -> Option<&Object> {
        self.objects.get(&id)
    }

    /// Finds a branch, tag, full ref or object name. Follows annotated tags.
    #[must_use]
    pub fn resolve(&self, name: &str) -> Option<Oid> {
        let mut id = self
            .refs
            .get(name)
            .or_else(|| self.refs.get(&format!("refs/heads/{name}")))
            .or_else(|| self.refs.get(&format!("refs/tags/{name}")))
            .copied()
            .or_else(|| name.parse().ok().filter(|id| self.published(*id)))?;
        loop {
            let object = self.object(id)?;
            if object.kind != Kind::Tag {
                return Some(id);
            }
            id = field(headers(&object.data).ok()?, "object ")
                .ok()?
                .parse()
                .ok()?;
        }
    }

    /// Reads a commit.
    ///
    /// # Errors
    /// The object must exist and be a commit.
    pub fn commit(&self, id: Oid) -> Result<Commit<'_>, Error> {
        let obj = self.object(id).ok_or(Error::Missing)?;
        if obj.kind != Kind::Commit {
            return Err(Error::Invalid);
        }
        Commit::parse(&obj.data)
    }

    /// Walks the snapshot of a commit.
    ///
    /// # Errors
    /// The commit and all its trees must exist. Names must be UTF-8.
    pub fn files(&self, id: Oid) -> Result<Files, Error> {
        self.tree_files(self.commit(id)?.tree, false)
    }

    pub(crate) fn tree_files(&self, tree: Oid, include_dirs: bool) -> Result<Files, Error> {
        if self.object(tree).is_none_or(|o| o.kind != Kind::Tree) {
            return Err(Error::Missing);
        }
        let mut todo = alloc::vec![(String::new(), tree)];
        let mut files = Files::new();
        while let Some((prefix, tree)) = todo.pop() {
            for (file, name) in entries(&self.object(tree).ok_or(Error::Missing)?.data)? {
                let name = str::from_utf8(name).map_err(|_| Error::Invalid)?;
                let path = format!("{prefix}{name}");
                if file.mode == 0o040_000 {
                    if include_dirs {
                        files.insert(path.clone(), file);
                    }
                    todo.push((path + "/", file.id));
                } else {
                    files.insert(path, file);
                }
            }
        }
        Ok(files)
    }

    pub(crate) fn published(&self, id: Oid) -> bool {
        self.loose.contains(&id)
            || self
                .reachable(self.refs.values().copied())
                .is_ok_and(|ids| ids.contains(&id))
    }

    /// Writes one object without moving a ref. Its dependencies must be present.
    ///
    /// # Errors
    /// Rejects malformed objects, missing dependencies and oversized blobs.
    pub fn write(&mut self, object: Object) -> Result<Oid, Error> {
        if object.kind == Kind::Blob && object.data.len() > MAX_FILE {
            return Err(Error::Large);
        }
        for (id, kind) in object.links()? {
            if self.object(id).ok_or(Error::Missing)?.kind != kind {
                return Err(Error::Invalid);
            }
        }
        let id = object.id();
        self.loose.insert(id);
        self.objects.insert(id, object);
        Ok(id)
    }

    fn reachable(&self, roots: impl IntoIterator<Item = Oid>) -> Result<BTreeSet<Oid>, Error> {
        let mut todo: Vec<_> = roots.into_iter().collect();
        let mut seen = BTreeSet::new();
        while let Some(id) = todo.pop() {
            if seen.insert(id) {
                for (child, kind) in self.object(id).ok_or(Error::Missing)?.links()? {
                    if self.object(child).ok_or(Error::Missing)?.kind != kind {
                        return Err(Error::Invalid);
                    }
                    todo.push(child);
                }
            }
        }
        Ok(seen)
    }

    fn store(&mut self, kind: Kind, data: impl Into<Arc<[u8]>>) -> Oid {
        let object = Object {
            kind,
            data: data.into(),
        };
        let id = object.id();
        self.objects.insert(id, object);
        id
    }
}

mod change;
mod diff;
pub use diff::Diff;
mod pack;
mod protocol;
pub use change::{Merge, Signature, valid_ref};
pub use protocol::{Push, Update};

const MAX_FILE: usize = 100 * 1024 * 1024;

impl Git {
    pub(crate) fn import(&mut self, other: &Self, tip: Oid) -> Result<(), Error> {
        for id in other.reachable([tip])? {
            self.objects
                .entry(id)
                .or_insert_with(|| other.objects[&id].clone());
        }
        Ok(())
    }
}

impl Git {
    pub(crate) fn subtree(&self, tip: Oid, path: &str) -> Result<Oid, Error> {
        let mut tree = self.commit(tip)?.tree;
        for name in path.split('/') {
            let data = &self.object(tree).ok_or(Error::Missing)?.data;
            let (file, _) = entries(data)?
                .into_iter()
                .find(|(file, n)| file.mode == 0o040_000 && *n == name.as_bytes())
                .ok_or(Error::Missing)?;
            tree = file.id;
        }
        Ok(tree)
    }
}
