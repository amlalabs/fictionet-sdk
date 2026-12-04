//! The Lean packages that hold reached hand-written declarations, and
//! their built modules: where the witness search looks.

use std::collections::BTreeMap;
use std::fs;
use std::io::{self, Error};
use std::path::{Path, PathBuf};

use super::walk::Walk;

/// A Lean package of the tree.
#[derive(Debug, PartialEq, Eq)]
pub struct Package {
    /// Its folder.
    pub dir: PathBuf,
    /// The name its lakefile declares.
    pub name: String,
}

/// The packages holding the reached `a` and `b` declarations of `walk`:
/// for each declaration's file, the nearest folder above it with a
/// `lakefile.lean`, inside `tree`.
pub fn of(tree: &Path, walk: &Walk) -> io::Result<Vec<Package>> {
    let mut found: BTreeMap<PathBuf, String> = BTreeMap::new();
    for node in walk.nodes.iter().filter(|n| n.counted()) {
        let mut dir = Path::new(&node.f).parent();
        while let Some(d) = dir {
            if !d.starts_with(tree) {
                return Err(Error::other(format!(
                    "{} is outside {}",
                    node.f,
                    tree.display()
                )));
            }
            if found.contains_key(d) {
                break;
            }
            let lakefile = d.join("lakefile.lean");
            if lakefile.exists() {
                let name = package_name(&fs::read_to_string(&lakefile)?).ok_or_else(|| {
                    Error::other(format!("{} declares no package", lakefile.display()))
                })?;
                found.insert(d.to_owned(), name);
                break;
            }
            dir = d.parent();
        }
    }
    Ok(found
        .into_iter()
        .map(|(dir, name)| Package { dir, name })
        .collect())
}

/// The name a lakefile declares: `package <name>`.
pub fn package_name(lakefile: &str) -> Option<String> {
    lakefile.lines().find_map(|line| {
        let mut words = line.split_whitespace();
        (words.next() == Some("package"))
            .then(|| words.next().map(str::to_owned))
            .flatten()
    })
}

/// The built hand-written modules of the package in `dir`: each `.lean`
/// file under it (not in `.lake`, not the lakefile, not in a folder that is
/// a package of its own) whose `.olean` its build wrote, without the
/// generated translation (modules whose name starts with `Fictionet`).
pub fn modules(dir: &Path) -> io::Result<Vec<String>> {
    let mut out = Vec::new();
    collect(dir, dir, &mut out)?;
    out.sort();
    Ok(out)
}

/// The modules under `folder` of the package in `dir`.
fn collect(dir: &Path, folder: &Path, out: &mut Vec<String>) -> io::Result<()> {
    for entry in fs::read_dir(folder)? {
        let path = entry?.path();
        let name = path
            .file_name()
            .map(|n| n.to_string_lossy().into_owned())
            .unwrap_or_default();
        if path.is_dir() {
            if name.starts_with('.') || path.join("lakefile.lean").exists() {
                continue;
            }
            collect(dir, &path, out)?;
            continue;
        }
        if path.extension().is_none_or(|e| e != "lean") || name == "lakefile.lean" {
            continue;
        }
        let Ok(relative) = path.strip_prefix(dir) else {
            continue;
        };
        let module = relative
            .with_extension("")
            .components()
            .map(|c| c.as_os_str().to_string_lossy().into_owned())
            .collect::<Vec<_>>()
            .join(".");
        if module.starts_with("Fictionet") {
            continue;
        }
        let olean = dir
            .join(".lake/build/lib/lean")
            .join(relative.with_extension("olean"));
        if olean.exists() {
            out.push(module);
        }
    }
    Ok(())
}
