//! The libraries and programs of the SDK's Lake package, as Lake reads them
//! from the root `lakefile.lean`: its `libraries` target (built by `lake
//! build`) writes each library's name, source folder, roots and globs to
//! `.lake/build/libraries.json`, and its `executables` target each program's
//! name, source folder and root module to `.lake/build/executables.json`.

use std::fs;
use std::io::{self, Error};
use std::path::{Path, PathBuf};

use serde::Deserialize;

/// Where the `libraries` target writes the metadata, below the root.
const METADATA: &str = ".lake/build/libraries.json";

/// Where the `executables` target writes the programs, below the root.
const EXECUTABLES: &str = ".lake/build/executables.json";

/// One `lean_lib` of the package.
#[derive(Debug, Deserialize)]
pub struct Library {
    pub name: String,
    /// Its source folder, relative to the root.
    #[serde(rename = "srcDir")]
    pub src_dir: PathBuf,
    pub roots: Vec<String>,
    /// Its globs as Lake writes them: `A`, `A.+` (the submodules of `A`),
    /// `A.*` (`A` and its submodules).
    pub globs: Vec<String>,
    /// Whether `lake build` builds it.
    pub default: bool,
}

/// One `lean_exe` of the package: a program, such as a table generator.
#[derive(Debug, Deserialize)]
pub struct Executable {
    /// Its source folder, relative to the root.
    #[serde(rename = "srcDir")]
    pub src_dir: PathBuf,
    /// Its root module, which holds `main`.
    pub root: String,
}

/// Whether `module` is `prefix` or below it, by name components.
fn under(prefix: &str, module: &str) -> bool {
    module == prefix
        || module
            .strip_prefix(prefix)
            .is_some_and(|rest| rest.starts_with('.'))
}

/// Whether a glob, as Lake writes it, matches `module` (`Lake.Glob.matches`).
fn matches(glob: &str, module: &str) -> bool {
    if let Some(prefix) = glob.strip_suffix(".*") {
        under(prefix, module)
    } else if let Some(prefix) = glob.strip_suffix(".+") {
        under(prefix, module) && module != prefix
    } else {
        glob == module
    }
}

impl Library {
    /// Whether Lake builds `module` in this library
    /// (`Lake.LeanLibConfig.isBuildableModule`).
    pub fn builds(&self, module: &str) -> bool {
        self.globs.iter().any(|glob| matches(glob, module))
            || self.roots.iter().any(|root| {
                under(root, module) && self.globs.iter().any(|glob| matches(glob, root))
            })
    }

    /// Whether one of its globs names `module`: the modules Lake builds for
    /// the library itself (`Lake.LeanLib.getModuleArray`), before their
    /// imports.
    pub fn globbed(&self, module: &str) -> bool {
        self.globs.iter().any(|glob| matches(glob, module))
    }
}

/// The JSON file `file` below the root, which a target of the lakefile writes.
fn read_json<T: serde::de::DeserializeOwned>(
    root: &Path,
    file: &str,
    target: &str,
) -> io::Result<T> {
    let path = root.join(file);
    let text = fs::read_to_string(&path).map_err(|error| {
        Error::other(format!(
            "{}: {error}; `lake build {target}` writes it",
            path.display()
        ))
    })?;
    serde_json::from_str(&text)
        .map_err(|error| Error::other(format!("{}: {error}", path.display())))
}

/// The package's libraries, in the lakefile's order.
pub fn read(root: &Path) -> io::Result<Vec<Library>> {
    let mut libraries: Vec<Library> = read_json(root, METADATA, "libraries")?;
    // Lake writes a library in the package's own folder as `.`.
    for library in &mut libraries {
        if library.src_dir == Path::new(".") {
            library.src_dir = PathBuf::new();
        }
    }
    Ok(libraries)
}

/// The package's programs, in the lakefile's order.
pub fn executables(root: &Path) -> io::Result<Vec<Executable>> {
    let mut executables: Vec<Executable> = read_json(root, EXECUTABLES, "executables")?;
    for executable in &mut executables {
        if executable.src_dir == Path::new(".") {
            executable.src_dir = PathBuf::new();
        }
    }
    Ok(executables)
}

/// The library Lake builds `module` in: the last one that builds it
/// (`Lake.Package.findModule?`).
pub fn owner<'a>(libraries: &'a [Library], module: &str) -> Option<&'a Library> {
    libraries
        .iter()
        .rev()
        .find(|library| library.builds(module))
}

/// The modules of `library` that have a source file: each `.lean` file below
/// its source folder, outside hidden folders and the source folders of the
/// other libraries, that Lake builds in `library`, by module name with its
/// path relative to the source folder.
pub fn modules(
    root: &Path,
    libraries: &[Library],
    library: &Library,
) -> io::Result<Vec<(String, PathBuf)>> {
    let mut found = Vec::new();
    let mut pending = vec![PathBuf::new()];
    while let Some(relative) = pending.pop() {
        let folder = library.src_dir.join(&relative);
        for entry in fs::read_dir(root.join(&folder))? {
            let entry = entry?;
            let name = entry.file_name();
            let path = relative.join(&name);
            if entry.file_type()?.is_dir() {
                let inner = folder.join(&name);
                if !name.to_string_lossy().starts_with('.')
                    && !libraries.iter().any(|other| other.src_dir == inner)
                {
                    pending.push(path);
                }
            } else if path
                .extension()
                .is_some_and(|extension| extension == "lean")
            {
                let module = path
                    .with_extension("")
                    .components()
                    .map(|part| part.as_os_str().to_string_lossy())
                    .collect::<Vec<_>>()
                    .join(".");
                if owner(libraries, &module).is_some_and(|found| found.name == library.name) {
                    found.push((module, path));
                }
            }
        }
    }
    found.sort();
    Ok(found)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn library(name: &str, roots: &[&str], globs: &[&str]) -> Library {
        Library {
            name: name.to_owned(),
            src_dir: PathBuf::from(name),
            roots: roots.iter().map(|root| (*root).to_owned()).collect(),
            globs: globs.iter().map(|glob| (*glob).to_owned()).collect(),
            default: true,
        }
    }

    #[test]
    fn modules_belong_to_the_library_lake_builds_them_in() {
        let libraries = [
            library("spec", &["Dns.Spec"], &["Dns.Spec.*"]),
            library("proofs", &["TcpLayer"], &["TcpLayer.+"]),
            library("single", &["Table", "Queue"], &["Table", "Queue"]),
        ];
        let name = |module| owner(&libraries, module).map(|library| library.name.as_str());
        assert_eq!(name("Dns.Spec"), Some("spec"));
        assert_eq!(name("Dns.Spec.Message"), Some("spec"));
        assert_eq!(name("Dns.Facts"), None);
        assert_eq!(name("TcpLayer.Step"), Some("proofs"));
        assert_eq!(name("TcpLayer"), None);
        assert_eq!(name("Queue"), Some("single"));
        // A root's submodules, imported by the root, are the library's too.
        assert_eq!(name("Queue.Facts"), Some("single"));
        assert_eq!(name("Queues"), None);
    }
}
