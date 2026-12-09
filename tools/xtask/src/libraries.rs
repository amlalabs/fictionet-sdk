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

/// A library's fragile-proof lint switch.
#[derive(Debug, Default, Clone, Copy, PartialEq, Eq, Deserialize)]
#[serde(rename_all = "lowercase")]
pub enum Switch {
    /// Its refused sites are counted, not errors.
    #[default]
    Off,
    /// `weak.fragile.enabled`: its refused sites but the strict ones are
    /// errors.
    On,
    /// `weak.fragile.strict` too: every refused site is an error.
    Strict,
}

impl Switch {
    /// Whether a refused site, strict or not, is an error under it.
    pub const fn refuses(self, strict: bool) -> bool {
        match self {
            Self::Off => false,
            Self::On => !strict,
            Self::Strict => true,
        }
    }

    /// Its name, as the lakefile writes it.
    pub const fn name(self) -> &'static str {
        match self {
            Self::Off => "off",
            Self::On => "on",
            Self::Strict => "strict",
        }
    }
}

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
    /// Whether it loads the lint plugin (`FragileLint`).
    pub lint: bool,
    /// Which of the fragile-proof lint's refused sites fail its build.
    #[serde(default)]
    pub switch: Switch,
    /// The Lean options it builds with, as `lean` arguments (`-Dname=value`).
    #[serde(default)]
    pub options: Vec<String>,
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
    /// Whether it is a library a tool writes: a crate's translation (the
    /// one root `<Module>`) or its `<Module>Pz`, which `cargo xtask aeneas`
    /// writes, or its counted twins `<Module>Counted`, which `cargo xtask
    /// counted` writes, given the translations' modules.
    pub fn generated(&self, modules: &[String]) -> bool {
        let [root] = self.roots.as_slice() else {
            return false;
        };
        modules.iter().any(|module| {
            root == module || *root == format!("{module}Pz") || *root == format!("{module}Counted")
        })
    }

    /// Whether it sets the lint's `fragile.meta` (with or without `weak.`),
    /// which allows its meta code to change the options or the scope.
    pub fn meta(&self) -> bool {
        self.options.iter().any(|option| {
            option
                .strip_prefix("-D")
                .and_then(|o| o.split_once('='))
                .is_some_and(|(name, value)| {
                    name.strip_prefix("weak.").unwrap_or(name) == "fragile.meta" && value != "false"
                })
        })
    }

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
