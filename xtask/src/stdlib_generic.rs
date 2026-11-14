//! The stdlib's steps are written for any world: no code under
//! `src/stdlib` names the async world's state, its proc type, or its
//! tasks.
//!
//! A stdlib step bounds the world's state by the traits it needs, such as
//! `Network`, and its proc type by `From` of the procs it spawns. One that
//! named `AsyncState`, `RunProc`, `AsyncProcs` or the task type `Async`
//! would run only in `run` and `lab`, and a world that forks could not use
//! it. Each file is parsed, so comments and strings do not count, and
//! neither does another type's `Async`, such as a variant written
//! `Target::Async`.

use std::path::{Path, PathBuf};

use syn::visit::Visit;

use crate::Result;

/// Names that are always the async world's.
const ASYNC_WORLD: [&str; 3] = ["AsyncState", "RunProc", "AsyncProcs"];

/// The async world's task type, which other types may also name a variant
/// or a field.
const TASK: &str = "Async";

/// Path segments after which `Async` is the run's task type.
const TASK_HOMES: [&str; 3] = ["crate", "fictionet", "run"];

pub fn run(args: &[String]) -> Result {
    if !args.is_empty() {
        return Err("expected stdlib-generic with no arguments".into());
    }
    let root = Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .ok_or("xtask lives in the repository")?;
    check(&root.join("src/stdlib"))
}

/// Fails with every place under `stdlib` that names the async world.
pub fn check(stdlib: &Path) -> Result {
    let mut files = Vec::new();
    rust_files(stdlib, &mut files)?;
    files.sort();
    let mut found = Vec::new();
    for file in &files {
        let text = std::fs::read_to_string(file)?;
        let parsed = syn::parse_file(&text).map_err(|e| format!("{}: {e}", file.display()))?;
        for name in names(&parsed) {
            found.push(format!("{}: {name}", file.display()));
        }
    }
    if found.is_empty() {
        return Ok(());
    }
    Err(format!(
        "the stdlib names the async world; bound the state by its traits and the proc type by \
         From instead:\n{}",
        found.join("\n")
    )
    .into())
}

/// Each name of the async world in `file`, in order.
fn names(file: &syn::File) -> Vec<String> {
    let mut finder = Finder::default();
    finder.visit_file(file);
    finder.found
}

#[derive(Default)]
struct Finder {
    found: Vec<String>,
}

impl Finder {
    /// Notes `segments`, a path, if it names the async world.
    fn path(&mut self, segments: &[&syn::Ident]) {
        for (at, ident) in segments.iter().enumerate() {
            let name = ident.to_string();
            let task = name == TASK
                && match at.checked_sub(1) {
                    None => true,
                    Some(before) => TASK_HOMES.iter().any(|home| segments[before] == home),
                };
            if task || ASYNC_WORLD.contains(&name.as_str()) {
                self.found.push(name);
            }
        }
    }

    /// Notes each path a `use` tree imports under `prefix`.
    fn tree<'a>(&mut self, prefix: &mut Vec<&'a syn::Ident>, tree: &'a syn::UseTree) {
        match tree {
            syn::UseTree::Path(path) => {
                prefix.push(&path.ident);
                self.tree(prefix, &path.tree);
                prefix.pop();
            }
            syn::UseTree::Name(name) => {
                prefix.push(&name.ident);
                self.path(prefix);
                prefix.pop();
            }
            syn::UseTree::Rename(rename) => {
                prefix.push(&rename.ident);
                self.path(prefix);
                prefix.pop();
            }
            syn::UseTree::Glob(_) => {}
            syn::UseTree::Group(group) => {
                for tree in &group.items {
                    self.tree(prefix, tree);
                }
            }
        }
    }
}

impl<'ast> Visit<'ast> for Finder {
    fn visit_path(&mut self, path: &'ast syn::Path) {
        let segments: Vec<_> = path.segments.iter().map(|s| &s.ident).collect();
        self.path(&segments);
        syn::visit::visit_path(self, path);
    }

    fn visit_item_use(&mut self, item: &'ast syn::ItemUse) {
        self.tree(&mut Vec::new(), &item.tree);
    }
}

fn rust_files(dir: &Path, out: &mut Vec<PathBuf>) -> Result {
    for entry in std::fs::read_dir(dir)? {
        let path = entry?.path();
        if path.is_dir() {
            rust_files(&path, out)?;
        } else if path.extension().is_some_and(|ext| ext == "rs") {
            out.push(path);
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    fn found(code: &str) -> Vec<String> {
        let file = syn::parse_file(code).unwrap();
        names(&file)
    }

    #[test]
    fn the_async_world_is_found_in_code() {
        assert_eq!(found("impl Step<AsyncState, P> for X {}"), ["AsyncState"]);
        assert_eq!(
            found("use crate::run::{Async, RunProc};"),
            ["Async", "RunProc"]
        );
        assert_eq!(found("fn f(task: fictionet::Async) {}"), ["Async"]);
        assert_eq!(found("type P = Proc<AsyncProcs>;"), ["AsyncProcs"]);
    }

    #[test]
    fn comments_strings_and_other_types_async_are_not() {
        assert!(found("/// Runs in an [`Async`] task.\nfn f() {}").is_empty());
        assert!(found("const KIND: &str = \"Async\";").is_empty());
        assert!(found("enum Target { Async { id: u64 } }").is_empty());
        assert!(found("fn f(t: Target) -> bool { matches!(t, Target::Async { .. }) }").is_empty());
        assert!(found("fn f() -> Target { Target::Async { id: 1 } }").is_empty());
        assert!(found("struct MyAsyncState;").is_empty());
    }

    #[test]
    fn the_stdlib_names_no_part_of_the_async_world() {
        let stdlib = Path::new(env!("CARGO_MANIFEST_DIR")).join("../src/stdlib");
        if let Err(found) = check(&stdlib) {
            panic!("{found}");
        }
    }
}
