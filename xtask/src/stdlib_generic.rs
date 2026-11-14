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
//! `Target::Async`. The run's `TaskWaker` bound is allowed only in the
//! handle connections' files, until their handles go.
//!
//! It also prints how many bounds under `src/stdlib` name the run's
//! `Spawn`, the trait of a step that starts async code. The count does not
//! fail the check; it shows the stdlib's async callers going.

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

/// The run's state trait for a connection that waits on its task's waker,
/// which the core does not see: a proc that waits that way cannot be
/// forked or explored.
const WAKER: &str = "TaskWaker";

/// The only files under `src/stdlib` that may bound a state by
/// [`WAKER`]: the handle connections. Each leaves this list when its
/// handle goes: TCP and UDP when their connections become procs of their
/// own (M5.T), and the opened stack and the tunnel when the stack runner
/// becomes a step (M5.C).
const WAKER_HOMES: [&str; 4] = [
    "network/tcp.rs",
    "network/udp.rs",
    "services/stack/open.rs",
    "services/stack/tunnel.rs",
];

pub fn run(args: &[String]) -> Result {
    if !args.is_empty() {
        return Err("expected stdlib-generic with no arguments".into());
    }
    let root = Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .ok_or("xtask lives in the repository")?;
    let spawn = check(&root.join("src/stdlib"))?;
    println!("stdlib-generic: {spawn} bounds on the run's Spawn under src/stdlib");
    Ok(())
}

/// Fails with every place under `stdlib` that names the async world.
/// Otherwise gives how many bounds there name the run's [`SPAWN`] trait:
/// steps that still start async code, which go as the stdlib's async
/// callers become steps.
pub fn check(stdlib: &Path) -> Result<usize> {
    let mut files = Vec::new();
    rust_files(stdlib, &mut files)?;
    files.sort();
    let mut found = Vec::new();
    let mut spawn = SpawnBounds::default();
    for file in &files {
        let text = std::fs::read_to_string(file)?;
        let parsed = syn::parse_file(&text).map_err(|e| format!("{}: {e}", file.display()))?;
        spawn.visit_file(&parsed);
        let waits_on_tasks = WAKER_HOMES.iter().any(|home| {
            file.strip_prefix(stdlib)
                .is_ok_and(|at| at == Path::new(home))
        });
        for name in names(&parsed, waits_on_tasks) {
            found.push(format!("{}: {name}", file.display()));
        }
    }
    if found.is_empty() {
        return Ok(spawn.0);
    }
    Err(format!(
        "the stdlib names the async world; bound the state by its traits and the proc type by \
         From instead:\n{}",
        found.join("\n")
    )
    .into())
}

/// Each name of the async world in `file`, in order. `TaskWaker` counts
/// unless `waits_on_tasks`.
fn names(file: &syn::File, waits_on_tasks: bool) -> Vec<String> {
    let mut finder = Finder {
        found: Vec::new(),
        waits_on_tasks,
    };
    finder.visit_file(file);
    finder.found
}

struct Finder {
    found: Vec<String>,
    /// Whether the file is one of [`WAKER_HOMES`].
    waits_on_tasks: bool,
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
            let waker = name == WAKER && !self.waits_on_tasks;
            if task || waker || ASYNC_WORLD.contains(&name.as_str()) {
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

/// The run's trait for a state that starts async code from a step.
const SPAWN: &str = "Spawn";

/// Counts trait bounds that name [`SPAWN`], wherever they are written: on
/// a type parameter, in a `where` clause, or in `impl Trait`.
#[derive(Default)]
struct SpawnBounds(usize);

impl<'ast> Visit<'ast> for SpawnBounds {
    fn visit_trait_bound(&mut self, bound: &'ast syn::TraitBound) {
        if bound
            .path
            .segments
            .last()
            .is_some_and(|last| last.ident == SPAWN)
        {
            self.0 += 1;
        }
        syn::visit::visit_trait_bound(self, bound);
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
        names(&file, false)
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
    fn the_task_waker_is_found_outside_the_handle_files() {
        let code = "impl<S: TaskWaker<P>, P> Connection<S, P> for X {}";
        let file = syn::parse_file(code).unwrap();
        assert_eq!(names(&file, false), ["TaskWaker"]);
        assert!(names(&file, true).is_empty());
    }

    #[test]
    fn bounds_on_spawn_are_counted_wherever_they_are_written() {
        let code = "impl<S: Network + Spawn, P> Step<S, P> for X {}\n\
                    fn f<S>(s: S) where S: fictionet::run::Spawn {}\n\
                    fn g(s: &mut impl Spawn) {}\n\
                    fn h<S: Network>(s: S) {}\n\
                    fn spawn() { let _ = Spawned::new(); }";
        let mut spawn = SpawnBounds::default();
        spawn.visit_file(&syn::parse_file(code).unwrap());
        assert_eq!(spawn.0, 3);
    }

    #[test]
    fn the_stdlib_names_no_part_of_the_async_world() {
        let stdlib = Path::new(env!("CARGO_MANIFEST_DIR")).join("../src/stdlib");
        if let Err(found) = check(&stdlib) {
            panic!("{found}");
        }
    }
}
