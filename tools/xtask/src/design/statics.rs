//! Check 8: no global state in Rust. No `static mut`, and no `static`
//! whose type holds state that can change through a shared reference.

use std::fs;
use std::io::{self, Write};
use std::path::Path;

use syn::visit::{self, Visit};

use super::text;

/// The types whose value can change through a shared reference, besides
/// every type named `Atomic...`.
const CHANGING: [&str; 7] = [
    "Mutex", "RwLock", "Cell", "RefCell", "OnceLock", "LazyLock", "OnceCell",
];

/// Whether a type named `name` can change through a shared reference.
fn changes(name: &str) -> bool {
    name.starts_with("Atomic") || CHANGING.contains(&name)
}

/// The names in a static's type that can change.
#[derive(Default)]
struct Names(Vec<String>);

impl Visit<'_> for Names {
    fn visit_path_segment(&mut self, segment: &syn::PathSegment) {
        let name = segment.ident.to_string();
        if changes(&name) {
            self.0.push(name);
        }
        visit::visit_path_segment(self, segment);
    }
}

/// Every global-state static in one file: its name and why.
#[derive(Default)]
struct Statics(Vec<String>);

impl Visit<'_> for Statics {
    fn visit_item_static(&mut self, item: &syn::ItemStatic) {
        if matches!(item.mutability, syn::StaticMutability::Mut(_)) {
            self.0.push(format!("static mut {}", item.ident));
        }
        let mut names = Names::default();
        names.visit_type(&item.ty);
        if !names.0.is_empty() {
            self.0.push(format!(
                "static {} holds {}",
                item.ident,
                names.0.join(", ")
            ));
        }
        visit::visit_item_static(self, item);
    }
}

/// Check 8: no Rust file declares a `static mut` or a `static` whose type
/// names `Atomic...`, `Mutex`, `RwLock`, `Cell`, `RefCell`, `OnceLock`,
/// `LazyLock` or `OnceCell`: state is passed explicitly.
pub fn check(root: &Path, out: &mut impl Write) -> io::Result<bool> {
    let mut wrong = Vec::new();
    for path in text::files(root, "rs")? {
        let shown = text::shown(root, &path);
        let parsed = match syn::parse_file(&fs::read_to_string(&path)?) {
            Ok(parsed) => parsed,
            Err(error) => {
                wrong.push(format!("{shown}: does not parse: {error}"));
                continue;
            }
        };
        let mut statics = Statics::default();
        statics.visit_file(&parsed);
        wrong.extend(statics.0.into_iter().map(|s| format!("{shown}: {s}")));
    }
    for line in &wrong {
        writeln!(
            out,
            "error: rust statics: {line}: pass the state explicitly"
        )?;
    }
    if wrong.is_empty() {
        writeln!(
            out,
            "rust statics: no static mut and no static with state that changes"
        )?;
    }
    Ok(wrong.is_empty())
}
