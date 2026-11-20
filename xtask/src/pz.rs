//! The Lean theorems about a crate's `fictionet-pz` structs, written next to
//! its translation. The crate's sources are read from `src/lib.rs` along its
//! `mod` items; every struct that derives `FromBytes` gets the block
//! `fictionet-pz-layout` writes for it, from the same field list the derive
//! used for the Rust.
use std::fs;
use std::io::{self, Error};
use std::path::{Path, PathBuf};

use fictionet_pz_layout::{Layout, lean};
use syn::{Attribute, Data, DataStruct, DeriveInput, Item};

/// Whether `attrs` hold `#[cfg(test)]`: such modules are not translated.
fn is_test(attrs: &[Attribute]) -> bool {
    attrs.iter().any(|a| {
        a.path().is_ident("cfg")
            && a.meta
                .require_list()
                .is_ok_and(|l| l.tokens.to_string() == "test")
    })
}

/// Whether the struct derives `FromBytes`.
fn derives_from_bytes(attrs: &[Attribute]) -> bool {
    attrs.iter().any(|a| {
        a.path().is_ident("derive")
            && a.meta.require_list().is_ok_and(|l| {
                l.tokens
                    .to_string()
                    .split(',')
                    .any(|t| t.trim().rsplit(':').next() == Some("FromBytes"))
            })
    })
}

/// The `#[path = ".."]` of a `mod` item, if it has one.
fn path_attr(attrs: &[Attribute]) -> Option<String> {
    attrs.iter().find_map(|a| {
        let syn::Meta::NameValue(nv) = &a.meta else {
            return None;
        };
        if !nv.path.is_ident("path") {
            return None;
        }
        match &nv.value {
            syn::Expr::Lit(syn::ExprLit {
                lit: syn::Lit::Str(s),
                ..
            }) => Some(s.value()),
            _ => None,
        }
    })
}

/// The derived structs among `items`, with their module's Lean name.
/// `dir` is where the files of `items`' child modules are; `path_dir` is
/// what their `#[path]` is relative to, as rustc resolves it: the directory
/// of the file for a file's own items, `dir` inside an inline module.
fn walk(
    items: &[Item],
    module: &str,
    dir: &Path,
    path_dir: &Path,
    file: &Path,
    out: &mut Vec<(String, Layout)>,
) -> io::Result<()> {
    for item in items {
        match item {
            Item::Struct(s) if derives_from_bytes(&s.attrs) => {
                let input = DeriveInput {
                    attrs: s.attrs.clone(),
                    vis: s.vis.clone(),
                    ident: s.ident.clone(),
                    generics: s.generics.clone(),
                    data: Data::Struct(DataStruct {
                        struct_token: s.struct_token,
                        fields: s.fields.clone(),
                        semi_token: s.semi_token,
                    }),
                };
                let layout = Layout::of(&input)
                    .map_err(|e| Error::other(format!("{}: {}: {e}", file.display(), s.ident)))?;
                out.push((module.to_owned(), layout));
            }
            Item::Mod(m) if !is_test(&m.attrs) => {
                let name = m.ident.to_string();
                let child = format!("{module}.{name}");
                if let Some((_, inner)) = &m.content {
                    let inline = dir.join(&name);
                    walk(inner, &child, &inline, &inline, file, out)?;
                } else {
                    // A file named by `#[path]` owns its directory, as a
                    // `mod.rs` does: its children sit beside it.
                    let (path, owns_dir) = match path_attr(&m.attrs) {
                        Some(p) => (path_dir.join(p), true),
                        None if dir.join(format!("{name}.rs")).is_file() => {
                            (dir.join(format!("{name}.rs")), false)
                        }
                        None => (dir.join(&name).join("mod.rs"), true),
                    };
                    let child_dir = if owns_dir {
                        path.parent().map(Path::to_path_buf).unwrap_or_default()
                    } else {
                        dir.join(&name)
                    };
                    read(&path, &child, &child_dir, out)?;
                }
            }
            _ => {}
        }
    }
    Ok(())
}

fn read(path: &Path, module: &str, dir: &Path, out: &mut Vec<(String, Layout)>) -> io::Result<()> {
    let text =
        fs::read_to_string(path).map_err(|e| Error::other(format!("{}: {e}", path.display())))?;
    let parsed =
        syn::parse_file(&text).map_err(|e| Error::other(format!("{}: {e}", path.display())))?;
    let path_dir = path.parent().map(Path::to_path_buf).unwrap_or_default();
    walk(&parsed.items, module, dir, &path_dir, path, out)
}

/// The derived structs of the crate in `folder`, whose Lean namespace is
/// `krate` (`fictionet_proto_udp`). A crate with no `src/lib.rs` (a test
/// fixture of the translation driver) has none; the count against the
/// translation still runs.
fn layouts(folder: &Path, krate: &str) -> io::Result<Vec<(String, Layout)>> {
    let mut out = Vec::new();
    let src = folder.join("src");
    if src.join("lib.rs").is_file() {
        read(&src.join("lib.rs"), krate, &src, &mut out)?;
    }
    Ok(out)
}

/// The generated file's path for a crate whose translation module is
/// `module` (`FictionetProtoUdp`): `<folder>/verification/FictionetProtoUdpPz.lean`.
pub fn lean_path(folder: &Path, module: &str) -> PathBuf {
    folder.join("verification").join(format!("{module}Pz.lean"))
}

/// Writes (or with `check`, compares) the crate's generated Lean, or removes
/// a stale one when the crate has no derived structs. `translation` is the
/// crate's raw Aeneas module: the number of `pz_read` definitions in it must
/// be the number of blocks written, so no struct goes without its theorems.
/// Returns the file written, if any.
pub fn deliver(
    folder: &Path,
    krate: &str,
    module: &str,
    translation: &str,
    check: bool,
) -> io::Result<Option<PathBuf>> {
    let found = layouts(folder, krate)?;
    let defs = translation
        .lines()
        .filter(|l| {
            l.starts_with("def ")
                && l.split_whitespace()
                    .nth(1)
                    .is_some_and(|n| n.ends_with(".pz_read"))
        })
        .count();
    if defs != found.len() {
        return Err(Error::other(format!(
            "{krate}: {defs} pz_read in the translation, {} derived structs found in the sources",
            found.len()
        )));
    }
    let path = lean_path(folder, module);
    let old = match fs::read(&path) {
        Ok(old) => Some(old),
        Err(e) if e.kind() == io::ErrorKind::NotFound => None,
        Err(e) => return Err(e),
    };
    if found.is_empty() {
        if old.is_some() {
            if check {
                return Err(Error::other(format!(
                    "{} is stale; run cargo xtask aeneas",
                    path.display()
                )));
            }
            fs::remove_file(&path)?;
        }
        return Ok(None);
    }
    let text = lean::file(module, &found);
    if old.as_deref() != Some(text.as_bytes()) {
        if check {
            return Err(Error::other(format!(
                "{} differs; run cargo xtask aeneas",
                path.display()
            )));
        }
        fs::write(&path, &text)?;
    }
    Ok(Some(path))
}

#[cfg(test)]
mod tests {
    use super::*;

    const STRUCT: &str = "#[derive(FromBytes)] #[repr(C)] pub struct S { a: u8 }\n";

    fn write(path: &Path, contents: &str) -> io::Result<()> {
        fs::create_dir_all(path.parent().ok_or_else(|| Error::other("no parent"))?)?;
        fs::write(path, contents)
    }

    /// Module files are found where rustc finds them: a `#[path]` in a
    /// non-`mod.rs` file is beside that file, one inside an inline module is
    /// under the module's directory, and a `#[path]` file owns its directory.
    #[test]
    fn module_files_resolve_as_rustc_resolves_them() -> io::Result<()> {
        let folder = crate::target()?
            .join("xtask-tests")
            .join(format!("pz-paths-{}", std::process::id()));
        match fs::remove_dir_all(&folder) {
            Err(e) if e.kind() != io::ErrorKind::NotFound => return Err(e),
            _ => {}
        }
        let src = folder.join("src");
        write(
            &src.join("lib.rs"),
            "mod dispatch;\nmod outer { #[path = \"far.rs\"] mod inner; }\n\
             #[path = \"elsewhere/named.rs\"] mod named;\n",
        )?;
        write(
            &src.join("dispatch.rs"),
            "#[path = \"x86.rs\"] mod x86;\nmod plain;\n",
        )?;
        write(&src.join("x86.rs"), STRUCT)?;
        write(&src.join("dispatch").join("plain.rs"), STRUCT)?;
        write(&src.join("outer").join("far.rs"), STRUCT)?;
        write(&src.join("elsewhere").join("named.rs"), "mod kid;\n")?;
        write(&src.join("elsewhere").join("kid.rs"), STRUCT)?;
        let mut found: Vec<String> = layouts(&folder, "k")?
            .into_iter()
            .map(|(module, _)| module)
            .collect();
        found.sort();
        assert_eq!(
            found,
            [
                "k.dispatch.plain",
                "k.dispatch.x86",
                "k.named.kid",
                "k.outer.inner"
            ]
        );
        fs::remove_dir_all(folder)
    }
}
