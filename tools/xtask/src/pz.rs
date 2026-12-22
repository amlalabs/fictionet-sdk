//! The Lean theorems about a crate's `fictionet-pz` structs, written next to
//! its translation. The crate's sources are read from `src/lib.rs` along its
//! `mod` items; every struct that derives `FromBytes` gets the block
//! `fictionet-pz-layout` writes for it, from the same field list the derive
//! used for the Rust.
use std::collections::BTreeMap;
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
/// `files` are the files the translation was split into; the ones that hold a
/// derived struct's functions are opened here, since these theorems are their
/// specs.
/// Returns the file written, if any.
pub fn deliver(
    folder: &Path,
    krate: &str,
    module: &str,
    translation: &str,
    files: &BTreeMap<String, String>,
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
    let methods: Vec<String> = found
        .iter()
        .map(|(path, layout)| {
            let path = path.strip_prefix(krate).unwrap_or(path);
            format!("{path}.{}.", layout.name)
                .trim_start_matches('.')
                .to_owned()
        })
        .collect();
    let opened: Vec<String> = files
        .iter()
        .filter(|(_, text)| {
            // Aeneas breaks the line after `def` when the name is long.
            text.split("\ndef").skip(1).any(|declaration| {
                let name = declaration.trim_start();
                methods
                    .iter()
                    .any(|method| name.starts_with(method.as_str()))
            })
        })
        .map(|(file, _)| file.trim_end_matches(".lean").replace('/', "."))
        .collect();
    let text = lean::file(module, &opened, &found);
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
