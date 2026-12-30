//! No twins: two functions of one crate (outside its tests) whose names
//! differ only by a suffix that marks a second version of the same thing
//! (`take` and `take_with_mtu`, `arrive_fast` and `arrive_rare`). One
//! function does the job, made fast, so that no second code path has to be
//! kept in step with it.

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::io::{self, Error, Write};
use std::path::{Path, PathBuf};

use syn::punctuated::Punctuated;
use syn::{
    Attribute, Block, Expr, ImplItem, Item, Meta, Signature, Stmt, Token, TraitItem, Type,
    Visibility,
};

use super::receive;
use super::text::{self, shown};
use super::{CLEANUP_BASE, at_base, git};

/// The suffixes that mark a twin; `_with_` takes anything after it.
const SUFFIXES: [&str; 7] = [
    "_fast",
    "_general",
    "_predicted",
    "_rare",
    "_v2",
    "_old",
    "_new",
];

/// `name` with its twin suffixes taken off, last first.
fn base(name: &str) -> &str {
    let mut name = name;
    loop {
        if let Some(at) = name.rfind("_with_").filter(|&at| at > 0) {
            name = &name[..at];
        } else if let Some(s) = SUFFIXES
            .iter()
            .find(|s| name.len() > s.len() && name.ends_with(*s))
        {
            name = &name[..name.len() - s.len()];
        } else {
            return name;
        }
    }
}

/// Whether the attributes mark test-only code: `#[test]`, `#[cfg(test)]`
/// or `#[cfg(all(test, ...))]`.
pub(super) fn test_only(attributes: &[Attribute]) -> bool {
    attributes.iter().any(|attribute| {
        attribute.path().is_ident("test")
            || (attribute.path().is_ident("cfg")
                && attribute
                    .parse_args::<Meta>()
                    .is_ok_and(|meta| requires_test(&meta)))
    })
}

fn requires_test(meta: &Meta) -> bool {
    if let Meta::List(list) = meta {
        let Ok(items) = list.parse_args_with(Punctuated::<Meta, Token![,]>::parse_terminated)
        else {
            return false;
        };
        if list.path.is_ident("all") {
            return items.iter().any(requires_test);
        }
        if list.path.is_ident("any") {
            return !items.is_empty() && items.iter().all(requires_test);
        }
    }
    matches!(meta, Meta::Path(path) if path.is_ident("test"))
}

/// The `#[path = "..."]` of a module, if it has one.
fn path_attribute(attributes: &[Attribute]) -> Option<String> {
    attributes.iter().find_map(|a| {
        let value = &a.meta.require_name_value().ok()?.value;
        if !a.path().is_ident("path") {
            return None;
        }
        match value {
            Expr::Lit(syn::ExprLit {
                lit: syn::Lit::Str(s),
                ..
            }) => Some(s.value()),
            _ => None,
        }
    })
}

#[derive(PartialEq, Eq)]
struct Delegate {
    name: String,
    associated: bool,
}

#[derive(PartialEq, Eq)]
struct Shape {
    signature: Signature,
    body: Option<Block>,
    visibility: Visibility,
    folder: PathBuf,
}

struct Definition {
    file: String,
    owner: Option<String>,
    delegate: Option<Delegate>,
    reviewed_shape: Option<Box<Shape>>,
}

type Functions = BTreeMap<String, Vec<Definition>>;

fn forwarded_arg(expr: &Expr) -> bool {
    match expr {
        Expr::Lit(_) => true,
        Expr::Path(path) => path.qself.is_none() && path.path.segments.len() == 1,
        Expr::Call(call) => {
            matches!(call.func.as_ref(), Expr::Path(path) if path.path.is_ident("Some"))
                && call.args.len() == 1
                && call.args.iter().all(forwarded_arg)
        }
        _ => false,
    }
}

/// A single forwarding call with arguments that are values or defaults.
fn delegate(block: &Block) -> Option<Delegate> {
    let [Stmt::Expr(expr, _)] = block.stmts.as_slice() else {
        return None;
    };
    let expr = match expr {
        Expr::Return(ret) => ret.expr.as_deref()?,
        expr => expr,
    };
    match expr {
        Expr::MethodCall(call)
            if matches!(call.receiver.as_ref(), Expr::Path(path) if path.path.is_ident("self"))
                && call.args.iter().all(forwarded_arg) =>
        {
            Some(Delegate {
                name: call.method.to_string(),
                associated: true,
            })
        }
        Expr::Call(call) if call.args.iter().all(forwarded_arg) => {
            let Expr::Path(path) = call.func.as_ref() else {
                return None;
            };
            if path.qself.is_some() || path.path.leading_colon.is_some() {
                return None;
            }
            let mut segments = path.path.segments.iter();
            let first = segments.next()?;
            let (target, associated) = match (segments.next(), segments.next()) {
                (None, None) => (first, false),
                (Some(target), None) if first.ident == "Self" => (target, true),
                _ => return None,
            };
            Some(Delegate {
                name: target.ident.to_string(),
                associated,
            })
        }
        _ => None,
    }
}

/// Where one file's modules are: `folder` holds the files of its child
/// modules.
struct Place<'a> {
    root: &'a Path,
    file: &'a Path,
    folder: PathBuf,
}

fn items(
    place: &Place<'_>,
    items: &[Item],
    found: &mut Functions,
    follow_modules: bool,
) -> io::Result<()> {
    let file = shown(place.root, place.file);
    let crate_name = file.rsplit_once("/src/").map_or("", |(folder, _)| folder);
    let add = |found: &mut Functions,
               signature: &Signature,
               owner,
               body: Option<&Block>,
               visibility: &Visibility| {
        let name = signature.ident.to_string();
        let reviewed_shape =
            (deferred_file(crate_name, base(&name)) == Some(file.as_str())).then(|| {
                Box::new(Shape {
                    signature: signature.clone(),
                    body: body.cloned(),
                    visibility: visibility.clone(),
                    folder: place.folder.clone(),
                })
            });
        found.entry(name).or_default().push(Definition {
            file: file.clone(),
            owner,
            delegate: body.and_then(delegate),
            reviewed_shape,
        });
    };
    for item in items {
        match item {
            Item::Fn(f) if !test_only(&f.attrs) => {
                add(found, &f.sig, None, Some(f.block.as_ref()), &f.vis);
            }
            Item::Impl(i) if !test_only(&i.attrs) => {
                let owner = match i.self_ty.as_ref() {
                    Type::Path(ty) => ty.path.segments.last().map(|p| p.ident.to_string()),
                    _ => None,
                };
                for item in &i.items {
                    if let ImplItem::Fn(f) = item
                        && !test_only(&f.attrs)
                    {
                        add(found, &f.sig, owner.clone(), Some(&f.block), &f.vis);
                    }
                }
            }
            Item::Trait(t) if !test_only(&t.attrs) => {
                for item in &t.items {
                    if let TraitItem::Fn(f) = item
                        && !test_only(&f.attrs)
                    {
                        add(
                            found,
                            &f.sig,
                            Some(t.ident.to_string()),
                            f.default.as_ref(),
                            &Visibility::Inherited,
                        );
                    }
                }
            }
            Item::Mod(m) if follow_modules && !test_only(&m.attrs) => module(place, m, found)?,
            _ => {}
        }
    }
    Ok(())
}

/// A module declared in `place`: its inline items or its file.
fn module(place: &Place<'_>, m: &syn::ItemMod, found: &mut Functions) -> io::Result<()> {
    let name = m.ident.to_string();
    if let Some((_, inner)) = &m.content {
        let inner_place = Place {
            root: place.root,
            file: place.file,
            folder: place.folder.join(&name),
        };
        return items(&inner_place, inner, found, true);
    }
    let file = path_attribute(&m.attrs).map_or_else(
        || {
            let flat = place.folder.join(format!("{name}.rs"));
            if flat.exists() {
                flat
            } else {
                place.folder.join(&name).join("mod.rs")
            }
        },
        |p| place.file.parent().unwrap_or(place.root).join(p),
    );
    source(place.root, &file, found)
}

/// The functions of the source file `file` and the modules it declares.
fn source(root: &Path, file: &Path, found: &mut Functions) -> io::Result<()> {
    let text = fs::read_to_string(file)
        .map_err(|e| Error::other(format!("{}: {e}", shown(root, file))))?;
    let parsed =
        syn::parse_file(&text).map_err(|e| Error::other(format!("{}: {e}", shown(root, file))))?;
    items(&place(root, file), &parsed.items, found, true)
}

fn place<'a>(root: &'a Path, file: &'a Path) -> Place<'a> {
    let stem = file.file_stem().and_then(|s| s.to_str()).unwrap_or("");
    let parent = file.parent().unwrap_or(root);
    let folder = if matches!(stem, "lib" | "main" | "mod") {
        parent.to_owned()
    } else {
        parent.join(stem)
    };
    Place { root, file, folder }
}

type Function<'a> = (&'a str, &'a str);

fn permitted_pair(left: Function<'_>, right: Function<'_>) -> bool {
    const TCP: &str = "crates/layers/tcp/src/lib.rs";
    const ROW: &str = "crates/layers/tcp/src/arrive.rs";
    const ARP: &str = "crates/protocols/link/src/arp.rs";
    const ETHERNET: &str = "crates/protocols/link/src/ethernet.rs";

    match (left, right) {
        // ARP decodes an ARP payload. Ethernet decodes a frame.
        // Ethernet FCS decoding validates and removes the frame's CRC.
        (("decode", ARP | ETHERNET), ("decode_with_fcs", ETHERNET))
        // ARP encodes an ARP payload. Ethernet encodes a frame.
        // Ethernet FCS encoding additionally emits the frame's CRC.
        | (("encode", ARP | ETHERNET), ("encode_with_fcs", ETHERNET)) => true,
        ((name, ROW), (other, ROW)) => receive::proved_row_prediction(name, other),
        ((name, TCP), (other, TCP)) => {
            (receive::proved_host_prediction(name) && tcp_receive_entry(other))
                || (receive::proved_host_prediction(other) && tcp_receive_entry(name))
        }
        _ => false,
    }
}

fn tcp_receive_entry(name: &str) -> bool {
    name == "take"
}

fn forwards_to(delegate: Option<&Delegate>, target: &str, definition: &Definition) -> bool {
    delegate
        .is_some_and(|call| call.name == target && call.associated == definition.owner.is_some())
}

fn pure_forwarders(left: (&str, &Definition), right: (&str, &Definition)) -> bool {
    left.1.file == right.1.file
        && left.1.owner == right.1.owner
        && (forwards_to(left.1.delegate.as_ref(), right.0, right.1)
            || forwards_to(right.1.delegate.as_ref(), left.0, left.1)
            || left
                .1
                .delegate
                .as_ref()
                .is_some_and(|call| Some(call) == right.1.delegate.as_ref()))
}

/// The audited boundaries deferred to the layer API work.
fn deferred_file(crate_name: &str, family: &str) -> Option<&'static str> {
    match (crate_name, family) {
        ("crates/layers/tcp", "listen_syn_would_owe_reset") => Some("crates/layers/tcp/src/lib.rs"),
        ("crates/layers/tcp", "plan") => Some("crates/layers/tcp/src/output.rs"),
        ("crates/protocols/tcp", "options" | "options_received") => {
            Some("crates/protocols/tcp/src/segment.rs")
        }
        _ => None,
    }
}

fn baseline_definitions(root: &Path, relative: &str) -> io::Result<Functions> {
    let revision_path = format!("{CLEANUP_BASE}:{}", at_base(relative));
    let source = git(root, &["show", &revision_path])?;
    let text = String::from_utf8(source.stdout).map_err(Error::other)?;
    let parsed = syn::parse_file(&text).map_err(Error::other)?;
    let file = root.join(relative);
    let mut definitions = Functions::new();
    items(&place(root, &file), &parsed.items, &mut definitions, false)?;
    Ok(definitions)
}

type Member<'a> = (&'a str, &'a Definition);

fn matches_baseline(family: &str, members: &[Member<'_>], baseline: &Functions) -> bool {
    let original = baseline
        .iter()
        .filter(|(name, _)| base(name) == family)
        .flat_map(|(name, definitions)| definitions.iter().map(|item| (name.as_str(), item)));
    let mut current = members.iter().copied();
    for (name, expected) in original {
        let Some((actual_name, actual)) = current.next() else {
            return false;
        };
        if actual_name != name
            || actual.file != expected.file
            || actual.owner != expected.owner
            || expected.reviewed_shape.is_none()
            || actual.reviewed_shape != expected.reviewed_shape
        {
            return false;
        }
    }
    current.next().is_none()
}

fn crate_functions(root: &Path, folder: &Path) -> io::Result<Functions> {
    let mut found = Functions::new();
    let src = folder.join("src");
    let mut entries = vec![src.join("lib.rs"), src.join("main.rs")];
    if src.join("bin").is_dir() {
        entries.extend(text::files(&src.join("bin"), "rs")?);
    }
    for entry in entries.into_iter().filter(|e| e.exists()) {
        source(root, &entry, &mut found)?;
    }
    Ok(found)
}

/// The twins of the crate in `folder`: groups of names with one base and
/// at least one unapproved pair.
fn crate_twins(root: &Path, folder: &Path, out: &mut impl Write) -> io::Result<Vec<Vec<String>>> {
    let found = crate_functions(root, folder)?;
    let mut by_base: BTreeMap<&str, Vec<Member<'_>>> = BTreeMap::new();
    for (name, files) in &found {
        by_base
            .entry(base(name))
            .or_default()
            .extend(files.iter().map(|definition| (name.as_str(), definition)));
    }
    let mut groups = Vec::new();
    let mut forwarding = BTreeSet::new();
    let crate_name = shown(root, folder);
    let mut baselines = BTreeMap::new();
    for (family, members) in by_base {
        let mut invalid = BTreeSet::new();
        for (at, &left) in members.iter().enumerate() {
            for &right in &members[at + 1..] {
                let left_place = (left.0, left.1.file.as_str());
                let right_place = (right.0, right.1.file.as_str());
                if left.0 == right.0 || permitted_pair(left_place, right_place) {
                    continue;
                }
                if pure_forwarders(left, right) {
                    forwarding.insert((left.0, right.0, left.1.file.as_str()));
                } else {
                    invalid.extend([left_place, right_place]);
                }
            }
        }
        let reviewed_file = deferred_file(&crate_name, family);
        if invalid.is_empty() {
            if reviewed_file.is_none()
                || members.first().map(|member| member.0) == members.last().map(|member| member.0)
            {
                continue;
            }
            invalid.extend(
                members
                    .iter()
                    .map(|(name, item)| (*name, item.file.as_str())),
            );
        }
        let group: Vec<_> = invalid
            .into_iter()
            .map(|(name, file)| format!("{name} ({file})"))
            .collect();
        if let Some(file) = reviewed_file {
            use std::collections::btree_map::Entry;
            let baseline = match baselines.entry(file) {
                Entry::Occupied(entry) => entry.into_mut(),
                Entry::Vacant(entry) => entry.insert(baseline_definitions(root, file)?),
            };
            if matches_baseline(family, &members, baseline) {
                writeln!(
                    out,
                    "twins: deferred to layer APIs: {}",
                    group.join(" and ")
                )?;
                continue;
            }
        }
        groups.push(group);
    }
    for (left, right, file) in forwarding {
        writeln!(out, "twins: forwarding API {left} and {right} ({file})")?;
    }
    Ok(groups)
}

/// Check 3: no twins in any crate.
pub fn check(root: &Path, out: &mut impl Write) -> io::Result<bool> {
    let mut count = 0;
    for manifest in text::files(root, "toml")? {
        let is_crate = manifest.file_name().is_some_and(|n| n == "Cargo.toml")
            && fs::read_to_string(&manifest)?.contains("[package]");
        let Some(folder) = manifest.parent().filter(|_| is_crate) else {
            continue;
        };
        for twins in crate_twins(root, folder, out)? {
            writeln!(
                out,
                "error: twins: {}: {}: one function does the job",
                shown(root, folder),
                twins.join(" and ")
            )?;
            count += 1;
        }
    }
    if count == 0 {
        writeln!(out, "twins: no new or changed collisions")?;
    }
    Ok(count == 0)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn recognizes_only_direct_forwarding() {
        let direct = syn::parse_str("{ self.take_with_mtu(net, bytes, 0) }").unwrap();
        assert_eq!(delegate(&direct).unwrap().name, "take_with_mtu");
        let callback = syn::parse_str("{ self.take_with_mtu(net, bytes, other()) }").unwrap();
        assert!(delegate(&callback).is_none());
        let multi = syn::parse_str("{ note(); self.take_with_mtu(net, bytes, 0) }").unwrap();
        assert!(delegate(&multi).is_none());
    }

    #[test]
    fn permits_only_named_prediction_and_frame_pairs() {
        let tcp = "crates/layers/tcp/src/lib.rs";
        let arp = "crates/protocols/link/src/arp.rs";
        let ethernet = "crates/protocols/link/src/ethernet.rs";
        assert!(permitted_pair(("take", tcp), ("take_predicted", tcp)));
        assert!(!permitted_pair(("take_new", tcp), ("take_predicted", tcp)));
        assert!(!permitted_pair(
            ("take_with_ce", tcp),
            ("take_predicted", tcp)
        ));
        assert!(permitted_pair(
            ("decode", arp),
            ("decode_with_fcs", ethernet)
        ));
        assert!(!permitted_pair(("decode", arp), ("decode_with_fcs", arp)));
    }
    #[test]
    fn deferred_groups_require_the_same_members_and_shapes() {
        fn definitions(source: &str) -> Functions {
            let root = Path::new(".");
            let file = root.join("crates/layers/tcp/src/lib.rs");
            let parsed = syn::parse_file(source).unwrap();
            let mut definitions = Functions::new();
            items(&place(root, &file), &parsed.items, &mut definitions, false).unwrap();
            definitions
        }

        let baseline = definitions(
            "fn listen_syn_would_owe_reset(n: u8) -> u8 { n } fn listen_syn_would_owe_reset_general() {}",
        );
        for (source, matches) in [
            (
                "// comment\n #[inline] fn listen_syn_would_owe_reset(n: u8) -> u8 { n } fn listen_syn_would_owe_reset_general() {}",
                true,
            ),
            (
                "fn listen_syn_would_owe_reset(n: u8) -> u8 { n + 1 } fn listen_syn_would_owe_reset_general() {}",
                false,
            ),
            (
                "fn listen_syn_would_owe_reset(n: u16) -> u16 { n } fn listen_syn_would_owe_reset_general() {}",
                false,
            ),
            (
                "pub fn listen_syn_would_owe_reset(n: u8) -> u8 { n } fn listen_syn_would_owe_reset_general() {}",
                false,
            ),
            (
                "fn listen_syn_would_owe_reset(n: u8) -> u8 { n } fn listen_syn_would_owe_reset_general() {} fn listen_syn_would_owe_reset_new() {}",
                false,
            ),
            ("fn listen_syn_would_owe_reset(n: u8) -> u8 { n }", false),
        ] {
            let current = definitions(source);
            let members = current
                .iter()
                .flat_map(|(name, defs)| defs.iter().map(|item| (name.as_str(), item)))
                .collect::<Vec<_>>();
            assert_eq!(
                matches_baseline("listen_syn_would_owe_reset", &members, &baseline),
                matches
            );
        }
    }
}
