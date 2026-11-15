//! Runs the models and production harnesses belonging to one area.

use crate::Result;
use std::collections::BTreeSet;
use std::path::{Path, PathBuf};

pub fn run(args: &[String]) -> Result {
    let (area, kind) = match args {
        [area] => (area, None),
        [area, kind] => (
            area,
            Some(match kind.as_str() {
                "kani" => Kind::Kani,
                "tla" => Kind::Tla,
                "lean" => Kind::Lean,
                "rust" => Kind::Rust,
                _ => return Err("expected verify AREA [kani|tla|lean|rust]".into()),
            }),
        ),
        _ => return Err("expected verify AREA [kani|tla|lean|rust]".into()),
    };
    if Path::new(area).components().count() != 1 || area.starts_with('.') {
        return Err("an area is a directory name under verification".into());
    }
    let root = Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .ok_or("xtask has a parent")?;
    let dir = root.join("verification").join(area);
    if !dir.is_dir() {
        return Err(format!("no verification area {}", dir.display()).into());
    }
    let out = crate::verification_run(&crate::target_dir(root).join("verify").join(area))?;
    let mut report = crate::report::Report::new("verify");
    let mut attempted = false;
    if kind.is_none() || kind == Some(Kind::Tla) {
        for config in files(&dir, "cfg")? {
            attempted = true;
            let name = config.strip_prefix(&dir)?.display().to_string();
            verdict(
                &mut report,
                &name,
                check_model(root, &config, &out.join(&name)),
            );
        }
    }
    if kind.is_none() || kind == Some(Kind::Kani) {
        let mut sources = Vec::new();
        for source in files(&dir, "rs")? {
            let text = std::fs::read_to_string(&source)?;
            if text.contains("kani::proof") || text.contains("counted_proof!") {
                sources.push(source);
            }
        }
        if !sources.is_empty() {
            attempted = true;
            let limit = KaniArea::of(area)?.limit();
            match discover(root, &out, &sources) {
                Ok(proofs) => {
                    for proof in proofs {
                        let name = format!(
                            "{} {} {}",
                            proof.package,
                            proof.target.argument(),
                            proof.name
                        );
                        let result = crate::gate::kani(&[
                            "--timeout-secs".into(),
                            limit.to_string(),
                            proof.package,
                            proof.target.argument().into(),
                            proof.name,
                        ]);
                        verdict(&mut report, &name, result);
                    }
                }
                Err(error) => verdict(&mut report, "Kani discovery", Err(error)),
            }
        }
    }
    let steps = steps(area);
    if (kind.is_none() || kind == Some(Kind::Lean))
        && dir.join("lean").exists()
        && !steps.iter().any(|step| step.kind == Kind::Lean)
    {
        for source in files(&dir.join("lean"), "lean")? {
            attempted = true;
            let name = source.strip_prefix(&dir)?.display().to_string();
            let status = std::process::Command::new("lean").arg(&source).current_dir(source.parent().unwrap()).status();
            verdict(&mut report, &name, match status {
                Ok(status) if status.success() => Ok(()),
                Ok(status) => Err(format!("Lean failed: {status}").into()),
                Err(error) => Err(error.into()),
            });
        }
    }
    for step in steps {
        if kind.is_some_and(|kind| kind != step.kind) {
            continue;
        }
        attempted = true;
        verdict(
            &mut report,
            step.name,
            (step.run)(
                &step
                    .arguments
                    .iter()
                    .map(|s| (*s).into())
                    .collect::<Vec<_>>(),
            ),
        );
    }
    if !attempted {
        verdict(
            &mut report,
            area,
            Err("no checks discovered for the requested kind".into()),
        );
    }
    report.result("cargo xtask")
}

fn verdict(report: &mut crate::report::Report, name: &str, result: Result) {
    match result {
        Ok(()) => {
            println!("PASS {name}");
            report.pass(name.into());
        }
        Err(error) => {
            println!("FAIL {name}: {error}");
            report.fail(format!("{name}: {error}"));
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Kind {
    Kani,
    Tla,
    Lean,
    Rust,
}

struct Step {
    kind: Kind,
    name: &'static str,
    run: fn(&[String]) -> Result,
    arguments: &'static [&'static str],
}

impl Step {
    fn new(
        kind: Kind,
        name: &'static str,
        run: fn(&[String]) -> Result,
        arguments: &'static [&'static str],
    ) -> Self {
        Self {
            kind,
            name,
            run,
            arguments,
        }
    }
}

/// The areas under `verification` that have Kani harnesses, one each. An
/// area that gains harnesses gets a variant here and a limit of its own.
#[derive(Clone, Copy)]
enum KaniArea {
    Buf,
    Codec,
    Dissector,
    HpackGrpc,
    Http2Layer,
    Http,
    Layer,
    LayerRuntime,
    Observer,
    Ot,
    PacketUdp,
    Quic,
    Resources,
    S7,
    SshLayer,
    TcpStore,
    TcpPortZero,
    TlsContract,
    Tls,
    Websocket,
    World,
    WorldLayers,
    WorldNet,
}

impl KaniArea {
    /// The area named by its directory under `verification`, or an error
    /// for a directory with no entry here.
    fn of(area: &str) -> Result<KaniArea> {
        Ok(match area {
            "buf" => KaniArea::Buf,
            "codec" => KaniArea::Codec,
            "dissector" => KaniArea::Dissector,
            "hpack-grpc" => KaniArea::HpackGrpc,
            "http2-layer" => KaniArea::Http2Layer,
            "http" => KaniArea::Http,
            "layer" => KaniArea::Layer,
            "layer-runtime" => KaniArea::LayerRuntime,
            "observer" => KaniArea::Observer,
            "ot" => KaniArea::Ot,
            "packet-udp" => KaniArea::PacketUdp,
            "quic" => KaniArea::Quic,
            "resources" => KaniArea::Resources,
            "s7" => KaniArea::S7,
            "ssh-layer" => KaniArea::SshLayer,
            "tcp-store" => KaniArea::TcpStore,
            "tcp-port-zero" => KaniArea::TcpPortZero,
            "tls-contract" => KaniArea::TlsContract,
            "tls" => KaniArea::Tls,
            "websocket" => KaniArea::Websocket,
            "world" => KaniArea::World,
            "world-layers" => KaniArea::WorldLayers,
            "world-net" => KaniArea::WorldNet,
            _ => {
                return Err(format!(
                    "{area} has Kani harnesses but no time limit: add it to KaniArea"
                )
                .into());
            }
        })
    }

    /// Seconds for each of the area's Kani harnesses in CBMC: a little
    /// above the longest pass its README records, or the 60 s default
    /// where every recorded pass is shorter.
    fn limit(self) -> u64 {
        match self {
            // The removed-id arena ordering harness passed in 155 s.
            KaniArea::Buf => 300,
            // `charges_split_and_drop_within_the_limit` passed in 562.0 s.
            KaniArea::Layer => 900,
            // The symbolic decoder failure harness verified in 277 s.
            KaniArea::LayerRuntime => 600,
            // A body harness passed in 120.8 s.
            KaniArea::Http => 300,
            // `a_second_datagram_is_paid_before_it_is_kept` passed in 90.0 s.
            KaniArea::PacketUdp => 300,
            // `encoding_into_a_table_of_four_stays_within_its_charge`
            // passed in 716 s.
            KaniArea::HpackGrpc => 1200,
            KaniArea::Codec
            | KaniArea::Dissector
            | KaniArea::Http2Layer
            | KaniArea::Observer
            | KaniArea::Ot
            | KaniArea::Quic
            | KaniArea::Resources
            | KaniArea::S7
            | KaniArea::SshLayer
            | KaniArea::TcpStore
            | KaniArea::TcpPortZero
            | KaniArea::TlsContract
            | KaniArea::Tls
            | KaniArea::Websocket
            | KaniArea::World
            | KaniArea::WorldLayers
            | KaniArea::WorldNet => crate::gate::KANI_TIMEOUT_SECS,
        }
    }
}

fn steps(area: &str) -> Vec<Step> {
    use Kind::{Lean, Rust, Tla};
    match area {
        "packet-udp" => vec![Step::new(
            Lean,
            "IP Lean and vectors",
            crate::ip_verify::run,
            &["all"],
        )],
        "http" => vec![Step::new(
            Lean,
            "HTTP Lean and vectors",
            crate::http_verify::run,
            &["all"],
        )],
        "dns" => vec![
            Step::new(Lean, "DNS Lean", crate::dns_verify::run, &["lean"]),
            Step::new(Lean, "DNS vectors", crate::dns_verify::run, &["diff"]),
        ],
        "mptcp" => vec![
            Step::new(Lean, "MPTCP Lean", crate::mptcp_verify::run, &["lean"]),
            Step::new(Lean, "MPTCP vectors", crate::mptcp_verify::run, &["diff"]),
        ],
        "hpack-grpc" => vec![
            Step::new(Lean, "HPACK Lean", crate::hpack_verify::run, &["lean"]),
            Step::new(Lean, "HPACK vectors", crate::hpack_verify::run, &["diff"]),
        ],
        "tcp-rfc" => vec![
            Step::new(Lean, "TCP Lean", crate::tcp_rfc_verify::run, &["lean"]),
            Step::new(Lean, "TCP vectors", crate::tcp_rfc_verify::run, &["diff"]),
            Step::new(Tla, "TCP traces", crate::tcp_rfc_verify::run, &["trace"]),
        ],
        "tls-rfc" => vec![
            Step::new(Lean, "TLS Lean", crate::tls_verify::run, &["lean"]),
            Step::new(Lean, "TLS vectors", crate::tls_verify::run, &["vectors"]),
            Step::new(
                Tla,
                "TLS handshake traces",
                crate::tls_verify::run,
                &["handshake-trace"],
            ),
            Step::new(
                Tla,
                "TLS record traces",
                crate::tls_verify::run,
                &["record-trace"],
            ),
        ],
        "qpack" => vec![Step::new(
            Rust,
            "QPACK exploration and allocator replay",
            crate::qpack_verify::run,
            &["all"],
        )],
        _ => Vec::new(),
    }
}

fn files(dir: &Path, extension: &str) -> Result<Vec<PathBuf>> {
    let mut found = Vec::new();
    if dir.exists() {
        for entry in std::fs::read_dir(dir)? {
            let path = entry?.path();
            if path.is_dir() {
                found.extend(files(&path, extension)?);
            } else if path.extension().is_some_and(|e| e == extension) {
                found.push(path.canonicalize()?);
            }
        }
    }
    found.sort();
    Ok(found)
}

fn check_model(root: &Path, config: &Path, out: &Path) -> Result {
    let name = config
        .file_stem()
        .and_then(|s| s.to_str())
        .ok_or("config name is UTF-8")?;
    let source = std::fs::read_to_string(config)?;
    let expected = expectation(name, &source)?;
    let dir = config.parent().ok_or("config has a parent")?;
    // A config may add several suffixes to its model's name.
    let mut stem = name;
    let module = loop {
        let candidate = dir.join(format!("{stem}.tla"));
        if candidate.is_file() {
            break candidate;
        }
        stem = stem
            .rsplit_once('_')
            .ok_or("config has no corresponding TLA module")?
            .0;
    };
    let result = crate::layer_verify::tlc(root, dir, config, &module, out)?;
    let accepted = match expected {
        Expectation::Pass => result.status.success(),
        Expectation::Violation(property) => match (property.kind, result.status.code()) {
            (PropertyKind::Invariant, Some(12)) => invariant_violated(&result.text, &property.name),
            (PropertyKind::Temporal, Some(13)) => true,
            _ => false,
        },
    };
    if accepted {
        Ok(())
    } else {
        Err(format!(
            "unexpected TLC outcome {}; see {}",
            result.status,
            out.join("tlc.out").display()
        )
        .into())
    }
}

fn invariant_violated(text: &str, property: &str) -> bool {
    text.lines().any(|line| {
        line.trim()
            .strip_prefix("Error: Invariant ")
            .and_then(|line| {
                line.strip_suffix(" is violated.")
                    .or_else(|| line.strip_suffix(" is violated by the initial state:"))
            })
            == Some(property)
    })
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum PropertyKind {
    Invariant,
    Temporal,
}

#[derive(Clone, Debug, PartialEq, Eq)]
struct Property {
    name: String,
    kind: PropertyKind,
}

fn properties(source: &str) -> Vec<Property> {
    let mut active = None;
    let mut names = Vec::new();
    for line in source.lines() {
        let line = line.split("\\*").next().unwrap_or_default();
        for word in line.split_whitespace() {
            match word {
                "PROPERTY" | "PROPERTIES" => active = Some(PropertyKind::Temporal),
                "INVARIANT" | "INVARIANTS" => active = Some(PropertyKind::Invariant),
                "SPECIFICATION" | "INIT" | "NEXT" | "CONSTANT" | "CONSTANTS" | "CHECK_DEADLOCK"
                | "CONSTRAINT" | "CONSTRAINTS" | "ACTION_CONSTRAINT" | "SYMMETRY" | "VIEW"
                | "ALIAS" | "POSTCONDITION" => active = None,
                _ => {
                    if let Some(kind) = active {
                        names.push(Property {
                            name: word.into(),
                            kind,
                        });
                    }
                }
            }
        }
    }
    names
}

impl Target {
    fn argument(self) -> &'static str {
        match self {
            Self::Lib => "lib",
            Self::Tests => "tests",
        }
    }
}

struct Proof {
    package: String,
    target: Target,
    name: String,
}

#[derive(serde::Deserialize)]
struct Metadata {
    packages: Vec<Package>,
}
#[derive(serde::Deserialize)]
struct Package {
    name: String,
    targets: Vec<CargoTarget>,
    manifest_path: PathBuf,
}
#[derive(serde::Deserialize)]
struct CargoTarget {
    kind: Vec<String>,
    src_path: PathBuf,
}

/// The harnesses in `sources`, as Kani lists them after expanding every
/// macro, for each package and target that compiles one of them. Fails
/// when a harness written as a plain function is not in Kani's list, and
/// when a source with a `#[kani::proof]` has no harness in it: a harness
/// that exists but never runs.
fn discover(root: &Path, out: &Path, sources: &[PathBuf]) -> Result<Vec<Proof>> {
    let metadata: Metadata = crate::workspace_metadata(root)?;
    let mut discovery = Discovery {
        sources,
        found: BTreeSet::new(),
        declared: Vec::new(),
        included: BTreeSet::new(),
    };
    let mut dirs = std::collections::BTreeMap::new();
    for package in metadata.packages {
        if let Some(dir) = package.manifest_path.parent() {
            dirs.insert(package.name.clone(), dir.to_path_buf());
        }
        for target in package.targets {
            let kind = if target.kind.iter().any(|k| k == "lib") {
                Target::Lib
            } else if target.kind.iter().any(|k| k == "test") {
                Target::Tests
            } else {
                continue;
            };
            discovery.walk(&target.src_path, &package.name, kind, "")?;
        }
    }
    for source in sources {
        if !discovery.found.contains(source) {
            return Err(format!("no compiling target found for {}", source.display()).into());
        }
    }
    let mut proofs = Vec::new();
    let mut listed_in = BTreeSet::new();
    for (package, target) in &discovery.included {
        let into = out.join("kani-list").join(package).join(target.argument());
        let listed = crate::gate::kani_list(root, &into, package, target.argument())?;
        let dir = dirs
            .get(package)
            .ok_or("a listed package has a directory")?;
        for (file, names) in listed.harnesses {
            let path = [root.join(&file), dir.join(&file)]
                .into_iter()
                .find_map(|path| path.canonicalize().ok());
            let Some(path) = path.filter(|path| sources.contains(path)) else {
                continue;
            };
            listed_in.insert(path);
            for name in names {
                proofs.push(Proof {
                    package: package.clone(),
                    target: *target,
                    name,
                });
            }
        }
    }
    for declared in &discovery.declared {
        let listed = proofs.iter().any(|proof| {
            proof.package == declared.package
                && proof.target == declared.target
                && proof.name == declared.name
        });
        if !listed {
            return Err(format!(
                "{} {} {} is a #[kani::proof] that Kani does not list",
                declared.package,
                declared.target.argument(),
                declared.name
            )
            .into());
        }
    }
    for source in sources {
        if std::fs::read_to_string(source)?.contains("kani::proof]") && !listed_in.contains(source)
        {
            return Err(format!(
                "{} holds a #[kani::proof] but Kani lists no harness from it",
                source.display()
            )
            .into());
        }
    }
    if proofs.is_empty() {
        return Err("no Kani harnesses discovered".into());
    }
    Ok(proofs)
}

struct Discovery<'a> {
    sources: &'a [PathBuf],
    found: BTreeSet<PathBuf>,
    /// The harnesses written as plain functions in the sources.
    declared: Vec<Proof>,
    /// Each package and target that compiles one of the sources.
    included: BTreeSet<(String, Target)>,
}

impl Discovery<'_> {
    fn walk(&mut self, file: &Path, package: &str, target: Target, prefix: &str) -> Result {
        let source = std::fs::read_to_string(file)?;
        let canonical = file.canonicalize()?;
        if self.sources.contains(&canonical) && self.found.insert(canonical) {
            self.included.insert((package.into(), target));
            let names = harnesses(&source)?;
            for name in names {
                self.declared.push(Proof {
                    package: package.into(),
                    target,
                    name: qualified(prefix, &name),
                });
            }
        }
        for child in inclusions(&source, package, target)? {
            let parent = file.parent().ok_or("source has a parent")?;
            let stem = file
                .file_stem()
                .and_then(|s| s.to_str())
                .ok_or("source name is UTF-8")?;
            let base = if matches!(stem, "lib" | "main" | "mod") {
                parent.to_path_buf()
            } else {
                parent.join(stem)
            };
            let inline = child
                .module
                .rsplit_once("::")
                .map(|(p, _)| p.replace("::", "/"))
                .unwrap_or_default();
            let path = if child.file_relative {
                parent.join(&child.path)
            } else if child.explicit {
                if inline.is_empty() {
                    parent.join(&child.path)
                } else {
                    base.join(inline).join(&child.path)
                }
            } else {
                let module = base.join(child.module.replace("::", "/"));
                if module.with_extension("rs").is_file() {
                    module.with_extension("rs")
                } else {
                    module.join("mod.rs")
                }
            };
            if path.is_file() {
                self.walk(
                    &path,
                    &child.package,
                    child.target,
                    &qualified(prefix, &child.module),
                )?;
            }
        }
        Ok(())
    }
}

fn qualified(prefix: &str, name: &str) -> String {
    if name.is_empty() {
        prefix.into()
    } else if prefix.is_empty() {
        name.into()
    } else {
        format!("{prefix}::{name}")
    }
}

#[derive(Debug, PartialEq, Eq)]
enum Expectation {
    Pass,
    Violation(Property),
}

fn expectation(name: &str, source: &str) -> Result<Expectation> {
    let first = source.lines().next().unwrap_or_default();
    let declared = first
        .strip_prefix("\\* expect violation: ")
        .or_else(|| first.strip_prefix("\\* Must violate "));
    let properties = properties(source);
    if let Some(rest) = declared {
        let name = rest.split([':', ' ', '.']).next().unwrap_or_default();
        let property = properties
            .iter()
            .find(|p| p.name == name)
            .ok_or("a control must check its named property")?;
        // TLC's liveness exit identifies the checked temporal property only
        // when the config checks one. Invariants have named diagnostics.
        if property.kind == PropertyKind::Temporal
            && properties
                .iter()
                .filter(|p| p.kind == PropertyKind::Temporal)
                .count()
                != 1
        {
            return Err("a temporal control must check only its named temporal property".into());
        }
        return Ok(Expectation::Violation(property.clone()));
    }
    if name.contains("_without_") {
        return match properties.as_slice() {
            [property] => Ok(Expectation::Violation(property.clone())),
            _ => {
                Err("an ambiguous control needs a first line naming its expected violation".into())
            }
        };
    }
    Ok(Expectation::Pass)
}

fn harnesses(source: &str) -> Result<Vec<String>> {
    fn collect(items: &[syn::Item], prefix: &str, names: &mut Vec<String>) -> Result {
        for item in items {
            match item {
                syn::Item::Fn(function)
                    if function.attrs.iter().any(|a| {
                        a.path()
                            .segments
                            .iter()
                            .map(|s| s.ident.to_string())
                            .eq(["kani", "proof"].map(String::from))
                    }) =>
                {
                    names.push(qualified(prefix, &function.sig.ident.to_string()))
                }
                syn::Item::Mod(module) => {
                    if let Some((_, items)) = &module.content {
                        collect(items, &qualified(prefix, &module.ident.to_string()), names)?;
                    }
                }
                syn::Item::Macro(mac) if mac.mac.path.is_ident("counted_proof") => {
                    let function: syn::ItemFn = syn::parse2(mac.mac.tokens.clone())?;
                    names.push(qualified(prefix, &function.sig.ident.to_string()));
                }
                _ => (),
            }
        }
        Ok(())
    }
    let mut names = Vec::new();
    collect(&syn::parse_file(source)?.items, "", &mut names)?;
    Ok(names)
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum Target {
    Lib,
    Tests,
}

struct Inclusion {
    package: String,
    target: Target,
    module: String,
    path: std::path::PathBuf,
    explicit: bool,
    file_relative: bool,
}

fn inclusions(source: &str, package: &str, target: Target) -> Result<Vec<Inclusion>> {
    fn requires_test(meta: &syn::Meta) -> bool {
        match meta {
            syn::Meta::Path(path) => path.is_ident("test"),
            syn::Meta::List(list) => {
                let Ok(parts) = list.parse_args_with(
                    syn::punctuated::Punctuated::<syn::Meta, syn::Token![,]>::parse_terminated,
                ) else {
                    return false;
                };
                if list.path.is_ident("any") {
                    !parts.is_empty() && parts.iter().all(requires_test)
                } else if list.path.is_ident("all") || list.path.is_ident("cfg") {
                    parts.iter().any(requires_test)
                } else {
                    false
                }
            }
            _ => false,
        }
    }
    fn collect(
        items: &[syn::Item],
        package: &str,
        target: Target,
        prefix: &str,
        found: &mut Vec<Inclusion>,
    ) -> Result {
        for item in items {
            if let syn::Item::Macro(mac) = item
                && mac.mac.path.is_ident("include")
            {
                let Ok(path) = syn::parse2::<syn::LitStr>(mac.mac.tokens.clone()) else {
                    continue;
                };
                found.push(Inclusion {
                    package: package.into(),
                    target,
                    module: prefix.into(),
                    path: path.value().into(),
                    explicit: true,
                    file_relative: true,
                });
                continue;
            }
            let syn::Item::Mod(module) = item else {
                continue;
            };
            let target = if module.attrs.iter().any(|a| requires_test(&a.meta)) {
                Target::Tests
            } else {
                target
            };
            let name = qualified(prefix, &module.ident.to_string());
            if let Some((_, items)) = &module.content {
                collect(items, package, target, &name, found)?;
            } else {
                let path = module
                    .attrs
                    .iter()
                    .find(|a| a.path().is_ident("path"))
                    .map(|attribute| -> Result<PathBuf> {
                        if let syn::Meta::NameValue(value) = &attribute.meta
                            && let syn::Expr::Lit(value) = &value.value
                            && let syn::Lit::Str(path) = &value.lit
                        {
                            return Ok(PathBuf::from(path.value()));
                        }
                        Err("a module path must be a string literal".into())
                    })
                    .transpose()?;
                found.push(Inclusion {
                    package: package.into(),
                    target,
                    module: name,
                    explicit: path.is_some(),
                    file_relative: false,
                    path: path.unwrap_or_default(),
                });
            }
        }
        Ok(())
    }
    let mut found = Vec::new();
    collect(
        &syn::parse_file(source)?.items,
        package,
        target,
        "",
        &mut found,
    )?;
    Ok(found)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn controls_accept_initial_violations_only_of_the_named_property() {
        let diagnostic = "Error: Invariant Paid is violated by the initial state:\nheld = 1";
        assert!(invariant_violated(diagnostic, "Paid"));
        assert!(!invariant_violated(diagnostic, "Ordered"));
        assert!(!invariant_violated("Error: Deadlock reached.", "Paid"));
    }

    #[test]
    fn controls_require_a_named_property() {
        assert!(matches!(
            expectation("Queue_base", "INVARIANT Paid").unwrap(),
            Expectation::Pass
        ));
        assert!(matches!(
            expectation("Queue_wide", "INVARIANT Paid").unwrap(),
            Expectation::Pass
        ));
        assert!(matches!(
            expectation(
                "Queue_without_charge",
                "\\* expect violation: Paid\nINVARIANT Paid"
            )
            .unwrap(),
            Expectation::Violation(_)
        ));
        assert!(matches!(
            expectation(
                "Queue_without_charge",
                "\\* Must violate Paid: allocation before payment\nINVARIANT Paid"
            )
            .unwrap(),
            Expectation::Violation(_)
        ));
        assert!(matches!(
            expectation(
                "Queue_without_wake",
                "\\* expect violation: Progress\nINVARIANT TypeOK\nPROPERTY Progress"
            )
            .unwrap(),
            Expectation::Violation(_)
        ));
        assert!(expectation("Queue_without_wake", "INVARIANT TypeOK\nPROPERTY Progress").is_err());
        assert!(expectation("Queue_without_order", "INVARIANTS Paid Ordered").is_err());
    }

    #[test]
    fn discovers_proofs_without_counting_comments_or_helpers() {
        let source = r#"
            // #[kani::proof] fn comment() {}
            fn helper() {}
            #[kani::proof]
            #[kani::unwind(5)]
            fn ownership() {}
            mod nested {
                counted_proof! { fn charge() {} }
            }
        "#;
        let proofs = harnesses(source).unwrap();
        assert!(proofs.iter().any(|name| name.ends_with("ownership")));
        assert!(proofs.iter().any(|name| name.starts_with("nested::")));
        assert!(
            !proofs
                .iter()
                .any(|name| name.ends_with("helper") || name.ends_with("comment"))
        );
    }

    #[test]
    fn included_proofs_keep_the_including_module() {
        let source = r#"mod proofs { include!("proof.rs"); }"#;
        let included = inclusions(source, "buffer", Target::Lib).unwrap();
        let declared = inclusions("mod proofs;", "buffer", Target::Lib).unwrap();
        assert!(included.iter().zip(&declared).all(|(included, declared)|
            included.file_relative && included.module == declared.module
                && included.package == declared.package && included.target == declared.target));
        let generated = r#"include!(concat!(env!("OUT_DIR"), "/generated.rs"));"#;
        assert!(inclusions(generated, "buffer", Target::Lib).unwrap().is_empty());
    }

    #[test]
    fn inclusions_keep_the_compiling_crate_and_target() {
        let source = r#"
            #[cfg(kani)]
            #[path = "../../verification/bytes/kani/mod.rs"]
            mod proofs;
            #[cfg(test)]
            mod tests {
                #[path = "../../../verification/bytes/kani/packet.rs"]
                mod packets;
            }
        "#;
        let bindings = inclusions(source, "buffer", Target::Lib).unwrap();
        assert!(bindings.iter().any(|b| b.target == Target::Lib
            && b.package == "buffer"
            && b.path.ends_with("mod.rs")
            && b.module == "proofs"));
        assert!(bindings.iter().any(|b| b.target == Target::Tests
            && b.module.starts_with("tests::")
            && b.path.ends_with("packet.rs")));
    }
}
