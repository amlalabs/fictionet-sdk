use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::fmt::Write as _;
use std::io::{self, Error};
use std::ops::Range;

pub type Imports = BTreeMap<String, BTreeMap<String, String>>;

/// The module of each item that has a model written by hand.
pub type Models = BTreeMap<&'static str, &'static str>;

struct Declaration<'a> {
    text: &'a str,
    names: Vec<String>,
    dependencies: BTreeSet<usize>,
}

fn declaration(line: &str) -> Option<&str> {
    let mut line = line.trim_start();
    while let Some(attribute) = line.strip_prefix("@[") {
        line = attribute.split_once(']')?.1.trim_start();
    }
    for keyword in [
        "def",
        "impl_def",
        "axiom",
        "structure",
        "inductive",
        "theorem",
        "abbrev",
        "instance",
        "opaque",
        "class",
    ] {
        if let Some(rest) = line
            .strip_prefix(keyword)
            .filter(|rest| rest.is_empty() || rest.starts_with(char::is_whitespace))
        {
            return Some(rest.split_whitespace().next().unwrap_or(""));
        }
    }
    None
}

/// Lean identifiers outside comments and strings. Dotted constructor and
/// projection names are resolved through the declaration that introduces them.
fn identifiers(text: &str) -> Vec<String> {
    let mut chars = text.chars().peekable();
    let mut tokens = Vec::new();
    while let Some(c) = chars.next() {
        if c == '-' && chars.peek() == Some(&'-') {
            for c in chars.by_ref() {
                if c == '\n' {
                    break;
                }
            }
        } else if c == '/' && chars.peek() == Some(&'-') {
            chars.next();
            let mut depth = 1;
            while let Some(c) = chars.next() {
                if c == '/' && chars.peek() == Some(&'-') {
                    chars.next();
                    depth += 1;
                } else if c == '-' && chars.peek() == Some(&'/') {
                    chars.next();
                    depth -= 1;
                    if depth == 0 {
                        break;
                    }
                }
            }
        } else if c == '"' {
            while let Some(c) = chars.next() {
                if c == '\\' {
                    chars.next();
                } else if c == '"' {
                    break;
                }
            }
        } else if c.is_alphabetic() || c == '_' || c == '«' {
            let mut token = String::from(c);
            let mut quoted = c == '«';
            while let Some(&c) = chars.peek() {
                if quoted || c.is_alphanumeric() || matches!(c, '_' | '\'' | '.' | '«' | '!' | '?')
                {
                    chars.next();
                    token.push(c);
                    if c == '«' {
                        quoted = true;
                    }
                    if c == '»' {
                        quoted = false;
                    }
                } else {
                    break;
                }
            }
            tokens.push(token.trim_end_matches('.').to_owned());
        }
    }
    tokens
}

/// Whether `token` names `name` or something under it (a constructor,
/// projection or equation of the declaration).
fn prefix_of(name: &str, token: &str) -> bool {
    token
        .strip_prefix(name)
        .is_some_and(|rest| rest.starts_with('.'))
}

/// The body's declarations, without the axioms of the items `models` has.
fn declarations<'a>(
    body: &'a str,
    namespace: &str,
    models: &Models,
) -> io::Result<Vec<Declaration<'a>>> {
    if body.trim().is_empty() {
        return Ok(Vec::new());
    }
    let mut blocks = blocks(body)?;
    for item in models.keys() {
        let before = blocks.len();
        blocks.retain(|block| !is_axiom(block) || block.names != [*item]);
        if blocks.len() == before {
            return Err(Error::other(format!("no axiom {item} to model")));
        }
    }
    link_dependencies(&mut blocks, namespace)?;
    Ok(blocks)
}

/// The body cut at declaration boundaries, each block with the names it
/// declares and no dependencies yet. A mutual block stays whole.
fn blocks(body: &str) -> io::Result<Vec<Declaration<'_>>> {
    let mut blocks = Vec::new();
    let mut start = 0;
    let mut offset = 0;
    let mut names = Vec::new();
    let mut mutual = false;
    let mut pending = false;
    for line in body.split_inclusive('\n') {
        if pending {
            names.push(
                line.split_whitespace()
                    .next()
                    .ok_or_else(|| Error::other("Aeneas declaration name missing"))?
                    .to_owned(),
            );
            pending = false;
            offset += line.len();
            continue;
        }
        let boundary = line.starts_with("/--")
            || line.starts_with("@[")
            || declaration(line).is_some() && !line.starts_with(char::is_whitespace)
            || line.trim_end() == "mutual";
        if boundary && !names.is_empty() && !mutual {
            blocks.push(Declaration {
                text: &body[start..offset],
                names: std::mem::take(&mut names),
                dependencies: BTreeSet::new(),
            });
            start = offset;
        }
        if line.trim_end() == "mutual" {
            mutual = true;
        }
        if let Some(name) = declaration(line) {
            if name.is_empty() {
                pending = true;
            } else {
                names.push(name.to_owned());
            }
        }
        if mutual && line.trim_end() == "end" {
            mutual = false;
        }
        offset += line.len();
    }
    if mutual || pending || names.is_empty() {
        return Err(Error::other(
            "unrecognized Aeneas declaration or unterminated mutual block",
        ));
    }
    blocks.push(Declaration {
        text: &body[start..],
        names,
        dependencies: BTreeSet::new(),
    });
    Ok(blocks)
}

/// Records, for each block, the earlier blocks whose names it uses. A dotted
/// name that no block declares resolves through its longest declared prefix.
fn link_dependencies(blocks: &mut [Declaration<'_>], namespace: &str) -> io::Result<()> {
    let mut owners = HashMap::new();
    for (index, block) in blocks.iter_mut().enumerate() {
        for token in identifiers(block.text) {
            let mut name = token
                .strip_prefix(namespace)
                .and_then(|name| name.strip_prefix('.'))
                .unwrap_or(&token);
            loop {
                if let Some(&owner) = owners.get(name) {
                    block.dependencies.insert(owner);
                    break;
                }
                let Some((parent, _)) = name.rsplit_once('.') else {
                    break;
                };
                name = parent;
            }
        }
        for name in &block.names {
            if owners.insert(name.clone(), index).is_some() {
                return Err(Error::other(format!("duplicate Aeneas declaration {name}")));
            }
        }
    }
    Ok(())
}

/// The first line of every generated file.
const GENERATED: &str = "-- THIS FILE WAS AUTOMATICALLY GENERATED BY AENEAS\nmodule\n";

/// Split only at declaration boundaries; recursive declarations stay together.
/// Source order makes the resulting import graph acyclic. An item with a model
/// in `models` is imported from there.
pub fn split(
    source: &str,
    module: &str,
    imports: &Imports,
    models: &Models,
) -> io::Result<BTreeMap<String, String>> {
    let (header, namespace, body) = namespace_parts(source)?;
    let blocks = declarations(body, namespace, models)?;
    if blocks.is_empty() {
        return Ok(BTreeMap::from([(
            format!("{module}.lean"),
            source.to_owned(),
        )]));
    }
    let groups = Groups::new(header, namespace, module, blocks)?;
    let mut files = BTreeMap::new();
    let mut umbrella = String::from(GENERATED);
    for (group, name) in groups.names.iter().enumerate() {
        files.insert(
            format!("{module}/Groups/{name}.lean"),
            groups.file(group, imports, models)?,
        );
        writeln!(umbrella, "public import {module}.Groups.{name}").expect("write to String");
    }
    files.insert(format!("{module}.lean"), umbrella);
    Ok(files)
}

/// The header before the namespace, the namespace's name, and its body.
fn namespace_parts(source: &str) -> io::Result<(&str, &str, &str)> {
    let namespace_at = source
        .find("\nnamespace ")
        .ok_or_else(|| Error::other("Aeneas namespace missing"))?
        + 1;
    let (header, rest) = source.split_at(namespace_at);
    let (namespace, body) = rest
        .strip_prefix("namespace ")
        .and_then(|rest| rest.split_once('\n'))
        .ok_or_else(|| Error::other("Aeneas namespace malformed"))?;
    let (body, footer) = body
        .rsplit_once(&format!("end {namespace}"))
        .ok_or_else(|| Error::other("Aeneas namespace not closed"))?;
    if !footer.trim().is_empty() {
        return Err(Error::other("unexpected Aeneas footer"));
    }
    Ok((header, namespace, body))
}

/// Whether the block is an item Aeneas has no model of.
fn is_axiom(block: &Declaration<'_>) -> bool {
    block.text.lines().any(|line| line.starts_with("axiom "))
}

/// Whether the block declares a type, as Aeneas does for what a closure
/// captures: `def NAME :=`, with no result type.
fn is_type(block: &Declaration<'_>) -> bool {
    block
        .text
        .lines()
        .any(|line| line.starts_with("def ") && line.split(' ').nth(2) == Some(":="))
}

/// A translated function: its body is what the Rust code does, so only the
/// file that proves its spec may read it. Aeneas marks type aliases and trait
/// records `reducible`; Lean needs those bodies to check the types.
fn is_function(block: &Declaration<'_>) -> bool {
    block
        .text
        .lines()
        .any(|line| line.split(' ').next() == Some("def"))
        && !block.text.contains("@[reducible")
        && !is_type(block)
}

/// The block's text with the bodies other modules need exported: those of
/// types, trait records and a trait's default methods (Aeneas copies the last
/// into each `impl_def` that leaves them out).
fn exported(block: &Declaration<'_>) -> String {
    if block.text.contains("\nimpl_def") {
        return block.text.to_owned();
    }
    let text = block
        .text
        .replace("@[reducible", "@[expose, reducible")
        .replace("@[trait_default", "@[expose, trait_default");
    if is_type(block) && !block.text.contains("@[reducible") {
        text.replace("\ndef ", "\n@[expose]\ndef ")
    } else {
        implicit_types(&text)
    }
}

/// The text with the type parameters of a trait record's methods implicit, as
/// the fields take them. Aeneas writes `room := fun (T : Type) =>` for a method
/// `room<T>` without bounds on `T`, which Lean refuses.
fn implicit_types(text: &str) -> String {
    let lines = text.split('\n').map(|line| {
        let types = line
            .split_once(" := fun (")
            .and_then(|(field, rest)| Some((field, rest.strip_suffix(" : Type) =>")?)));
        match types {
            Some((field, types)) => {
                let types = types.replace(") (", "} {");
                format!("{field} := fun {{{types} : Type}} =>")
            }
            None => line.to_owned(),
        }
    });
    lines.collect::<Vec<_>>().join("\n")
}

/// The ranges of blocks that form each group, in source order. A group holds
/// at most one Rust function, with its loops, so that the file which proves
/// that function's spec can import its body and no other.
fn group_ranges(blocks: &[Declaration<'_>]) -> Vec<Range<usize>> {
    let mut ranges = Vec::new();
    let mut start = 0;
    let family = |index: usize| {
        blocks[index]
            .text
            .trim_start()
            .lines()
            .next()?
            .strip_prefix("/-- [")?
            .rsplit_once("]:")
            .map(|(name, _)| name)
    };
    // Small crates keep function-sized groups. In larger crates, stop a
    // group at 128 declarations or when the next declaration is independent.
    let size = if blocks.len() <= 128 { 1 } else { 128 };
    for (index, block) in blocks.iter().enumerate().skip(1) {
        let boundary = (index - start >= size
            || !block.dependencies.iter().any(|&dep| dep >= start)
            || is_function(block) && blocks[start..index].iter().any(is_function))
            && family(index).is_none_or(|name| family(index - 1) != Some(name));
        if boundary {
            ranges.push(start..index);
            start = index;
        }
    }
    ranges.push(start..blocks.len());
    ranges
}

/// A crate's declarations cut into groups, one generated file each.
struct Groups<'a> {
    header: &'a str,
    namespace: &'a str,
    module: &'a str,
    blocks: Vec<Declaration<'a>>,
    ranges: Vec<Range<usize>>,
    /// Each group's file name, from its first declaration.
    names: Vec<String>,
    /// The group of each block.
    owners: Vec<usize>,
}

impl<'a> Groups<'a> {
    fn new(
        header: &'a str,
        namespace: &'a str,
        module: &'a str,
        blocks: Vec<Declaration<'a>>,
    ) -> io::Result<Self> {
        let ranges = group_ranges(&blocks);
        let names: Vec<String> = ranges
            .iter()
            .map(|range| component(&blocks[range.start].names[0]))
            .collect();
        if names.iter().collect::<BTreeSet<_>>().len() != names.len() {
            return Err(Error::other("Aeneas group names collide"));
        }
        let mut owners = vec![0; blocks.len()];
        for (group, range) in ranges.iter().enumerate() {
            for index in range.clone() {
                owners[index] = group;
            }
        }
        Ok(Self {
            header,
            namespace,
            module,
            blocks,
            ranges,
            names,
            owners,
        })
    }

    /// The Lean source of one group: the header's imports, the other crates'
    /// and other groups' modules it uses, the rest of the header, then its
    /// declarations inside the namespace.
    fn file(&self, group: usize, imports: &Imports, models: &Models) -> io::Result<String> {
        let range = self.ranges[group].clone();
        let mut text = String::from(GENERATED);
        for line in self
            .header
            .lines()
            .filter(|line| line.starts_with("public import "))
        {
            let imported = line.trim_start_matches("public import ");
            if !imports.contains_key(imported) {
                text.push_str(line);
                text.push('\n');
            }
        }
        for dep in self.external(range.clone(), imports)? {
            writeln!(text, "public import {dep}").expect("write to String");
        }
        let modeled: BTreeSet<_> = range
            .clone()
            .flat_map(|index| identifiers(self.blocks[index].text))
            .filter_map(|token| models.get(token.as_str()))
            .collect();
        for module in modeled {
            writeln!(text, "public import {module}").expect("write to String");
        }
        let dependencies: BTreeSet<_> = range
            .clone()
            .flat_map(|index| {
                self.blocks[index]
                    .dependencies
                    .iter()
                    .map(|&dep| self.owners[dep])
            })
            .filter(|&dep| dep != group)
            .collect();
        for dep in dependencies {
            writeln!(
                text,
                "public import {}.Groups.{}",
                self.module, self.names[dep]
            )
            .expect("write to String");
        }
        for line in self.header.lines().filter(|line| {
            !line.starts_with("public import ") && *line != "module" && !line.starts_with("--")
        }) {
            text.push_str(if line == "@[expose] public section" {
                "public section"
            } else {
                line
            });
            text.push('\n');
        }
        writeln!(text, "namespace {}", self.namespace).expect("write to String");
        for index in range {
            text.push_str(&exported(&self.blocks[index]));
        }
        writeln!(text, "end {}", self.namespace).expect("write to String");
        Ok(text)
    }

    /// The other crates' group modules that the blocks in `range` use.
    fn external<'i>(
        &self,
        range: Range<usize>,
        imports: &'i Imports,
    ) -> io::Result<BTreeSet<&'i String>> {
        // A crate's instance of its own trait for another crate's type is
        // declared under that crate's prefix inside this namespace; it is
        // local, not an import.
        let local: BTreeSet<&str> = self
            .blocks
            .iter()
            .flat_map(|block| block.names.iter().map(String::as_str))
            .collect();
        let mut external = BTreeSet::new();
        for index in range {
            for token in identifiers(self.blocks[index].text) {
                let bare = token.strip_prefix("_root_.").unwrap_or(&token);
                if local.contains(bare) || local.iter().any(|name| prefix_of(name, bare)) {
                    continue;
                }
                for declarations in imports.values() {
                    let mut name = token.strip_prefix("_root_.").unwrap_or(&token);
                    let namespace = name.split_once('.').map(|(namespace, _)| namespace);
                    if !namespace.is_some_and(|namespace| {
                        declarations
                            .keys()
                            .next()
                            .is_some_and(|name| name.starts_with(&format!("{namespace}.")))
                    }) {
                        continue;
                    }
                    loop {
                        if let Some(owner) = declarations.get(name) {
                            external.insert(owner);
                            break;
                        }
                        let Some((parent, _)) = name.rsplit_once('.') else {
                            return Err(Error::other(format!(
                                "unresolved cross-crate Aeneas declaration {token}"
                            )));
                        };
                        name = parent;
                    }
                }
            }
        }
        Ok(external)
    }
}

/// Declaration owners from generated group files, including the parent of
/// constructors, projections and generated equation names.
pub fn exports(files: &BTreeMap<String, String>) -> io::Result<BTreeMap<String, String>> {
    let mut exports = BTreeMap::new();
    for (path, source) in files {
        let Some((_, rest)) = source.split_once("\nnamespace ") else {
            continue;
        };
        let (namespace, body) = rest
            .split_once('\n')
            .ok_or_else(|| Error::other("Aeneas namespace malformed"))?;
        let (body, _) = body
            .rsplit_once(&format!("end {namespace}"))
            .ok_or_else(|| Error::other("Aeneas namespace not closed"))?;
        let module = path.trim_end_matches(".lean").replace('/', ".");
        for block in declarations(body, namespace, &Models::new())? {
            for name in block.names {
                let name = format!("{namespace}.{name}");
                if exports.insert(name.clone(), module.clone()).is_some() {
                    return Err(Error::other(format!("duplicate Aeneas declaration {name}")));
                }
            }
        }
    }
    Ok(exports)
}

fn component(name: &str) -> String {
    let mut component: String = name
        .chars()
        .map(|c| {
            if c.is_ascii_alphanumeric() || c == '_' {
                c
            } else {
                '_'
            }
        })
        .collect();
    if component.len() > 160 {
        // FNV-1a, 64 bits.
        let hash = name.bytes().fold(0xcbf2_9ce4_8422_2325_u64, |hash, byte| {
            (hash ^ u64::from(byte)).wrapping_mul(0x0100_0000_01b3)
        });
        component.truncate(140);
        write!(component, "_{hash:016x}").expect("write to String");
    }
    component
}
