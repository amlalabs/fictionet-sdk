use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::fmt::Write as _;
use std::io::{self, Error};
use std::ops::Range;

pub type Imports = BTreeMap<String, BTreeMap<String, String>>;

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

fn declarations<'a>(body: &'a str, namespace: &str) -> io::Result<Vec<Declaration<'a>>> {
    if body.trim().is_empty() {
        return Ok(Vec::new());
    }
    let mut blocks = blocks(body)?;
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
/// Source order makes the resulting import graph acyclic.
pub fn split(
    source: &str,
    module: &str,
    imports: &Imports,
) -> io::Result<BTreeMap<String, String>> {
    let (header, namespace, body) = namespace_parts(source)?;
    let blocks = declarations(body, namespace)?;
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
            groups.file(group, imports)?,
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

/// The ranges of blocks that form each group, in source order.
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
            || !block.dependencies.iter().any(|&dep| dep >= start))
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
    fn file(&self, group: usize, imports: &Imports) -> io::Result<String> {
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
            text.push_str(line);
            text.push('\n');
        }
        writeln!(text, "namespace {}", self.namespace).expect("write to String");
        for index in range {
            text.push_str(self.blocks[index].text);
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
        for block in declarations(body, namespace)? {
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

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn dependencies_follow_multiline_names_and_ignore_comments_and_strings() -> io::Result<()> {
        let body = "/-- A type. -/\nstructure Thing where\n  x : Nat\n\n/-- A long name. -/\n@[reducible]\ndef\n  Thing.value\n  (t : Thing) : Nat := t.x\n\n/-- Thing.value is deliberately not called. -/\ndef label : String := \"Thing.value\"\n\n/-- A caller. -/\ndef caller (t : Thing) : Nat := test.Thing.value t\n";
        let blocks = declarations(body, "test")?;
        assert_eq!(blocks.len(), 4);
        assert_eq!(blocks[1].names, ["Thing.value"]);
        assert_eq!(blocks[1].dependencies, BTreeSet::from([0]));
        assert!(blocks[2].dependencies.is_empty());
        assert_eq!(blocks[3].dependencies, BTreeSet::from([0, 1]));
        assert_eq!(
            blocks.iter().map(|block| block.text).collect::<String>(),
            body
        );
        Ok(())
    }

    #[test]
    fn loops_and_mutually_recursive_declarations_stay_together() -> io::Result<()> {
        let source = "module\npublic import Aeneas\n@[expose] public section\nnamespace test\n\n/-- [rust::f]: loop 0: -/\n@[rust_loop]\ndef f_loop (n : Nat) : Nat := n\n\n/-- [rust::f]: -/\ndef f (n : Nat) : Nat := f_loop n\n\nmutual\n  /-- The first half. -/\n  def a : Nat := 1\n  /-- The second half. -/\n  def b : Nat := 2\nend\n\n/-- A later function. -/\ndef last : Nat := a + b\nend test\n";
        let files = split(source, "Test", &Imports::new())?;
        assert_eq!(files.len(), 4);
        let loop_group = &files["Test/Groups/f_loop.lean"];
        assert!(loop_group.contains("def f_loop"));
        assert!(loop_group.contains("def f (n"));
        assert!(files["Test/Groups/a.lean"].contains("def b"));
        let last = &files["Test/Groups/last.lean"];
        assert!(last.contains("public import Test.Groups.a\n"));
        assert!(!last.contains("public import Test.Groups.f_loop\n"));
        Ok(())
    }

    #[test]
    fn body_edits_leave_other_group_sources_and_the_umbrella_identical() -> io::Result<()> {
        let source = "module\npublic import Aeneas\n@[expose] public section\nnamespace test\n/-- One. -/\ndef one : Nat := 1\n/-- Two. -/\ndef two : Nat := one + 1\n/-- Unused. -/\ndef unused : Nat := 3\nend test\n";
        let before = split(source, "Test", &Imports::new())?;
        let after = split(
            &source.replace("unused : Nat := 3", "unused : Nat := 4"),
            "Test",
            &Imports::new(),
        )?;
        let changed: Vec<_> = before
            .keys()
            .filter(|path| before[*path] != after[*path])
            .map(String::as_str)
            .collect();
        assert_eq!(changed, ["Test/Groups/unused.lean"]);
        Ok(())
    }

    #[test]
    fn empty_crates_and_long_or_colliding_names_are_handled() -> io::Result<()> {
        let empty = "module\npublic import Aeneas\nnamespace test\n\nend test\n";
        assert_eq!(
            split(empty, "Test", &Imports::new())?,
            BTreeMap::from([("Test.lean".to_owned(), empty.to_owned())])
        );
        assert!(component(&"Long".repeat(100)).len() < 200);
        assert_ne!(
            component(&("Long".repeat(100) + "a")),
            component(&("Long".repeat(100) + "b"))
        );
        let collision = "module\nnamespace test\ndef a.b := 1\ndef a_b := 2\nend test\n";
        assert!(split(collision, "Test", &Imports::new()).is_err());
        assert!(split("module\n", "Test", &Imports::new()).is_err());
        Ok(())
    }

    #[test]
    fn cross_crate_imports_follow_declarations_and_their_generated_names() -> io::Result<()> {
        let dependency = "module\npublic import Aeneas\n@[expose] public section\nnamespace dependency\nstructure Thing where\n  value : Nat\ndef unused : Nat := 2\nmutual\n  def even : Nat := 0\n  def odd : Nat := 1\nend\nend dependency\n";
        let files = split(dependency, "Dependency", &Imports::new())?;
        let imports = Imports::from([("Dependency".to_owned(), exports(&files)?)]);
        let source = "module\npublic import Aeneas\npublic import Dependency\n@[expose] public section\nnamespace test\n-- dependency.unused is not a reference.\ndef label : String := \"dependency.unused\"\ndef make : dependency.Thing := dependency.Thing.mk dependency.odd\ndef get (t : dependency.Thing) : Nat := _root_.dependency.Thing.value t\nend test\n";
        let files = split(source, "Test", &imports)?;
        let label = &files["Test/Groups/label.lean"];
        assert!(!label.contains("public import Dependency"));
        let make = &files["Test/Groups/make.lean"];
        assert!(make.contains("public import Dependency.Groups.Thing\n"));
        assert!(make.contains("public import Dependency.Groups.even\n"));
        assert!(!make.contains("public import Dependency.Groups.unused"));
        let get = &files["Test/Groups/get.lean"];
        assert!(get.contains("public import Dependency.Groups.Thing\n"));
        assert!(!get.contains("public import Dependency.Groups.even"));
        assert!(
            split(
                &source.replace("dependency.odd", "dependency.missing"),
                "Test",
                &imports
            )
            .is_err()
        );
        Ok(())
    }
}
