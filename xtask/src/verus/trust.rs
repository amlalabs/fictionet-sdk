//! Finds what a Verus selection takes on trust: the items it reads without
//! proving them. It walks the crate from its root through every `mod`
//! declaration whose `cfg` holds for the selection, the proof modules
//! included, and reads the attributes and keywords that mark trusted code,
//! with `cfg_attr` resolved for the selection. It lexes the files rather
//! than parsing them, because the proofs sit in `verus!` blocks whose
//! syntax is not Rust's.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt;
use std::path::{Path, PathBuf};
use std::str::FromStr;

use proc_macro2::{Delimiter, Group, Spacing, TokenStream, TokenTree};

use crate::Result;

/// How an item stands outside what Verus proves.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum Kind {
    /// A fact stated without proof (`axiom fn`).
    Axiom,
    /// A contract given to a standard-library function without proof.
    StdContract,
    /// A standard-library type Verus reads as opaque.
    StdType,
    /// A standard-library type whose fields or variants are stated to
    /// Verus without proof.
    StdShape,
    /// A type of ours whose fields Verus does not read.
    OpaqueType,
    /// A body Verus does not read, whose contract it takes as given.
    ExternalBody,
    /// A contract on a trait's methods that an implementation Verus does
    /// not read is taken to keep.
    TraitContract,
    /// An `assume` in a proof.
    Assume,
    /// An `admit` in a proof.
    Admit,
    /// An item Verus does not read at all. It has no contract, verified
    /// code cannot call it, and nothing rests on it.
    LeftOut,
}

impl Kind {
    /// Whether a proof that uses the item rests on it without proof.
    pub fn trusted(self) -> bool {
        self != Kind::LeftOut
    }

    /// What a `verifier::` attribute marks. An attribute the runner does
    /// not know is an error, so a new way to leave code unproved cannot
    /// pass unlisted.
    fn of_verifier_attribute(name: &str) -> std::result::Result<Option<Kind>, String> {
        match name {
            "external_body" => Ok(Some(Kind::ExternalBody)),
            "external_fn_specification" => Ok(Some(Kind::StdContract)),
            "external_type_specification" => Ok(Some(Kind::StdType)),
            "external" => Ok(Some(Kind::LeftOut)),
            _ if CHECKED.contains(&name) => Ok(None),
            _ => Err(format!(
                "unknown attribute verifier::{name}: list it in xtask/src/verus/trust.rs, \
                 as a mark of unproved code or as one that leaves the proof whole"
            )),
        }
    }
}

/// The `verifier::` attributes that change how Verus checks an item and
/// leave nothing unproved: which recursive types it accepts, what a loop
/// sees of the code before it, which specification may read the value a
/// mutable reference ends with, which solver process checks a function,
/// and which property a type keeps, which Verus checks wherever one is
/// made.
const CHECKED: &[&str] = &[
    "accept_recursive_types",
    "loop_isolation",
    "prophetic",
    "spinoff_prover",
    "type_invariant",
];

impl fmt::Display for Kind {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            Kind::Axiom => "axiom",
            Kind::StdContract => "standard-library contract",
            Kind::StdType => "opaque standard-library type",
            Kind::StdShape => "standard-library type shape",
            Kind::OpaqueType => "opaque type",
            Kind::ExternalBody => "external body",
            Kind::TraitContract => "trait contract kept by implementations Verus does not read",
            Kind::Assume => "assume",
            Kind::Admit => "admit",
            Kind::LeftOut => "left out",
        })
    }
}

/// One item that stands outside the proof, where it is.
#[derive(PartialEq, Eq, PartialOrd, Ord)]
pub struct Item {
    pub kind: Kind,
    pub file: PathBuf,
    pub line: usize,
    pub name: String,
}

/// The items outside the proof in the crates rooted at `roots`, as a
/// build with the cfgs `cfgs` set compiles them: names, and keys with
/// values written as `key="value"`.
pub fn scan(root: &Path, roots: &[PathBuf], cfgs: &[&str]) -> Result<Vec<Item>> {
    let mut scan = Scan {
        root: std::fs::canonicalize(root)?,
        cfgs,
        items: BTreeSet::new(),
        seen: BTreeSet::new(),
        contracts: BTreeMap::new(),
        unread: BTreeSet::new(),
    };
    for file in roots {
        let dir = file.parent().ok_or("a crate root has no directory")?;
        scan.file(file, dir)?;
    }
    scan.trait_contracts();
    Ok(scan.items.into_iter().collect())
}

struct Scan<'a> {
    root: PathBuf,
    cfgs: &'a [&'a str],
    items: BTreeSet<Item>,
    seen: BTreeSet<PathBuf>,
    /// The traits with a contract on a method, by name, with where each is.
    contracts: BTreeMap<String, (PathBuf, usize)>,
    /// The names of the traits some implementation of which Verus does not
    /// read.
    unread: BTreeSet<String>,
}

/// What an outer attribute says to the scan.
enum Attribute {
    /// A `cfg` that holds, or does not, for the selection.
    Cfg(bool),
    /// A module's `path`.
    Path(String),
    /// A mark of trusted or left-out code.
    Mark(Kind),
    /// `verus_verify`: Verus reads the item.
    Verified,
}

impl Scan<'_> {
    /// Reads one file. `dir` is where the modules it declares live.
    fn file(&mut self, file: &Path, dir: &Path) -> Result {
        let file =
            std::fs::canonicalize(file).map_err(|error| format!("{}: {error}", file.display()))?;
        if !self.seen.insert(file.clone()) {
            return Ok(());
        }
        let source = std::fs::read_to_string(&file)?;
        let tokens = TokenStream::from_str(&source)
            .map_err(|error| format!("{}: {error}", file.display()))?;
        let shown = file.strip_prefix(&self.root).unwrap_or(&file).to_path_buf();
        self.stream(tokens, &file, &shown, dir, false)
    }

    /// Reads a token stream of `file`, shown as `shown`, whose module
    /// declarations live in `dir`. `ghost` says the stream is Verus code
    /// (a `verus!` or `proof!` body, or a `proof` block), the only place
    /// where `assume` and `admit` are Verus's own.
    fn stream(
        &mut self,
        tokens: TokenStream,
        file: &Path,
        shown: &Path,
        dir: &Path,
        ghost: bool,
    ) -> Result {
        let tokens: Vec<TokenTree> = tokens.into_iter().collect();
        let mut pending: Vec<Attribute> = Vec::new();
        let mut at = 0;
        while at < tokens.len() {
            match &tokens[at] {
                TokenTree::Punct(punct) if punct.as_char() == '#' => {
                    let mut next = at + 1;
                    if matches!(tokens.get(next), Some(TokenTree::Punct(bang)) if bang.as_char() == '!')
                    {
                        next += 1;
                    }
                    if let Some(TokenTree::Group(group)) = tokens.get(next)
                        && group.delimiter() == Delimiter::Bracket
                    {
                        self.attribute(group.stream(), &mut pending, shown)?;
                        at = next + 1;
                        continue;
                    }
                }
                TokenTree::Punct(punct) if punct.as_char() == ';' => pending.clear(),
                TokenTree::Group(group) => {
                    if group.delimiter() == Delimiter::Brace {
                        pending.clear();
                    }
                    let inner = ghost || opens_ghost(&tokens[..at]);
                    self.stream(group.stream(), file, shown, dir, inner)?;
                }
                TokenTree::Ident(ident) => {
                    let word = ident.to_string();
                    let line = ident.span().start().line;
                    match word.as_str() {
                        "axiom" if is_ident(tokens.get(at + 1), "fn") => {
                            let name = ident_at(&tokens, at + 2);
                            self.record(&pending, Kind::Axiom, shown, line, name);
                            pending.clear();
                        }
                        "assume_specification" => {
                            let name = specified(&tokens, at + 1);
                            self.record(&pending, Kind::StdContract, shown, line, name);
                            pending.clear();
                        }
                        "assume" | "admit" if ghost && is_paren(tokens.get(at + 1)) => {
                            let kind = if word == "assume" {
                                Kind::Assume
                            } else {
                                Kind::Admit
                            };
                            self.record(&pending, kind, shown, line, String::new());
                        }
                        "mod" => {
                            let name = ident_at(&tokens, at + 1);
                            let holds = cfg_holds(&pending);
                            match tokens.get(at + 2) {
                                Some(TokenTree::Punct(end)) if end.as_char() == ';' => {
                                    if holds {
                                        let path = module_file(file, dir, &name, &pending)?;
                                        let inner = module_dir(&path);
                                        self.file(&path, &inner)?;
                                    }
                                    at += 3;
                                }
                                Some(TokenTree::Group(body)) if holds => {
                                    self.stream(
                                        body.stream(),
                                        file,
                                        shown,
                                        &dir.join(&name),
                                        ghost,
                                    )?;
                                    at += 3;
                                }
                                _ => at += 3,
                            }
                            pending.clear();
                            continue;
                        }
                        "fn" | "struct" | "enum" | "trait" | "type" | "impl" | "static"
                        | "union" => {
                            let name = if word == "impl" {
                                impl_name(&tokens, at + 1)
                            } else {
                                ident_at(&tokens, at + 1)
                            };
                            if let Some(kind) = item_kind(&pending, &word) {
                                self.record(&pending, kind, shown, line, name.clone());
                            }
                            let holds = cfg_holds(&pending);
                            if holds && word == "trait" && self.has_contract(&tokens, at) {
                                self.contracts.insert(name, (shown.to_path_buf(), line));
                            } else if holds
                                && word == "impl"
                                && !pending
                                    .iter()
                                    .any(|mark| matches!(mark, Attribute::Verified))
                                && let Some(implemented) = implemented_trait(&tokens, at + 1)
                            {
                                self.unread.insert(implemented);
                            }
                            pending.clear();
                            if !holds {
                                at = past_item(&tokens, at);
                                continue;
                            }
                        }
                        _ => {}
                    }
                }
                _ => {}
            }
            at += 1;
        }
        Ok(())
    }

    fn record(
        &mut self,
        pending: &[Attribute],
        kind: Kind,
        shown: &Path,
        line: usize,
        name: String,
    ) {
        if cfg_holds(pending) {
            self.items.insert(Item {
                kind,
                file: shown.to_path_buf(),
                line,
                name,
            });
        }
    }

    /// Adds what the attribute with these tokens, in the file shown as
    /// `shown`, says to `pending`.
    fn attribute(&self, tokens: TokenStream, pending: &mut Vec<Attribute>, shown: &Path) -> Result {
        let tokens: Vec<TokenTree> = tokens.into_iter().collect();
        let Some(TokenTree::Ident(head)) = tokens.first() else {
            return Ok(());
        };
        match head.to_string().as_str() {
            "cfg" => {
                if let Some(TokenTree::Group(predicate)) = tokens.get(1) {
                    pending.push(Attribute::Cfg(self.holds(predicate.stream())));
                }
            }
            "cfg_attr" => {
                if let Some(TokenTree::Group(group)) = tokens.get(1) {
                    let mut parts = split_commas(group.stream()).into_iter();
                    if let Some(predicate) = parts.next()
                        && self.holds(predicate)
                    {
                        for attribute in parts {
                            self.attribute(attribute, pending, shown)?;
                        }
                    }
                }
            }
            "path" => {
                if let Some(TokenTree::Literal(literal)) = tokens.get(2) {
                    let text = literal.to_string();
                    pending.push(Attribute::Path(text.trim_matches('"').to_owned()));
                }
            }
            _ if path_end(&tokens).is_some_and(|(name, _)| name == "verus_verify") => {
                pending.push(Attribute::Verified);
            }
            "verifier" => {
                if let Some(TokenTree::Ident(name)) = tokens.get(3)
                    && let Some(kind) = Kind::of_verifier_attribute(&name.to_string())
                        .map_err(|error| format!("{}: {error}", shown.display()))?
                {
                    pending.push(Attribute::Mark(kind));
                }
            }
            _ => {}
        }
        Ok(())
    }

    /// Lists each trait with a contract on a method that an implementation
    /// Verus does not read takes as kept.
    fn trait_contracts(&mut self) {
        for (name, (file, line)) in &self.contracts {
            if self.unread.contains(name) {
                self.items.insert(Item {
                    kind: Kind::TraitContract,
                    file: file.clone(),
                    line: *line,
                    name: name.clone(),
                });
            }
        }
    }

    /// Whether the body of the trait whose keyword is at `at` gives a
    /// method a contract, as the selection compiles it.
    fn has_contract(&self, tokens: &[TokenTree], at: usize) -> bool {
        let Some(body) = tokens[at..].iter().find_map(|token| match token {
            TokenTree::Group(group) if group.delimiter() == Delimiter::Brace => Some(group),
            _ => None,
        }) else {
            return false;
        };
        let body: Vec<TokenTree> = body.stream().into_iter().collect();
        body.windows(2).any(|pair| match pair {
            [TokenTree::Punct(hash), TokenTree::Group(attribute)]
                if hash.as_char() == '#' && attribute.delimiter() == Delimiter::Bracket =>
            {
                self.is_contract(attribute.stream())
            }
            _ => false,
        })
    }

    /// Whether an attribute is a `verus_spec` with a `requires` or an
    /// `ensures`, directly or through a `cfg_attr` that holds.
    fn is_contract(&self, attribute: TokenStream) -> bool {
        let tokens: Vec<TokenTree> = attribute.into_iter().collect();
        match path_end(&tokens) {
            Some((name, Some(arguments))) if name == "verus_spec" => {
                names_any(arguments.stream(), &["requires", "ensures"])
            }
            Some((name, Some(arguments))) if name == "cfg_attr" => {
                let mut parts = split_commas(arguments.stream()).into_iter();
                parts.next().is_some_and(|predicate| self.holds(predicate))
                    && parts.any(|part| self.is_contract(part))
            }
            _ => false,
        }
    }

    /// Whether a cfg predicate holds for the selection.
    fn holds(&self, predicate: TokenStream) -> bool {
        let tokens: Vec<TokenTree> = predicate.into_iter().collect();
        let Some(TokenTree::Ident(head)) = tokens.first() else {
            return false;
        };
        let head = head.to_string();
        match (head.as_str(), tokens.get(1)) {
            ("all", Some(TokenTree::Group(group))) => split_commas(group.stream())
                .into_iter()
                .all(|part| self.holds(part)),
            ("any", Some(TokenTree::Group(group))) => split_commas(group.stream())
                .into_iter()
                .any(|part| self.holds(part)),
            ("not", Some(TokenTree::Group(group))) => !self.holds(group.stream()),
            (_, None) => self.cfgs.contains(&head.as_str()),
            // A key and value, such as `feature = "listen"`, held when the
            // cfgs set name it as `feature="listen"`.
            (_, Some(TokenTree::Punct(equals))) if equals.as_char() == '=' => match tokens.get(2) {
                Some(TokenTree::Literal(value)) if tokens.len() == 3 => {
                    self.cfgs.contains(&format!("{head}={value}").as_str())
                }
                _ => false,
            },
            _ => false,
        }
    }
}

/// How the marks among an item's attributes place it, for an item whose
/// keyword is `keyword`: a standard-library type spelled out for Verus
/// with `external_body` too is one opaque type, and without it states its
/// fields or variants; `external_body` on a type of ours hides its fields.
fn item_kind(pending: &[Attribute], keyword: &str) -> Option<Kind> {
    let marks: BTreeSet<Kind> = pending
        .iter()
        .filter_map(|attribute| match attribute {
            Attribute::Mark(kind) => Some(*kind),
            _ => None,
        })
        .collect();
    let is_type = matches!(keyword, "struct" | "enum" | "union");
    if marks.contains(&Kind::StdType) && marks.contains(&Kind::ExternalBody) {
        Some(Kind::StdType)
    } else if marks.contains(&Kind::StdType) {
        Some(Kind::StdShape)
    } else if marks.contains(&Kind::ExternalBody) && is_type {
        Some(Kind::OpaqueType)
    } else {
        marks.into_iter().next()
    }
}

/// Whether every `cfg` among the attributes holds.
fn cfg_holds(pending: &[Attribute]) -> bool {
    pending
        .iter()
        .all(|attribute| !matches!(attribute, Attribute::Cfg(false)))
}

/// Whether the group after `before` is Verus code: the body of `verus!`
/// or `proof!`, or a `proof` block.
fn opens_ghost(before: &[TokenTree]) -> bool {
    match before {
        [.., TokenTree::Ident(name), TokenTree::Punct(bang)] if bang.as_char() == '!' => {
            name == "verus" || name == "proof"
        }
        [.., TokenTree::Ident(name)] => name == "proof",
        _ => false,
    }
}

fn is_ident(token: Option<&TokenTree>, word: &str) -> bool {
    matches!(token, Some(TokenTree::Ident(ident)) if ident == word)
}

/// The function an `assume_specification` gives a contract to: the path
/// in the brackets after its generics, written without spaces.
fn specified(tokens: &[TokenTree], from: usize) -> String {
    tokens[from.min(tokens.len())..]
        .iter()
        .find_map(|token| match token {
            TokenTree::Group(group) if group.delimiter() == Delimiter::Bracket => Some(
                group
                    .stream()
                    .to_string()
                    .split_whitespace()
                    .collect::<String>(),
            ),
            _ => None,
        })
        .unwrap_or_default()
}

fn is_paren(token: Option<&TokenTree>) -> bool {
    matches!(token, Some(TokenTree::Group(group)) if group.delimiter() == Delimiter::Parenthesis)
}

fn ident_at(tokens: &[TokenTree], at: usize) -> String {
    match tokens.get(at) {
        Some(TokenTree::Ident(ident)) => ident.to_string(),
        _ => String::new(),
    }
}

/// The header of an `impl` up to its body, such as `<T> Ord for Id<T>`.
fn impl_name(tokens: &[TokenTree], from: usize) -> String {
    let mut name = String::new();
    for token in &tokens[from.min(tokens.len())..] {
        if let TokenTree::Group(group) = token
            && group.delimiter() == Delimiter::Brace
        {
            break;
        }
        let text = token.to_string();
        let joint = matches!(token, TokenTree::Punct(punct) if punct.spacing() == Spacing::Joint);
        name.push_str(&text);
        if !joint {
            name.push(' ');
        }
    }
    name.trim_end().to_owned()
}

/// The last name of the path an attribute starts with, such as
/// `verus_spec` in `vstd::prelude::verus_spec(...)`, and the group of
/// arguments after it, if any.
fn path_end(tokens: &[TokenTree]) -> Option<(String, Option<&Group>)> {
    let mut name = None;
    for (index, token) in tokens.iter().enumerate() {
        match token {
            TokenTree::Ident(ident) => name = Some(ident.to_string()),
            TokenTree::Punct(punct) if punct.as_char() == ':' => {}
            TokenTree::Group(group) => return name.map(|name| (name, Some(group))),
            _ => return name.map(|name| (name, None)),
        }
        if index + 1 == tokens.len() {
            return name.map(|name| (name, None));
        }
    }
    None
}

/// Whether a stream, at any depth, holds one of the words.
fn names_any(tokens: TokenStream, words: &[&str]) -> bool {
    tokens.into_iter().any(|token| match token {
        TokenTree::Ident(ident) => words.iter().any(|word| ident == word),
        TokenTree::Group(group) => names_any(group.stream(), words),
        _ => false,
    })
}

/// The trait an `impl` whose header starts at `from` implements, by its
/// last name: `Step` in `impl<S, P> super::Step<S, P> for Then<A, B>`.
/// None for an inherent `impl`.
fn implemented_trait(tokens: &[TokenTree], from: usize) -> Option<String> {
    let mut depth = 0usize;
    let mut name = None;
    let mut arrow = false;
    for (index, token) in tokens.iter().enumerate().skip(from) {
        match token {
            TokenTree::Group(group) if group.delimiter() == Delimiter::Brace => return None,
            TokenTree::Punct(punct) if punct.as_char() == '-' => arrow = true,
            TokenTree::Punct(punct) if punct.as_char() == '<' => depth += 1,
            TokenTree::Punct(punct) if punct.as_char() == '>' && !arrow => {
                depth = depth.saturating_sub(1);
            }
            TokenTree::Ident(ident) if depth == 0 && ident == "for" => {
                let higher_ranked = matches!(tokens.get(index + 1),
                    Some(TokenTree::Punct(punct)) if punct.as_char() == '<');
                if !higher_ranked {
                    return name;
                }
            }
            TokenTree::Ident(ident) if depth == 0 => name = Some(ident.to_string()),
            _ => {}
        }
        if !matches!(token, TokenTree::Punct(punct) if punct.as_char() == '-') {
            arrow = false;
        }
    }
    None
}

/// The index just past the item whose keyword is at `at`: past its body,
/// or past the `;` that ends it.
fn past_item(tokens: &[TokenTree], at: usize) -> usize {
    for (index, token) in tokens.iter().enumerate().skip(at + 1) {
        match token {
            TokenTree::Group(group) if group.delimiter() == Delimiter::Brace => return index + 1,
            TokenTree::Punct(punct) if punct.as_char() == ';' => return index + 1,
            _ => {}
        }
    }
    tokens.len()
}

/// The parts of a stream between its top-level commas.
fn split_commas(tokens: TokenStream) -> Vec<TokenStream> {
    let mut parts = vec![Vec::new()];
    for token in tokens {
        match &token {
            TokenTree::Punct(punct) if punct.as_char() == ',' => parts.push(Vec::new()),
            _ => parts.last_mut().expect("parts start with one").push(token),
        }
    }
    parts
        .into_iter()
        .filter(|part| !part.is_empty())
        .map(|part| part.into_iter().collect())
        .collect()
}

/// The file a `mod name;` in `file` names: its `path` attribute, taken
/// from the file's own directory, or `name.rs` or `name/mod.rs` in `dir`.
fn module_file(file: &Path, dir: &Path, name: &str, pending: &[Attribute]) -> Result<PathBuf> {
    for attribute in pending {
        if let Attribute::Path(path) = attribute {
            let base = file.parent().ok_or("a source file has no directory")?;
            return Ok(base.join(path));
        }
    }
    let flat = dir.join(format!("{name}.rs"));
    if flat.exists() {
        return Ok(flat);
    }
    let nested = dir.join(name).join("mod.rs");
    if nested.exists() {
        return Ok(nested);
    }
    Err(format!("module {name} declared in {} has no file", file.display()).into())
}

/// Where the modules a module file declares live: beside it for `mod.rs`,
/// `lib.rs` and `main.rs`, and in the directory named after it otherwise.
fn module_dir(file: &Path) -> PathBuf {
    let parent = file.parent().unwrap_or(Path::new("."));
    match file.file_stem().and_then(|stem| stem.to_str()) {
        Some("mod" | "lib" | "main") | None => parent.to_path_buf(),
        Some(stem) => parent.join(stem),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use proc_macro2::Group;

    fn group(source: &str) -> Group {
        match TokenStream::from_str(source)
            .expect("test source lexes")
            .into_iter()
            .next()
        {
            Some(TokenTree::Group(group)) => group,
            _ => panic!("test source is one group"),
        }
    }

    fn scan_with<'a>(cfgs: &'a [&'a str]) -> Scan<'a> {
        Scan {
            root: PathBuf::new(),
            cfgs,
            items: BTreeSet::new(),
            seen: BTreeSet::new(),
            contracts: BTreeMap::new(),
            unread: BTreeSet::new(),
        }
    }

    #[test]
    fn a_trait_contract_is_trusted_where_an_implementation_is_not_read() {
        let contracts = |source: &str| {
            let mut scan = scan_with(&["verus_keep_ghost", "verus_world"]);
            let tokens = TokenStream::from_str(source).expect("source lexes");
            scan.stream(
                tokens,
                Path::new("a.rs"),
                Path::new("a.rs"),
                Path::new("."),
                false,
            )
            .expect("no module files are read");
            scan.trait_contracts();
            scan.items
                .into_iter()
                .filter(|item| item.kind == Kind::TraitContract)
                .map(|item| item.name)
                .collect::<Vec<_>>()
        };
        let declared = "#[cfg_attr(all(verus_keep_ghost, verus_world), verus_verify)] \
             pub trait Step<S> { \
             #[cfg_attr(all(verus_keep_ghost, verus_world), vstd::prelude::verus_spec( \
             requires old(env).kept(), ensures final(env).kept(), ))] \
             fn step(&mut self, env: &mut Env<S>) -> bool; } ";
        let read = "#[cfg_attr(all(verus_keep_ghost, verus_world), verus_verify)] \
             impl<S> Step<S> for Read { fn step(&mut self, env: &mut Env<S>) -> bool { true } }";
        let unread = "impl<S, T: Fn() -> u8> super::Step<S> for Unread<T> \
             where for<'a> T: Fn(&'a u8) { fn step(&mut self, env: &mut Env<S>) -> bool { true } }";
        assert!(contracts(&format!("{declared} {read}")).is_empty());
        assert_eq!(
            contracts(&format!("{declared} {read} {unread}")),
            ["Step".to_owned()]
        );
        let elsewhere = declared.replace("verus_world), vstd", "verus_fixed), vstd");
        assert!(contracts(&format!("{elsewhere} {unread}")).is_empty());
    }

    #[test]
    fn predicates_follow_the_cfgs_set() {
        let scan = scan_with(&[
            "verus_keep_ghost",
            "verus_arena",
            "feature=\"listen\"",
            "target_arch=\"x86_64\"",
        ]);
        let holds = |source: &str| scan.holds(group(source).stream());
        assert!(holds("(all(verus_keep_ghost, verus_arena))"));
        assert!(!holds("(all(verus_keep_ghost, verus_fixed))"));
        assert!(holds("(any(verus_world, verus_arena))"));
        assert!(!holds("(not(verus_arena))"));
        assert!(!holds("(feature = \"verus\")"));
        assert!(holds("(feature = \"listen\")"));
        assert!(holds(
            "(all(feature = \"listen\", not(target_arch = \"wasm32\")))"
        ));
        assert!(!holds(
            "(all(feature = \"listen\", not(target_arch = \"x86_64\")))"
        ));
    }

    #[test]
    fn an_unknown_verifier_attribute_fails_the_scan() {
        let scan = |source: &str| {
            let tokens = TokenStream::from_str(source).expect("source lexes");
            scan_with(&["verus_keep_ghost", "verus_arena"]).stream(
                tokens,
                Path::new("a.rs"),
                Path::new("a.rs"),
                Path::new("."),
                false,
            )
        };
        assert!(scan("verus! { #[verifier::truncate] fn cut() {} }").is_err());
        assert!(
            scan(
                "#[cfg_attr(all(verus_keep_ghost, verus_arena), verifier::rlimit(100))] fn slow() {}"
            )
            .is_err()
        );
        assert!(scan("#[cfg_attr(verus_fixed, verifier::rlimit(100))] fn elsewhere() {}").is_ok());
        assert!(
            scan(
                "#[cfg_attr(all(verus_keep_ghost, verus_arena), verifier::spinoff_prover)] fn alone() {}"
            )
            .is_ok()
        );
    }

    #[test]
    fn marks_count_only_under_a_holding_cfg() {
        let scan = |cfgs: &[&str]| {
            let mut scan = scan_with(cfgs);
            let tokens = TokenStream::from_str(
                "#[cfg_attr(all(verus_keep_ghost, verus_fixed), verifier::external)] \
                 pub fn new() {} \
                 verus! { #[verifier::external_fn_specification] pub fn replace_value() {} \
                 pub axiom fn one_marker(); \
                 pub assume_specification<K, V>[ BTreeMap::<K, V>::len ](m: &BTreeMap<K, V>) -> usize; } \
                 #[cfg(kani)] mod proofs { #[verifier::external_body] fn hidden() {} \
                 verus! { pub assume_specification[ Vec::len ](v: &Vec<u8>) -> usize; } } \
                 fn admits(peer: u8) { admit(peer);\n proof! { admit(); } }",
            )
            .expect("source lexes");
            scan.stream(
                tokens,
                Path::new("a.rs"),
                Path::new("a.rs"),
                Path::new("."),
                false,
            )
            .expect("no module files are read");
            scan.items
                .into_iter()
                .map(|item| (item.kind, item.name))
                .collect::<Vec<_>>()
        };
        let fixed = scan(&["verus_keep_ghost", "verus_fixed"]);
        assert!(fixed.contains(&(Kind::LeftOut, "new".to_owned())));
        let arena = scan(&["verus_keep_ghost", "verus_arena"]);
        assert!(!arena.iter().any(|(kind, _)| *kind == Kind::LeftOut));
        assert!(arena.contains(&(Kind::StdContract, "replace_value".to_owned())));
        assert!(arena.contains(&(Kind::Axiom, "one_marker".to_owned())));
        assert!(arena.contains(&(Kind::StdContract, "BTreeMap::<K,V>::len".to_owned())));
        assert!(!arena.iter().any(|(_, name)| name == "Vec::len"));
        assert!(!arena.iter().any(|(_, name)| name == "hidden"));
        let admits = arena
            .iter()
            .filter(|(kind, _)| *kind == Kind::Admit)
            .count();
        assert_eq!(admits, 1, "only the admit in ghost code is Verus's");
    }
}
