//! The review document's content: per top theorem, the declarations it
//! reaches as source units, sorted into rules and helpers, with their
//! quotes, witnesses and requirement-map rows.

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::io;
use std::path::Path;

use super::quotes::{self, Reader, Shown};
use super::requirements::{Outcome, Row};
use super::walk::{Node, Root, Surface, Walk, surface};

/// One top theorem's page.
pub struct Page {
    /// Its short name (`UDP`).
    pub label: String,
    /// Its file name without `.html`.
    pub slug: String,
    /// The theorem's full name.
    pub root: String,
    /// The theorem's file, from the tree's top.
    pub file: String,
    /// The theorem's first line.
    pub line: usize,
    /// The theorem's statement, as written (up to its `:=`).
    pub statement: Vec<String>,
    /// The trusted-surface counts of what it reaches.
    pub surface: Surface,
    /// The source units it reaches, by file and line.
    pub units: Vec<Unit>,
    /// The rows of the map, by index, listed as missing, of the groups
    /// placed on this page (`place_missing`).
    pub missing: Vec<usize>,
    /// The groups of the map whose stated rules this theorem reaches but
    /// whose missing rows are listed on other pages (`Placed::elsewhere`).
    pub elsewhere: Vec<(String, usize, Vec<usize>)>,
}

/// A run of source lines holding reached declarations: one declaration,
/// or several whose ranges overlap.
pub struct Unit {
    /// Its file, from the tree's top.
    pub file: String,
    /// Its first line.
    pub start: usize,
    /// Its last line.
    pub end: usize,
    /// The declarations whose ranges make it.
    pub names: Vec<String>,
    /// The kind of its first declaration.
    pub kind: String,
    /// `a` (an RFC spec) or `b` (proof form).
    pub category: String,
    /// Whether a declaration of it is proposition-valued.
    pub prop: bool,
    /// The quotes in it or in the comments right above it.
    pub quotes: Vec<Shown>,
    /// The passages in quotation marks there that the check does not read.
    pub unread: Vec<Shown>,
    /// The map rows (by index) that name one of its members as stating
    /// their requirement.
    pub rows: Vec<usize>,
    /// Witness theorems (by index) stating a member holds.
    pub positive: Vec<usize>,
    /// Witness theorems (by index) stating a member does not hold.
    pub negative: Vec<usize>,
    /// The pages (by index) whose theorem reaches it.
    pub pages: Vec<usize>,
    /// The constant it was first reached from on this page.
    pub from: String,
    /// Its source lines.
    pub source: Vec<String>,
}

impl Unit {
    /// Whether it is a rule: proposition-valued, quoting an RFC, or named
    /// by the requirement map. Anything else is a helper.
    pub const fn is_rule(&self) -> bool {
        self.prop || !self.quotes.is_empty() || !self.rows.is_empty()
    }

    /// The quote it is ordered by: its first that the check finds in its
    /// cited section, else its first that passes the check and cites an
    /// RFC or Internet-Draft, else its first.
    pub fn primary(&self) -> Option<&Shown> {
        self.quotes
            .iter()
            .find(|q| q.found.is_some())
            .or_else(|| {
                self.quotes
                    .iter()
                    .find(|q| q.ok && q.source.file_name().is_some())
            })
            .or_else(|| self.quotes.first())
    }
}

/// A top theorem to document.
pub struct Top<'a> {
    /// Its short name.
    pub label: &'a str,
    /// Its page's file name without `.html`.
    pub slug: &'a str,
}

/// Everything shared by the pages while they are built.
pub struct Inputs<'a> {
    /// The tree's top.
    pub top: &'a Path,
    /// The walk.
    pub walk: &'a Walk,
    /// The requirement map's rows.
    pub rows: &'a [Row],
}

/// The pages, one per root of the walk, in its order.
pub fn pages(inputs: &Inputs<'_>, tops: &[Top<'_>], texts: &Path) -> io::Result<Vec<Page>> {
    let walk = inputs.walk;
    let mut reader = Reader::new(texts);
    let mut file_quotes: BTreeMap<String, Vec<(Option<usize>, Shown)>> = BTreeMap::new();
    let mut sources: BTreeMap<String, Vec<String>> = BTreeMap::new();
    let mut pages = Vec::new();
    for (r, top) in tops.iter().enumerate() {
        let root = &walk.roots[r];
        let mut units = Vec::new();
        for group in groups(&walk.nodes, |i| root.reaches(i)) {
            let file = &walk.nodes[group[0]].f;
            if !file_quotes.contains_key(file) {
                let owned = owned(&walk.decls, file, reader.file(Path::new(file))?);
                file_quotes.insert(file.clone(), owned);
                sources.insert(file.clone(), read_lines(Path::new(file))?);
            }
            let mut unit = unit(inputs, r, &group, &sources[file]);
            let (read, unread) = file_quotes[file]
                .iter()
                .filter(|(at, _)| at.is_some_and(|s| unit.start <= s && s <= unit.end))
                .map(|(_, q)| q.clone())
                .partition(|q| q.read);
            unit.quotes = read;
            unit.unread = unread;
            units.push(unit);
        }
        let source = read_lines(Path::new(&root.source))?;
        let line = root.s.unwrap_or(1);
        pages.push(Page {
            label: top.label.to_owned(),
            slug: top.slug.to_owned(),
            root: root.name.clone(),
            file: relative(inputs.top, &root.source),
            line,
            statement: statement(&source, line, root.e.unwrap_or(line)),
            surface: surface(
                &walk.nodes,
                (0..walk.nodes.len()).filter(|&i| root.reaches(i)),
            ),
            units,
            missing: Vec::new(),
            elsewhere: Vec::new(),
        });
    }
    let mut placed = place_missing(walk, inputs.rows);
    for (r, page) in pages.iter_mut().enumerate() {
        page.missing = placed.listed.remove(&r).unwrap_or_default();
        page.elsewhere = placed.elsewhere.remove(&r).unwrap_or_default();
    }
    Ok(pages)
}

/// The counted nodes `reached` accepts, grouped into units: per file, the
/// nodes whose ranges overlap, by first line.
pub fn groups(nodes: &[Node], reached: impl Fn(usize) -> bool) -> Vec<Vec<usize>> {
    let mut by_file: BTreeMap<&str, Vec<(usize, usize, usize)>> = BTreeMap::new();
    for (i, node) in nodes.iter().enumerate() {
        if !node.counted() || !reached(i) {
            continue;
        }
        if let (Some(s), Some(e)) = (node.s, node.e) {
            by_file.entry(&node.f).or_default().push((s, e, i));
        }
    }
    let mut out = Vec::new();
    for (_, mut ranges) in by_file {
        ranges.sort_by_key(|&(s, e, i)| (s, std::cmp::Reverse(e), i));
        let mut current: Option<(usize, Vec<usize>)> = None;
        for (s, e, i) in ranges {
            match &mut current {
                Some((end, members)) if s <= *end => {
                    *end = (*end).max(e);
                    members.push(i);
                }
                _ => {
                    if let Some((_, members)) = current.take() {
                        out.push(members);
                    }
                    current = Some((e, vec![i]));
                }
            }
        }
        if let Some((_, members)) = current {
            out.push(members);
        }
    }
    out
}

/// One unit from its group of nodes, on page `r`.
fn unit(inputs: &Inputs<'_>, r: usize, group: &[usize], lines: &[String]) -> Unit {
    let walk = inputs.walk;
    let nodes = &walk.nodes;
    let first = &nodes[group[0]];
    let start = group.iter().filter_map(|&i| nodes[i].s).min().unwrap_or(1);
    let end = group
        .iter()
        .filter_map(|&i| nodes[i].e)
        .max()
        .unwrap_or(start);
    let mut ranged: Vec<String> = Vec::new();
    for &i in group {
        let name = nodes[i].o.clone().unwrap_or_else(|| nodes[i].n.clone());
        if !ranged.contains(&name) {
            ranged.push(name);
        }
    }
    // The declarations as written: not those Lean made inside another
    // (`T.casesOn`, `T.mk`, a field, a derived instance's `decEq`).
    let names: Vec<String> = ranged
        .iter()
        .filter(|n| !ranged.iter().any(|m| n.starts_with(&format!("{m}."))))
        .cloned()
        .collect();
    let members: Vec<String> = group.iter().map(|&i| nodes[i].n.clone()).collect();
    let owners: Vec<&Node> = group
        .iter()
        .map(|&i| &nodes[i])
        .filter(|n| names.contains(&n.n))
        .collect();
    // Proposition-valued: a declaration with a range of its own is (one
    // nested in `where` included).
    let prop = group
        .iter()
        .any(|&i| nodes[i].prop && ranged.contains(&nodes[i].n));
    let kind = owners
        .first()
        .map_or_else(|| first.k.clone(), |n| n.k.clone());
    let lead = group
        .iter()
        .copied()
        .find(|&i| names.contains(&nodes[i].n))
        .unwrap_or(group[0]);
    let root = &walk.roots[r];
    let from = reached_from(root, nodes, lead);
    let pages = (0..walk.roots.len())
        .filter(|&q| group.iter().any(|&i| walk.roots[q].reaches(i)))
        .collect();
    let (positive, negative) = witnesses(walk, &members);
    Unit {
        file: relative(inputs.top, &first.f),
        start,
        end,
        rows: rows_naming(inputs.rows, &members),
        names,
        kind,
        category: first.c.clone(),
        prop,
        quotes: Vec::new(),
        unread: Vec::new(),
        positive,
        negative,
        pages,
        from,
        source: lines
            .get(start.saturating_sub(1)..end.min(lines.len()))
            .map(<[String]>::to_vec)
            .unwrap_or_default(),
    }
}

/// The constant node `i` was first reached from on `root`'s page,
/// skipping constants Lean made for its own use (`match_1`, `_proof_1`).
fn reached_from(root: &Root, nodes: &[Node], i: usize) -> String {
    let mut at = root.parent_of(i);
    while let Some(p) = at {
        let name = &nodes[p].n;
        if !name.contains(".match_") && !name.contains("._") {
            return name.clone();
        }
        at = root.parent_of(p);
    }
    root.name.clone()
}

/// The quotes of `file`, each with the first line of the declaration it
/// belongs to (`quotes::owner`): the one holding it or the next after it.
/// A quote in a module doc comment (`/-! ... -/`) belongs to none.
fn owned(
    decls: &BTreeMap<String, Vec<(usize, usize, String)>>,
    file: &str,
    file_quotes: Vec<Shown>,
) -> Vec<(Option<usize>, Shown)> {
    let empty = Vec::new();
    let decls = decls.get(file).unwrap_or(&empty);
    file_quotes
        .into_iter()
        .map(|q| {
            let at = if q.module_doc {
                None
            } else {
                quotes::owner(decls, q.line).map(|(s, _)| s)
            };
            (at, q)
        })
        .collect()
}

/// The witnesses (by index) of the constants `members`: positive, negative.
fn witnesses(walk: &Walk, members: &[String]) -> (Vec<usize>, Vec<usize>) {
    let mut positive = Vec::new();
    let mut negative = Vec::new();
    for (i, w) in walk.witnesses.iter().enumerate() {
        if w.pos.iter().any(|c| members.contains(c)) {
            positive.push(i);
        }
        if w.neg.iter().any(|c| members.contains(c)) {
            negative.push(i);
        }
    }
    (positive, negative)
}

/// The rows (by index) whose stated rules include one of `members`.
fn rows_naming(rows: &[Row], members: &[String]) -> Vec<usize> {
    rows.iter()
        .enumerate()
        .filter(|(_, row)| match &row.outcome {
            Outcome::Stated(names) => names.iter().any(|n| members.contains(n)),
            _ => false,
        })
        .map(|(i, _)| i)
        .collect()
}

/// Where the missing rows of each group of the map (`Row::group`: a
/// document, or an RFC 1122 summary table) are listed.
#[derive(Debug, Default)]
pub struct Placed {
    /// Per page (by index): the missing rows listed on it.
    pub listed: BTreeMap<usize, Vec<usize>>,
    /// Per page: the groups whose stated rules it reaches but whose missing
    /// rows are listed on other pages: (group, missing rows, those pages).
    pub elsewhere: BTreeMap<usize, Vec<(String, usize, Vec<usize>)>>,
    /// The missing rows of groups no page reaches.
    pub unplaced: Vec<usize>,
}

/// Places the missing rows: those of a group go on the pages whose
/// theorem reaches the most distinct stated rules of the group (all of
/// them on a tie); a page that reaches fewer gets a pointer.
pub fn place_missing(walk: &Walk, rows: &[Row]) -> Placed {
    let mut index: BTreeMap<&str, Vec<usize>> = BTreeMap::new();
    for (i, node) in walk.nodes.iter().enumerate() {
        index.entry(node.n.as_str()).or_default().push(i);
    }
    // Per group, per page: the distinct stated rules reached.
    let mut reached: BTreeMap<String, BTreeMap<usize, BTreeSet<&str>>> = BTreeMap::new();
    for row in rows {
        let entry = reached.entry(row.group()).or_default();
        let Outcome::Stated(names) = &row.outcome else {
            continue;
        };
        for name in names {
            for &i in index.get(name.as_str()).into_iter().flatten() {
                for r in (0..walk.roots.len()).filter(|&r| walk.roots[r].reaches(i)) {
                    entry.entry(r).or_default().insert(name);
                }
            }
        }
    }
    let mut missing: BTreeMap<String, Vec<usize>> = BTreeMap::new();
    for (i, row) in rows.iter().enumerate() {
        if row.outcome == Outcome::Missing {
            missing.entry(row.group()).or_default().push(i);
        }
    }
    let mut placed = Placed::default();
    for (group, list) in missing {
        let pages = &reached[&group];
        let most = pages.values().map(BTreeSet::len).max().unwrap_or(0);
        let owners: Vec<usize> = pages
            .iter()
            .filter(|(_, names)| names.len() == most)
            .map(|(&r, _)| r)
            .collect();
        if owners.is_empty() {
            placed.unplaced.extend(&list);
            continue;
        }
        for &r in pages.keys() {
            if owners.contains(&r) {
                placed.listed.entry(r).or_default().extend(&list);
            } else {
                placed.elsewhere.entry(r).or_default().push((
                    group.clone(),
                    list.len(),
                    owners.clone(),
                ));
            }
        }
    }
    placed
}

/// A file's lines.
fn read_lines(path: &Path) -> io::Result<Vec<String>> {
    Ok(fs::read_to_string(path)?
        .lines()
        .map(str::to_owned)
        .collect())
}

/// A path from the tree's top, when it is in the tree.
pub fn relative(top: &Path, path: &str) -> String {
    Path::new(path)
        .strip_prefix(top)
        .map_or_else(|_| path.to_owned(), |p| p.display().to_string())
}

/// A theorem's statement: its lines from `start` up to the line where its
/// proof starts (`:= by` or a line ending in `:=`), at most to `end`.
pub fn statement(lines: &[String], start: usize, end: usize) -> Vec<String> {
    let mut out = Vec::new();
    for line in lines.iter().take(end).skip(start.saturating_sub(1)) {
        out.push(line.clone());
        let trimmed = line.trim_end();
        if trimmed.contains(":= by") || trimmed.ends_with(":=") {
            break;
        }
    }
    out
}
