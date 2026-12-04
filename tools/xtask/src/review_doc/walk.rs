//! The output of `review-walk` (`tools/lean/review-doc/ReviewWalk.lean`), and
//! the counts of the trusted-surface measure over it.

use std::collections::{BTreeMap, BTreeSet};

use serde::Deserialize;

/// Everything `review-walk` writes.
#[derive(Debug, Deserialize)]
pub struct Walk {
    /// The top theorems, in the order asked.
    pub roots: Vec<Root>,
    /// Every constant reached from any root.
    pub nodes: Vec<Node>,
    /// Per `.lean` file holding a reached `a` or `b` constant: every
    /// declaration of its module with a range, `(start, end, name)`.
    pub decls: BTreeMap<String, Vec<(usize, usize, String)>>,
    /// The witness theorems of reached constants (from the witness search,
    /// a file of its own).
    #[serde(default)]
    pub witnesses: Vec<Witness>,
}

/// One top theorem.
#[derive(Debug, Deserialize)]
pub struct Root {
    /// Its full name.
    pub name: String,
    /// Its `.lean` file.
    pub source: String,
    /// Its first line.
    pub s: Option<usize>,
    /// Its last line.
    pub e: Option<usize>,
    /// Per node: the index of the node it was first reached from, `-1` for
    /// the root itself, `-2` when this root does not reach it.
    pub parent: Vec<i64>,
}

/// One constant reached.
#[derive(Debug, Deserialize)]
pub struct Node {
    /// Its full name.
    pub n: String,
    /// Its kind: `def`, `theorem`, `inductive`, `ctor`, ...
    pub k: String,
    /// Its module's `.lean` file.
    pub f: String,
    /// Its category: `a` (an RFC spec under `rfc/`), `b` (other hand-written,
    /// the shared specs under `rfc/` included), `c` (generated translation),
    /// `d` (Aeneas library), `e` (Lean, Std, Mathlib).
    pub c: String,
    /// The declaration whose range it takes.
    pub o: Option<String>,
    /// The range's first line.
    pub s: Option<usize>,
    /// The range's last line.
    pub e: Option<usize>,
    /// Whether it is proposition-valued.
    pub prop: bool,
}

/// One witness theorem.
#[derive(Debug, Deserialize)]
pub struct Witness {
    /// Its full name.
    pub n: String,
    /// Its `.lean` file.
    pub f: String,
    /// Its first line.
    pub line: usize,
    /// The constants it states hold on a concrete input.
    pub pos: Vec<String>,
    /// The constants it states do not hold on a concrete input.
    pub neg: Vec<String>,
}

impl Node {
    /// Whether the measure counts it: hand-written (`a` or `b`) and not a
    /// theorem.
    pub fn counted(&self) -> bool {
        (self.c == "a" || self.c == "b") && self.k != "theorem"
    }
}

impl Root {
    /// Whether this root reaches node `i`.
    pub fn reaches(&self, i: usize) -> bool {
        self.parent.get(i).is_some_and(|&p| p != -2)
    }

    /// The node node `i` was first reached from, if not the root.
    pub fn parent_of(&self, i: usize) -> Option<usize> {
        self.parent.get(i).and_then(|&p| usize::try_from(p).ok())
    }
}

/// The counts of the trusted-surface measure for a set of nodes: per
/// category `a` and `b`, the declarations (nodes that are not theorems) and
/// the lines (the union, per file, of their ranges).
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Surface {
    /// Declarations of the RFC specs.
    pub a_decls: usize,
    /// Lines of the RFC specs.
    pub a_lines: usize,
    /// Declarations of the proof form.
    pub b_decls: usize,
    /// Lines of the proof form.
    pub b_lines: usize,
    /// Declarations of the generated translation reached.
    pub c_decls: usize,
}

/// The measure over the nodes `reached`.
pub fn surface(nodes: &[Node], reached: impl Iterator<Item = usize>) -> Surface {
    let mut out = Surface::default();
    let mut lines: BTreeMap<(&str, &str), BTreeSet<usize>> = BTreeMap::new();
    for i in reached {
        let node = &nodes[i];
        if node.c == "c" && node.k != "theorem" {
            out.c_decls += 1;
        }
        if !node.counted() {
            continue;
        }
        if node.c == "a" {
            out.a_decls += 1;
        } else {
            out.b_decls += 1;
        }
        if let (Some(s), Some(e)) = (node.s, node.e) {
            lines
                .entry((node.c.as_str(), node.f.as_str()))
                .or_default()
                .extend(s..=e);
        }
    }
    for ((c, _), set) in &lines {
        if *c == "a" {
            out.a_lines += set.len();
        } else {
            out.b_lines += set.len();
        }
    }
    out
}
