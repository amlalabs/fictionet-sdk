//! The text of Lean sources: lines and bytes, the source's own text of a
//! declaration's facts, field names, and where each written part came from.

use std::collections::{BTreeMap, BTreeSet, HashMap};

/// What a part of a written file came from, for the errors a build reports
/// there.
#[derive(Debug, Clone)]
pub(super) enum Mark {
    Rewrite(usize),
    View(String),
}

/// The lines (from 1) each part of a written file spans, and where each
/// rewrite's command ends.
#[derive(Debug, Default)]
pub(super) struct Placed {
    pub(super) marks: Vec<(usize, usize, Mark)>,
    pub(super) command_ends: HashMap<usize, usize>,
}

/// The line (from 1) of byte `at` of `text`.
pub(super) fn line_of(text: &str, at: usize) -> usize {
    text[..at.min(text.len())].matches('\n').count() + 1
}

/// The byte of line `line` (from 1), column `col` (in characters) of `text`.
pub(super) fn byte_of(text: &str, line: usize, col: usize) -> usize {
    let start: usize = text
        .split_inclusive('\n')
        .take(line - 1)
        .map(str::len)
        .sum();
    let rest = &text[start.min(text.len())..];
    start + rest.char_indices().nth(col).map_or(rest.len(), |(i, _)| i)
}

/// A field name from the name a proof gave a fact: `hstep` and `h_step` are
/// `step`; nothing for short or numbered names.
pub(super) fn binder_word(name: &str) -> Option<String> {
    let s = name.strip_prefix("h_").map_or_else(
        || match name.strip_prefix('h') {
            Some(rest) if rest.starts_with(|c: char| c.is_ascii_lowercase()) => rest,
            _ => name,
        },
        |rest| rest,
    );
    let plain = s.len() > 2
        && s.starts_with(|c: char| c.is_ascii_lowercase())
        && s.chars().all(|c| c.is_ascii_alphabetic() || c == '_')
        && !["this", "rfl", "left", "right", "mk", "of", "to"].contains(&s);
    plain.then(|| s.to_owned())
}

/// The field names of view `id`: for each field, the name the proofs gave
/// it most often, else what it states (`words`); each once.
pub(super) fn field_names(
    id: &str,
    words: &[String],
    names: &HashMap<(String, usize), BTreeMap<String, usize>>,
) -> Vec<String> {
    let mut taken = BTreeSet::new();
    let mut out = Vec::new();
    for (i, word) in words.iter().enumerate() {
        let given = names.get(&(id.to_owned(), i)).and_then(|counts| {
            counts
                .iter()
                .max_by_key(|(_, n)| **n)
                .map(|(w, _)| w.clone())
        });
        let base = given
            .filter(|g| !taken.contains(g))
            .unwrap_or_else(|| word.clone());
        let mut name = base.clone();
        let mut k = 2;
        while !taken.insert(name.clone()) {
            name = format!("{base}_{k}");
            k += 1;
        }
        out.push(name);
    }
    out
}

/// The bytes of `text` outside comments and strings, each with the depth of
/// brackets it is at.
pub(super) fn depths(text: &str) -> Vec<(usize, char, usize)> {
    let mut out = Vec::new();
    let mut depth = 0usize;
    let mut chars = text.char_indices().peekable();
    while let Some((i, c)) = chars.next() {
        let next = chars.peek().map(|(_, n)| *n);
        match (c, next) {
            ('-', Some('-')) => {
                while chars.peek().is_some_and(|(_, n)| *n != '\n') {
                    chars.next();
                }
            }
            ('/', Some('-')) => {
                let mut last = ' ';
                for (_, n) in chars.by_ref() {
                    if last == '-' && n == '/' {
                        break;
                    }
                    last = n;
                }
            }
            ('"', _) => {
                let mut escaped = false;
                for (_, n) in chars.by_ref() {
                    if n == '"' && !escaped {
                        break;
                    }
                    escaped = n == '\\' && !escaped;
                }
            }
            ('(' | '[' | '{' | '⦃' | '⟨', _) => {
                out.push((i, c, depth));
                depth += 1;
            }
            (')' | ']' | '}' | '⦄' | '⟩', _) => {
                depth = depth.saturating_sub(1);
                out.push((i, c, depth));
            }
            _ => out.push((i, c, depth)),
        }
    }
    out
}

/// `piece` trimmed, its later lines indented by 6.
pub(super) fn tidy(piece: &str) -> String {
    let lines: Vec<&str> = piece.trim().lines().collect();
    let least = lines
        .iter()
        .skip(1)
        .filter(|l| !l.trim().is_empty())
        .map(|l| l.len() - l.trim_start().len())
        .min()
        .unwrap_or(0);
    let mut out = lines.first().map_or(String::new(), |l| (*l).to_owned());
    for l in lines.iter().skip(1) {
        out.push('\n');
        out.push_str(&" ".repeat(6));
        out.push_str(l.get(least..).unwrap_or_else(|| l.trim_start()));
    }
    out
}

/// The source's own text of what the declaration `text` states (a
/// theorem's type after its binders, a definition's body after `:=`): its
/// first `witnesses` names under `∃` taken off and the rest split at `∧` into
/// `fields` conjuncts, and the rest as one text. Nothing when it does not
/// split into exactly those (an `∨`, `→` or `↔` around them, a binder in
/// between, a definition by cases).
pub(super) fn source_facts(
    text: &str,
    definition: bool,
    witnesses: usize,
    fields: usize,
) -> Option<(Vec<String>, String)> {
    let chars = depths(text);
    let at = |i: usize| text[i..].chars().next().unwrap_or(' ');
    let top: Vec<usize> = chars
        .iter()
        .filter(|(_, _, d)| *d == 0)
        .map(|(i, _, _)| *i)
        .collect();
    let assign = top.iter().copied().find(|&i| text[i..].starts_with(":="))?;
    let (start, end) = if definition {
        (assign + 2, text.len())
    } else {
        let colon = top
            .iter()
            .copied()
            .find(|&i| at(i) == ':' && !text[i..].starts_with(":="))?;
        (colon + 1, assign)
    };
    if definition && text[start..].trim_start().starts_with('|') {
        return None;
    }
    let mut rest = start;
    let mut left = witnesses;
    while left > 0 {
        let s = text[rest..end].trim_start();
        let s = s.strip_prefix('∃')?;
        let comma = rest + text[rest..end].find(',')?;
        let names = &s[..s.find(',')?];
        if names.contains(['∈', '<', '≤', '>', '≥', '(', ':']) {
            return None;
        }
        let n = names.split_whitespace().count();
        if n > left {
            return None;
        }
        left -= n;
        rest = comma + 1;
    }
    let words = [
        "∀", "∃", "fun ", "λ", "match ", "if ", "let ", "have ", "show ",
    ];
    let mut pieces = Vec::new();
    let mut piece_start = rest;
    for &(i, c, d) in chars.iter().filter(|(i, _, _)| *i >= rest && *i < end) {
        if d != 0 {
            continue;
        }
        let tail = &text[i..];
        if words.iter().any(|w| tail.starts_with(w)) {
            break;
        }
        if matches!(c, '∨' | '→' | '↔') {
            return None;
        }
        if c == '∧' {
            pieces.push(tidy(&text[piece_start..i]));
            piece_start = i + '∧'.len_utf8();
        }
    }
    pieces.push(tidy(&text[piece_start..end]));
    (pieces.len() == fields).then(|| (pieces, tidy(&text[rest..end])))
}

/// The declared identifier of the declaration starting at byte `at` of
/// `text` (after its doc comment, attributes and modifiers).
pub(super) fn declared_id(text: &str, at: usize) -> Option<String> {
    let keywords = [
        "theorem ",
        "lemma ",
        "def ",
        "abbrev ",
        "structure ",
        "class ",
        "inductive ",
        "instance ",
    ];
    let rest = &text[at..];
    let (i, k) = keywords
        .iter()
        .filter_map(|k| rest.find(k).map(|i| (i, k.len())))
        .min()?;
    let id: String = rest[i + k..]
        .trim_start()
        .chars()
        .take_while(|c| !c.is_whitespace() && !"([{:".contains(*c))
        .collect();
    (!id.is_empty()).then_some(id)
}
