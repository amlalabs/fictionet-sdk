//! Writing the rewrites and views into the files.

use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::fs;
use std::io;
use std::path::{Path, PathBuf};

use super::source::{Mark, Placed, line_of};
use super::*;

/// The import lines `source` lacks of `modules`, inserted after its last
/// import.
pub(super) fn imports_change(
    source: &str,
    modules: &BTreeSet<String>,
) -> Option<(usize, usize, Change)> {
    let missing: Vec<&String> = modules
        .iter()
        .filter(|m| !source.lines().any(|l| l.trim() == format!("import {m}")))
        .collect();
    if missing.is_empty() {
        return None;
    }
    let mut at = 0;
    let mut offset = 0;
    for line in source.split_inclusive('\n') {
        offset += line.len();
        if line.starts_with("import ") {
            at = offset;
        } else if !(line.trim().is_empty() || line.starts_with("--")) {
            break;
        }
    }
    let text = missing.iter().fold(String::new(), |mut text, m| {
        let _ = writeln!(text, "import {m}");
        text
    });
    Some((at, at, Change::Insert(text, None)))
}

/// One change to a file: a rewrite (by index) or a text inserted.
pub(super) enum Change {
    Rewrite(usize),
    Insert(String, Option<Mark>),
}

impl Fixer<'_> {
    /// `template` with its holes filled: field names, sources (with the kept
    /// rewrites inside them), and the breaks of a tactic sequence and of a
    /// structure instance, as the place at byte `start` of `source` allows.
    #[allow(clippy::too_many_arguments)]
    pub(super) fn fill(
        &self,
        template: &str,
        source: &str,
        start: usize,
        top: bool,
        inner: &[(usize, usize, usize)],
        rewrites: &[Rewrite],
        views: &BTreeMap<String, View>,
    ) -> String {
        let mut text = String::new();
        let mut rest = template;
        while let Some(i) = rest.find('⟦') {
            text.push_str(&rest[..i]);
            let after = &rest[i + '⟦'.len_utf8()..];
            let j = after.find('⟧').unwrap_or(after.len());
            let hole: Vec<&str> = after[..j].split(' ').collect();
            match hole.as_slice() {
                ["S", a, b] => {
                    let (a, b) = (a.parse().unwrap_or(0), b.parse().unwrap_or(0));
                    text.push_str(&self.render(source, a, b, false, inner, rewrites, views));
                }
                ["F", id, i] => {
                    let i: usize = i.parse().unwrap_or(0);
                    let name = views
                        .get(*id)
                        .and_then(|v| v.fields.get(i))
                        .map_or("fact", String::as_str);
                    text.push_str(name);
                }
                ["NL"] => text.push('\u{1}'),
                [","] => text.push('\u{2}'),
                _ => text.push_str(&after[..j]),
            }
            rest = after.get(j + '⟧'.len_utf8()..).unwrap_or("");
        }
        text.push_str(rest);
        let line_start = source[..start].rfind('\n').map_or(0, |i| i + 1);
        let prefix = &source[line_start..start];
        let col = prefix.chars().count();
        let indent = prefix.chars().take_while(|c| *c == ' ').count();
        if text.contains('\u{1}') {
            text = if top && prefix.chars().all(|c| c == ' ' || c == '·') {
                text.replace('\u{1}', &format!("\n{}", " ".repeat(col)))
            } else {
                format!("({})", text.replace('\u{1}', "; "))
            };
        }
        if text.contains('\u{2}') {
            let one_line = text.replace('\u{2}', ", ");
            text = if !one_line.contains('\n') && col + one_line.chars().count() <= 100 {
                one_line
            } else {
                // Every field on a line of its own, at one column: the fields
                // of a structure instance must line up.
                let gap = format!("\n{}", " ".repeat(indent + 4));
                text.replacen("{ ", &format!("{{{gap}"), 1)
                    .replace('\u{2}', &format!(",{gap}"))
            };
        }
        text
    }

    /// Bytes `a` to `b` of `source` with the kept rewrites in them.
    #[allow(clippy::too_many_arguments)]
    pub(super) fn render(
        &self,
        source: &str,
        a: usize,
        b: usize,
        top: bool,
        kept: &[(usize, usize, usize)],
        rewrites: &[Rewrite],
        views: &BTreeMap<String, View>,
    ) -> String {
        let mut out = String::new();
        let mut pos = a;
        for &(start, stop, i) in kept {
            if start < pos || stop > b || start < a {
                continue;
            }
            out.push_str(&source[pos..start]);
            out.push_str(&self.fill(&rewrites[i].text, source, start, top, kept, rewrites, views));
            pos = stop;
        }
        out.push_str(&source[pos..b]);
        out
    }

    /// The view's text with its names.
    pub(super) fn view_text(view: &View) -> String {
        let mut text = view
            .text
            .replace("⟦NAME⟧", &view.declared)
            .replace("⟦BODY⟧", &view.body);
        for (i, ty) in view.types.iter().enumerate() {
            text = text.replace(&format!("⟦T {i}⟧"), ty);
        }
        for (i, field) in view.fields.iter().enumerate() {
            text = text.replace(&format!("⟦F {} {i}⟧", view.id), field);
        }
        text
    }

    /// Writes every touched file with the kept rewrites and views; what each
    /// written part came from.
    pub(super) fn write(
        &self,
        originals: &BTreeMap<PathBuf, String>,
        rewrites: &[Rewrite],
        kept_rewrites: &[bool],
        views: &BTreeMap<String, View>,
        kept_views: &BTreeMap<String, bool>,
    ) -> io::Result<HashMap<PathBuf, Placed>> {
        let mut placed = HashMap::new();
        let kept_view = |id: &str| kept_views.get(id).copied().unwrap_or(false);
        for (file, source) in originals {
            let here: Vec<&View> = views
                .values()
                .filter(|v| &v.file == file && kept_view(&v.id))
                .collect();
            if views.values().any(|v| &v.file == file && v.at.is_none()) {
                if let Some(p) = self.write_record(file, source, &here)? {
                    placed.insert(file.clone(), p);
                }
                continue;
            }
            let p = self.write_source(file, source, &here, rewrites, kept_rewrites, views)?;
            placed.insert(file.clone(), p);
        }
        Ok(placed)
    }

    /// The changes to a file at the top: the rewrites in no other, the views
    /// `here` and the imports the rest need.
    pub(super) fn changes(
        source: &str,
        here: &[&View],
        kept: &[(usize, usize, usize)],
        rewrites: &[Rewrite],
        views: &BTreeMap<String, View>,
    ) -> Vec<(usize, usize, Change)> {
        let mut changes: Vec<(usize, usize, Change)> = Vec::new();
        let mut end = 0;
        for &(start, stop, i) in kept {
            if start >= end {
                changes.push((start, stop, Change::Rewrite(i)));
                end = stop;
            }
        }
        for v in here {
            let at = v.at.unwrap_or(0);
            let text = if source[..at].ends_with('\n') || at == 0 {
                format!("{}\n", Self::view_text(v))
            } else {
                format!("\n\n{}", Self::view_text(v).trim_end())
            };
            changes.push((at, at, Change::Insert(text, Some(Mark::View(v.id.clone())))));
        }
        let mut imports: BTreeSet<String> = BTreeSet::new();
        if !here.is_empty() {
            imports.insert("NamedFields".to_owned());
        }
        for &(_, _, i) in kept {
            for id in &rewrites[i].views {
                if let Some(module) = views.get(id).and_then(|v| v.import.clone()) {
                    imports.insert(module);
                }
            }
        }
        if let Some(change) = imports_change(source, &imports) {
            changes.push(change);
        }
        changes
    }

    /// A file of the library with the kept rewrites in it and the views
    /// `here` next to the declarations they name; what each part came from.
    pub(super) fn write_source(
        &self,
        file: &Path,
        source: &str,
        here: &[&View],
        rewrites: &[Rewrite],
        kept_rewrites: &[bool],
        views: &BTreeMap<String, View>,
    ) -> io::Result<Placed> {
        let mut kept: Vec<(usize, usize, usize)> = rewrites
            .iter()
            .enumerate()
            .filter(|(i, r)| kept_rewrites[*i] && r.file == file)
            .map(|(i, r)| (r.start, r.stop, i))
            .collect();
        kept.sort_by_key(|&(start, stop, _)| (start, std::cmp::Reverse(stop)));
        let mut changes = Self::changes(source, here, &kept, rewrites, views);
        changes.sort_by_key(|(start, stop, _)| (*start, *stop));
        let mut out = String::new();
        let mut pos = 0;
        let mut spans = Vec::new();
        let mut checkpoints = vec![(0usize, 0usize)];
        for (start, stop, change) in changes {
            if start < pos {
                continue;
            }
            out.push_str(&source[pos..start]);
            let begin = out.len();
            match change {
                Change::Rewrite(i) => {
                    out.push_str(&self.fill(
                        &rewrites[i].text,
                        source,
                        start,
                        true,
                        &kept,
                        rewrites,
                        views,
                    ));
                    spans.push((begin, out.len(), Mark::Rewrite(i)));
                }
                Change::Insert(text, mark) => {
                    out.push_str(&text);
                    if let Some(mark) = mark {
                        spans.push((begin, out.len(), mark));
                    }
                }
            }
            pos = stop;
            checkpoints.push((pos, out.len()));
        }
        out.push_str(&source[pos..]);
        let new_of = |orig: usize| {
            let (o, n) = checkpoints
                .iter()
                .rev()
                .find(|(o, _)| *o <= orig)
                .copied()
                .unwrap_or((0, 0));
            n + (orig - o)
        };
        let marks = spans
            .iter()
            .map(|(a, b, m)| (line_of(&out, *a), line_of(&out, *b), m.clone()))
            .collect();
        let command_ends = kept
            .iter()
            .map(|&(_, _, i)| (i, line_of(&out, new_of(rewrites[i].command.1))))
            .collect();
        fs::write(self.root.join(file), &out)?;
        Ok(Placed {
            marks,
            command_ends,
        })
    }

    /// A `Record/Views/` file with the views `here`, or as it was when there
    /// are none; what each part came from.
    pub(super) fn write_record(
        &self,
        file: &Path,
        source: &str,
        here: &[&View],
    ) -> io::Result<Option<Placed>> {
        let path = self.root.join(file);
        let Some(first) = here.first() else {
            if source.is_empty() {
                let _ = fs::remove_file(&path);
            } else {
                fs::write(&path, source)?;
            }
            return Ok(None);
        };
        let from = &first.from;
        let mut text = format!(
            "import {from}\nimport NamedFields\n\n/-!\nNamed views of the propositions `{from}` states, written by `cargo xtask lint-fix`.\n-/\n"
        );
        let mut marks = Vec::new();
        for v in here {
            text.push('\n');
            let begin = line_of(&text, text.len());
            text.push_str(&Self::view_text(v));
            marks.push((begin, line_of(&text, text.len()), Mark::View(v.id.clone())));
        }
        if let Some(parent) = path.parent() {
            fs::create_dir_all(parent)?;
        }
        fs::write(&path, &text)?;
        Ok(Some(Placed {
            marks,
            command_ends: HashMap::new(),
        }))
    }
}
