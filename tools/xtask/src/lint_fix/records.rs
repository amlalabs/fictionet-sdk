//! What the rewrite pass wrote: the rewrites, the views and where each goes,
//! and the field names.

use std::collections::{BTreeMap, BTreeSet, HashMap, btree_map};
use std::fs;
use std::io::{self, Error};
use std::path::PathBuf;

use super::source::{binder_word, byte_of, declared_id, field_names, source_facts};
use super::{Fixer, Record, Rewrite, View, ViewRecord, libraries};

impl Fixer<'_> {
    /// The rewrites, views and lefts the pass wrote.
    #[allow(clippy::type_complexity)]
    pub(super) fn gather(
        &self,
        records: Vec<(PathBuf, String)>,
    ) -> io::Result<(
        Vec<Rewrite>,
        BTreeMap<String, View>,
        Vec<(PathBuf, usize, String, String)>,
    )> {
        let mut rewrites = Vec::new();
        let mut seen = BTreeSet::new();
        let mut views = BTreeMap::new();
        let mut words: HashMap<String, Vec<String>> = HashMap::new();
        let mut names: HashMap<(String, usize), BTreeMap<String, usize>> = HashMap::new();
        let mut lefts = Vec::new();
        for (file, line) in records {
            match serde_json::from_str::<Record>(&line).map_err(Error::other)? {
                Record::Edit(e) => {
                    if seen.insert((file.clone(), e.start, e.stop)) {
                        rewrites.push(Rewrite {
                            file,
                            start: e.start,
                            stop: e.stop,
                            text: e.text,
                            views: e.views,
                            what: e.what,
                            line: e.line,
                            command: (e.cmd_start, e.cmd_end),
                        });
                    }
                }
                Record::View(v) => {
                    if let btree_map::Entry::Vacant(slot) = views.entry(v.id.clone())
                        && let Some(view) = self.place(&v)?
                    {
                        words.insert(v.id.clone(), v.words);
                        slot.insert(view);
                    }
                }
                Record::Name { view, field, name } => {
                    if let Some(word) = binder_word(&name) {
                        *names
                            .entry((view, field))
                            .or_default()
                            .entry(word)
                            .or_default() += 1;
                    }
                }
                Record::Left { line, what, why } => lefts.push((file, line, what, why)),
            }
        }
        for (id, view) in &mut views {
            view.fields = field_names(id, &words[id], &names);
        }
        rewrites.retain(|r| r.views.iter().all(|v| views.contains_key(v)));
        Ok((rewrites, views, lefts))
    }

    /// Where view `id` goes: next to `place` when this library declares it,
    /// else in this library's `Record/Views/` file for `module`.
    pub(super) fn place(&self, v: &ViewRecord) -> io::Result<Option<View>> {
        let (id, name, place, module) = (&v.id, &v.name, &v.place, &v.module);
        let (line, col, end_line, end_col) = (v.line, v.col, v.end_line, v.end_col);
        let text = v.text.clone();
        let owner = libraries::owner(self.libraries, module);
        let relative: PathBuf = module
            .split('.')
            .collect::<PathBuf>()
            .with_extension("lean");
        if owner.is_some_and(|o| o.name == self.library.name) {
            let file = self.library.src_dir.join(&relative);
            let source = fs::read_to_string(self.root.join(&file))?;
            let start = byte_of(&source, line, col);
            let Some(declared_place) = declared_id(&source, start) else {
                return Ok(None);
            };
            // The namespace the declaration is in: its name without what it declares.
            let namespace = place
                .strip_suffix(&declared_place)
                .unwrap_or("")
                .trim_end_matches('.');
            let declared = if namespace.is_empty() {
                name.to_owned()
            } else {
                name.strip_prefix(&format!("{namespace}."))
                    .unwrap_or(name)
                    .to_owned()
            };
            let at = if v.before {
                byte_of(&source, line, 0)
            } else {
                byte_of(&source, end_line, end_col)
            };
            let (types, body) = Self::own_text(&source, start, v);
            return Ok(Some(View {
                id: id.to_owned(),
                file,
                at: Some(at),
                import: None,
                from: module.to_owned(),
                declared,
                text,
                types,
                body,
                fields: Vec::new(),
            }));
        }
        let root = self.library.roots.first().cloned().unwrap_or_default();
        let file = self
            .library
            .src_dir
            .join(&root)
            .join("Record/Views")
            .join(&relative);
        Ok(Some(View {
            id: id.to_owned(),
            file,
            at: None,
            import: Some(format!("{root}.Record.Views.{module}")),
            from: module.to_owned(),
            declared: name.to_owned(),
            text,
            types: v.types.clone(),
            body: v.body.clone(),
            fields: Vec::new(),
        }))
    }

    /// The source's own text of the facts a view of a declaration starting
    /// at byte `start` of `source` names, when it splits into them; else the
    /// printed text.
    pub(super) fn own_text(source: &str, start: usize, v: &ViewRecord) -> (Vec<String>, String) {
        let end = byte_of(source, v.end_line, v.end_col);
        match source_facts(&source[start..end], !v.before, v.witnesses, v.types.len()) {
            Some((types, rest)) => (
                types,
                if v.before || v.witnesses > 0 {
                    rest
                } else {
                    v.body.clone()
                },
            ),
            None => (v.types.clone(), v.body.clone()),
        }
    }

    /// The text of every file the rewrites and views touch, as it was (empty
    /// for a `Record/Views/` file not yet written).
    pub(super) fn originals(
        &self,
        rewrites: &[Rewrite],
        views: &BTreeMap<String, View>,
    ) -> BTreeMap<PathBuf, String> {
        let mut out = BTreeMap::new();
        for file in rewrites
            .iter()
            .map(|r| &r.file)
            .chain(views.values().map(|v| &v.file))
        {
            if !out.contains_key(file) {
                let text = fs::read_to_string(self.root.join(file)).unwrap_or_default();
                out.insert(file.clone(), text);
            }
        }
        out
    }
}
