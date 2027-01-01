//! Public archives and account folders.

use alloc::format;
use alloc::string::{String, ToString};
use core::fmt::Write;
use fictionet_web_app_common::escape;

use super::{FOLDER, Page, size};
use crate::{Error, Paste, Visibility, syntax};

impl Page<'_> {
    pub(crate) fn archive(&self, filter: Option<&str>) -> Result<String, Error> {
        let title = match filter {
            Some(code) => format!("{} Pastes", syntax::label(code).ok_or(Error::Missing)?),
            None => "Public Pastes".to_string(),
        };
        let limit = if self.reader.is_some_and(|u| u.pro) {
            250
        } else {
            50
        };
        let pastes = self
            .site
            .archive(self.now)
            .filter(|p| filter.is_none_or(|s| s == p.draft.syntax()));
        let rows = self.table(pastes.take(limit), false);
        Ok(self.whole(&title, &format!("<h1>{title}</h1>{rows}")))
    }

    pub(crate) fn search(&self, query: &str) -> String {
        let term = query.to_lowercase();
        let results = self.site.archive(self.now).filter(|p| {
            p.draft.name().to_lowercase().contains(&term)
                || (!p.draft.burn && p.draft.text.to_lowercase().contains(&term))
        });
        let table = self.table(results.take(50), false);
        let escaped = escape(query);
        let heading = if query.is_empty() {
            "Search".to_string()
        } else {
            format!("Search results for {escaped}")
        };
        self.whole(
            "Search",
            &format!(
                r#"<h1>{heading}</h1>
                <form class="find" action="/search">
                <label for="search-q">Search</label>
                <input id="search-q" type="search" name="q" value="{escaped}">
                <button class="primary">Search</button></form>{table}"#
            ),
        )
    }

    pub(crate) fn profile(
        &self,
        name: &str,
        folder: Option<&str>,
        page: &str,
    ) -> Result<String, Error> {
        let user = self.site.user(name).ok_or(Error::Missing)?;
        let name = &user.name;
        let mine = self.reader.is_some_and(|u| u.name == *name);
        let mut folders = String::new();
        if mine {
            let _ = write!(
                folders,
                r#"<div class="folders"><a href="/u/{name}">My Pastebin</a>"#
            );
            for (id, title) in &user.folders {
                let _ = write!(
                    folders,
                    r#"<a href="/u/{name}?folder={id}">{FOLDER} {}</a>"#,
                    escape(title)
                );
            }
            folders.push_str("</div>");
        }
        if let Some(key) = folder {
            if !mine {
                return Err(Error::Missing);
            }
            let title = user.folders.get(key).ok_or(Error::Missing)?;
            let _ = write!(
                folders,
                "<p>{} &nbsp; Folder key <code>{key}</code></p>",
                escape(title)
            );
        }
        let reader = self.reader.map(|u| u.name.as_str());
        let mut pastes = self.site.entries.iter().rev().filter(|p| {
            p.owned_by(Some(name))
                && p.visible(reader, self.now)
                && if mine {
                    p.draft.folder.as_deref() == folder
                } else {
                    p.draft.visibility == Visibility::Public
                }
        });
        let page = page.parse::<usize>().unwrap_or(1).max(1);
        let mut pastes = pastes.by_ref().skip((page - 1).saturating_mul(50));
        let table = self.table(pastes.by_ref().take(50), mine);
        let mut links = String::new();
        let suffix = folder
            .map(|id| format!("&amp;folder={id}"))
            .unwrap_or_default();
        if page > 1 {
            let _ = write!(
                links,
                r#"<a href="?page={}{suffix}">Previous</a> "#,
                page - 1
            );
        }
        if pastes.next().is_some() {
            let _ = write!(
                links,
                r#"<a href="?page={}{suffix}">Next</a>"#,
                page.saturating_add(1)
            );
        }
        let title = format!("{name}'s Pastebin");
        Ok(self.whole(&title, &format!("<h1>{title}</h1>{folders}{table}{links}")))
    }

    fn table<'a>(&self, pastes: impl Iterator<Item = &'a Paste>, mine: bool) -> String {
        let mut rows = String::new();
        for paste in pastes {
            let key = &paste.key;
            let code = paste.draft.syntax();
            let _ = write!(
                rows,
                r#"<tr><td><a href="/{key}">{}</a>"#,
                escape(paste.draft.name())
            );
            if mine {
                let _ = write!(
                    rows,
                    r#"<small>{} &nbsp; <a href="/edit/{key}">edit</a>
                    <a href="/delete/{key}">delete</a></small>"#,
                    paste.draft.visibility.label()
                );
            }
            let _ = write!(
                rows,
                r#"</td><td>{}</td><td>{}</td><td>
                <a href="/archive/{code}">{}</a></td><td>{}</td></tr>"#,
                self.age(paste.created),
                size(paste),
                syntax::label(code).unwrap_or("None"),
                paste.hits
            );
        }
        if rows.is_empty() {
            return "<p>No pastes found.</p>".into();
        }
        format!(
            r#"<div class="scroll"><table><thead><tr><th>Name / Title</th>
            <th>Added</th><th>Size</th><th>Syntax</th><th>Hits</th></tr></thead>
            <tbody>{rows}</tbody></table></div>"#
        )
    }
}
