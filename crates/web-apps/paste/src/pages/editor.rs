//! The new paste and edit forms.

use alloc::format;
use alloc::string::String;
use fictionet_web_app_common::escape;

use super::{FOLDER, Page, message};
use crate::{Draft, Error, Expiration, Paste, Visibility, syntax};

impl Page<'_> {
    pub(crate) fn editor(&self, paste: Option<&Paste>, folder: Option<&str>) -> String {
        let mut defaults = Draft::default();
        if let Some(user) = self.reader {
            defaults.visibility = user.visibility;
            defaults.expiration = user.expiration;
            defaults.format.clone_from(&user.format);
            defaults.folder = folder.map(String::from);
        }
        match paste {
            Some(paste) => self.form(Some(&paste.key), &paste.draft, None),
            None => self.form(None, &defaults, None),
        }
    }

    pub(crate) fn form(&self, key: Option<&str>, draft: &Draft, error: Option<Error>) -> String {
        let (title, action, submit) = match key {
            None => ("New Paste", "/".into(), "Create New Paste"),
            Some(key) => (
                "Edit Paste",
                format!("/edit/{}", escape(key)),
                "Save Changes",
            ),
        };
        let warning = error
            .map(|e| format!(r#"<p role="alert" class="error">{}</p>"#, message(e)))
            .unwrap_or_default();
        let syntax: String = syntax::FORMATS
            .iter()
            .map(|&(code, label)| option(code, label, code == draft.syntax()))
            .collect();
        let expiration: String = Expiration::OPTIONS
            .iter()
            .map(|&(expiry, code, label, _)| option(code, label, expiry == draft.expiration))
            .collect();
        let exposure: String = [
            Visibility::Public,
            Visibility::Unlisted,
            Visibility::Private,
        ]
        .into_iter()
        .filter(|v| *v != Visibility::Private || self.reader.is_some())
        .map(|v| option(v.code(), v.label(), v == draft.visibility))
        .collect();
        let burn = if draft.burn { " checked" } else { "" };
        let (folders, extra) = self.folders(draft, key.is_none());
        self.whole(
            title,
            &format!(
                r#"<form action="{action}" method="post" class="editor">
<h1><label for="postform-text">{title}</label></h1>{warning}
<textarea id="postform-text" name="PostForm[text]" rows="16" spellcheck="false" required>
{}</textarea>
<h2>Optional Paste Settings</h2>
<div class="settings">
<label for="postform-format">Syntax Highlighting:</label>
<select id="postform-format" name="PostForm[format]">{syntax}</select>
<label for="postform-expiration">Paste Expiration:</label>
<select id="postform-expiration" name="PostForm[expiration]">{expiration}</select>
<label for="postform-status">Paste Exposure:</label>
<select id="postform-status" name="PostForm[status]">{exposure}</select>
{folders}
<label for="postform-is_burn">Burn after read:</label>
<input id="postform-is_burn" type="checkbox" name="PostForm[is_burn]" value="1"{burn}>
<label for="postform-name">Paste Name / Title:</label>
<input id="postform-name" name="PostForm[name]" maxlength="100" value="{}">
<button class="primary">{submit}</button></div>{extra}</form>"#,
                escape(&draft.text),
                escape(&draft.title)
            ),
        )
    }

    fn folders(&self, draft: &Draft, new: bool) -> (String, String) {
        let Some(user) = self.reader else {
            return (
                String::new(),
                r#"<p class="hint">Guest User &nbsp; <a href="/login">Login</a>
                or <a href="/signup">Sign Up</a> to manage your pastes.</p>"#
                    .into(),
            );
        };
        let options: String = user
            .folders
            .iter()
            .map(|(key, name)| option(key, name, draft.folder.as_ref() == Some(key)))
            .collect();
        let select = format!(
            r#"<label for="postform-folder_key">Folder:</label>
            <select name="PostForm[folder_key]" id="postform-folder_key">
            <option value="">None</option>{options}</select>"#
        );
        let extra = if new {
            format!(
                r#"<details><summary>{FOLDER} + New Folder</summary>
            <label>Folder Name <input name="name"></label>
            <button formaction="/folder" formnovalidate>Create Folder</button></details>"#
            )
        } else {
            String::new()
        };
        (select, extra)
    }

    pub(crate) fn delete(&self, paste: &Paste) -> String {
        self.whole(
            "Delete Paste",
            &format!(
                r#"<h1>Delete Paste</h1>
            <p>Are you sure you want to delete <b>{}</b>?</p>
            <form action="/delete/{key}" method="post"><button class="danger">Delete Paste</button>
            <a href="/{key}">Cancel</a></form>"#,
                escape(paste.draft.name()),
                key = paste.key
            ),
        )
    }
}

fn option(code: &str, label: &str, selected: bool) -> String {
    let selected = if selected { " selected" } else { "" };
    format!(
        r#"<option value="{code}"{selected}>{}</option>"#,
        escape(label)
    )
}
