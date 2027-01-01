//! Repository browsing.

use super::{BOOK, CODE, PLUS, STAR, avatar};
use crate::{Error, Repository, Role};
use alloc::{
    collections::BTreeSet,
    format,
    string::{String, ToString},
    vec::Vec,
};
use core::fmt::Write;
use fictionet_web_app_common::{encode, escape};

const FORK: &str = include_str!("icons/git-fork.svg");
const WATCH: &str = include_str!("icons/eye.svg");
const BRANCH: &str = include_str!("icons/git-branch.svg");
const TAG: &str = include_str!("icons/tag.svg");
const FOLDER: &str = include_str!("icons/folder.svg");
const FILE: &str = include_str!("icons/file.svg");
const HISTORY: &str = include_str!("icons/history.svg");
const BOX: &str = include_str!("icons/box.svg");

fn tools(r: &Repository, user: &str, role: Role, branch: &str) -> String {
    let full = &r.full_name;
    let starred = if r.stars.contains(user) {
        "Starred"
    } else {
        "Star"
    };
    let watched = if r.watchers.contains(user) {
        "Unwatch"
    } else {
        "Watch"
    };
    let fork = if r.names().0 == user {
        String::new()
    } else {
        format!("<button name=\"do\" value=\"fork\">{FORK} Fork</button>")
    };
    let writable =
        r.git.refs().is_empty() || (r.branch(branch).is_ok() && !r.protected.contains_key(branch));
    let add = if role >= Role::Write && writable {
        format!(
            "<a class=\"button\" href=\"/{full}/new/{}\">{PLUS} Add file</a>",
            encode(branch)
        )
    } else {
        String::new()
    };
    let mut menu = String::new();
    for name in r
        .git
        .refs()
        .keys()
        .filter_map(|s| s.strip_prefix("refs/heads/"))
    {
        let _ = write!(
            menu,
            "<a href=\"/{full}/tree/{}\">{}</a>",
            encode(name),
            escape(name)
        );
    }
    format!(
        r#"<div class="row heading">{}<h2>{}</h2><form action="/{full}" method="post" class="row end">
    <button name="do" value="watch">{WATCH} {watched}</button>{fork}
    <button name="do" value="star">{STAR} {starred} <span class="count">{}</span></button></form></div>
    <div class="row tools"><details><summary class="button">{BRANCH} {} ▾</summary><div class="menu left">{menu}
    <a href="/{full}/branches">View all branches</a></div></details>
    <a href="/{full}/branches">{BRANCH} Branches</a><a href="/{full}/tags">{TAG} Tags</a>
    <div class="end">{add}</div><details><summary class="button green">{CODE} Code ▾</summary><div class="menu">
    <label>Clone<input aria-label="Clone URL" readonly value="https://github.com/{full}.git"></label></div></details></div>"#,
        avatar(r.names().0),
        r.names().1,
        r.stars.len(),
        escape(branch)
    )
}

fn about(r: &Repository) -> String {
    let full = &r.full_name;
    let description = if r.description.is_empty() {
        "No description provided."
    } else {
        &r.description
    };
    format!(
        r#"<aside><h2>About</h2><p class="description">{}</p>
    <a href="/{full}/stargazers">{STAR} <b>{}</b> stars</a><a href="/{full}/watchers">{WATCH} <b>{}</b> watching</a>
    <a href="/{full}/forks">{FORK} Forks</a><hr><a href="/{full}/releases"><strong>Releases</strong> <span class="count">{}</span></a>
    <hr><a href="/{full}/packages">{BOX} Packages</a><small>No packages published</small></aside>"#,
        escape(description),
        r.stars.len(),
        r.watchers.len(),
        r.releases.len()
    )
}

pub(super) fn directory(
    r: &Repository,
    user: &str,
    role: Role,
    rest: &[&str],
) -> Result<String, Error> {
    for end in (1..=rest.len()).rev() {
        let branch = rest[..end].join("/");
        if r.git.resolve(&branch).is_some() {
            return tree(r, user, role, &branch, &rest[end..].join("/"));
        }
    }
    Err(Error::Missing)
}

pub(super) fn tree(
    r: &Repository,
    user: &str,
    role: Role,
    branch: &str,
    path: &str,
) -> Result<String, Error> {
    let mut out = tools(r, user, role, branch);
    let full = &r.full_name;
    let Some(tip) = r.git.resolve(branch) else {
        if !r.git.refs().is_empty() {
            return Err(Error::Missing);
        }
        let _ = write!(
            out,
            r#"<article class="panel"><h2>Quick setup</h2>
        Get started by <a href="/{full}/new/main">creating a new file</a> or push an existing repository.
        <pre>git remote add origin https://github.com/{full}.git
git push -u origin main</pre></article>"#
        );
        return Ok(out);
    };
    let commit = r.git.commit(tip)?;
    let msg = String::from_utf8_lossy(commit.message);
    let first = escape(msg.lines().next().unwrap_or_default());
    let author = escape(commit.author.split(" <").next().unwrap_or_default());
    let _ = write!(
        out,
        r#"<div class="columns"><section><article class="files"><div class="bar row">
    <strong>{author}</strong> <a href="/{full}/commit/{tip}">{first}</a><a class="end" href="/{full}/commits/{}">{HISTORY} {} Commits</a></div>"#,
        encode(branch),
        r.git.history(tip)?.len()
    );
    let prefix = if path.is_empty() {
        String::new()
    } else {
        format!("{path}/")
    };
    let files = r.git.files(tip)?;
    rows(&mut out, r, branch, path, &prefix, &files)?;
    out.push_str("</article>");
    if let Some(file) = files.get(&format!("{prefix}README.md"))
        && let Some(obj) = r.git.object(file.id)
    {
        let _ = write!(
            out,
            "<article class=\"readme\"><div class=\"bar\">{BOOK} README</div><div class=\"text\">{}</div></article>",
            super::discussion::markdown(&String::from_utf8_lossy(&obj.data))
        );
    }
    let _ = write!(out, "</section>{}</div>", about(r));
    Ok(out)
}

fn encoded(path: &str) -> String {
    path.split('/').map(encode).collect::<Vec<_>>().join("/")
}

pub(super) fn blob(r: &Repository, role: Role, rest: &[&str]) -> Result<String, Error> {
    let (tip, branch, path) = r.file_ref(rest)?;
    let files = r.git.files(tip)?;
    let file = files.get(&path).ok_or(Error::Missing)?;
    let data = &r.git.object(file.id).ok_or(Error::Missing)?.data;
    let mut out = format!(
        "<h2><a href=\"/{}\">{}</a> / {}</h2><article><div class=\"bar row\">{FILE} {} bytes",
        r.full_name,
        r.names().1,
        escape(&path),
        data.len()
    );
    if role >= Role::Write && r.branch(&branch).is_ok() && !r.protected.contains_key(&branch) {
        let url = format!("{}/{}", encode(&branch), encoded(&path));
        let name = &r.full_name;
        if str::from_utf8(data).is_ok() && !data.contains(&0) {
            let _ = write!(
                out,
                r#"<a class="end button" href="/{name}/edit/{url}">Edit this file</a>"#
            );
        }
        let _ = write!(
            out,
            r#"<a class="button" href="/{name}/delete/{url}">Delete file</a>"#
        );
    }
    out.push_str("</div><pre class=\"source\">");
    if let Ok(text) = str::from_utf8(data) {
        for (n, line) in text.lines().enumerate() {
            let _ = writeln!(
                out,
                "<span id=\"L{}\"><small>{}</small>{}</span>",
                n + 1,
                n + 1,
                escape(line)
            );
        }
    } else {
        out.push_str("Binary file");
    }
    out.push_str("</pre></article>");
    Ok(out)
}

pub(super) fn edit(r: &Repository, rest: &[&str], delete: bool) -> Result<String, Error> {
    let (tip, branch, path) = r.file_ref(rest)?;
    r.branch(&branch)?;
    let files = r.git.files(tip)?;
    let file = files.get(&path).ok_or(Error::Missing)?;
    let (title, field) = if delete {
        ("Delete file", String::new())
    } else {
        let data = &r.git.object(file.id).ok_or(Error::Missing)?.data;
        let text = str::from_utf8(data).map_err(|_| Error::Invalid("Binary file"))?;
        if text.contains('\0') {
            return Err(Error::Invalid("Binary file"));
        }
        (
            "Edit file",
            format!(
                "<label>File contents<textarea name=\"content\" rows=\"18\">\n{}</textarea></label>",
                escape(text)
            ),
        )
    };
    Ok(format!(
        r#"<h1>{title}</h1><h2>{} / {}</h2><form class="editor" method="post">
        <input type="hidden" name="sha" value="{}">{field}
        <label>Commit message<input name="message" required></label>
        <button class="green">Commit changes</button></form>"#,
        escape(&branch),
        escape(&path),
        file.id
    ))
}

pub(super) fn commit(r: &Repository, id: &str) -> Result<String, Error> {
    let id = r.git.resolve(id).ok_or(Error::Missing)?;
    let c = r.git.commit(id)?;
    let mut out = format!(
        "<h1>Commit <code>{}</code></h1><article class=\"panel\"><pre>{}</pre><p>{}</p><code>{id}</code></article>",
        &id.to_string()[..7],
        escape(&String::from_utf8_lossy(c.message)),
        escape(c.author)
    );
    let files = r.git.diff(c.parents.first().copied(), id)?;
    for parent in c.parents {
        let _ = write!(
            out,
            "<p>Parent <a href=\"/{}/commit/{parent}\">{parent}</a></p>",
            r.full_name
        );
    }
    out.push_str(&super::discussion::patches(&files, ""));
    Ok(out)
}

pub(super) fn history(r: &Repository, path: &[&str], role: Role) -> Result<String, Error> {
    let full = &r.full_name;
    let mut out = format!("<h1 class=\"capitalize\">{}</h1>", escape(path[0]));
    match path[0] {
        "commits" => {
            let branch = if path.len() > 1 {
                path[1..].join("/")
            } else {
                r.default_branch.clone()
            };
            let tip = r.git.resolve(&branch).ok_or(Error::Missing)?;
            for id in r.git.history(tip)? {
                let c = r.git.commit(id)?;
                let _ = write!(
                    out,
                    "<div class=\"item\"><a href=\"/{full}/commit/{id}\"><strong>{}</strong></a><br><small>{}</small></div>",
                    escape(&String::from_utf8_lossy(c.message)),
                    escape(c.author)
                );
            }
        }
        "releases" => {
            if role >= Role::Write {
                out.push_str(r#"<form class="editor panel" method="post"><label>Tag<input name="tag" placeholder="Tag" required></label><label>Release title<input name="name" placeholder="Release title"></label><label>Release notes<textarea name="body" placeholder="Release notes"></textarea></label><button class="green">Publish release</button></form>"#);
            }
            for rel in r.releases.iter().rev() {
                let _ = write!(
                    out,
                    "<article class=\"panel\"><h2>{}</h2>{TAG} {}<p>{}</p></article>",
                    escape(&rel.name),
                    escape(&rel.tag_name),
                    escape(&rel.body)
                );
            }
        }
        _ => {
            let prefix = if path[0] == "tags" {
                "refs/tags/"
            } else {
                "refs/heads/"
            };
            if path[0] == "branches" && role >= Role::Write {
                let _ = write!(
                    out,
                    r#"<form class="panel row" method="post"><label>Branch name<input name="name" placeholder="New branch name" required></label><label>Source branch<input name="from" value="{}"></label><button class="green">New branch</button></form>"#,
                    escape(&r.default_branch)
                );
            }
            for name in r
                .git
                .refs()
                .keys()
                .filter_map(|key| key.strip_prefix(prefix))
            {
                let _ = write!(
                    out,
                    "<div class=\"item\"><a href=\"/{full}/tree/{}\">{}</a></div>",
                    encode(name),
                    escape(name)
                );
            }
        }
    }
    Ok(out)
}

fn rows(
    out: &mut String,
    r: &Repository,
    branch: &str,
    path: &str,
    prefix: &str,
    files: &crate::git::Files,
) -> Result<(), Error> {
    let full = &r.full_name;
    let mut rows = BTreeSet::new();
    for (name, file) in files {
        let Some(suffix) = name.strip_prefix(prefix) else {
            continue;
        };
        let (entry, dir) = suffix
            .split_once('/')
            .map_or((suffix, false), |(part, _)| (part, true));
        let size = if dir {
            0
        } else {
            r.git.object(file.id).map_or(0, |o| o.data.len())
        };
        rows.insert((!dir, entry, size));
    }
    if !path.is_empty() {
        if rows.is_empty() {
            return Err(Error::Missing);
        }
        let up = match path.rsplit_once('/') {
            Some((parent, _)) => format!("/{full}/tree/{}/{}", encode(branch), encoded(parent)),
            None => format!("/{full}/tree/{}", encode(branch)),
        };
        let _ = write!(
            out,
            "<div class=\"item\"><a href=\"{up}\">..</a> / {}</div>",
            escape(path)
        );
    }
    for (file, name, size) in rows {
        let (view, icon) = if file {
            ("blob", FILE)
        } else {
            ("tree", FOLDER)
        };
        let path = encoded(&format!("{prefix}{name}"));
        let size = if file {
            format!("{size} bytes")
        } else {
            String::new()
        };
        let _ = write!(
            out,
            r#"<div class="item row">{icon}<a href="/{full}/{view}/{}/{path}">{}</a><small class="end">{size}</small></div>"#,
            encode(branch),
            escape(name)
        );
    }
    Ok(())
}
