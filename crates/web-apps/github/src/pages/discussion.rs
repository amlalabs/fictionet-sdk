//! Conversations, patches and decisions.

use super::{ISSUE, PR, avatar};
use crate::{Decision, Error, Issue, Repository, Role, api::show::date};
use alloc::{format, string::String};
use core::fmt::Write;
use fictionet_web_app_common::escape;

const COMMENT: &str = include_str!("icons/message-square.svg");
const MERGE: &str = include_str!("icons/git-merge.svg");

pub(super) fn markdown(text: &str) -> String {
    let mut out = String::new();
    let mut code = false;
    for line in text.lines() {
        if line.starts_with("```") {
            out.push_str(if code { "</code></pre>" } else { "<pre><code>" });
            code = !code;
            continue;
        }
        let line = escape(line);
        if code {
            let _ = writeln!(out, "{line}");
            continue;
        }
        let (tag, line) = if let Some(title) = line.strip_prefix("# ") {
            ("h1", title)
        } else if let Some(title) = line.strip_prefix("## ") {
            ("h2", title)
        } else if let Some(quote) = line.strip_prefix("&gt; ") {
            ("blockquote", quote)
        } else {
            ("p", line.as_str())
        };
        let _ = write!(out, "<{tag}>");
        for (i, part) in line.split('`').enumerate() {
            if i % 2 == 1 {
                let _ = write!(out, "<code>{part}</code>");
            } else {
                out.push_str(part);
            }
        }
        let _ = write!(out, "</{tag}>");
    }
    if code {
        out.push_str("</code></pre>");
    }
    out
}

pub(super) fn list(r: &Repository, pulls: bool, closed: bool) -> String {
    let full = &r.full_name;
    let (kind, new, button, icon) = if pulls {
        ("pulls", "compare", "New pull request", PR)
    } else {
        ("issues", "issues/new", "New issue", ISSUE)
    };
    let count = |closed| {
        r.issues
            .iter()
            .filter(|i| i.pull.is_some() == pulls && i.closed.is_some() == closed)
            .count()
    };
    let mut out = format!(
        r#"<div class="row tools"><a class="button" href="/{full}/labels">Labels <span class="count">{}</span></a>
        <a class="button" href="/{full}/milestones">Milestones <span class="count">{}</span></a>
        <a class="button green end" href="/{full}/{new}">{button}</a></div>
        <article><div class="bar row"><a href="/{full}/{kind}">{icon} {} Open</a>
        <a href="/{full}/{kind}?state=closed">{} Closed</a></div>"#,
        r.labels.len(),
        r.milestones.len(),
        count(false),
        count(true)
    );
    if count(closed) == 0 {
        out.push_str("<div class=\"empty\">No results</div>");
    }
    for i in r
        .issues
        .iter()
        .rev()
        .filter(|i| i.pull.is_some() == pulls && i.closed.is_some() == closed)
    {
        let path = if pulls { "pull" } else { "issues" };
        let color = if closed { "purple" } else { "open" };
        let _ = write!(
            out,
            r#"<div class="item row"><span class="{color}">{icon}</span><div><a class="title" href="/{full}/{path}/{}">{}</a>"#,
            i.number,
            escape(&i.title)
        );
        for label in &i.labels {
            let _ = write!(out, " <span class=\"pill\">{}</span>", escape(label));
        }
        let _ = write!(
            out,
            "<br><small>#{} opened by {} on {}</small></div><span class=\"end\">{COMMENT} {}</span></div>",
            i.number,
            i.author.login,
            &date(i.author.time)[..10],
            i.comments.iter().filter(|c| c.deleted.is_none()).count()
        );
    }
    out.push_str("</article>");
    out
}

pub(super) fn thread(
    r: &Repository,
    i: &Issue,
    user: &str,
    role: Role,
    rest: &[&str],
) -> Result<String, Error> {
    let author = &i.author.login;
    let number = i.number;
    let mut out = heading(i);
    if let Some(pr) = &i.pull {
        let link = format!("/{}/pull/{number}", r.full_name);
        let _ = write!(
            out,
            r#"<nav><a href="{link}">Conversation</a><a href="{link}/commits">Commits</a>
        <a href="{link}/files">Files changed</a></nav>"#
        );
        if rest == ["files"] {
            let base = r.git.merge_base(pr.base, pr.head)?;
            out.push_str(&patches(&r.git.diff(Some(base), pr.head)?, user));
            return Ok(out);
        }
        if rest == ["commits"] {
            for id in pr.commits(&r.git)? {
                let _ = write!(
                    out,
                    "<p><a href=\"/{}/commit/{id}\">{}</a></p>",
                    r.full_name,
                    escape(&String::from_utf8_lossy(r.git.commit(id)?.message))
                );
            }
            return Ok(out);
        }
    }
    if !rest.is_empty() {
        return Err(Error::Missing);
    }
    out.push_str("<hr><div class=\"columns\"><section>");
    out.push_str(&post(author, i.author.time, &i.body, "", ""));
    out.push_str(&reactions(&i.reactions, None, user));
    if author == user || role >= Role::Triage {
        let _ = write!(
            out,
            r#"<details class="panel"><summary>Edit issue details</summary>
            <form method="post" class="editor"><label>Title<input name="title" value="{}" required></label>
            <label>Description<textarea name="description">{}</textarea></label>
            <button name="do" value="edit">Save changes</button></form></details>"#,
            escape(&i.title),
            escape(&i.body)
        );
    }
    conversation(&mut out, i, user, role);
    if user.is_empty() {
        out.push_str("<a class=\"button\" href=\"/login\">Sign in to comment</a>");
    } else {
        out.push_str(r#"<form method="post" class="editor"><label>Add a comment<textarea name="body" required placeholder="Leave a comment"></textarea></label><button class="green" name="do" value="comment">Comment</button></form>"#);
        if i.pull.as_ref().is_none_or(|p| p.merged.is_none())
            && (role >= Role::Triage || author == user)
        {
            let (action, title) = if i.closed.is_some() {
                ("reopen", "Reopen")
            } else {
                ("close", "Close")
            };
            let _ = write!(
                out,
                "<form method=\"post\"><button name=\"do\" value=\"{action}\">{title}</button></form>"
            );
        }
    }
    out.push_str("</section><aside>");
    sidebar(&mut out, r, i, user, role);
    out.push_str("</aside></div>");
    Ok(out)
}

fn sidebar(out: &mut String, r: &Repository, i: &Issue, user: &str, role: Role) {
    let _ = write!(
        out,
        "<strong>Assignees</strong><p>{}</p><hr><strong>Labels</strong><p>{}</p>",
        names(&i.assignees),
        names(&i.labels)
    );
    let milestone = i.milestone.and_then(|n| r.milestones.get(n - 1));
    let _ = write!(
        out,
        "<hr><strong>Milestone</strong><p>{}</p>",
        milestone.map_or_else(|| "No milestone".into(), |m| escape(&m.title))
    );
    if role >= Role::Triage {
        out.push_str(r#"<details><summary>Manage issue</summary>
            <form method="post" class="editor"><label>Assignee<input name="assignee" placeholder="Username" required></label>
            <button name="do" value="assign">Add or remove assignee</button></form>"#);
        if !r.labels.is_empty() {
            out.push_str(r#"<form method="post" class="editor"><label>Label<select name="label">"#);
            for name in r.labels.keys() {
                let _ = write!(out, "<option>{}</option>", escape(name));
            }
            out.push_str(
                r#"</select></label><button name="do" value="label">Add or remove label</button></form>"#,
            );
        }
        if !r.milestones.is_empty() {
            out.push_str(r#"<form method="post" class="editor"><label>Milestone<select name="milestone"><option value="0">No milestone</option>"#);
            for (index, m) in r.milestones.iter().enumerate() {
                let _ = write!(
                    out,
                    r#"<option value="{}">{}</option>"#,
                    index + 1,
                    escape(&m.title)
                );
            }
            out.push_str(
                r#"</select></label><button name="do" value="milestone">Set milestone</button></form>"#,
            );
        }
        out.push_str("</details>");
    }
    if let Some(pr) = &i.pull {
        let _ = write!(
            out,
            "<hr><strong>Reviewers</strong><p>{}</p>",
            names(&pr.requested)
        );
        if i.closed.is_none() && (i.author.login == user || role >= Role::Write) {
            out.push_str(r#"<form method="post" class="editor"><label>Reviewer<input name="login" placeholder="Username" required></label><button name="do" value="request">Request review</button></form>"#);
        }
    }
}

fn names(values: &alloc::collections::BTreeSet<String>) -> String {
    if values.is_empty() {
        return "None yet".into();
    }
    values
        .iter()
        .map(|s| escape(s))
        .collect::<alloc::vec::Vec<_>>()
        .join(", ")
}

fn conversation(out: &mut String, i: &Issue, user: &str, role: Role) {
    for c in i.comments.iter().filter(|c| c.deleted.is_none()) {
        let delete = if role >= Role::Write || user == c.author.login {
            format!(
                r#"<form class="end" method="post"><input type="hidden" name="id" value="{}"><button name="do" value="delete">Delete</button></form>"#,
                c.id
            )
        } else {
            String::new()
        };
        let line = c
            .line
            .as_ref()
            .map(|(l, _)| format!(" on {} line {}", escape(&l.path), l.line))
            .unwrap_or_default();
        let prefix = if c.line.is_some() {
            "discussion_r"
        } else {
            "issuecomment-"
        };
        let _ = write!(
            out,
            "<div id=\"{prefix}{}\">{}</div>",
            c.id,
            post(&c.author.login, c.author.time, &c.body, &line, &delete)
        );
        out.push_str(&reactions(&c.reactions, Some(c.id), user));
        if role >= Role::Write || c.author.login == user {
            let _ = write!(
                out,
                r#"<details><summary>Edit comment</summary><form method="post" class="editor">
            <input type="hidden" name="id" value="{}"><label>Comment<textarea name="revision" required>{}</textarea></label>
            <button name="do" value="revise">Update comment</button></form></details>"#,
                c.id,
                escape(&c.body)
            );
        }
    }
    reviews(out, i, user, role);
}

fn reviews(out: &mut String, i: &Issue, user: &str, role: Role) {
    let Some(pr) = &i.pull else {
        return;
    };
    for review in &pr.reviews {
        let decision = match review.state {
            Decision::Comment => "reviewed",
            Decision::Approve => "approved",
            Decision::RequestChanges => "requested changes",
        };
        let _ = write!(
            out,
            "<div class=\"item\">{PR} <b>{}</b> {decision}{}</div>",
            review.author.login,
            markdown(&review.body)
        );
    }
    if i.closed.is_some() {
        return;
    }
    if !user.is_empty() && user != i.author.login {
        out.push_str(r#"<details class="panel"><summary>Review changes</summary>
        <form method="post" class="editor"><label>Review comment<textarea name="body" placeholder="Leave a review"></textarea></label>
        <label>Decision<select name="event"><option>Comment</option><option value="approve">Approve</option><option value="request">Request changes</option></select></label>
        <button name="do" value="review" class="green">Submit review</button></form></details>"#);
    }
    if role >= Role::Write {
        let _ = write!(
            out,
            r#"<form class="row panel" method="post">{MERGE}
        <input type="hidden" name="sha" value="{}"><label>Merge method<select name="method"><option value="merge">Create a merge commit</option>
        <option value="squash">Squash and merge</option><option value="rebase">Rebase and merge</option></select></label>
        <button class="green" name="do" value="merge">Merge pull request</button></form>"#,
            pr.head
        );
    }
}

fn post(user: &str, time: i64, body: &str, line: &str, controls: &str) -> String {
    let text = if body.is_empty() {
        "<em>No description provided.</em>".into()
    } else {
        markdown(body)
    };
    format!(
        r#"<div class="post">{}<article><div class="bar row"><strong>{user}</strong> commented{line} on {} {controls}</div><div class="text">{text}</div></article></div>"#,
        avatar(user),
        &date(time)[..10]
    )
}

fn reactions(items: &[crate::Reaction], comment: Option<u64>, user: &str) -> String {
    let mut out = String::from("<div class=\"row reactions\">");
    let target = comment
        .map(|id| format!(r#"<input type="hidden" name="comment" value="{id}">"#))
        .unwrap_or_default();
    for key in [
        "+1", "-1", "heart", "rocket", "eyes", "laugh", "hooray", "confused",
    ] {
        let count = items.iter().filter(|v| v.content == key).count();
        let remove = items
            .iter()
            .any(|v| v.content == key && v.author.login == user);
        if user.is_empty() {
            if count > 0 {
                let _ = write!(out, "<span>{key} {count}</span>");
            }
        } else {
            let _ = write!(
                out,
                r#"<form method="post"><input type="hidden" name="reaction" value="{key}"><input type="hidden" name="remove" value="{remove}">
            {target}<button name="do" value="react">{key} {count}</button></form>"#
            );
        }
    }
    out.push_str("</div>");
    out
}

pub(super) fn patches(files: &[crate::git::Diff], user: &str) -> String {
    let mut out = String::new();
    for file in files {
        let path = escape(&file.path);
        let _ = write!(
            out,
            "<article><div class=\"bar\">{path}</div><pre class=\"diff\">"
        );
        for line in file.patch.as_deref().unwrap_or("Binary file").lines() {
            let class = if line.starts_with('+') {
                "add"
            } else if line.starts_with('-') {
                "del"
            } else {
                "context"
            };
            let _ = write!(out, "<span class=\"{class}\">{}</span>", escape(line));
        }
        out.push_str("</pre></article>");
        if !user.is_empty() && file.patch.is_some() {
            let _ = write!(
                out,
                r#"<form method="post" class="row"><input name="path" type="hidden" value="{path}">
            <label>Side<select name="side"><option value="RIGHT">New file</option><option value="LEFT">Old file</option></select></label>
            <label>Line<input type="number" min="1" name="line" placeholder="Line" required></label>
            <label>Comment<input name="body" placeholder="Leave a comment" required></label>
            <button name="do" value="comment">Add single comment</button></form>"#
            );
        }
    }
    out
}

pub(super) fn organize(r: &Repository, role: Role, kind: &str) -> String {
    let mut out = format!("<h1 class=\"capitalize\">{kind}</h1>");
    if kind == "labels" {
        if role >= Role::Triage {
            out.push_str(r#"<form class="row" method="post"><label>Label name<input name="name" placeholder="Label name" required></label><label>Description<input name="description" placeholder="Description"></label><label>Color<input name="color" type="color"></label><button>New label</button></form>"#);
        }
        for label in r.labels.values() {
            let _ = write!(
                out,
                "<p><span class=\"pill\">{}</span> {}</p>",
                escape(&label.name),
                escape(&label.description)
            );
        }
    } else {
        if role >= Role::Triage {
            out.push_str(r#"<form class="row" method="post"><label>Title<input name="title" placeholder="Title" required></label><label>Description<input name="description" placeholder="Description"></label><button>New milestone</button></form>"#);
        }
        for m in &r.milestones {
            let _ = write!(
                out,
                "<p><b>{}</b> {}</p>",
                escape(&m.title),
                escape(&m.description)
            );
        }
    }
    out
}

fn heading(i: &Issue) -> String {
    let author = &i.author.login;
    let merged = i.pull.as_ref().is_some_and(|p| p.merged.is_some());
    let state = if merged {
        "Merged"
    } else if i.closed.is_some() {
        "Closed"
    } else {
        "Open"
    };
    let icon = if merged {
        MERGE
    } else if i.pull.is_some() {
        PR
    } else {
        ISSUE
    };
    let number = i.number;
    format!(
        r#"<h1><bdi>{}</bdi> <span class="muted">#{number}</span></h1>
        <div class="row"><span class="state {state}">{icon} {state}</span><a href="/{author}"><strong>{author}</strong></a> opened this on {}</div>"#,
        escape(&i.title),
        &date(i.author.time)[..10]
    )
}
