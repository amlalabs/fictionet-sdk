//! Server-rendered pages. Navigation and edits work without JavaScript.

use crate::web::Exchange;
use crate::{Credential, Error, GitHub, Repository, Role};
use alloc::{format, string::String};
use core::fmt::Write;
use fictionet_web_app_common::reply::{Reply, Respond};
use fictionet_web_app_common::{Url, escape};

mod code;
mod discussion;
mod forms;

const BOOK: &str = include_str!("icons/book-open.svg");
const ISSUE: &str = include_str!("icons/circle-dot.svg");
const PR: &str = include_str!("icons/git-pull-request.svg");
const BELL: &str = include_str!("icons/bell.svg");
const STAR: &str = include_str!("icons/star.svg");
const CODE: &str = include_str!("icons/code.svg");
const SEARCH: &str = include_str!("icons/search.svg");
const PLUS: &str = include_str!("icons/plus.svg");
const ACTIONS: &str = include_str!("icons/circle-play.svg");
const SETTINGS: &str = include_str!("icons/settings.svg");

struct Page<'a> {
    site: &'a GitHub,
    who: &'a Credential,
    url: &'a Url,
}

impl GitHub {
    pub(crate) fn pages(&mut self, req: &Exchange<'_>, url: &Url, who: &Credential) -> Reply {
        if url.parts() == ["assets", "github.css"] {
            return Reply::ok("text/css; charset=utf-8", include_str!("style.css"));
        }
        if who.scopes.is_some() {
            return Reply::page("Forbidden".into()).status(403);
        }
        let result = match req.head.method {
            "GET" | "HEAD" => Page {
                site: self,
                who,
                url,
            }
            .render()
            .map(Reply::page),
            "POST" => self.submit(req, url, who),
            _ => Err(Error::Missing),
        };
        let reply = result.unwrap_or_else(|error| {
            if error == Error::Unauthorized {
                return Reply::see_other("/login".into());
            }
            let body = format!(
                "<section class=\"empty\"><h1>{}</h1><a href=\"/\">Return to dashboard</a></section>",
                escape(&format!("{error}"))
            );
            let page = Page { site: self, who, url }.frame("GitHub", "", &body);
            let status = crate::web::failure(&error);
            Reply::page(page).status(status.status)
        });
        reply.with(
            "Content-Security-Policy",
            "default-src 'none'; style-src 'self'; form-action 'self'; base-uri 'none'",
        )
    }
}

impl Page<'_> {
    fn render(&self) -> Result<String, Error> {
        let parts = self.url.parts();
        let user = &self.who.user;
        let content = match parts.as_slice() {
            [] => self.home(None),
            ["login" | "signup"] => forms::enter(parts[0] == "signup"),
            ["search"] => self.results()?,
            ["gists"] => self.gists(),
            ["gists", id] => self.gist(id)?,
            ["notifications"] if !user.is_empty() => self.inbox(),
            ["new"] if !user.is_empty() => forms::new_repository(),
            ["organizations", "new"] if !user.is_empty() => forms::organization(),
            ["settings", "profile"] if !user.is_empty() => {
                forms::profile(self.site.account(user).ok_or(Error::Missing)?)
            }
            ["settings", "tokens"] if !user.is_empty() => forms::tokens(),
            ["notifications" | "new"] | ["organizations", "new"] | ["settings", _] => {
                return Err(Error::Unauthorized);
            }
            [login] => self.home(Some(
                self.site
                    .account(login)
                    .ok_or(Error::Missing)?
                    .login
                    .as_str(),
            )),
            [owner, name, rest @ ..] => {
                let repo = self.site.visible(&format!("{owner}/{name}"), user)?;
                let role = self.site.role(repo, user).ok_or(Error::Missing)?;
                let content = self.repository(repo, role, rest)?;
                let nav = navigation(repo, role, rest.first().copied().unwrap_or_default());
                return Ok(self.frame(&repo.full_name, &nav, &content));
            }
        };
        Ok(self.frame("GitHub", "", &content))
    }

    fn repository(&self, r: &Repository, role: Role, path: &[&str]) -> Result<String, Error> {
        let user = &self.who.user;
        let body = match path {
            [] => code::tree(r, user, role, &r.default_branch, "")?,
            ["tree", rest @ ..] => code::directory(r, user, role, rest)?,
            ["blob", rest @ ..] => code::blob(r, role, rest)?,
            ["edit" | "delete", rest @ ..] if role >= Role::Write => {
                code::edit(r, rest, path[0] == "delete")?
            }
            ["branches" | "tags" | "releases" | "commits", ..] => code::history(r, path, role)?,
            ["commit", id] => code::commit(r, id)?,
            ["new", rest @ ..] if role >= Role::Write && !rest.is_empty() => {
                let branch = rest.join("/");
                if r.protected.contains_key(&branch) {
                    return Err(Error::Forbidden);
                }
                if !r.git.refs().is_empty() && r.branch(&branch).is_err() {
                    return Err(Error::Missing);
                }
                forms::new_file(&branch)
            }
            ["issues" | "pulls"] => discussion::list(
                r,
                path[0] == "pulls",
                self.url.query.get("state") == "closed",
            ),
            ["issues", "new"] | ["compare"] if user.is_empty() => return Err(Error::Unauthorized),
            ["issues", "new"] => forms::open(r, false),
            ["compare"] => forms::open(r, true),
            [kind @ ("issues" | "pull"), number, rest @ ..] => {
                let number = number.parse().map_err(|_| Error::Missing)?;
                let issue = r
                    .issue(number)
                    .filter(|i| *kind == "issues" || i.pull.is_some())
                    .ok_or(Error::Missing)?;
                discussion::thread(r, issue, user, role, rest)?
            }
            ["labels" | "milestones"] => discussion::organize(r, role, path[0]),
            ["settings"] if role == Role::Admin => forms::settings(r),
            ["stargazers" | "watchers" | "forks"] => self.people(r, path[0]),
            ["actions"] => empty(
                "Get started with GitHub Actions",
                "There are no workflows in this repository.",
            ),
            ["packages"] => empty("Packages", "No packages published"),
            ["settings", "pages"] if role == Role::Admin => {
                empty("GitHub Pages", "GitHub Pages is currently disabled.")
            }
            ["codespaces"] => empty("Codespaces", "You have no codespaces for this repository."),
            ["copilot"] => empty("GitHub Copilot", "Copilot is not enabled."),
            _ => return Err(Error::Missing),
        };
        Ok(body)
    }

    fn frame(&self, title: &str, nav: &str, body: &str) -> String {
        let login = &self.who.user;
        let controls = if login.is_empty() {
            String::from(
                "<a href=\"/login\">Sign in</a><a class=\"button\" href=\"/signup\">Sign up</a>",
            )
        } else {
            let unread = self.site.notifications.iter().any(|n| {
                n.user == *login
                    && n.read.is_none()
                    && self
                        .site
                        .visible(&n.repo, login)
                        .is_ok_and(|r| r.id == n.repository_id)
            });
            let dot = if unread { " unread" } else { "" };
            format!(
                r#"<a class="button" href="/new" aria-label="New repository">{PLUS}</a>
            <a class="button{dot}" href="/notifications" aria-label="Notifications">{BELL}</a>
            <details><summary>{}</summary><div class="menu"><a href="/{login}">{login}</a>
            <a href="/settings/profile">Settings</a><a href="/settings/tokens">Personal access tokens</a>
            <a href="/organizations/new">New organization</a><form method="post" action="/logout"><button>Sign out</button></form></div></details>"#,
                avatar(login)
            )
        };
        let title = escape(title);
        format!(
            r#"<!doctype html><html lang="en"><head><meta charset="utf-8"><title>{title} · GitHub</title>
        <meta name="viewport" content="width=device-width,initial-scale=1"><link rel="stylesheet" href="/assets/github.css"></head>
        <body><header><div class="top"><a href="/" class="brand"><b>GitHub</b></a><a href="/gists">Gists</a>
        <form class="search" action="/search">{SEARCH}<input name="q" value="{}" placeholder="Search or jump to…" aria-label="Search GitHub"></form>
        {controls}</div>{nav}</header><main>{body}</main><footer>GitHub &nbsp; · &nbsp; Icons by Lucide</footer></body></html>"#,
            escape(self.url.query.get("q"))
        )
    }

    fn home(&self, owner: Option<&str>) -> String {
        let user = &self.who.user;
        let mut cards = String::new();
        for r in self
            .site
            .repositories()
            .filter(|r| self.site.role(r, user).is_some() && owner.is_none_or(|o| o == r.names().0))
        {
            let full = &r.full_name;
            let _ = write!(
                cards,
                r#"<article class="card"><div class="row">{BOOK} <a href="/{full}"><strong>{full}</strong></a>{}</div>
            <p>{}</p><small>{STAR} {} &nbsp; {ISSUE} {} open</small></article>"#,
                visibility(r),
                escape(&r.description),
                r.stars.len(),
                r.issues.iter().filter(|i| i.closed.is_none()).count()
            );
        }
        let side = if let Some(a) = owner.and_then(|name| self.site.account(name)) {
            let mut profile = format!(
                "<div class=\"profile\">{}<h1>{}</h1><h2>{}</h2><p>{}</p></div>",
                avatar(&a.login),
                escape(&a.name),
                a.login,
                escape(&a.bio)
            );
            for login in a.members.keys() {
                let _ = write!(profile, "<p><a href=\"/{login}\">{login}</a></p>");
            }
            profile
        } else {
            format!(
                "<h2>Dashboard</h2><p><a href=\"/notifications\">{BELL} Notifications</a></p><a href=\"/gists\">{CODE} Gists</a>"
            )
        };
        format!(
            r#"<div class="home"><aside>{side}</aside><section><div class="row"><h2>Repositories</h2>
        <a class="button green end" href="/new">{PLUS} New</a></div><div class="cards">{cards}</div></section></div>"#
        )
    }

    fn results(&self) -> Result<String, Error> {
        let q = self.url.query.get("q");
        if q.trim().is_empty() {
            return Ok(empty("Search GitHub", "Enter a search query above."));
        }
        let mut out = format!("<h1>Search results for {}</h1>", escape(q));
        for kind in ["repositories", "issues", "users", "code"] {
            if kind == "code" && self.who.user.is_empty() {
                continue;
            }
            let found = self.site.search(self.who, kind, q)?;
            if let Some(items) = found["items"].as_array() {
                let _ = write!(out, "<h2>{} {kind}</h2>", items.len());
                for item in items {
                    let link = item["html_url"]
                        .as_str()
                        .unwrap_or_default()
                        .trim_start_matches("https://github.com");
                    let name = ["full_name", "title", "login", "path"]
                        .iter()
                        .find_map(|key| item[key].as_str())
                        .unwrap_or_default();
                    let _ = write!(
                        out,
                        "<div class=\"item\"><a href=\"{}\">{}</a></div>",
                        escape(link),
                        escape(name)
                    );
                }
            }
        }
        Ok(out)
    }

    fn inbox(&self) -> String {
        let user = &self.who.user;
        let mut out = String::from(
            "<h1>Notifications</h1><form method=\"post\"><button>Mark all as read</button></form>",
        );
        for n in self
            .site
            .notifications
            .iter()
            .rev()
            .filter(|n| n.user == *user)
        {
            if let Some(i) = self
                .site
                .visible(&n.repo, user)
                .ok()
                .filter(|r| r.id == n.repository_id)
                .and_then(|r| r.issue(n.number))
            {
                let state = if n.read.is_some() { "Read" } else { "Unread" };
                let _ = write!(
                    out,
                    "<p class=\"item\">{state} <a href=\"/{}/issues/{}\">{} #{} {}</a> {}</p>",
                    n.repo,
                    n.number,
                    n.repo,
                    n.number,
                    escape(&i.title),
                    n.reason
                );
            }
        }
        out
    }

    fn people(&self, r: &Repository, kind: &str) -> String {
        let mut out = format!("<h1>{kind}</h1>");
        if kind == "forks" {
            for f in self.site.repositories().filter(|f| {
                f.parent.as_ref() == Some(&r.full_name)
                    && self.site.role(f, &self.who.user).is_some()
            }) {
                let _ = write!(out, "<p><a href=\"/{0}\">{0}</a></p>", f.full_name);
            }
        } else {
            for login in if kind == "watchers" {
                &r.watchers
            } else {
                &r.stars
            } {
                let _ = write!(
                    out,
                    "<p><a href=\"/{login}\">{} {login}</a></p>",
                    avatar(login)
                );
            }
        }
        out
    }

    fn gists(&self) -> String {
        let mut out = String::from("<h1>Gists</h1>");
        if !self.who.user.is_empty() {
            out.push_str(forms::GIST);
        }
        for g in self
            .site
            .gists()
            .filter(|g| g.deleted.is_none() && (g.public || g.author.login == self.who.user))
        {
            let _ = write!(
                out,
                "<div class=\"item\"><a href=\"/gists/{}\">{} / {}</a> {}</div>",
                g.id,
                g.author.login,
                escape(g.files.keys().next().map_or("", String::as_str)),
                escape(&g.description)
            );
        }
        out
    }

    fn gist(&self, id: &str) -> Result<String, Error> {
        let g = self
            .site
            .gists
            .get(id)
            .filter(|g| g.deleted.is_none())
            .ok_or(Error::Missing)?;
        let mut out = format!(
            "<h1>{}</h1><p>{}</p>",
            g.author.login,
            escape(&g.description)
        );
        for (name, content) in &g.files {
            let _ = write!(
                out,
                "<article><h3>{}</h3><pre>{}</pre></article>",
                escape(name),
                escape(content)
            );
            if g.author.login == self.who.user {
                let _ = write!(
                    out,
                    r#"<details><summary>Edit file</summary>
                    <form class="editor" method="post"><input type="hidden" name="filename" value="{}">
                    <label>Contents<textarea name="content">
{}</textarea></label><button name="do" value="update">Update gist</button></form></details>"#,
                    escape(name),
                    escape(content)
                );
            }
        }
        if g.author.login == self.who.user {
            out.push_str(r#"<form method="post"><button name="do" value="delete">Delete gist</button></form>"#);
        }
        Ok(out)
    }
}

fn empty(title: &str, text: &str) -> String {
    format!("<section class=\"empty\"><h1>{title}</h1><p>{text}</p></section>")
}

const fn visibility(r: &Repository) -> &'static str {
    if r.private {
        "<span class=\"pill\">Private</span>"
    } else {
        "<span class=\"pill\">Public</span>"
    }
}

fn avatar(user: &str) -> String {
    let letter = user.chars().next().unwrap_or('?').to_ascii_uppercase();
    let tint = user.bytes().fold(0u8, u8::wrapping_add) % 6;
    format!("<span class=\"avatar tint{tint}\">{letter}</span>")
}

fn navigation(r: &Repository, role: Role, current: &str) -> String {
    let (owner, short) = r.names();
    let mut nav = format!(
        r#"<div class="crumb"><a href="/{owner}">{owner}</a> / <a href="/{owner}/{short}"><strong>{short}</strong></a> {}</div><nav>"#,
        visibility(r)
    );
    let tabs = [
        ("", "Code", CODE),
        ("issues", "Issues", ISSUE),
        ("pulls", "Pull requests", PR),
        ("actions", "Actions", ACTIONS),
        ("settings", "Settings", SETTINGS),
    ];
    for (path, title, icon) in tabs {
        if path == "settings" && role != Role::Admin {
            continue;
        }
        let active = match current {
            "pull" | "compare" => "pulls",
            "settings" | "issues" | "pulls" | "actions" => current,
            _ => "",
        };
        let class = if active == path { "active" } else { "" };
        let count = if matches!(path, "issues" | "pulls") {
            let n = r
                .issues
                .iter()
                .filter(|i| i.closed.is_none() && i.pull.is_some() == (path == "pulls"))
                .count();
            format!("<span class=\"count\">{n}</span>")
        } else {
            String::new()
        };
        let _ = write!(
            nav,
            "<a class=\"{class}\" href=\"/{owner}/{short}/{path}\">{icon} {title} {count}</a>"
        );
    }
    nav.push_str("</nav>");
    nav
}
