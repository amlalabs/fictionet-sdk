//! Every form submits to the same action path as a direct caller.

use super::Page;
use crate::web::Exchange;
use crate::{
    Account, Action, Branches, Change, Credential, Decision, EditIssue, Error, GitHub, Label, Line,
    Milestone, NewIssue, NewRepository, Release, Repository, Role, Scope,
    git::{Merge, Oid, Update},
};
use alloc::{borrow::ToOwned, format, string::String};
use base64::{Engine, engine::general_purpose::URL_SAFE_NO_PAD};
use fictionet_web_app_common::reply::{Reply, Respond};
use fictionet_web_app_common::{Form, Url, escape, session};

pub const GIST: &str = r#"<form method="post" class="panel editor"><label>Description<input name="description" placeholder="Gist description"></label>
<label>Filename<input name="filename" placeholder="Filename including extension" required></label><label>Contents<textarea name="content" required></textarea></label>
<label><input name="public" type="checkbox"> Public</label><button class="green">Create gist</button></form>"#;

pub fn enter(signup: bool) -> String {
    let (title, action, button, other) = if signup {
        (
            "Create your account",
            "/signup",
            "Create account",
            "<a href=\"/login\">Sign in</a>",
        )
    } else {
        (
            "Sign in to GitHub",
            "/session",
            "Sign in",
            "New to GitHub? <a href=\"/signup\">Create an account</a>",
        )
    };
    format!(
        r#"<section class="auth"><h1>{title}</h1><form class="panel" action="{action}" method="post">
    <label>Username<input name="login" autocomplete="username" required></label>
    <label>Password<input name="password" type="password" minlength="8" required></label>
    <button class="green">{button}</button></form><p>{other}</p></section>"#
    )
}

pub fn new_repository() -> String {
    r#"<section class="narrow"><h1>Create a new repository</h1><form method="post" class="editor">
    <label>Repository name<input name="name" required></label><label>Description<input name="description"></label>
    <label><input type="checkbox" name="private"> Private</label>
    <label><input type="checkbox" name="init"> Add a README file</label>
    <button class="green">Create repository</button></form></section>"#.into()
}

pub fn organization() -> String {
    r#"<h1>New organization</h1><form method="post" class="editor"><label>Organization name<input name="login" required></label><button class="green">Create organization</button></form>"#.into()
}

pub fn profile(account: &Account) -> String {
    format!(
        r#"<h1>Public profile</h1><form method="post" class="editor"><label>Name<input name="name" value="{}"></label>
    <label>Bio<textarea name="bio">{}</textarea></label><button class="green">Update profile</button></form>"#,
        escape(&account.name),
        escape(&account.bio)
    )
}

pub fn tokens() -> String {
    r#"<section class="narrow"><h1>Personal access tokens</h1><form method="post" class="editor">
    <h2>Select scopes</h2><label><input name="repo" type="checkbox"> repo</label>
    <label><input name="public_repo" type="checkbox"> public_repo</label>
    <label><input name="gist" type="checkbox"> gist</label><button class="green">Generate token</button></form></section>"#.into()
}

pub fn new_file(branch: &str) -> String {
    format!(
        r#"<h1>New file on {}</h1><form method="post" class="editor">
    <label>File path<input name="path" placeholder="Name your file…" required></label><label>File contents<textarea rows="15" name="content" placeholder="Enter file contents here"></textarea></label>
    <label>Commit message<input name="message" required></label><button class="green">Commit changes</button></form>"#,
        escape(branch)
    )
}

pub fn open(repo: &Repository, pull: bool) -> String {
    let (title, compare, button) = if pull {
        (
            "Open a pull request",
            format!(
                r#"<div class="row panel">
        <label>base: <input name="base" value="{}" required></label>
        <label>compare: <input name="head" placeholder="branch or owner:branch" required></label></div>"#,
                escape(&repo.default_branch)
            ),
            "Create pull request",
        )
    } else {
        ("Create new issue", String::new(), "Submit new issue")
    };
    format!(
        r#"<section class="narrow"><h1>{title}</h1><form method="post" class="editor">{compare}
    <label>Add a title<input name="title" placeholder="Title" required maxlength="256"></label>
    <label>Add a description<textarea name="body" rows="10" placeholder="Leave a comment"></textarea></label>
    <button class="green">{button}</button></form></section>"#
    )
}

pub fn settings(r: &Repository) -> String {
    format!(
        r#"<h1>Settings</h1><section class="narrow"><h2>Collaborators</h2><form method="post" class="panel row">
    <label>Username<input name="login" placeholder="Username" required></label><label>Permission<select name="permission"><option>Read</option><option>Write</option><option>Admin</option><option>Remove</option></select></label>
    <button name="do" value="access">Update access</button></form><h2>Branch protection</h2>
    <form method="post" class="panel row"><label>Branch<input name="branch" value="{}" required></label>
    <label>Required approvals<input type="number" min="0" max="6" name="approvals" value="1"></label>
    <button name="do" value="protect">Require a pull request</button></form>
    <p><a href="/{}/settings/pages">Pages</a></p></section>"#,
        escape(&r.default_branch),
        r.full_name
    )
}

impl GitHub {
    pub(super) fn submit(
        &mut self,
        req: &Exchange<'_>,
        url: &Url,
        who: &Credential,
    ) -> Result<Reply, Error> {
        let user = who.user.as_str();
        let form =
            Form::read(str::from_utf8(req.body).map_err(|_| Error::Invalid("Invalid form"))?);
        let f = &form;
        let now = req.visit.unix_seconds;
        let location = match url.parts().as_slice() {
            ["signup" | "session"] => return self.enter(req, f, url.parts() == ["signup"]),
            _ if user.is_empty() => return Err(Error::Unauthorized),
            ["logout"] => {
                if let Some(secret) = req.session {
                    self.act(
                        user,
                        now,
                        Action::Revoke {
                            secret: secret.into(),
                        },
                    )?;
                }
                return Ok(
                    Reply::see_other("/".into()).with("Set-Cookie", session("user_session", None))
                );
            }
            ["settings", "tokens"] => {
                let scopes = [
                    ("repo", Scope::Repo),
                    ("public_repo", Scope::PublicRepo),
                    ("gist", Scope::Gist),
                ]
                .into_iter()
                .filter(|(key, _)| f.yes(key))
                .map(|(_, v)| v)
                .collect();
                let secret = format!("ghp_{}", URL_SAFE_NO_PAD.encode(req.visit.random));
                self.act(
                    user,
                    now,
                    Action::Token {
                        secret: secret.clone(),
                        scopes,
                        expires: None,
                    },
                )?;
                let body = format!(
                    r#"<section class="narrow"><h1>Personal access token</h1><article class="panel"><p><code>{secret}</code></p><p>Copy this token now. It will not be shown again.</p><a class="button" href="/">Home</a></article></section>"#
                );
                let page = Page {
                    site: self,
                    who,
                    url,
                }
                .frame("Personal access tokens", "", &body);
                return Ok(Reply::page(page).with("Cache-Control", "no-store"));
            }
            path => self.post(user, now, f, path)?,
        };
        Ok(Reply::see_other(location))
    }
    fn post(&mut self, user: &str, now: i64, f: &Form, path: &[&str]) -> Result<String, Error> {
        let location = match path {
            ["new"] => {
                let name = f.get("name");
                let new = NewRepository {
                    name: name.into(),
                    description: f.text("description").into(),
                    auto_init: f.yes("init"),
                    private: f.yes("private"),
                    organization: None,
                };
                self.act(user, now, Action::Create(new))?;
                format!("/{user}/{name}")
            }
            ["organizations", "new"] => {
                let login = f.get("login");
                self.act(
                    user,
                    now,
                    Action::Organization {
                        login: login.into(),
                    },
                )?;
                format!("/{login}")
            }
            ["settings", "profile"] => {
                self.act(
                    user,
                    now,
                    Action::Profile {
                        name: f.get("name").into(),
                        bio: f.text("bio").into(),
                    },
                )?;
                format!("/{user}")
            }
            ["notifications"] => {
                self.act(user, now, Action::Read { thread: None })?;
                "/notifications".into()
            }
            ["gists", ..] => self.gist_form(user, now, path, f)?,
            [owner, name, rest @ ..] => {
                self.repo_form(user, now, &format!("{owner}/{name}"), rest, f)?
            }
            _ => return Err(Error::Missing),
        };
        Ok(location)
    }

    fn gist_form(
        &mut self,
        user: &str,
        now: i64,
        path: &[&str],
        f: &Form,
    ) -> Result<String, Error> {
        Ok(match path {
            ["gists"] => {
                let files = [(f.get("filename").into(), content(f))].into();
                let id = self.act(
                    user,
                    now,
                    Action::Gist {
                        id: None,
                        public: f.yes("public"),
                        description: f.get("description").into(),
                        files,
                    },
                )?;
                format!("/gists/{id:032x}")
            }
            ["gists", id] if f.get("do") == "update" => {
                let g = self
                    .gists
                    .get(*id)
                    .filter(|g| g.deleted.is_none() && g.author.login == user)
                    .ok_or(Error::Missing)?;
                let mut files = g.files.clone();
                *files.get_mut(f.raw("filename")).ok_or(Error::Missing)? = content(f);
                let update = Action::Gist {
                    id: Some(g.id.clone()),
                    description: g.description.clone(),
                    public: g.public,
                    files,
                };
                self.act(user, now, update)?;
                format!("/gists/{id}")
            }
            ["gists", id] if f.get("do") == "delete" => {
                self.act(user, now, Action::DeleteGist { id: (*id).into() })?;
                "/gists".into()
            }
            _ => return Err(Error::Missing),
        })
    }
    fn enter(&mut self, req: &Exchange<'_>, f: &Form, signup: bool) -> Result<Reply, Error> {
        let user = f.get("login");
        let password = f.raw("password");
        let secret = URL_SAFE_NO_PAD.encode(req.visit.random);
        if self.tokens.contains_key(&secret) {
            return Err(Error::Invalid("Supply fresh session bytes"));
        }
        if signup {
            self.act(
                user,
                req.visit.unix_seconds,
                Action::SignUp {
                    password: Some(password.to_owned()),
                },
            )?;
        } else if self.account(user).and_then(|a| a.password.as_deref()) != Some(password) {
            return Err(Error::Invalid("Incorrect username or password."));
        }
        self.act(
            user,
            req.visit.unix_seconds,
            Action::Session {
                secret: secret.clone(),
            },
        )?;
        Ok(Reply::see_other("/".into()).with("Set-Cookie", session("user_session", Some(&secret))))
    }

    fn repo_form(
        &mut self,
        user: &str,
        time: i64,
        name: &str,
        path: &[&str],
        f: &Form,
    ) -> Result<String, Error> {
        let r = self.visible(name, user)?;
        let repo = r.full_name.clone();
        let mut next = format!("/{repo}");
        let change = match path {
            [] if f.get("do") == "fork" => {
                let name = r.names().1.to_owned();
                self.act(
                    user,
                    time,
                    Action::Fork {
                        source: repo,
                        name: name.clone(),
                    },
                )?;
                return Ok(format!("/{user}/{name}"));
            }
            [] if f.get("do") == "star" => Change::Star(!r.stars.contains(user)),
            [] if f.get("do") == "watch" => Change::Watch(!r.watchers.contains(user)),
            ["new" | "edit" | "delete", ..] => file_change(r, path, f)?,
            ["branches"] => {
                let new = r.branch(f.get("from"))?;
                Change::Ref(Update {
                    name: format!("refs/heads/{}", f.get("name")),
                    old: Oid::ZERO,
                    new,
                })
            }
            ["releases"] => Change::Release(Release {
                tag_name: f.get("tag").into(),
                name: f.get("name").into(),
                body: f.text("body").into(),
                ..Release::default()
            }),
            ["issues", "new"] | ["compare"] => {
                let pull = (path == ["compare"]).then(|| branches(r, f));
                let kind = if pull.is_some() { "pull" } else { "issues" };
                next = format!("/{repo}/{kind}/{}", r.issues.len() + 1);
                Change::Open(NewIssue {
                    title: f.get("title").into(),
                    body: f.text("body").into(),
                    pull,
                    ..NewIssue::default()
                })
            }
            [kind @ ("issues" | "pull"), n, ..] => {
                let number = n.parse().map_err(|_| Error::Missing)?;
                next = format!("/{repo}/{kind}/{number}");
                thread_form(r.issue(number).ok_or(Error::Missing)?, f)?
            }
            _ => manage(path, f)?,
        };
        let duplicate_react = matches!(&change, Change::React { add, .. } if *add);
        let missing_unreact = matches!(&change, Change::React { add, .. } if !*add);
        match self.act(user, time, Action::Repository { repo, change }) {
            Ok(_) => Ok(next),
            Err(Error::Conflict) if duplicate_react => Ok(next),
            Err(Error::Missing) if missing_unreact => Ok(next),
            Err(error) => Err(error),
        }
    }
}

fn file_change(r: &Repository, path: &[&str], f: &Form) -> Result<Change, Error> {
    let (branch, file, expected) = match path {
        ["new", rest @ ..] if !rest.is_empty() => (rest.join("/"), f.get("path").into(), None),
        ["edit" | "delete", rest @ ..] => {
            let (_, branch, file) = r.file_ref(rest)?;
            (branch, file, Some(f.get("sha").parse::<Oid>()?))
        }
        _ => return Err(Error::Missing),
    };
    let current = r
        .branch(&branch)
        .ok()
        .map(|tip| r.git.files(tip))
        .transpose()?
        .and_then(|files| files.get(&file).map(|entry| entry.id));
    if current != expected {
        return Err(Error::Conflict);
    }
    let bytes = (path[0] != "delete").then(|| content(f).into_bytes());
    Ok(Change::Commit {
        branch,
        files: [(file, bytes)].into(),
        message: f.get("message").into(),
    })
}

fn branches(r: &Repository, f: &Form) -> Branches {
    let (owner, head) = f
        .get("head")
        .split_once(':')
        .unwrap_or_else(|| (r.names().0, f.get("head")));
    Branches {
        base: f.get("base").into(),
        head: head.into(),
        fork: (owner != r.names().0).then(|| format!("{owner}/{}", r.names().1)),
    }
}

fn content(f: &Form) -> String {
    f.raw("content").replace("\r\n", "\n")
}

fn thread_form(issue: &crate::Issue, f: &Form) -> Result<Change, Error> {
    let number = issue.number;
    let body = f.text("body").to_owned();
    let change = match f.get("do") {
        "close" | "reopen" | "assign" | "label" | "milestone" | "edit" => Change::Edit {
            number,
            fields: edit(issue, f)?,
        },
        "request" => Change::RequestReviews {
            number,
            reviewers: [f.get("login").into()].into(),
        },
        "review" => {
            let event = match f.get("event") {
                "approve" => Decision::Approve,
                "request" => Decision::RequestChanges,
                _ => Decision::Comment,
            };
            Change::Review {
                number,
                body,
                event,
                comments: alloc::vec::Vec::new(),
            }
        }
        "merge" => {
            let method = match f.get("method") {
                "squash" => Merge::Squash,
                "rebase" => Merge::Rebase,
                _ => Merge::Merge,
            };
            Change::Merge {
                number,
                sha: Some(f.get("sha").parse()?),
                method,
                message: None,
            }
        }
        "react" => Change::React {
            number,
            comment: f
                .given("comment")
                .map(str::parse)
                .transpose()
                .map_err(|_| Error::Missing)?,
            content: f.get("reaction").into(),
            add: !f.yes("remove"),
        },
        "delete" | "revise" => Change::EditComment {
            id: f.get("id").parse().map_err(|_| Error::Missing)?,
            body: (f.get("do") == "revise").then(|| f.text("revision").into()),
        },
        "comment" => {
            let line = if let Some(path) = f.given("path") {
                Some(Line {
                    path: path.into(),
                    line: f
                        .get("line")
                        .parse()
                        .map_err(|_| Error::Invalid("Invalid line"))?,
                    left: f.get("side") == "LEFT",
                })
            } else {
                None
            };
            Change::Comment { number, body, line }
        }
        _ => return Err(Error::Missing),
    };
    Ok(change)
}

fn edit(i: &crate::Issue, f: &Form) -> Result<EditIssue, Error> {
    let mut fields = EditIssue::default();
    match f.get("do") {
        "close" | "reopen" => fields.closed = Some(f.get("do") == "close"),
        "edit" => {
            fields.title = Some(f.get("title").into());
            fields.body = Some(f.text("description").into());
        }
        "assign" | "label" => {
            let assign = f.get("do") == "assign";
            let (mut names, name) = if assign {
                (i.assignees.clone(), f.get("assignee"))
            } else {
                (i.labels.clone(), f.get("label"))
            };
            if !names.remove(name) {
                names.insert(name.into());
            }
            if assign {
                fields.assignees = Some(names);
            } else {
                fields.labels = Some(names);
            }
        }
        "milestone" => {
            fields.milestone = Some(f.get("milestone").parse().map_err(|_| Error::Missing)?);
        }
        _ => return Err(Error::Missing),
    }
    Ok(fields)
}

fn manage(path: &[&str], f: &Form) -> Result<Change, Error> {
    Ok(match path {
        ["settings"] if f.get("do") == "protect" => Change::Protect {
            branch: f.get("branch").into(),
            approvals: Some(
                f.get("approvals")
                    .parse()
                    .map_err(|_| Error::Invalid("Invalid count"))?,
            ),
        },
        ["settings"] => {
            let role = match f.get("permission") {
                "Admin" => Some(Role::Admin),
                "Read" => Some(Role::Read),
                "Write" => Some(Role::Write),
                "Remove" => None,
                _ => return Err(Error::Invalid("Invalid permission")),
            };
            Change::Collaborator {
                login: f.get("login").into(),
                role,
            }
        }
        ["labels"] => Change::Label(Label {
            name: f.get("name").into(),
            color: f.get("color").trim_start_matches('#').into(),
            description: f.get("description").into(),
        }),
        ["milestones"] => Change::Milestone(Milestone {
            title: f.get("title").into(),
            description: f.get("description").into(),
            closed: false,
        }),
        _ => return Err(Error::Missing),
    })
}
