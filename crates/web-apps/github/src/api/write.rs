//! Convert a REST write to one action. Read the result from the new state.

use super::{created, empty, number, release, show::milestone};
use crate::web::Exchange;
use crate::{
    Action, Branches, Change, Credential, EditIssue, Error, GitHub, Issue, Line, NewIssue,
    NewRepository, Repository, Role, Scope,
    git::{Oid, Update},
};
use alloc::{borrow::ToOwned, collections::BTreeSet, format, string::String};
use base64::{Engine, engine::general_purpose::STANDARD};
use fictionet_web_app_common::Form;
use fictionet_web_app_common::reply::{Reply, Respond};
use serde::de::DeserializeOwned;
use serde_json::{Value, json};

pub(super) fn field<'a>(v: &'a Value, key: &str) -> Result<&'a str, Error> {
    v[key]
        .as_str()
        .ok_or(Error::Invalid("Missing required field"))
}

fn optional<'a>(v: &'a Value, key: &str) -> &'a str {
    v[key].as_str().unwrap_or_default()
}

pub(super) fn parse<T: DeserializeOwned>(value: &Value) -> Result<T, Error> {
    serde_json::from_value(value.clone()).map_err(|_| Error::Invalid("Invalid field"))
}

fn set(v: &Value, key: &str) -> Result<BTreeSet<String>, Error> {
    if v.get(key).is_none() {
        return Ok(BTreeSet::new());
    }
    v[key]
        .as_array()
        .ok_or(Error::Invalid("Expected an array"))?
        .iter()
        .map(|item| {
            item.as_str()
                .or_else(|| item["name"].as_str())
                .map(ToOwned::to_owned)
                .ok_or(Error::Invalid("Expected a name"))
        })
        .collect()
}

impl GitHub {
    pub(super) fn write(
        &mut self,
        req: &Exchange<'_>,
        path: &[&str],
        v: &Value,
        who: &Credential,
    ) -> Result<Reply, Error> {
        let user = &who.user;
        let time = req.visit.unix_seconds;
        match (req.head.method, path) {
            ("POST", ["user", "repos"] | ["orgs", _, "repos"]) => {
                self.create_from_request(user, time, path, v, who)
            }
            ("PATCH", ["user"]) => {
                let account = self.account(user).ok_or(Error::Missing)?;
                let action = Action::Profile {
                    name: v["name"].as_str().unwrap_or(&account.name).into(),
                    bio: v["bio"].as_str().unwrap_or(&account.bio).into(),
                };
                self.act(user, time, action)?;
                Ok(Reply::json(&self.user_json(user)))
            }
            ("PUT" | "DELETE", ["user", "starred", owner, name]) => {
                let repo = format!("{owner}/{name}");
                if !who.may_read(self.visible(&repo, user)?) {
                    return Err(Error::Missing);
                }
                self.act(
                    user,
                    time,
                    Action::Repository {
                        repo,
                        change: Change::Star(req.head.method == "PUT"),
                    },
                )?;
                Ok(empty())
            }
            ("POST", ["repos", owner, short, "forks"]) => {
                let name = v["name"].as_str().unwrap_or(short);
                self.act(
                    user,
                    time,
                    Action::Fork {
                        source: format!("{owner}/{short}"),
                        name: name.into(),
                    },
                )?;
                let fork = self.visible(&format!("{user}/{name}"), user)?;
                Ok(Reply::json(&self.repo_json(fork, user)).status(202))
            }
            ("POST", ["repos", owner, name, "issues" | "pulls", .., "reactions"])
            | ("DELETE", ["repos", owner, name, "issues" | "pulls", .., "reactions", _]) => {
                self.react(req, user, &format!("{owner}/{name}"), &path[3..], v)
            }
            (_, ["repos", owner, name, tail @ ..]) => {
                self.repo_write(req, &format!("{owner}/{name}"), tail, v, user)
            }
            ("PUT", ["notifications"]) | ("PATCH", ["notifications", "threads", _]) => {
                self.read_notifications(user, time, path)
            }
            ("POST", ["gists"]) | ("PATCH", ["gists", _]) => {
                self.save_gist(user, time, path.get(1).copied(), v)
            }
            ("DELETE", ["gists", id]) => {
                self.act(user, time, Action::DeleteGist { id: (*id).into() })?;
                Ok(empty())
            }
            _ => Err(Error::Missing),
        }
    }

    fn read_notifications(&mut self, user: &str, time: i64, path: &[&str]) -> Result<Reply, Error> {
        let thread = path
            .get(2)
            .map(|n| number(n).map(|n| n as u64))
            .transpose()?;
        self.act(user, time, Action::Read { thread })?;
        Ok(if thread.is_some() {
            empty().status(205)
        } else {
            empty()
        })
    }

    fn create_from_request(
        &mut self,
        user: &str,
        time: i64,
        path: &[&str],
        v: &Value,
        who: &Credential,
    ) -> Result<Reply, Error> {
        let name = field(v, "name")?;
        let org = if path.len() == 3 { Some(path[1]) } else { None };
        let private = v["private"].as_bool().unwrap_or(false) || v["visibility"] == "private";
        if private && !who.has(Scope::Repo) {
            return Err(Error::Forbidden);
        }
        let new = NewRepository {
            name: name.into(),
            organization: org.map(ToOwned::to_owned),
            private,
            description: optional(v, "description").into(),
            auto_init: v["auto_init"] == true,
        };
        self.act(user, time, Action::Create(new))?;
        let repo = self.visible(&format!("{}/{name}", org.unwrap_or(user)), user)?;
        Ok(created(&self.repo_json(repo, user)))
    }
    fn save_gist(
        &mut self,
        user: &str,
        time: i64,
        id: Option<&str>,
        v: &Value,
    ) -> Result<Reply, Error> {
        let old = id.and_then(|id| self.gists.get(id));
        let public = old.map_or(v["public"] == true, |g| g.public);
        let description = v["description"]
            .as_str()
            .or_else(|| old.map(|g| g.description.as_str()))
            .unwrap_or_default()
            .into();
        let mut files = old.map(|g| g.files.clone()).unwrap_or_default();
        if let Some(values) = v["files"].as_object() {
            for (name, file) in values {
                if file.is_null() {
                    files.remove(name);
                } else {
                    let target = file["filename"].as_str().unwrap_or(name);
                    let old = files.remove(name);
                    let text = match file.get("content") {
                        Some(_) => field(file, "content")?.into(),
                        None => old.ok_or(Error::Invalid("Missing gist content"))?,
                    };
                    if files.insert(target.into(), text).is_some() {
                        return Err(Error::Conflict);
                    }
                }
            }
        }
        let event = self.act(
            user,
            time,
            Action::Gist {
                id: id.map(ToOwned::to_owned),
                public,
                description,
                files,
            },
        )?;
        let key = id.map_or_else(|| format!("{event:032x}"), ToOwned::to_owned);
        let value = self.gist_json(self.gists.get(&key).ok_or(Error::Missing)?);
        Ok(if id.is_none() {
            created(&value)
        } else {
            Reply::json(&value)
        })
    }

    fn repo_write(
        &mut self,
        req: &Exchange<'_>,
        name: &str,
        path: &[&str],
        v: &Value,
        user: &str,
    ) -> Result<Reply, Error> {
        let r = self.visible(name, user)?;
        let method = req.head.method;
        let change = match (method, path) {
            ("POST", ["labels"]) => Change::Label(parse(v)?),
            ("POST", ["milestones"]) => Change::Milestone(crate::Milestone {
                title: field(v, "title")?.into(),
                description: optional(v, "description").into(),
                closed: v["state"] == "closed",
            }),
            ("POST", ["releases"]) if v["draft"] == true => {
                return Err(Error::Invalid("Draft releases are not supported"));
            }
            ("POST", ["releases"]) => Change::Release(crate::Release {
                tag_name: field(v, "tag_name")?.into(),
                target_commitish: optional(v, "target_commitish").into(),
                name: optional(v, "name").into(),
                body: optional(v, "body").into(),
                prerelease: v["prerelease"] == true,
            }),
            ("POST", ["git", kind @ ("blobs" | "trees" | "commits" | "tags")]) => {
                return self.write_object(user, req.visit.unix_seconds, name, kind, v);
            }
            ("POST", ["git", "refs"]) => Change::Ref(Update {
                name: field(v, "ref")?.into(),
                old: Oid::ZERO,
                new: parse(&v["sha"])?,
            }),
            ("PATCH" | "DELETE", ["git", "refs", parts @ ..]) => {
                move_ref(r, method, &parts.join("/"), v)?
            }
            ("PUT" | "DELETE", ["contents", parts @ ..]) => {
                return self.file_write(req, name, user, &parts.join("/"), v);
            }
            ("POST", [kind @ ("issues" | "pulls")]) => Change::Open(open(r, v, *kind == "pulls")?),
            ("PATCH" | "DELETE", [kind @ ("issues" | "pulls"), "comments", id]) => {
                let id = number(id)? as u64;
                r.find_comment(id, *kind == "pulls")?;
                Change::EditComment {
                    id,
                    body: if method == "DELETE" {
                        None
                    } else {
                        Some(field(v, "body")?.into())
                    },
                }
            }
            (_, [kind @ ("issues" | "pulls"), n, rest @ ..]) => {
                let issue = r
                    .issue(number(n)?)
                    .filter(|i| *kind == "issues" || i.pull.is_some())
                    .ok_or(Error::Missing)?;
                discussion(method, issue, *kind == "pulls", rest, v)?
            }
            _ => settings(method, path, v)?,
        };
        let action = Action::Repository {
            repo: name.into(),
            change: change.clone(),
        };
        self.act(user, req.visit.unix_seconds, action)?;
        if method == "DELETE" {
            return Ok(empty());
        }
        self.result(self.visible(name, user)?, &change, path, user)
    }

    fn file_write(
        &mut self,
        req: &Exchange<'_>,
        name: &str,
        user: &str,
        path: &str,
        v: &Value,
    ) -> Result<Reply, Error> {
        let repo = self.visible(name, user)?;
        let branch = v["branch"]
            .as_str()
            .unwrap_or(&repo.default_branch)
            .to_owned();
        let previous = repo
            .branch(&branch)
            .ok()
            .map(|tip| repo.git.files(tip))
            .transpose()?
            .and_then(|f| f.get(path).copied());
        if previous.map(|file| file.id) != v.get("sha").map(parse).transpose()? {
            return Err(Error::Conflict);
        }
        let delete = req.head.method == "DELETE";
        let data = if delete {
            None
        } else {
            Some(
                STANDARD
                    .decode(field(v, "content")?.replace(['\n', '\r'], ""))
                    .map_err(|_| Error::Invalid("Invalid base64"))?,
            )
        };
        let change = Change::Commit {
            branch: branch.clone(),
            files: [(path.into(), data)].into(),
            message: field(v, "message")?.into(),
        };
        self.act(
            user,
            req.visit.unix_seconds,
            Action::Repository {
                repo: name.into(),
                change,
            },
        )?;
        let repo = self.visible(name, user)?;
        let commit = repo.commit_json(repo.branch(&branch)?)?;
        let mut detail = commit["commit"].clone();
        for key in ["sha", "parents", "html_url"] {
            detail[key] = commit[key].clone();
        }
        let content = if delete {
            Value::Null
        } else {
            repo.contents(&branch, path)?
        };
        let value = json!({"commit":detail,"content":content});
        Ok(if previous.is_none() {
            created(&value)
        } else {
            Reply::json(&value)
        })
    }

    fn result(
        &self,
        r: &Repository,
        change: &Change,
        path: &[&str],
        user: &str,
    ) -> Result<Reply, Error> {
        let issue = |n| r.issue(n).ok_or(Error::Missing);
        let reply = match change {
            Change::Open(new) => {
                created(&self.issue_json(r, issue(r.issues.len())?, new.pull.is_some()))
            }
            Change::Edit { number, .. } => {
                let i = issue(*number)?;
                let value = self.issue_json(r, i, path[0] == "pulls");
                Reply::json(if path.last() == Some(&"labels") {
                    &value["labels"]
                } else {
                    &value
                })
            }
            Change::Comment { number, .. } => {
                let i = issue(*number)?;
                created(&self.comment_json(r, i, i.comments.last().ok_or(Error::Missing)?))
            }
            Change::EditComment { id, .. } => {
                let (i, c) = r.find_comment(*id, path[0] == "pulls")?;
                Reply::json(&self.comment_json(r, i, c))
            }
            Change::Review { number, .. } => {
                let i = issue(*number)?;
                let review = i
                    .pull
                    .as_ref()
                    .and_then(|p| p.reviews.last())
                    .ok_or(Error::Missing)?;
                Reply::json(&self.review_json(r, i, review))
            }
            Change::Merge { number, .. } => {
                let sha = issue(*number)?.pull.as_ref().and_then(|p| p.merged);
                Reply::json(
                    &json!({"sha":sha,"merged":true,"message":"Pull Request successfully merged"}),
                )
            }
            Change::RequestReviews { number, .. } => {
                created(&self.issue_json(r, issue(*number)?, true))
            }
            Change::Watch(true) | Change::Protect { .. } => {
                Reply::json(&self.repo_read(r, user, path, &Form::default())?)
            }
            Change::Ref(u) => {
                let value = r.ref_json(&u.name)?;
                if u.old == Oid::ZERO {
                    created(&value)
                } else {
                    Reply::json(&value)
                }
            }
            Change::Hook { url, events } => created(
                &json!({"name":"web","events":events,"active":true,"config":{"url":url,"content_type":"json"},"id":r.hooks.keys().position(|k|k==url).map(|n|n+1)}),
            ),
            Change::Label(label) => created(&json!(label)),
            Change::Milestone(_) => created(&milestone(r, r.milestones.len())),
            Change::Release(_) => created(&release(r, r.releases.len())?),
            _ => empty(),
        };
        Ok(reply)
    }
}

fn move_ref(repo: &Repository, method: &str, short: &str, v: &Value) -> Result<Change, Error> {
    let name = format!("refs/{short}");
    let old = *repo.git.refs().get(&name).ok_or(Error::Missing)?;
    let new = if method == "DELETE" {
        Oid::ZERO
    } else {
        parse(&v["sha"])?
    };
    if method != "DELETE" && v["force"] != true && !repo.git.history(new)?.contains(&old) {
        return Err(Error::Invalid("Update is not a fast forward"));
    }
    Ok(Change::Ref(Update { name, old, new }))
}

fn open(r: &Repository, v: &Value, pull: bool) -> Result<NewIssue, Error> {
    let branches = if pull {
        let head = field(v, "head")?;
        let (owner, head) = head.split_once(':').unwrap_or_else(|| (r.names().0, head));
        let fork = (owner != r.names().0).then(|| {
            format!(
                "{owner}/{}",
                v["head_repo"].as_str().unwrap_or_else(|| r.names().1)
            )
        });
        Some(Branches {
            base: field(v, "base")?.into(),
            head: head.into(),
            fork,
        })
    } else {
        None
    };
    let mut assignees = set(v, "assignees")?;
    if let Some(u) = v["assignee"].as_str() {
        assignees.insert(u.into());
    }
    Ok(NewIssue {
        title: field(v, "title")?.into(),
        body: optional(v, "body").into(),
        pull: branches,
        draft: v["draft"] == true,
        labels: set(v, "labels")?,
        assignees,
        milestone: v["milestone"].as_u64().map(|n| n as usize),
    })
}

fn discussion(
    method: &str,
    i: &Issue,
    pull: bool,
    path: &[&str],
    v: &Value,
) -> Result<Change, Error> {
    let number = i.number;
    let change = match (method, path) {
        ("PATCH", []) => {
            let fields = edit_fields(v)?;
            Change::Edit { number, fields }
        }
        ("POST", ["comments"]) => {
            let line = review_line(i, v, pull)?;
            Change::Comment {
                number,
                body: field(v, "body")?.into(),
                line,
            }
        }
        ("POST" | "PUT", ["labels"]) => {
            let mut labels = set(v, "labels")?;
            if method == "POST" {
                labels.extend(i.labels.iter().cloned());
            }
            Change::Edit {
                number,
                fields: EditIssue {
                    labels: Some(labels),
                    ..EditIssue::default()
                },
            }
        }
        ("POST", ["reviews"]) if pull => submitted_review(i, v)?,
        ("POST", ["requested_reviewers"]) if pull => Change::RequestReviews {
            number,
            reviewers: set(v, "reviewers")?,
        },
        ("PUT", ["merge"]) if pull => Change::Merge {
            number,
            method: v
                .get("merge_method")
                .map(parse)
                .transpose()?
                .unwrap_or_default(),
            sha: v.get("sha").map(parse).transpose()?,
            message: v["commit_title"]
                .as_str()
                .or_else(|| v["commit_message"].as_str())
                .map(ToOwned::to_owned),
        },
        _ => return Err(Error::Missing),
    };
    Ok(change)
}

fn settings(method: &str, path: &[&str], v: &Value) -> Result<Change, Error> {
    Ok(match (method, path) {
        ("DELETE", []) => Change::Delete,
        ("PUT" | "DELETE", ["subscription"]) => {
            Change::Watch(method == "PUT" && v["subscribed"] != false)
        }
        ("PUT" | "DELETE", ["collaborators", login]) => {
            let role = match optional(v, "permission") {
                "pull" => Role::Read,
                "triage" => Role::Triage,
                "push" | "" => Role::Write,
                "maintain" => Role::Maintain,
                "admin" => Role::Admin,
                _ => return Err(Error::Invalid("Invalid permission")),
            };
            Change::Collaborator {
                login: (*login).into(),
                role: (method == "PUT").then_some(role),
            }
        }
        ("PUT" | "DELETE", ["branches", branch, "protection"]) => {
            let count = v["required_pull_request_reviews"]["required_approving_review_count"]
                .as_u64()
                .unwrap_or(0);
            let count = u8::try_from(count).map_err(|_| Error::Invalid("Invalid count"))?;
            Change::Protect {
                branch: (*branch).into(),
                approvals: (method == "PUT").then_some(count),
            }
        }
        ("POST", ["hooks"]) => {
            let url = field(&v["config"], "url")?.into();
            let events = if v.get("events").is_none() {
                ["push".into()].into()
            } else {
                set(v, "events")?
            };
            if events.is_empty() || v["active"] == false || v["config"].get("secret").is_some() {
                return Err(Error::Invalid("Expected an active unsigned hook"));
            }
            Change::Hook { url, events }
        }
        _ => return Err(Error::Missing),
    })
}

fn edit_fields(v: &Value) -> Result<EditIssue, Error> {
    Ok(EditIssue {
        title: v["title"].as_str().map(ToOwned::to_owned),
        body: v["body"].as_str().map(ToOwned::to_owned),
        closed: match v["state"].as_str() {
            Some("open") => Some(false),
            Some("closed") => Some(true),
            None => None,
            _ => return Err(Error::Invalid("Invalid state")),
        },
        milestone: v
            .get("milestone")
            .map(|m| m.as_u64().unwrap_or_default() as usize),
        labels: v.get("labels").map(|_| set(v, "labels")).transpose()?,
        assignees: v
            .get("assignees")
            .map(|_| set(v, "assignees"))
            .transpose()?,
        draft: None,
    })
}

fn review_line(i: &Issue, v: &Value, pull: bool) -> Result<Option<Line>, Error> {
    if pull {
        check_commit(i, v)?;
        Ok(Some(line(v)?))
    } else {
        Ok(None)
    }
}

fn line(v: &Value) -> Result<Line, Error> {
    let left = match v.get("side").map(Value::as_str) {
        None | Some(Some("RIGHT")) => false,
        Some(Some("LEFT")) => true,
        _ => return Err(Error::Invalid("Invalid side")),
    };
    Ok(Line {
        path: field(v, "path")?.into(),
        line: parse(&v["line"])?,
        left,
    })
}

fn check_commit(i: &Issue, v: &Value) -> Result<(), Error> {
    let pr = i.pull.as_ref().ok_or(Error::Missing)?;
    if v.get("commit_id")
        .map(parse::<Oid>)
        .transpose()?
        .is_some_and(|id| id != pr.head)
    {
        return Err(Error::Invalid("Invalid commit"));
    }
    Ok(())
}

fn submitted_review(i: &Issue, v: &Value) -> Result<Change, Error> {
    check_commit(i, v)?;
    let mut comments = alloc::vec::Vec::new();
    if let Some(notes) = v.get("comments") {
        for note in notes
            .as_array()
            .ok_or(Error::Invalid("Expected comments"))?
        {
            comments.push(crate::ReviewComment {
                body: field(note, "body")?.into(),
                line: line(note)?,
            });
        }
    }
    Ok(Change::Review {
        number: i.number,
        event: parse(&v["event"])?,
        body: optional(v, "body").into(),
        comments,
    })
}
