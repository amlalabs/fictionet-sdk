//! GET and HEAD.

use super::{
    number, release,
    show::{date, milestone, permission},
};
use crate::{Credential, Error, GitHub, Issue, Repository, Role, Scope};
use alloc::{
    format,
    string::{String, ToString},
    vec::Vec,
};
use fictionet_web_app_common::Form;
use serde_json::{Value, json};

impl GitHub {
    pub(super) fn read(&self, who: &Credential, path: &[&str], q: &Form) -> Result<Value, Error> {
        let user = who.user.as_str();
        if user.is_empty() && matches!(path, ["user" | "notifications", ..]) {
            return Err(Error::Unauthorized);
        }
        let visible = |r: &&Repository| who.may_read(r) && self.role(r, user).is_some();
        let repos = || self.repositories().filter(visible);
        let result = match path {
            ["user"] => self.user_json(user),
            ["users" | "orgs", login] if self.account(login).is_some() => self.user_json(login),
            ["user", "repos"] => repos()
                .filter(|r| self.affiliated(r, user))
                .map(|r| self.repo_json(r, user))
                .collect(),
            ["users" | "orgs", login, "repos"] => repos()
                .filter(|r| r.names().0.eq_ignore_ascii_case(login))
                .map(|r| self.repo_json(r, user))
                .collect(),
            ["orgs", org, "members"] => self
                .account(org)
                .ok_or(Error::Missing)?
                .members
                .keys()
                .map(|u| self.user_json(u))
                .collect(),
            ["user", "orgs"] => self
                .accounts
                .values()
                .filter(|a| a.members.contains_key(user))
                .map(|a| self.user_json(&a.login))
                .collect(),
            ["user", kind @ ("starred" | "subscriptions")] => repos()
                .filter(|r| {
                    if *kind == "starred" {
                        r.stars.contains(user)
                    } else {
                        r.watchers.contains(user)
                    }
                })
                .map(|r| self.repo_json(r, user))
                .collect(),
            ["user", "starred", owner, name] => {
                let r = self.visible(&format!("{owner}/{name}"), user)?;
                if !who.may_read(r) || !r.stars.contains(user) {
                    return Err(Error::Missing);
                }
                Value::Null
            }
            ["repos", owner, name, rest @ ..] => {
                let r = self.visible(&format!("{owner}/{name}"), user)?;
                self.repo_read(r, user, rest, q)?
            }
            ["notifications"] => self.inbox_json(who, q.yes("all")),
            ["gists", ..] | ["users", _, "gists"] => self.gist_read(who, path)?,
            ["search", kind] => self.search(who, kind, q.get("q"))?,
            _ => return Err(Error::Missing),
        };
        Ok(result)
    }

    fn affiliated(&self, r: &Repository, user: &str) -> bool {
        let owner = r.names().0;
        owner == user
            || r.collaborators.contains_key(user)
            || self
                .account(owner)
                .is_some_and(|a| a.members.contains_key(user))
    }

    fn inbox_json(&self, who: &Credential, all: bool) -> Value {
        let mut items = Vec::new();
        for n in self
            .notifications
            .iter()
            .filter(|n| n.user == who.user && (n.read.is_none() || all))
        {
            let Some(repo) = self
                .visible(&n.repo, &who.user)
                .ok()
                .filter(|r| r.id == n.repository_id && who.may_read(r))
            else {
                continue;
            };
            let Some(issue) = repo.issue(n.number) else {
                continue;
            };
            let kind = if issue.pull.is_some() {
                "PullRequest"
            } else {
                "Issue"
            };
            let subject = self.issue_json(repo, issue, issue.pull.is_some());
            let item = json!({
                "id":n.id.to_string(), "reason":n.reason, "unread":n.read.is_none(),
                "updated_at":date(n.updated), "last_read_at":n.read.map(date),
                "repository":self.repo_json(repo,&who.user),
                "subject":{"type":kind,"title":issue.title,"url":subject["url"]},
                "url":format!("https://api.github.com/notifications/threads/{}",n.id)
            });
            items.push((n.updated, item));
        }
        items.sort_by_key(|(time, _)| core::cmp::Reverse(*time));
        items.into_iter().map(|(_, item)| item).collect()
    }

    pub(super) fn repo_read(
        &self,
        r: &Repository,
        user: &str,
        path: &[&str],
        q: &Form,
    ) -> Result<Value, Error> {
        let result = match path {
            [] => self.repo_json(r, user),
            ["forks"] => self
                .repositories()
                .filter(|f| f.parent.as_ref() == Some(&r.full_name) && self.role(f, user).is_some())
                .map(|f| self.repo_json(f, user))
                .collect(),
            ["collaborators"] => self
                .accounts
                .values()
                .filter(|a| a.members.is_empty() && self.affiliated(r, &a.login))
                .map(|a| {
                    let mut value = self.user_json(&a.login);
                    value["permissions"] = permission(self.role(r, &a.login));
                    value
                })
                .collect(),
            ["collaborators", u]
                if self
                    .account(u)
                    .is_some_and(|a| self.affiliated(r, &a.login)) =>
            {
                Value::Null
            }
            ["collaborators", u, "permission"] => {
                let role = self.role(r, u);
                let name = match role {
                    Some(Role::Admin) => "admin",
                    Some(Role::Write | Role::Maintain) => "write",
                    Some(_) => "read",
                    None => "none",
                };
                json!({"permission":name,"user":self.user_json(u),"role_name":role})
            }
            ["stargazers"] => r.stars.iter().map(|u| self.user_json(u)).collect(),
            ["subscribers"] => r.watchers.iter().map(|u| self.user_json(u)).collect(),
            ["subscription"] if r.watchers.contains(user) => {
                let url = format!("https://api.github.com/repos/{}", r.full_name);
                json!({"subscribed":true,"ignored":false,"repository_url":url})
            }
            ["hooks"] if self.role(r, user) == Some(Role::Admin) => hooks(r),
            ["labels"] => r.labels.values().map(|l| json!(l)).collect(),
            ["labels", name] => json!(r.labels.get(*name).ok_or(Error::Missing)?),
            ["milestones"] => (1..=r.milestones.len()).map(|n| milestone(r, n)).collect(),
            ["milestones", n] if number(n)? <= r.milestones.len() => milestone(r, number(n)?),
            [kind @ ("issues" | "pulls")] => self.issue_list(r, kind, q),
            [target @ .., "reactions"] if matches!(target.first(), Some(&"issues" | &"pulls")) => {
                self.reactions(r, target, q.given("content"))?
            }
            [kind @ ("issues" | "pulls"), "comments", id] => {
                let (i, c) = r.find_comment(number(id)? as u64, *kind == "pulls")?;
                self.comment_json(r, i, c)
            }
            [kind @ ("issues" | "pulls"), n, rest @ ..] => {
                let i = r
                    .issue(number(n)?)
                    .filter(|i| *kind == "issues" || i.pull.is_some())
                    .ok_or(Error::Missing)?;
                self.discussion_read(r, i, *kind == "pulls", rest)?
            }
            _ => code_read(r, path, q)?,
        };
        Ok(result)
    }

    fn issue_list(&self, r: &Repository, kind: &str, q: &Form) -> Value {
        let mut issues: Vec<_> = r.issues.iter().filter(|i| filter(r, i, kind, q)).collect();
        match q.get("sort") {
            "updated" => issues.sort_by_key(|i| i.updated),
            "comments" => {
                issues.sort_by_key(|i| i.comments.iter().filter(|c| c.deleted.is_none()).count());
            }
            _ => {}
        }
        if q.get("direction") != "asc" {
            issues.reverse();
        }
        issues
            .into_iter()
            .map(|i| self.issue_json(r, i, kind == "pulls"))
            .collect()
    }

    fn discussion_read(
        &self,
        r: &Repository,
        i: &Issue,
        pull: bool,
        rest: &[&str],
    ) -> Result<Value, Error> {
        let pr = || i.pull.as_ref().filter(|_| pull).ok_or(Error::Missing);
        let value = match rest {
            [] => self.issue_json(r, i, pull),
            ["comments"] => i
                .comments
                .iter()
                .filter(|c| c.deleted.is_none() && c.line.is_some() == pull)
                .map(|c| self.comment_json(r, i, c))
                .collect(),
            ["labels"] => i
                .labels
                .iter()
                .filter_map(|s| r.labels.get(s))
                .map(|l| json!(l))
                .collect(),
            ["reviews"] => pr()?
                .reviews
                .iter()
                .map(|review| self.review_json(r, i, review))
                .collect(),
            ["reviews", id, "comments"] => {
                let id = number(id)? as u64;
                if !pr()?.reviews.iter().any(|v| v.id == id) {
                    return Err(Error::Missing);
                }
                i.comments
                    .iter()
                    .filter(|c| c.review == Some(id) && c.deleted.is_none())
                    .map(|c| self.comment_json(r, i, c))
                    .collect()
            }
            ["reviews", id] => {
                let id = number(id)? as u64;
                let review = pr()?
                    .reviews
                    .iter()
                    .find(|v| v.id == id)
                    .ok_or(Error::Missing)?;
                self.review_json(r, i, review)
            }
            ["requested_reviewers"] => {
                let users: Vec<_> = pr()?.requested.iter().map(|u| self.user_json(u)).collect();
                json!({"users":users,"teams":[]})
            }
            ["commits"] => pr()?
                .commits(&r.git)?
                .into_iter()
                .map(|id| r.commit_json(id))
                .collect::<Result<_, _>>()?,
            ["files"] => Value::Array(super::code::changes(&r.git, pr()?)?),
            ["merge"] if pr()?.merged.is_some() => Value::Null,
            _ => return Err(Error::Missing),
        };
        Ok(value)
    }

    pub(crate) fn search(&self, who: &Credential, kind: &str, query: &str) -> Result<Value, Error> {
        if query.is_empty() {
            return Err(Error::Invalid("Missing search query"));
        }
        let query = query.to_lowercase();
        let words = || query.split_whitespace();
        let matches = |s: &str| {
            words()
                .filter(|w| !w.contains(':'))
                .all(|w| s.to_lowercase().contains(w))
        };
        let mut items = Vec::new();
        if kind == "users" {
            items.extend(
                self.accounts
                    .values()
                    .filter(|a| matches(&format!("{} {} {}", a.login, a.name, a.bio)))
                    .map(|a| self.user_json(&a.login)),
            );
        }
        for r in self
            .repositories()
            .filter(|r| who.may_read(r) && self.role(r, &who.user).is_some())
        {
            if words().any(|w| {
                w.strip_prefix("repo:")
                    .is_some_and(|name| !r.full_name.eq_ignore_ascii_case(name))
            }) {
                continue;
            }
            match kind {
                "repositories" if matches(&format!("{} {}", r.full_name, r.description)) => {
                    items.push(self.repo_json(r, &who.user));
                }
                "issues" => {
                    for i in &r.issues {
                        if matches_issue(i, &query, matches) {
                            items.push(self.issue_json(r, i, false));
                        }
                    }
                }
                "code" => {
                    if who.user.is_empty() {
                        return Err(Error::Unauthorized);
                    }
                    let Ok(tip) = r.branch(&r.default_branch) else {
                        continue;
                    };
                    for (path, file) in r.git.files(tip)? {
                        if let Some(o) = r.git.object(file.id)
                            && matches(&format!("{path} {}", String::from_utf8_lossy(&o.data)))
                        {
                            let encoded = path
                                .split('/')
                                .map(fictionet_web_app_common::encode)
                                .collect::<Vec<_>>()
                                .join("/");
                            items.push(json!({"name":path.rsplit('/').next(),"path":path,"sha":file.id,"repository":self.repo_json(r,&who.user),
                                "html_url":format!("https://github.com/{}/blob/{tip}/{encoded}",r.full_name)}));
                        }
                    }
                }
                _ => {}
            }
        }
        if !matches!(kind, "repositories" | "issues" | "users" | "code") {
            return Err(Error::Missing);
        }
        Ok(json!({"total_count":items.len(),"incomplete_results":false,"items":items}))
    }
}

fn filter(repo: &Repository, i: &Issue, kind: &str, q: &Form) -> bool {
    if kind == "pulls" && i.pull.is_none() {
        return false;
    }
    let state = match q.get("state") {
        "all" => true,
        "closed" => i.closed.is_some(),
        _ => i.closed.is_none(),
    };
    state
        && q.given("labels")
            .is_none_or(|s| s.split(',').all(|l| i.labels.contains(l)))
        && q.given("creator")
            .is_none_or(|u| u.eq_ignore_ascii_case(&i.author.login))
        && q.given("assignee")
            .is_none_or(|u| i.assignees.iter().any(|a| a.eq_ignore_ascii_case(u)))
        && q.given("base")
            .is_none_or(|b| i.pull.as_ref().is_some_and(|p| p.branches.base == b))
        && q.given("head").is_none_or(|h| {
            i.pull.as_ref().is_some_and(|p| {
                let Some((owner, branch)) = h.split_once(':') else {
                    return p.branches.head == h;
                };
                let source = p.branches.fork.as_deref().unwrap_or(&repo.full_name);
                p.branches.head == branch
                    && source
                        .split_once('/')
                        .is_some_and(|(name, _)| name.eq_ignore_ascii_case(owner))
            })
        })
}

impl Repository {
    pub(crate) fn find_comment(
        &self,
        id: u64,
        line: bool,
    ) -> Result<(&Issue, &crate::Comment), Error> {
        self.issues
            .iter()
            .find_map(|i| {
                i.comments
                    .iter()
                    .find(|c| c.id == id && c.deleted.is_none() && c.line.is_some() == line)
                    .map(|c| (i, c))
            })
            .ok_or(Error::Missing)
    }
}

fn code_read(r: &Repository, path: &[&str], q: &Form) -> Result<Value, Error> {
    let tip = |name: &str| r.git.resolve(name).ok_or(Error::Missing);
    let value = match path {
        ["branches"] => r
            .git
            .refs()
            .keys()
            .filter_map(|s| s.strip_prefix("refs/heads/"))
            .map(|b| r.branch_json(b))
            .collect::<Result<_, _>>()?,
        ["branches", branch, "protection"] => {
            json!({"required_pull_request_reviews":{"required_approving_review_count":r.protected.get(*branch).ok_or(Error::Missing)?}})
        }
        ["branches", rest @ ..] => r.branch_json(&rest.join("/"))?,
        ["tags"] => r
            .git
            .refs()
            .keys()
            .filter_map(|s| s.strip_prefix("refs/tags/"))
            .map(|name| json!({"name":name,"commit":{"sha":r.git.resolve(name)}}))
            .collect(),
        ["releases"] => (1..=r.releases.len())
            .rev()
            .map(|n| release(r, n))
            .collect::<Result<_, _>>()?,
        ["releases", "latest"] => release(
            r,
            r.releases
                .iter()
                .rposition(|v| !v.prerelease)
                .ok_or(Error::Missing)?
                + 1,
        )?,
        ["releases", "tags", tag] => release(
            r,
            r.releases
                .iter()
                .position(|v| v.tag_name == *tag)
                .ok_or(Error::Missing)?
                + 1,
        )?,
        ["releases", n] => release(r, number(n)?)?,
        ["git", kind @ ("blobs" | "trees" | "commits" | "tags"), sha] => {
            r.git_json(kind, sha.parse()?, q.0.contains_key("recursive"))?
        }
        ["git", "ref" | "refs", rest @ ..] => r.ref_json(&format!("refs/{}", rest.join("/")))?,
        ["commits"] => r
            .git
            .history(tip(q.given("sha").unwrap_or(&r.default_branch))?)?
            .into_iter()
            .map(|id| r.commit_json(id))
            .collect::<Result<_, _>>()?,
        ["commits", name] => r.commit_detail(tip(name)?)?,
        ["contents", parts @ ..] => r.contents(
            q.given("ref").unwrap_or(&r.default_branch),
            &parts.join("/"),
        )?,
        ["readme"] => r.contents(q.given("ref").unwrap_or(&r.default_branch), "README.md")?,
        _ => return Err(Error::Missing),
    };
    Ok(value)
}

fn matches_issue(i: &Issue, query: &str, matches: impl Fn(&str) -> bool) -> bool {
    let skip = query.split_whitespace().any(|w| match w {
        "is:pr" | "type:pr" => i.pull.is_none(),
        "is:issue" | "type:issue" => i.pull.is_some(),
        "is:open" | "state:open" => i.closed.is_some(),
        "is:closed" | "state:closed" => i.closed.is_none(),
        _ => false,
    });
    let comments = i
        .comments
        .iter()
        .filter(|c| c.deleted.is_none())
        .map(|c| c.body.as_str())
        .collect::<Vec<_>>()
        .join(" ");
    !skip && matches(&format!("{} {} {comments}", i.title, i.body))
}

fn hooks(r: &Repository) -> Value {
    r.hooks
        .iter()
        .enumerate()
        .map(|(i, (url, events))| {
            let config = json!({"url":url,"content_type":"json"});
            json!({"id":i+1,"name":"web","active":true,"events":events,"config":config})
        })
        .collect()
}

impl GitHub {
    fn gist_read(&self, who: &Credential, path: &[&str]) -> Result<Value, Error> {
        let user = who.user.as_str();
        Ok(match path {
            ["gists"] | ["gists", "public"] | ["users", _, "gists"] => self
                .gists()
                .filter(|g| g.deleted.is_none())
                .filter(|g| match path {
                    ["users", owner, "gists"] => {
                        g.public && g.author.login.eq_ignore_ascii_case(owner)
                    }
                    ["gists"] if !user.is_empty() => {
                        g.author.login == user && (g.public || who.has(Scope::Gist))
                    }
                    _ => g.public,
                })
                .map(|g| self.gist_json(g))
                .collect(),
            ["gists", id] => self.gist_json(
                self.gists
                    .get(*id)
                    .filter(|g| g.deleted.is_none())
                    .ok_or(Error::Missing)?,
            ),
            _ => return Err(Error::Missing),
        })
    }
}
