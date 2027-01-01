//! Repository queries, connections and mutations used by the GitHub CLI.

use super::show::date;
use crate::{
    Action, Branches, Change, Credential, Decision, EditIssue, Error, GitHub, Issue, NewIssue,
    Repository, Role, Scope, git::Merge,
};
use alloc::{borrow::ToOwned, format, string::ToString, vec::Vec};
use serde_json::{Value, json};

fn string<'a>(value: &'a Value, key: &str) -> &'a str {
    value[key].as_str().unwrap_or_default()
}

fn connection(nodes: Vec<Value>, vars: &Value) -> Value {
    let total = nodes.len();
    let skip = string(vars, "endCursor")
        .parse::<usize>()
        .unwrap_or_default();
    let limit = vars["limit"]
        .as_u64()
        .or_else(|| vars["perPage"].as_u64())
        .unwrap_or(100)
        .clamp(1, 100) as usize;
    let nodes: Vec<_> = nodes.into_iter().skip(skip).take(limit).collect();
    let end = skip.saturating_add(nodes.len());
    json!({"totalCount":total,"nodes":nodes,"pageInfo":{"hasNextPage":end<total,"endCursor":end.to_string()}})
}

impl GitHub {
    pub(super) fn graphql(
        &mut self,
        who: &Credential,
        time: i64,
        body: &Value,
        mutation: Option<&str>,
    ) -> Result<Value, Error> {
        let query = string(body, "query");
        let vars = &body["variables"];
        if let Some(name) = mutation {
            if !who.has(Scope::PublicRepo) && !who.has(Scope::Repo) {
                return Err(Error::Forbidden);
            }
            return self.mutate(who, time, name, &vars["input"]);
        }
        let tokens: Vec<_> = query
            .split(|c: char| !(c.is_ascii_alphanumeric() || c == '_'))
            .filter(|s| !s.is_empty())
            .collect();
        let asks = |name| tokens.contains(&name);
        let mut data = json!({});
        if asks("__type") {
            return Ok(introspect(&tokens));
        }
        if asks("repositories") && (asks("viewer") || asks("repositoryOwner")) {
            return self.graph_repositories(who, vars, asks("viewer"));
        }
        if asks("viewer") {
            data["viewer"] = self.actor(&who.user);
        }
        if asks("repository") {
            let owner = string(vars, "owner");
            let name = vars["repo"]
                .as_str()
                .unwrap_or_else(|| string(vars, "name"));
            let repo = self.visible(&format!("{owner}/{name}"), &who.user)?;
            if !who.may_read(repo) {
                return Err(Error::Missing);
            }
            let mut value = self.graph_repo(repo, &who.user);
            for (key, pull) in [("issues", false), ("pullRequests", true)] {
                if asks(key) {
                    let items = repo
                        .issues
                        .iter()
                        .rev()
                        .filter(|i| i.pull.is_some() == pull && selected(i, vars))
                        .map(|i| self.graph_issue(repo, i, &who.user))
                        .collect();
                    value[key] = connection(items, vars);
                }
            }
            if let Some(n) = vars["number"]
                .as_u64()
                .or_else(|| vars["pr_number"].as_u64())
            {
                let i = repo.issue(n as usize).ok_or(Error::Missing)?;
                let key = if asks("issueOrPullRequest") {
                    "issueOrPullRequest"
                } else if asks("pullRequest") {
                    "pullRequest"
                } else {
                    "issue"
                };
                if key == "pullRequest" && i.pull.is_none() {
                    return Err(Error::Missing);
                }
                value[key] = self.graph_issue(repo, i, &who.user);
            }
            data["repository"] = value;
        }
        if data.as_object().is_none_or(|map| map.is_empty()) {
            return Err(Error::Invalid("Unsupported query"));
        }
        Ok(data)
    }

    fn graph_repositories(
        &self,
        who: &Credential,
        vars: &Value,
        viewer: bool,
    ) -> Result<Value, Error> {
        let (key, owner) = if viewer {
            ("viewer", who.user.as_str())
        } else {
            ("repositoryOwner", string(vars, "owner"))
        };
        let owner = &self.account(owner).ok_or(Error::Missing)?.login;
        let mut actor = self.actor(owner);
        let mut repos: Vec<_> = self
            .repositories()
            .filter(|r| {
                r.names().0 == owner
                    && who.may_read(r)
                    && self.role(r, &who.user).is_some()
                    && vars["fork"]
                        .as_bool()
                        .is_none_or(|fork| fork == r.parent.is_some())
                    && vars["privacy"]
                        .as_str()
                        .is_none_or(|privacy| (privacy == "PRIVATE") == r.private)
            })
            .collect();
        repos.sort_by_key(|r| core::cmp::Reverse((r.updated, r.id)));
        let nodes = repos
            .into_iter()
            .map(|r| self.graph_repo(r, &who.user))
            .collect();
        actor["repositories"] = connection(nodes, vars);
        Ok(json!({(key):actor}))
    }

    fn actor(&self, login: &str) -> Value {
        let user = self.user_json(login);
        json!({"__typename":user["type"],"id":user["node_id"],"login":login,"name":user["name"],"url":user["html_url"]})
    }

    fn graph_repo(&self, r: &Repository, user: &str) -> Value {
        let permission = match self.role(r, user) {
            Some(Role::Admin) => "ADMIN",
            Some(Role::Maintain) => "MAINTAIN",
            Some(Role::Write) => "WRITE",
            Some(Role::Triage) => "TRIAGE",
            _ => "READ",
        };
        let branch = r
            .branch(&r.default_branch)
            .ok()
            .map(|id| json!({"name":r.default_branch,"target":{"oid":id}}));
        json!({"id":format!("R_{}",r.id),"name":r.names().1,"nameWithOwner":r.full_name,"owner":self.actor(r.names().0),
            "description":r.description,"url":format!("https://github.com/{}",r.full_name),"hasIssuesEnabled":true,"isPrivate":r.private,
            "isArchived":false,"isFork":r.parent.is_some(),"viewerPermission":permission,"defaultBranchRef":branch,
            "visibility":if r.private{"PRIVATE"}else{"PUBLIC"},"viewerCanAdminister":permission=="ADMIN",
            "forkCount":self.repositories().filter(|f|f.parent.as_ref()==Some(&r.full_name)).count(),
            "watchers":{"totalCount":r.watchers.len()},"pushedAt":date(r.updated),
            "mergeCommitAllowed":true,"squashMergeAllowed":true,"rebaseMergeAllowed":true,"stargazerCount":r.stars.len(),
            "viewerHasStarred":r.stars.contains(user),"createdAt":date(r.created),"updatedAt":date(r.updated)})
    }

    fn graph_issue(&self, r: &Repository, i: &Issue, user: &str) -> Value {
        let pull = i.pull.is_some();
        let issue = self.issue_json(r, i, pull);
        let comments = i.comments.iter()
            .filter(|c| c.deleted.is_none() && c.line.is_none())
            .map(|c| json!({
                "id": format!("IC_{}", c.id), "author": self.actor(&c.author.login), "body": c.body,
                "createdAt": date(c.author.time), "updatedAt": date(c.updated),
                "url": self.comment_json(r,i,c)["html_url"], "viewerDidAuthor": c.author.login == user
            })).collect();
        let state = if i.closed.is_none() {
            "OPEN"
        } else if i.pull.as_ref().is_some_and(|p| p.merged.is_some()) {
            "MERGED"
        } else {
            "CLOSED"
        };
        let mut value = json!({"__typename":if pull{"PullRequest"}else{"Issue"},"id":issue["node_id"],"number":i.number,"title":i.title,"body":i.body,
            "url":issue["html_url"],"author":self.actor(&i.author.login),"createdAt":date(i.author.time),"updatedAt":date(i.updated),"closedAt":issue["closed_at"],
            "state":state,"closed":i.closed.is_some(),"viewerDidAuthor":user==i.author.login,"comments":connection(comments,&Value::Null),
            "labels":{"nodes":issue["labels"],"totalCount":i.labels.len()},"assignees":{"nodes":issue["assignees"],"totalCount":i.assignees.len()}});
        if let Some(p) = &i.pull {
            value["headRefName"] = json!(p.branches.head);
            value["baseRefName"] = json!(p.branches.base);
            value["headRefOid"] = json!(p.head);
            value["baseRefOid"] = json!(p.base);
            value["isDraft"] = json!(p.draft);
            value["isCrossRepository"] = json!(p.branches.fork.is_some());
            value["mergedAt"] = issue["merged_at"].clone();
            value["mergeable"] = json!(if issue["mergeable"] == true {
                "MERGEABLE"
            } else {
                "CONFLICTING"
            });
            value["mergeStateStatus"] = json!(if !self.may_merge(r, i) {
                "BLOCKED"
            } else if issue["mergeable"] == true {
                "CLEAN"
            } else {
                "DIRTY"
            });
            value["headRepositoryOwner"] = issue["head"]["repo"]["owner"].clone();
            value["headRepository"] = issue["head"]["repo"].clone();
            value["changedFiles"] = issue["changed_files"].clone();
            value["additions"] = issue["additions"].clone();
            value["deletions"] = issue["deletions"].clone();
            self.graph_reviews(&mut value, r, i, p);
            value["files"] = changed_files(r, p);
            value["commits"] = commits(r, p);
            value["merged"] = json!(p.merged.is_some());
            value["mergeCommit"] = json!(p.merged.map(|oid| json!({"oid":oid})));
            value["mergedBy"] = json!(
                i.closed
                    .as_ref()
                    .filter(|_| p.merged.is_some())
                    .map(|a| self.actor(&a.login))
            );
        }
        value
    }

    fn graph_reviews(&self, value: &mut Value, r: &Repository, i: &Issue, p: &crate::Pull) {
        let reviews = p.reviews.iter().map(|v| json!({
                "id": format!("PRR_{}",v.id), "body": v.body, "author": self.actor(&v.author.login),
                "state": self.review_json(r,i,v)["state"], "submittedAt": date(v.author.time),
                "commit": {"oid":v.commit}
            })).collect();
        value["reviews"] = connection(reviews, &Value::Null);

        let requested = p
            .requested
            .iter()
            .map(|u| json!({"requestedReviewer":self.actor(u)}))
            .collect();
        value["reviewRequests"] = connection(requested, &Value::Null);
        value["reviewDecision"] = json!(self.review_decision(r, p));
    }

    fn graph_create(&mut self, who: &Credential, time: i64, input: &Value) -> Result<Value, Error> {
        let owner = match input["ownerId"].as_str() {
            None => who.user.clone(),
            Some(id) => self
                .accounts
                .values()
                .find(|a| id == format!("U_{}", a.id))
                .ok_or(Error::Missing)?
                .login
                .clone(),
        };
        let private = match string(input, "visibility") {
            "PUBLIC" => false,
            "PRIVATE" if who.has(Scope::Repo) => true,
            "PRIVATE" => return Err(Error::Forbidden),
            _ => return Err(Error::Invalid("Invalid visibility")),
        };
        let name = string(input, "name");
        let new = crate::NewRepository {
            name: name.into(),
            private,
            description: string(input, "description").into(),
            organization: (owner != who.user).then(|| owner.clone()),
            auto_init: false,
        };
        self.act(&who.user, time, Action::Create(new))?;
        let repo = self.visible(&format!("{owner}/{name}"), &who.user)?;
        Ok(json!({"createRepository":{"repository":self.graph_repo(repo,&who.user)}}))
    }

    fn mutate(
        &mut self,
        who: &Credential,
        time: i64,
        operation: &str,
        input: &Value,
    ) -> Result<Value, Error> {
        if operation == "createRepository" {
            return self.graph_create(who, time, input);
        }
        let (repo, number) = self.subject(input)?;
        if !who.may_read(repo) {
            return Err(Error::Missing);
        }
        let name = repo.full_name.clone();
        let change = mutation(operation, input, number, repo)?;
        if matches!(change, Change::Open(_)) != (number > repo.issues.len()) {
            return Err(Error::Missing);
        }
        let key = operation;
        self.act(
            &who.user,
            time,
            Action::Repository {
                repo: name.clone(),
                change,
            },
        )?;
        let repo = self.visible(&name, &who.user)?;
        let i = repo.issue(number).ok_or(Error::Missing)?;
        let node = self.graph_issue(repo, i, &who.user);
        let result = match key {
            "addComment" => {
                let comment = i.comments.last().ok_or(Error::Missing)?;
                json!({"subject":node,"commentEdge":{"node":{"id":format!("IC_{}",comment.id),"body":comment.body,
                    "url":self.comment_json(repo,i,comment)["html_url"]}}})
            }
            "addPullRequestReview" => json!({"pullRequestReview":{"pullRequest":node}}),
            _ if i.pull.is_some() => json!({"pullRequest":node}),
            _ => json!({"issue":node}),
        };
        Ok(json!({(key):result}))
    }

    fn subject(&self, input: &Value) -> Result<(&Repository, usize), Error> {
        for r in self.repositories() {
            if input["repositoryId"] == format!("R_{}", r.id) {
                return Ok((r, r.issues.len() + 1));
            }
            for key in ["subjectId", "issueId", "pullRequestId", "id"] {
                if let Some(id) = string(input, key)
                    .strip_prefix("I_")
                    .and_then(|s| s.parse::<u64>().ok())
                    && let Some(i) = r.issues.iter().find(|i| i.id == id)
                {
                    return Ok((r, i.number));
                }
            }
        }
        Err(Error::Missing)
    }
}

fn selected(i: &Issue, vars: &Value) -> bool {
    let state = if i.closed.is_none() {
        "OPEN"
    } else if i.pull.as_ref().is_some_and(|p| p.merged.is_some()) {
        "MERGED"
    } else {
        "CLOSED"
    };
    let states = vars["states"]
        .as_array()
        .or_else(|| vars["state"].as_array());
    states.is_none_or(|a| a.iter().any(|s| s == state))
        && vars["author"].as_str().is_none_or(|u| u == i.author.login)
        && vars["assignee"]
            .as_str()
            .is_none_or(|u| i.assignees.contains(u))
        && vars["headBranch"]
            .as_str()
            .is_none_or(|h| i.pull.as_ref().is_some_and(|p| p.branches.head == h))
        && vars["baseBranch"]
            .as_str()
            .is_none_or(|h| i.pull.as_ref().is_some_and(|p| p.branches.base == h))
}

fn graph_branches(repo: &Repository, input: &Value) -> Branches {
    let name = string(input, "headRefName");
    let (owner, head) = name
        .split_once(':')
        .unwrap_or_else(|| (repo.names().0, name));
    Branches {
        base: string(input, "baseRefName").into(),
        head: head.into(),
        fork: (!owner.eq_ignore_ascii_case(repo.names().0))
            .then(|| format!("{owner}/{}", repo.names().1)),
    }
}

fn mutation(key: &str, input: &Value, number: usize, repo: &Repository) -> Result<Change, Error> {
    let body = string(input, "body").to_owned();
    if matches!(key, "createIssue" | "createPullRequest") {
        let pull = (key == "createPullRequest").then(|| graph_branches(repo, input));
        return Ok(Change::Open(NewIssue {
            title: string(input, "title").into(),
            body,
            pull,
            draft: input["draft"] == true,
            ..NewIssue::default()
        }));
    }
    let issue = repo.issue(number).ok_or(Error::Missing)?;
    if key.contains("PullRequest") && issue.pull.is_none()
        || key.ends_with("Issue") && issue.pull.is_some()
    {
        return Err(Error::Missing);
    }
    match key {
        "addComment" => Ok(Change::Comment {
            number,
            body,
            line: None,
        }),
        "addPullRequestReview" => {
            let event: Decision = serde_json::from_value(input["event"].clone())
                .map_err(|_| Error::Invalid("Invalid review event"))?;
            Ok(Change::Review {
                number,
                body,
                event,
                comments: Vec::new(),
            })
        }
        "mergePullRequest" => merge(input, number),
        "closeIssue"
        | "reopenIssue"
        | "closePullRequest"
        | "reopenPullRequest"
        | "updateIssue"
        | "updatePullRequest"
        | "markPullRequestReadyForReview"
        | "convertPullRequestToDraft" => {
            let fields = EditIssue {
                closed: match key {
                    "closeIssue" | "closePullRequest" => Some(true),
                    "reopenIssue" | "reopenPullRequest" => Some(false),
                    _ => None,
                },
                draft: match key {
                    "markPullRequestReadyForReview" => Some(false),
                    "convertPullRequestToDraft" => Some(true),
                    _ => None,
                },
                body: input["body"].as_str().map(ToOwned::to_owned),
                title: input["title"].as_str().map(ToOwned::to_owned),
                ..EditIssue::default()
            };
            if fields == EditIssue::default() {
                return Err(Error::Invalid("No supported changes"));
            }
            Ok(Change::Edit { number, fields })
        }
        _ => Err(Error::Invalid("Unsupported mutation")),
    }
}

fn changed_files(repo: &Repository, pull: &crate::Pull) -> Value {
    let files = super::code::changes(&repo.git, pull).unwrap_or_default();
    let nodes = files.iter().map(|f| json!({
        "path": f["filename"], "additions": f["additions"], "deletions": f["deletions"],
        "changeType": string(f, "status").to_ascii_uppercase(), "viewerViewedState": "UNVIEWED"
    })).collect();
    connection(nodes, &Value::Null)
}

fn commits(repo: &Repository, pull: &crate::Pull) -> Value {
    let ids = pull.commits(&repo.git).unwrap_or_default();
    let nodes = ids
        .into_iter()
        .filter_map(|id| {
            let commit = repo.commit_json(id).ok()?;
            let c = &commit["commit"];
            let message = string(c, "message");
            let (title, body) = message.split_once('\n').unwrap_or((message, ""));
            Some(json!({"commit":{
                "oid":id, "url":commit["html_url"], "message":message, "messageHeadline":title,
                "messageBody":body.trim_start(), "authoredDate":c["author"]["date"],
                "committedDate":c["committer"]["date"], "author":c["author"],
                "authors":{"nodes":[c["author"]], "totalCount":1}, "committer":c["committer"]
            }}))
        })
        .collect();
    connection(nodes, &Value::Null)
}

fn introspect(tokens: &[&str]) -> Value {
    let mut data = json!({});
    for pair in tokens.windows(2).filter(|p| p[1] == "__type") {
        let fields = match pair[0] {
            "Issue" => "id number title body author state labels comments createdAt updatedAt url",
            "PullRequest" => {
                "id number title body author state isDraft headRefName baseRefName mergeable reviews files commits mergeStateStatus headRefOid baseRefOid reviewDecision reviewRequests"
            }
            "Repository" => {
                "id name owner hasIssuesEnabled viewerPermission defaultBranchRef issues pullRequests"
            }
            _ => continue,
        };
        let fields: Vec<_> = fields
            .split_whitespace()
            .map(|name| json!({"name":name}))
            .collect();
        data[pair[0]] = json!({"fields":fields});
    }
    data
}

fn merge(input: &Value, number: usize) -> Result<Change, Error> {
    let method = match string(input, "mergeMethod") {
        "SQUASH" => Merge::Squash,
        "REBASE" => Merge::Rebase,
        "MERGE" | "" => Merge::Merge,
        _ => return Err(Error::Invalid("Invalid merge method")),
    };
    let sha = input["expectedHeadOid"]
        .as_str()
        .map(str::parse)
        .transpose()?;
    let message = input["commitHeadline"].as_str().map(|headline| {
        input["commitBody"]
            .as_str()
            .map_or_else(|| headline.into(), |body| format!("{headline}\n\n{body}"))
    });
    Ok(Change::Merge {
        number,
        method,
        sha,
        message,
    })
}
