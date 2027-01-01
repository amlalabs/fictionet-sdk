//! JSON shared by REST, notifications and webhook deliveries.

use crate::{Comment, Decision, Gist, GitHub, Issue, Reaction, Repository, Review, Role};
use alloc::{format, string::String, vec::Vec};
use fictionet_web_app_common::encode;
use serde_json::{Value, json};
use time::OffsetDateTime;

pub fn date(seconds: i64) -> String {
    let d = OffsetDateTime::from_unix_timestamp(seconds).unwrap_or(OffsetDateTime::UNIX_EPOCH);
    format!(
        "{:04}-{:02}-{:02}T{:02}:{:02}:{:02}Z",
        d.year(),
        d.month() as u8,
        d.day(),
        d.hour(),
        d.minute(),
        d.second()
    )
}

pub fn permission(role: Option<Role>) -> Value {
    json!({"admin":role==Some(Role::Admin),"maintain":role>=Some(Role::Maintain),"push":role>=Some(Role::Write),"triage":role>=Some(Role::Triage),"pull":role.is_some()})
}

impl GitHub {
    pub(crate) fn user_json(&self, login: &str) -> Value {
        let Some(user) = self.account(login) else {
            return Value::Null;
        };
        let login = &user.login;
        let url = format!("https://api.github.com/users/{login}");
        let kind = if user.members.is_empty() {
            "User"
        } else {
            "Organization"
        };
        json!({"login":login,"id":user.id,"node_id":format!("U_{}",user.id),"type":kind,"site_admin":false,
            "url":url,"html_url":format!("https://github.com/{login}"),"avatar_url":format!("https://github.com/{login}.png"),
            "repos_url":format!("{url}/repos"),"name":user.name,"bio":user.bio,"created_at":date(user.created),
            "public_repos":self.repositories().filter(|r|!r.private&&r.names().0==login).count()})
    }

    pub(crate) fn repo_json(&self, r: &Repository, user: &str) -> Value {
        let name = &r.full_name;
        let url = format!("https://api.github.com/repos/{name}");
        let html = format!("https://github.com/{name}");
        let forks = self
            .repositories()
            .filter(|repo| repo.parent.as_ref() == Some(name))
            .count();
        let (owner, short) = r.names();
        let mut value = json!({"name":short,"full_name":name,"owner":self.user_json(owner),"id":r.id,"node_id":format!("R_{}",r.id),
            "description":r.description,"private":r.private,"visibility":if r.private{"private"}else{"public"},
            "default_branch":r.default_branch,"fork":r.parent.is_some(),"forks_count":forks,"forks":forks,
            "permissions":permission(self.role(r,user)),"created_at":date(r.created),"updated_at":date(r.updated),"pushed_at":date(r.updated),
            "url":url,"html_url":html,"clone_url":format!("{html}.git"),"ssh_url":format!("git@github.com:{name}.git"),
            "stargazers_count":r.stars.len(),"watchers_count":r.stars.len(),"subscribers_count":r.watchers.len(),
            "open_issues_count":r.issues.iter().filter(|i|i.closed.is_none()).count(),"archived":false,"disabled":false,
            "has_issues":true,"has_pages":false,"has_wiki":false,"has_projects":false,"has_discussions":false});
        for (key, suffix) in [
            ("issues", "issues{/number}"),
            ("pulls", "pulls{/number}"),
            ("contents", "contents/{+path}"),
            ("commits", "commits{/sha}"),
            ("branches", "branches{/branch}"),
            ("tags", "tags"),
            ("releases", "releases{/id}"),
            ("labels", "labels{/name}"),
            ("forks", "forks"),
            ("stargazers", "stargazers"),
            ("collaborators", "collaborators{/collaborator}"),
            ("milestones", "milestones{/number}"),
        ] {
            value[format!("{key}_url")] = json!(format!("{url}/{suffix}"));
        }
        value
    }

    pub(crate) fn issue_json(&self, r: &Repository, i: &Issue, as_pull: bool) -> Value {
        let number = i.number;
        let repo = format!("https://api.github.com/repos/{}", r.full_name);
        let issue = format!("{repo}/issues/{number}");
        let pr = format!("{repo}/pulls/{number}");
        let kind = if i.pull.is_some() { "pull" } else { "issues" };
        let html = format!("https://github.com/{}/{kind}/{number}", r.full_name);
        let assignees: Vec<_> = i.assignees.iter().map(|u| self.user_json(u)).collect();
        let labels: Vec<_> = i
            .labels
            .iter()
            .filter_map(|name| r.labels.get(name))
            .collect();
        let comments = i
            .comments
            .iter()
            .filter(|c| c.deleted.is_none() && c.line.is_none())
            .count();
        let mut value = json!({"id":i.id,"node_id":format!("I_{}",i.id),"number":number,"title":i.title,"body":i.body,
            "url":if as_pull{&pr}else{&issue},"html_url":html,"repository_url":repo,"comments_url":format!("{issue}/comments"),
            "labels_url":format!("{issue}/labels{{/name}}"),"events_url":format!("{issue}/events"),
            "state":if i.closed.is_some(){"closed"}else{"open"},"locked":false,"comments":comments,
            "user":self.user_json(&i.author.login),"labels":labels,"assignees":assignees,"assignee":assignees.first(),
            "created_at":date(i.author.time),"updated_at":date(i.updated),"closed_at":i.closed.as_ref().map(|c|date(c.time)),
            "milestone":i.milestone.map(|n|milestone(r,n)),"reactions":reactions(&i.reactions)});
        if let Some(p) = &i.pull {
            let merged_at = i
                .closed
                .as_ref()
                .filter(|_| p.merged.is_some())
                .map(|a| date(a.time));
            if !as_pull {
                value["pull_request"] = json!({"url":pr,"html_url":html,"merged_at":merged_at});
                return value;
            }
            let file_list = super::code::changes(&r.git, p).unwrap_or_default();
            let count = |key: &str| {
                file_list
                    .iter()
                    .filter_map(|f| f[key].as_u64())
                    .sum::<u64>()
            };
            value["draft"] = json!(p.draft);
            value["merged"] = json!(p.merged.is_some());
            value["merged_at"] = json!(merged_at);
            value["merge_commit_sha"] = json!(p.merged);
            value["head"] = self.pull_head(r, p);
            value["base"] = json!({"ref":p.branches.base,"sha":p.base,"repo":self.repo_json(r,""),"label":format!("{}:{}",r.names().0,p.branches.base),"user":self.user_json(r.names().0)});
            value["commits"] = json!(p.commits(&r.git).map_or(0, |list| list.len()));
            value["changed_files"] = json!(file_list.len());
            value["additions"] = json!(count("additions"));
            value["deletions"] = json!(count("deletions"));
            value["requested_reviewers"] = p.requested.iter().map(|u| self.user_json(u)).collect();
            value["review_comments"] = json!(
                i.comments
                    .iter()
                    .filter(|c| c.line.is_some() && c.deleted.is_none())
                    .count()
            );
            value["commits_url"] = json!(format!("{pr}/commits"));
            value["review_comments_url"] = json!(format!("{pr}/comments"));
            value["mergeable"] = json!(p.mergeable(&r.git));
        }
        value
    }

    fn pull_head(&self, r: &Repository, p: &crate::Pull) -> Value {
        let head = self.source(r, p);
        let owner = p
            .branches
            .fork
            .as_deref()
            .and_then(|s| s.split_once('/'))
            .map_or_else(|| r.names().0, |s| s.0);
        json!({
            "ref":p.branches.head, "sha":p.head, "repo":head.map(|r|self.repo_json(r,"")),
            "label":format!("{}:{}",owner,p.branches.head), "user":self.user_json(owner)
        })
    }

    pub(crate) fn comment_json(&self, r: &Repository, i: &Issue, c: &Comment) -> Value {
        let repo = format!("https://api.github.com/repos/{}", r.full_name);
        let kind = if c.line.is_some() { "pulls" } else { "issues" };
        let html = if i.pull.is_some() { "pull" } else { "issues" };
        let mut value = json!({"id":c.id,"node_id":format!("IC_{}",c.id),"body":c.body,"user":self.user_json(&c.author.login),
            "url":format!("{repo}/{kind}/comments/{}",c.id),"issue_url":format!("{repo}/issues/{}",i.number),
            "html_url":format!("https://github.com/{}/{html}/{}#issuecomment-{}",r.full_name,i.number,c.id),
            "created_at":date(c.author.time),"updated_at":date(c.updated),"reactions":reactions(&c.reactions)});
        if let Some((line, commit)) = &c.line {
            value["pull_request_review_id"] = json!(c.review);
            value["html_url"] = json!(format!(
                "https://github.com/{}/pull/{}#discussion_r{}",
                r.full_name, i.number, c.id
            ));
            value["commit_id"] = json!(commit);
            value["original_commit_id"] = json!(commit);
            value["path"] = json!(line.path);
            value["line"] = json!(line.line);
            value["original_line"] = json!(line.line);
            value["side"] = json!(if line.left { "LEFT" } else { "RIGHT" });
            value["pull_request_url"] = json!(format!("{repo}/pulls/{}", i.number));
        }
        value
    }

    pub(crate) fn review_json(&self, r: &Repository, i: &Issue, review: &Review) -> Value {
        let state = match review.state {
            Decision::Comment => "COMMENTED",
            Decision::Approve => "APPROVED",
            Decision::RequestChanges => "CHANGES_REQUESTED",
        };
        json!({"id":review.id,"node_id":format!("PRR_{}",review.id),"state":state,"body":review.body,"user":self.user_json(&review.author.login),
            "commit_id":review.commit,"submitted_at":date(review.author.time),"pull_request_url":format!("https://api.github.com/repos/{}/pulls/{}",r.full_name,i.number),
            "html_url":format!("https://github.com/{}/pull/{}#pullrequestreview-{}",r.full_name,i.number,review.id)})
    }

    pub(crate) fn gist_json(&self, gist: &Gist) -> Value {
        let id = &gist.id;
        let mut files = json!({});
        for (name, content) in &gist.files {
            files[name] = json!({"filename":name,"content":content,"size":content.len(),"truncated":false,"type":"text/plain",
                "raw_url":format!("https://gist.githubusercontent.com/{}/{id}/raw/{}",gist.author.login,encode(name))});
        }
        json!({"id":id,"url":format!("https://api.github.com/gists/{id}"),"html_url":format!("https://gist.github.com/{id}"),
            "public":gist.public,"owner":self.user_json(&gist.author.login),"description":gist.description,"files":files,"truncated":false,
            "created_at":date(gist.author.time),"updated_at":date(gist.updated)})
    }
}

fn reactions(items: &[Reaction]) -> Value {
    let mut value = json!({"total_count":items.len()});
    for key in [
        "+1", "-1", "laugh", "hooray", "confused", "heart", "rocket", "eyes",
    ] {
        value[key] = json!(items.iter().filter(|r| r.content == key).count());
    }
    value
}

pub fn milestone(repo: &Repository, n: usize) -> Value {
    let Some(m) = repo.milestones.get(n.wrapping_sub(1)) else {
        return Value::Null;
    };
    let count = |closed| {
        repo.issues
            .iter()
            .filter(|i| i.milestone == Some(n) && i.closed.is_some() == closed)
            .count()
    };
    json!({"id":n,"number":n,"title":m.title,"description":m.description,"state":if m.closed{"closed"}else{"open"},
        "open_issues":count(false),"closed_issues":count(true),"url":format!("https://api.github.com/repos/{}/milestones/{n}",repo.full_name)})
}
