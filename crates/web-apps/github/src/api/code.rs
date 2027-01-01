//! Git views for the API.

use super::show::date;
use crate::{
    Error, Pull, Repository,
    git::{Diff, Git, Oid},
};
use alloc::{
    collections::BTreeSet,
    format,
    string::{String, ToString},
    vec::Vec,
};
use base64::{Engine, engine::general_purpose::STANDARD};
use serde_json::{Value, json};

pub fn changes(git: &Git, pull: &Pull) -> Result<Vec<Value>, Error> {
    let base = git.merge_base(pull.base, pull.head)?;
    Ok(git
        .diff(Some(base), pull.head)?
        .iter()
        .map(file_change)
        .collect())
}

fn file_change(diff: &Diff) -> Value {
    let status = if diff.before.is_none() {
        "added"
    } else if diff.after.is_none() {
        "removed"
    } else {
        "modified"
    };
    let id = diff.after.or(diff.before).map(|f| f.id);
    let mut file = json!({
        "filename":diff.path, "sha":id, "status":status,
        "additions":diff.additions, "deletions":diff.deletions, "changes":diff.additions+diff.deletions
    });
    if let Some(patch) = &diff.patch {
        file["patch"] = json!(patch);
    }
    file
}

impl Repository {
    pub(super) fn commit_detail(&self, id: Oid) -> Result<Value, Error> {
        let mut value = self.commit_json(id)?;
        let parent = self.git.commit(id)?.parents.first().copied();
        let files = self.git.diff(parent, id)?;
        let additions = files.iter().map(|f| f.additions).sum::<usize>();
        let deletions = files.iter().map(|f| f.deletions).sum::<usize>();
        value["stats"] =
            json!({"additions":additions,"deletions":deletions,"total":additions+deletions});
        value["files"] = files.iter().map(file_change).collect();
        Ok(value)
    }

    pub(super) fn diff(&self, route: &[&str]) -> Result<String, Error> {
        let (before, after) = match route {
            ["commits", name] => {
                let id = self.git.resolve(name).ok_or(Error::Missing)?;
                (self.git.commit(id)?.parents.first().copied(), id)
            }
            ["pulls", n] => {
                let pr = self
                    .issue(super::number(n)?)
                    .and_then(|i| i.pull.as_ref())
                    .ok_or(Error::Missing)?;
                (Some(self.git.merge_base(pr.base, pr.head)?), pr.head)
            }
            _ => return Err(Error::Missing),
        };
        Ok(self
            .git
            .diff(before, after)?
            .iter()
            .map(ToString::to_string)
            .collect())
    }
}

pub(super) fn person(identity: &str) -> Value {
    let Some((name, rest)) = identity.rsplit_once(" <") else {
        return Value::Null;
    };
    let Some((email, rest)) = rest.split_once("> ") else {
        return Value::Null;
    };
    let time = rest
        .split_whitespace()
        .next()
        .and_then(|s| s.parse().ok())
        .map(date);
    json!({"name":name,"email":email,"date":time})
}

impl Repository {
    pub(crate) fn commit_json(&self, id: Oid) -> Result<Value, Error> {
        let c = self.git.commit(id)?;
        let url = format!("https://api.github.com/repos/{}", self.full_name);
        let parents: Vec<_> = c
            .parents
            .iter()
            .map(|p| json!({"sha":p,"url":format!("{url}/commits/{p}")}))
            .collect();
        Ok(
            json!({"sha":id,"url":format!("{url}/commits/{id}"),"html_url":format!("https://github.com/{}/commit/{id}",self.full_name),
            "parents":parents,"commit":{"message":String::from_utf8_lossy(c.message).trim_end_matches('\n'),
            "author":person(c.author),"committer":person(c.committer),"tree":{"sha":c.tree,"url":format!("{url}/git/trees/{}",c.tree)},
            "url":format!("{url}/git/commits/{id}")},"author":null,"committer":null}),
        )
    }

    pub(crate) fn ref_json(&self, name: &str) -> Result<Value, Error> {
        let id = self.git.refs().get(name).ok_or(Error::Missing)?;
        let kind = self.git.object(*id).ok_or(Error::Missing)?.kind.name();
        let api = format!("https://api.github.com/repos/{}/git", self.full_name);
        Ok(
            json!({"ref":name,"url":format!("{api}/{name}"),"object":{"sha":id,"type":kind,"url":format!("{api}/{kind}s/{id}")}}),
        )
    }

    pub(crate) fn contents(&self, reference: &str, path: &str) -> Result<Value, Error> {
        let id = self.git.resolve(reference).ok_or(Error::Missing)?;
        let files = self.git.files(id)?;
        if let Some(file) = files.get(path) {
            let obj = self.git.object(file.id).ok_or(Error::Missing)?;
            let mut value = self.file_json(reference, path, file.id);
            value["encoding"] = json!("base64");
            value["content"] = json!(STANDARD.encode(&obj.data));
            return Ok(value);
        }
        let prefix = if path.is_empty() {
            String::new()
        } else {
            format!("{path}/")
        };
        let mut dirs = BTreeSet::new();
        let mut list = Vec::new();
        for (name, file) in &files {
            if list.len() == 1000 {
                break;
            }
            let Some(suffix) = name.strip_prefix(&prefix) else {
                continue;
            };
            if let Some((dir, _)) = suffix.split_once('/') {
                if dirs.insert(dir) {
                    let full = format!("{prefix}{dir}");
                    let tree = self.git.subtree(id, &full)?;
                    list.push(json!({"type":"dir","size":0,"name":dir,"path":full,"sha":tree,"download_url":null,
                        "url":format!("https://api.github.com/repos/{}/contents/{full}?ref={reference}",self.full_name)}));
                }
            } else {
                list.push(self.file_json(reference, name, file.id));
            }
        }
        if list.is_empty() && !path.is_empty() {
            return Err(Error::Missing);
        }
        Ok(Value::Array(list))
    }

    fn file_json(&self, reference: &str, path: &str, id: Oid) -> Value {
        let repo = &self.full_name;
        let size = self.git.object(id).map_or(0, |o| o.data.len());
        let api = format!("https://api.github.com/repos/{repo}");
        json!({"type":"file","name":path.rsplit('/').next(),"path":path,"sha":id,"size":size,
            "url":format!("{api}/contents/{path}?ref={reference}"),"git_url":format!("{api}/git/blobs/{id}"),
            "html_url":format!("https://github.com/{repo}/blob/{reference}/{path}"),
            "download_url":format!("https://raw.githubusercontent.com/{repo}/{reference}/{path}")})
    }

    pub(crate) fn branch_json(&self, branch: &str) -> Result<Value, Error> {
        let commit = self.commit_json(self.branch(branch)?)?;
        Ok(
            json!({"name":branch,"commit":commit,"protected":self.protected.contains_key(branch),
            "protection_url":format!("https://api.github.com/repos/{}/branches/{branch}/protection",self.full_name)}),
        )
    }
}
