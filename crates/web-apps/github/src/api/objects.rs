//! The Git database endpoints expose the same objects as smart HTTP.

use super::{
    code::person,
    created,
    write::{field, parse},
};
use crate::{
    Action, Author, Change, Error, GitHub, Repository,
    git::{self, File, Files, Git, Kind, Object, Oid},
};
use alloc::{format, string::String, vec, vec::Vec};
use base64::{Engine, engine::general_purpose::STANDARD};
use core::fmt::Write;
use fictionet_web_app_common::reply::Reply;
use serde_json::{Value, json};

impl GitHub {
    pub(super) fn write_object(
        &mut self,
        user: &str,
        time: i64,
        name: &str,
        kind: &str,
        v: &Value,
    ) -> Result<Reply, Error> {
        let repo = self.visible(name, user)?;
        let author = Author {
            login: user.into(),
            time,
        };
        let objects = match kind {
            "trees" => tree(&repo.git, v)?,
            "blobs" => {
                let value = field(v, "content")?;
                let bytes = match v["encoding"].as_str().unwrap_or("utf-8") {
                    "base64" => STANDARD
                        .decode(value.replace(['\r', '\n'], ""))
                        .map_err(|_| Error::Invalid("Invalid base64"))?,
                    "utf-8" => value.as_bytes().to_vec(),
                    _ => return Err(Error::Invalid("Invalid encoding")),
                };
                vec![Object {
                    kind: Kind::Blob,
                    data: bytes.into(),
                }]
            }
            "tags" => vec![tag(&author, v)?],
            "commits" => vec![commit(&author, v)?],
            _ => return Err(Error::Missing),
        };
        let id = objects.last().ok_or(Error::Missing)?.id();
        self.act(
            user,
            time,
            Action::Repository {
                repo: name.into(),
                change: Change::Objects(objects),
            },
        )?;
        let mut value = self.visible(name, user)?.git_json(kind, id, false)?;
        if kind == "blobs" {
            value = json!({"sha":id,"url":value["url"]});
        }
        Ok(created(&value))
    }
}

fn identity(by: &Author, v: &Value) -> Result<String, Error> {
    let email = by.email();
    let (name, email) = if v.is_null() {
        (by.login.as_str(), email.as_str())
    } else {
        (field(v, "name")?, field(v, "email")?)
    };
    if [name, email]
        .iter()
        .any(|s| s.is_empty() || s.contains(['<', '>', '\n', '\r', '\0']))
    {
        return Err(Error::Invalid("Invalid author"));
    }
    let time = if v.get("date").is_some() {
        time::OffsetDateTime::parse(
            field(v, "date")?,
            &time::format_description::well_known::Rfc3339,
        )
        .map_err(|_| Error::Invalid("Invalid date"))?
        .unix_timestamp()
    } else {
        by.time
    };
    Ok(format!("{name} <{email}> {time} +0000"))
}

fn tag(by: &Author, v: &Value) -> Result<Object, Error> {
    let target: Oid = parse(&v["object"])?;
    let kind: Kind = parse(&v["type"])?;
    let name = field(v, "tag")?;
    if !git::valid_ref(&format!("refs/tags/{name}")) {
        return Err(Error::Invalid("Invalid tag"));
    }
    let tagger = identity(by, &v["tagger"])?;
    let message = field(v, "message")?;
    let text = format!(
        "object {target}\ntype {}\ntag {name}\ntagger {tagger}\n\n{message}\n",
        kind.name()
    );
    Ok(Object {
        kind: Kind::Tag,
        data: text.into_bytes().into(),
    })
}

fn commit(by: &Author, v: &Value) -> Result<Object, Error> {
    if v.get("signature").is_some() {
        return Err(Error::Invalid("Signed commits require a Git push"));
    }
    let tree: Oid = parse(&v["tree"])?;
    let parents: Vec<Oid> = v.get("parents").map(parse).transpose()?.unwrap_or_default();
    let mut text = format!("tree {tree}\n");
    for p in parents {
        let _ = writeln!(text, "parent {p}");
    }
    let author = identity(by, &v["author"])?;
    let committer = identity(by, v.get("committer").unwrap_or_else(|| &v["author"]))?;
    let message = field(v, "message")?;
    let _ = writeln!(text, "author {author}\ncommitter {committer}\n\n{message}");
    Ok(Object {
        kind: Kind::Commit,
        data: text.into_bytes().into(),
    })
}

fn tree(git: &Git, v: &Value) -> Result<Vec<Object>, Error> {
    let mut files = if let Some(base) = v.get("base_tree") {
        git.tree_files(parse(base)?, false)?
    } else {
        Files::new()
    };
    let mut objects = Vec::new();
    for entry in v["tree"].as_array().ok_or(Error::Invalid("Missing tree"))? {
        let path = field(entry, "path")?;
        let mode = u32::from_str_radix(field(entry, "mode")?, 8)
            .map_err(|_| Error::Invalid("Invalid mode"))?;
        let kind = match mode {
            0o040_000 => Kind::Tree,
            0o160_000 => Kind::Commit,
            0o100_644 | 0o100_755 | 0o120_000 => Kind::Blob,
            _ => return Err(Error::Invalid("Invalid mode")),
        };
        if entry["type"] != kind.name() {
            return Err(Error::Invalid("Mismatched object type"));
        }
        let prefix = format!("{path}/");
        let count = files.len();
        files.retain(|name, _| name != path && !name.starts_with(&prefix));
        let id = match (entry.get("sha"), entry.get("content")) {
            (Some(Value::Null), None) => {
                if count == files.len() {
                    return Err(Error::Missing);
                }
                continue;
            }
            (Some(sha), None) => parse(sha)?,
            (None, Some(Value::String(text))) if kind == Kind::Blob => {
                let object = Object {
                    kind,
                    data: text.as_bytes().into(),
                };
                let id = object.id();
                objects.push(object);
                id
            }
            _ => return Err(Error::Invalid("Expected sha or content")),
        };
        if kind == Kind::Tree {
            for (name, file) in git.tree_files(id, false)? {
                files.insert(format!("{prefix}{name}"), file);
            }
        } else {
            files.insert(path.into(), File { mode, id });
        }
    }
    let mut staging = Git::default();
    let tree = staging.tree(&files)?;
    let mut dirs = staging
        .tree_files(tree, true)?
        .into_iter()
        .filter(|(_, f)| f.mode == 0o040_000)
        .collect::<Vec<_>>();
    dirs.reverse();
    for (_, file) in dirs {
        objects.push(staging.object(file.id).ok_or(Error::Missing)?.clone());
    }
    objects.push(staging.object(tree).ok_or(Error::Missing)?.clone());
    Ok(objects)
}

impl Repository {
    pub(super) fn git_json(&self, kind: &str, id: Oid, recursive: bool) -> Result<Value, Error> {
        let object = self
            .git
            .object(id)
            .filter(|_| self.git.published(id))
            .ok_or(Error::Missing)?;
        let root = format!("https://api.github.com/repos/{}/git", self.full_name);
        let url = format!("{root}/{kind}/{id}");
        let value = match (kind, object.kind) {
            ("blobs", Kind::Blob) => {
                json!({"sha":id,"url":url,"size":object.data.len(),"content":STANDARD.encode(&object.data),"encoding":"base64"})
            }
            ("commits", Kind::Commit) => {
                let rest = self.commit_json(id)?;
                let mut value = rest["commit"].clone();
                value["sha"] = json!(id);
                value["html_url"] = rest["html_url"].clone();
                value["parents"] = self
                    .git
                    .commit(id)?
                    .parents
                    .iter()
                    .map(|p| json!({"sha":p,"url":format!("{root}/commits/{p}")}))
                    .collect();
                value
            }
            ("trees", Kind::Tree) => {
                let mut items = Vec::new();
                for (path, file) in self.git.tree_files(id, true)? {
                    if !recursive && path.contains('/') {
                        continue;
                    }
                    let kind = match file.mode {
                        0o040_000 => "tree",
                        0o160_000 => "commit",
                        _ => "blob",
                    };
                    let mut item = json!({"sha":file.id,"mode":format!("{:06o}",file.mode),"path":path,"type":kind,
                        "url":format!("{root}/{kind}s/{}",file.id)});
                    if kind == "blob" {
                        item["size"] = json!(self.git.object(file.id).map_or(0, |o| o.data.len()));
                    }
                    items.push(item);
                }
                json!({"sha":id,"url":url,"tree":items,"truncated":false})
            }
            ("tags", Kind::Tag) => {
                let head = git::headers(&object.data)?;
                let kind = git::field(head, "type ")?;
                let target = git::field(head, "object ")?;
                let tagger = git::field(head, "tagger ").ok().map(person);
                let message = String::from_utf8_lossy(&object.data[head.len() + 2..]);
                json!({"sha":id,"url":url,"tag":git::field(head,"tag ")?,"message":message.trim_end_matches('\n'),"tagger":tagger,
                    "object":{"sha":target,"type":kind,"url":format!("{root}/{kind}s/{target}")}})
            }
            _ => return Err(Error::Missing),
        };
        Ok(value)
    }
}
