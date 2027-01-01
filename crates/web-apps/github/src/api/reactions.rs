//! Issue, conversation comment and review comment reactions.

use super::{created, empty, number, write::field};
use crate::web::Exchange;
use crate::{Action, Change, Error, GitHub, Reaction, Repository};
use alloc::format;
use fictionet_web_app_common::reply::{Reply, Respond};

use serde_json::{Value, json};

struct Target<'a> {
    number: usize,
    comment: Option<u64>,
    reactions: &'a [Reaction],
}

fn target<'a>(repo: &'a Repository, path: &[&str]) -> Result<Target<'a>, Error> {
    match path {
        ["issues", n] => {
            let issue = repo.issue(number(n)?).ok_or(Error::Missing)?;
            Ok(Target {
                number: issue.number,
                comment: None,
                reactions: &issue.reactions,
            })
        }
        [kind @ ("issues" | "pulls"), "comments", id] => {
            let (issue, c) = repo.find_comment(number(id)? as u64, *kind == "pulls")?;
            Ok(Target {
                number: issue.number,
                comment: Some(c.id),
                reactions: &c.reactions,
            })
        }
        _ => Err(Error::Missing),
    }
}

impl GitHub {
    fn reaction_json(&self, r: &Reaction) -> Value {
        json!({
            "id":r.id, "node_id":format!("REA_{}",r.id), "user":self.user_json(&r.author.login),
            "content":r.content, "created_at":super::show::date(r.author.time)
        })
    }

    pub(super) fn reactions(
        &self,
        repo: &Repository,
        path: &[&str],
        content: Option<&str>,
    ) -> Result<Value, Error> {
        Ok(target(repo, path)?
            .reactions
            .iter()
            .filter(|r| content.is_none_or(|name| name == r.content))
            .map(|r| self.reaction_json(r))
            .collect())
    }

    pub(super) fn react(
        &mut self,
        req: &Exchange<'_>,
        user: &str,
        name: &str,
        path: &[&str],
        body: &Value,
    ) -> Result<Reply, Error> {
        let repo = self.visible(name, user)?;
        let (path, id) = match (req.head.method, path) {
            ("POST", [path @ .., "reactions"]) => (path, None),
            ("DELETE", [path @ .., "reactions", id]) => (path, Some(number(id)? as u64)),
            _ => return Err(Error::Missing),
        };
        let item = target(repo, path)?;
        let content = if let Some(id) = id {
            let old = item
                .reactions
                .iter()
                .find(|r| r.id == id)
                .ok_or(Error::Missing)?;
            if old.author.login != user {
                return Err(Error::Forbidden);
            }
            old.content.clone()
        } else {
            let content = field(body, "content")?;
            if let Some(old) = item
                .reactions
                .iter()
                .find(|r| r.author.login == user && r.content == content)
            {
                return Ok(Reply::json(&self.reaction_json(old)));
            }
            content.into()
        };
        let change = Change::React {
            number: item.number,
            comment: item.comment,
            content,
            add: id.is_none(),
        };
        self.act(
            user,
            req.visit.unix_seconds,
            Action::Repository {
                repo: name.into(),
                change,
            },
        )?;
        if id.is_some() {
            return Ok(empty());
        }
        let reactions = target(self.visible(name, user)?, path)?.reactions;
        Ok(created(
            &self.reaction_json(reactions.last().ok_or(Error::Missing)?),
        ))
    }
}
