//! Outgoing HTTP messages. Only the caller can send them.

use crate::{Author, Change, GitHub, Repository, git::Oid};
use alloc::{format, string::String, vec::Vec};
use serde_json::{Value, json};

/// An unsigned JSON POST to a repository webhook.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Delivery {
    /// Destination supplied by the administrator.
    pub url: String,
    /// Value of the X-GitHub-Event header.
    pub event: &'static str,
    /// Value of the X-GitHub-Delivery header.
    pub id: String,
    /// Event payload at the time of the change.
    pub body: Value,
}

impl GitHub {
    /// All webhook messages in order. Keep a cursor to read only new ones.
    #[must_use]
    pub fn deliveries(&self) -> &[Delivery] {
        &self.deliveries
    }

    pub(crate) fn deliver(&mut self, r: &Repository, by: &Author, change: &Change) {
        if r.hooks.is_empty() {
            return;
        }
        let mut messages = Vec::new();
        if let Some(event) = self.activity_payload(r, change) {
            messages.push(event);
        }
        if let Change::Review { number, .. } = change
            && let Some(issue) = r.issue(*number)
            && let Some(review) = issue.pull.as_ref().and_then(|p| p.reviews.last())
        {
            for comment in issue
                .comments
                .iter()
                .filter(|c| c.review == Some(review.id))
            {
                messages.push((
                    "pull_request_review_comment",
                    json!({
                        "action":"created", "comment":self.comment_json(r,issue,comment),
                        "pull_request":self.issue_json(r,issue,true)
                    }),
                ));
            }
        }
        if let Some(old) = self.repository(&r.full_name) {
            for name in old.git.refs().keys().chain(
                r.git
                    .refs()
                    .keys()
                    .filter(|k| !old.git.refs().contains_key(*k)),
            ) {
                let before = old.git.refs().get(name).copied().unwrap_or(Oid::ZERO);
                let after = r.git.refs().get(name).copied().unwrap_or(Oid::ZERO);
                if before != after && !name.starts_with("refs/pull/") {
                    messages.push(("push",json!({"ref":name,"before":before,"after":after,
                        "created":before==Oid::ZERO,"deleted":after==Oid::ZERO,"pusher":{"name":by.login,"email":by.email()}})));
                }
            }
        }
        for (event, mut body) in messages {
            body["repository"] = self.repo_json(r, &by.login);
            body["sender"] = self.user_json(&by.login);
            for (url, events) in &r.hooks {
                if events.contains(event) || events.contains("*") {
                    let n = self.deliveries.len() + 1;
                    self.deliveries.push(Delivery {
                        url: url.clone(),
                        event,
                        id: format!("00000000-0000-4000-8000-{n:012x}"),
                        body: body.clone(),
                    });
                }
            }
        }
    }

    fn activity_payload(&self, r: &Repository, change: &Change) -> Option<(&'static str, Value)> {
        let (number, action) = match change {
            Change::Open(_) => (r.issues.len(), "opened"),
            Change::Review { number, .. } => (*number, "submitted"),
            Change::Comment { number, .. } => (*number, "created"),
            Change::Merge { number, .. } => (*number, "closed"),
            Change::Edit { number, fields } => (
                *number,
                match fields.closed {
                    Some(true) => "closed",
                    Some(false) => "reopened",
                    None => "edited",
                },
            ),
            Change::RequestReviews { number, .. } => (*number, "review_requested"),
            Change::EditComment { id, body } => {
                let i = r
                    .issues
                    .iter()
                    .find(|i| i.comments.iter().any(|c| c.id == *id))?;
                (i.number, if body.is_some() { "edited" } else { "deleted" })
            }
            Change::Star(add) => {
                return Some(("star", json!({"action":if *add{"created"}else{"deleted"}})));
            }
            _ => return None,
        };
        let i = r.issue(number)?;
        let mut body = json!({"action":action});
        let event = match change {
            Change::Comment { .. } | Change::EditComment { .. } => {
                let c = if let Change::EditComment { id, .. } = change {
                    i.comments.iter().find(|c| c.id == *id)?
                } else {
                    i.comments.last()?
                };
                body["comment"] = self.comment_json(r, i, c);
                if c.line.is_some() {
                    "pull_request_review_comment"
                } else {
                    "issue_comment"
                }
            }
            Change::Review { .. } => {
                body["review"] = self.review_json(r, i, i.pull.as_ref()?.reviews.last()?);
                "pull_request_review"
            }
            _ if i.pull.is_some() => {
                body["number"] = json!(number);
                "pull_request"
            }
            _ => "issues",
        };
        let pull = event.starts_with("pull_request");
        body[if pull { "pull_request" } else { "issue" }] = self.issue_json(r, i, pull);
        Some((event, body))
    }
}
