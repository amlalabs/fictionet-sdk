//! Routes follow the GitHub REST API. Collections use page and `per_page`.

use crate::web::Exchange;
use fictionet_web_app_common::reply::{Reply, Respond};

use crate::{API, Credential, Error, GitHub, Repository};
use alloc::{format, string::String, vec::Vec};
use base64::{Engine, engine::general_purpose::STANDARD};
use fictionet_web_app_common::{Url, encode};
use serde_json::{Value, json};

pub mod code;
mod graphql;
mod objects;
mod reactions;
mod read;
mod selection;
pub mod show;
mod write;

impl GitHub {
    pub(crate) fn api(
        &mut self,
        req: &Exchange<'_>,
        url: &Url,
        who: &Credential,
    ) -> Result<Reply, Error> {
        let parts = url.parts();
        if let ["repos", owner, name, route @ ..] = parts.as_slice() {
            let repo = self.visible(&format!("{owner}/{name}"), &who.user)?;
            if !who.may_read(repo) {
                return Err(Error::Missing);
            }
            if matches!(req.head.method, "GET" | "HEAD")
                && req.accepts(|s| {
                    s.contains("application/vnd.github.diff")
                        || s.contains("application/vnd.github.v3.diff")
                })
            {
                return Ok(Reply::ok("application/vnd.github.diff", repo.diff(route)?));
            }
        }
        if matches!(req.head.method, "GET" | "HEAD") {
            let mut value = self.read(who, &parts, &url.query)?;
            if value.is_null() {
                return Ok(empty());
            }
            if req.accepts(|s| s.contains("application/vnd.github.raw"))
                && let Some(content) = value["content"].as_str()
            {
                return Ok(Reply::ok(
                    "application/octet-stream",
                    STANDARD.decode(content).map_err(|_| Error::Missing)?,
                ));
            }
            let link = match parts.as_slice() {
                ["search", ..] => page(&mut value["items"], url),
                ["repos", _, _, "contents", ..] => None,
                _ => page(&mut value, url),
            };
            let reply = Reply::json(&value);
            return Ok(if let Some(link) = link {
                reply.with("Link", link)
            } else {
                reply
            });
        }
        if who.user.is_empty() {
            return Err(Error::Unauthorized);
        }
        let body = if req.body.is_empty() {
            json!({})
        } else if let Ok(body) = serde_json::from_slice(req.body) {
            body
        } else {
            return Ok(Reply::json(&json!({"message":"Problems parsing JSON"})).status(400));
        };
        if parts == ["graphql"] && req.head.method == "POST" {
            let selection = selection::Selection::parse(body["query"].as_str().unwrap_or_default());
            let value = match selection.and_then(|s| {
                self.graphql(who, req.visit.unix_seconds, &body, s.mutation)
                    .map(|v| s.select(&v))
            }) {
                Ok(data) => json!({"data":data}),
                Err(error) => json!({"data":null,"errors":[{"message":alloc::format!("{error}")}]}),
            };
            return Ok(Reply::json(&value));
        }
        self.write(req, &parts, &body, who)
    }
}

fn page(value: &mut Value, url: &Url) -> Option<String> {
    let items = value.as_array_mut()?;
    let size = url
        .query
        .get("per_page")
        .parse::<usize>()
        .unwrap_or(30)
        .clamp(1, 100);
    let page = url.query.get("page").parse::<usize>().unwrap_or(1).max(1);
    let last = items.len().div_ceil(size);
    let start = (page - 1).saturating_mul(size).min(items.len());
    items.truncate(start + size);
    items.drain(..start);
    let mut links = Vec::new();
    let mut query = String::new();
    for (key, v) in &url.query.0 {
        if key != "page" {
            query.push_str(&encode(key));
            query.push('=');
            query.push_str(&encode(v));
            query.push('&');
        }
    }
    let path = url
        .path
        .iter()
        .map(|v| encode(v))
        .collect::<Vec<_>>()
        .join("/");
    let mut link = |n, rel| {
        links.push(format!(
            "<https://{API}/{path}?{query}page={n}>; rel=\"{rel}\""
        ));
    };
    if page < last {
        link(page + 1, "next");
        link(last, "last");
    }
    if page > 1 {
        link(1, "first");
        link(page - 1, "prev");
    }
    (!links.is_empty()).then(|| links.join(", "))
}

fn number(s: &str) -> Result<usize, Error> {
    s.parse::<usize>()
        .ok()
        .filter(|n| *n != 0)
        .ok_or(Error::Missing)
}

fn empty() -> Reply {
    Reply::ok("application/json", Vec::new()).status(204)
}

fn created(value: &Value) -> Reply {
    let reply = Reply::json(value).status(201);
    if let Some(url) = value["url"].as_str() {
        reply.with("Location", url)
    } else {
        reply
    }
}

fn release(repo: &Repository, n: usize) -> Result<Value, Error> {
    let release = repo.releases.get(n.wrapping_sub(1)).ok_or(Error::Missing)?;
    let mut value = json!(release);
    value["id"] = json!(n);
    value["url"] = json!(format!(
        "https://api.github.com/repos/{}/releases/{n}",
        repo.full_name
    ));
    value["html_url"] = json!(format!(
        "https://github.com/{}/releases/tag/{}",
        repo.full_name, release.tag_name
    ));
    value["draft"] = json!(false);
    value["assets"] = json!([]);
    Ok(value)
}
