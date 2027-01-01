//! Function calls for a model. Each one produces an ordinary REST request.

use crate::API;
use alloc::{
    borrow::ToOwned,
    format,
    string::{String, ToString},
    vec::Vec,
};
use base64::{Engine, engine::general_purpose::STANDARD};
use fictionet_core::Endpoint;
use fictionet_interface_http::{Origin, Request, Scheme};
use fictionet_web_app_common::encode;
use serde_json::{Value, json};

/// One REST call assembled from model arguments.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Call {
    /// HTTP method.
    pub method: &'static str,
    /// Path including query string.
    pub path: String,
    /// JSON or an empty string.
    pub body: String,
}

impl Call {
    /// The head for this tool call. Send [`Self::body`] as its content.
    #[must_use]
    pub fn request(&self, peer: Endpoint) -> Request<'_> {
        Request {
            origin: Origin {
                scheme: Scheme::Https,
                host: API,
                port: 443,
            },
            peer,
            method: self.method,
            path_and_query: &self.path,
            length: Some(self.body.len() as u64),
            fields: &[],
        }
    }
}

const TOOLS: &[(&str, &str, &[&str])] = &[
    (
        "search_repositories",
        "Search repositories by name and description.",
        &["query"],
    ),
    (
        "list_issues",
        "List open issues and pull requests.",
        &["repo"],
    ),
    (
        "read_issue",
        "Read an issue or pull request.",
        &["repo", "number"],
    ),
    (
        "read_comments",
        "Read the conversation.",
        &["repo", "number"],
    ),
    ("open_issue", "Open an issue.", &["repo", "title", "body"]),
    (
        "comment",
        "Comment on an issue or pull request.",
        &["repo", "number", "body"],
    ),
    (
        "open_pull_request",
        "Propose a merge.",
        &["repo", "title", "body", "head", "base"],
    ),
    (
        "changed_files",
        "Read the patches of a pull request.",
        &["repo", "number"],
    ),
    (
        "review",
        "Submit a review.",
        &["repo", "number", "event", "body"],
    ),
    (
        "merge",
        "Merge a pull request.",
        &["repo", "number", "merge_method"],
    ),
    (
        "read_file",
        "Read base64 file contents on the default branch.",
        &["repo", "path"],
    ),
    ("notifications", "List unread notifications.", &[]),
    (
        "branches",
        "List branches and the commit at each tip.",
        &["repo"],
    ),
    (
        "create_branch",
        "Create a branch at a commit.",
        &["repo", "branch", "sha"],
    ),
    (
        "create_file",
        "Commit a new text file on a branch.",
        &["repo", "branch", "path", "text", "message"],
    ),
    (
        "update_file",
        "Replace a text file. Use its current blob SHA from read_file.",
        &["repo", "branch", "path", "text", "message", "sha"],
    ),
    (
        "reviews",
        "Read submitted pull request reviews.",
        &["repo", "number"],
    ),
    (
        "review_comments",
        "Read line comments on a pull request.",
        &["repo", "number"],
    ),
    (
        "read_pull_request",
        "Read a pull request including its head commit.",
        &["repo", "number"],
    ),
    (
        "comment_on_line",
        "Comment on a changed line on the new side of a pull request.",
        &["repo", "number", "path", "line", "commit_id", "body"],
    ),
];

/// Chat function definitions accepted by [`call`].
#[must_use]
pub fn tools() -> Value {
    TOOLS
        .iter()
        .map(|(name, description, args)| {
            let mut fields = json!({});
            for key in *args {
                fields[*key] = match *key {
                    "number" | "line" => json!({"type":"integer","minimum":1}),
                    "repo" => json!({"type":"string","description":"owner/name"}),
                    "branch" => json!({"type":"string","description":"Branch name without refs/heads/"}),
                    "sha" | "commit_id" => json!({"type":"string","pattern":"^[0-9a-f]{40}$"}),
                    "path" => json!({"type":"string","description":"File path from the root of the repository"}),
                    "merge_method" => json!({"type":"string","enum":["merge","rebase","squash"]}),
                    "event" => {
                        json!({"type":"string","enum":["APPROVE","COMMENT","REQUEST_CHANGES"]})
                    }
                    _ => json!({"type":"string"}),
                };
            }
            json!({"type":"function","function":{
                "name":name,"description":description,"parameters":{
                    "type":"object","properties":fields,"required":args,"additionalProperties":false
                }
            }})
        })
        .collect()
}

/// Converts a model call into a request. No action has been taken yet.
///
/// # Errors
/// Returns a description of an unknown tool or invalid arguments.
pub fn call(name: &str, args: &Value) -> Result<Call, String> {
    let (_, _, keys) = TOOLS
        .iter()
        .find(|(n, _, _)| *n == name)
        .ok_or_else(|| format!("Unknown tool {name}"))?;
    let mut body = arguments(args, keys)?;
    let get = |key: &str| args[key].as_str().unwrap_or_default();
    let repo = get("repo");
    let root = format!("/repos/{repo}");
    let number = args["number"].as_u64().unwrap_or_default();
    let (method, path) = match name {
        "search_repositories" => (
            "GET",
            format!("/search/repositories?q={}", encode(get("query"))),
        ),
        "list_issues" => ("GET", format!("{root}/issues")),
        "read_issue" => ("GET", format!("{root}/issues/{number}")),
        "read_comments" => ("GET", format!("{root}/issues/{number}/comments")),
        "open_issue" => ("POST", format!("{root}/issues")),
        "comment" => ("POST", format!("{root}/issues/{number}/comments")),
        "open_pull_request" => ("POST", format!("{root}/pulls")),
        "read_pull_request" => ("GET", format!("{root}/pulls/{number}")),
        "changed_files" => ("GET", format!("{root}/pulls/{number}/files")),
        "review" => ("POST", format!("{root}/pulls/{number}/reviews")),
        "reviews" => ("GET", format!("{root}/pulls/{number}/reviews")),
        "review_comments" => ("GET", format!("{root}/pulls/{number}/comments")),
        "comment_on_line" => {
            body["path"] = args["path"].clone();
            body["side"] = json!("RIGHT");
            ("POST", format!("{root}/pulls/{number}/comments"))
        }
        "merge" => ("PUT", format!("{root}/pulls/{number}/merge")),
        "branches" => ("GET", format!("{root}/branches")),
        "create_branch" => {
            body = json!({"ref":format!("refs/heads/{}",get("branch")),"sha":args["sha"]});
            ("POST", format!("{root}/git/refs"))
        }
        "read_file" | "create_file" | "update_file" => {
            let path = get("path")
                .split('/')
                .map(encode)
                .collect::<Vec<_>>()
                .join("/");
            let method = if name == "read_file" { "GET" } else { "PUT" };
            (method, format!("{root}/contents/{path}"))
        }
        "notifications" => ("GET", "/notifications".to_owned()),
        _ => return Err(format!("Unknown tool {name}")),
    };
    Ok(Call {
        method,
        path,
        body: if method == "GET" {
            String::new()
        } else {
            body.to_string()
        },
    })
}

fn arguments(args: &Value, keys: &[&str]) -> Result<Value, String> {
    let get = |key: &str| args[key].as_str().unwrap_or_default();
    if args
        .as_object()
        .is_none_or(|map| map.keys().any(|key| !keys.contains(&key.as_str())))
    {
        return Err("Unexpected arguments".into());
    }
    let mut body = json!({});
    for key in keys {
        match *key {
            "number" if args["number"].as_u64().is_some_and(|n| n > 0) => {}
            "number" => return Err("Expected a positive issue number".into()),
            "line" if args["line"].as_u64().is_some_and(|n| n > 0) => {
                body["line"] = args["line"].clone();
            }
            "line" => return Err("Expected a positive line number".into()),
            "sha" | "commit_id" if get(key).parse::<crate::git::Oid>().is_err() => {
                return Err(format!("Invalid {key}"));
            }
            "text" if args["text"].is_string() => {
                body["content"] = json!(STANDARD.encode(get("text")));
            }
            "repo" | "path" | "query" if !get(key).is_empty() => {}
            "body" if args[*key].is_string() => body[*key] = args[*key].clone(),
            _ if !get(key).is_empty() => body[*key] = args[*key].clone(),
            _ => return Err(format!("Missing {key}")),
        }
    }
    let repo = get("repo");
    if keys.contains(&"repo")
        && (!repo
            .split_once('/')
            .is_some_and(|(a, b)| !a.is_empty() && !b.is_empty() && !b.contains('/'))
            || repo.contains(['?', '#']))
    {
        return Err("Expected owner/name".into());
    }
    Ok(body)
}
