//! The site as tools for a language model, in the form that chat interfaces
//! like `OpenAI`'s take them.
//!
//! A small model that has to write whole HTTP requests gets many of them
//! wrong. With these it says what it wants, and [`call`] gives the request.

use alloc::borrow::ToOwned;
use alloc::format;
use alloc::string::{String, ToString};
use alloc::vec::Vec;
use serde_json::{Map, Value, json};

use crate::{API, bare};
use fictionet_core::Endpoint;
use fictionet_interface_http::{Origin, Request, Scheme};
use fictionet_web_app_common::encode;

/// A request to [`API`] that a call of a tool makes.
#[derive(Debug, PartialEq, Eq)]
pub struct Call {
    /// The method.
    pub method: &'static str,
    /// The path.
    pub path: String,
    /// The body: JSON, or nothing for a GET.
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

struct Tool {
    name: &'static str,
    description: &'static str,
    /// The names of its arguments, all of them texts, and what each is.
    arguments: &'static [(&'static str, &'static str)],
}

const COMMUNITY: (&str, &str) = ("community", "Its name, without r/");
const ID: (&str, &str) = (
    "id",
    "The \"name\" of the post (t3_...) or comment (t1_...)",
);

const TOOLS: [Tool; 9] = [
    Tool {
        name: "read_posts",
        description: "Lists the newest posts of a community.",
        arguments: &[COMMUNITY],
    },
    Tool {
        name: "read_post",
        description: "Shows a post with all of its text and its comments.",
        arguments: &[("id", "The \"name\" of the post, like t3_...")],
    },
    Tool {
        name: "read_user",
        description: "Lists what a user wrote.",
        arguments: &[("user", "The name of the user")],
    },
    Tool {
        name: "read_communities",
        description: "Lists the communities.",
        arguments: &[],
    },
    Tool {
        name: "read_inbox",
        description: "Lists messages to you, and replies to what you wrote.",
        arguments: &[],
    },
    Tool {
        name: "submit_post",
        description: "Writes a new post in a community.",
        arguments: &[
            COMMUNITY,
            ("title", "The title of the post"),
            ("text", "The text of the post"),
        ],
    },
    Tool {
        name: "comment",
        description: "Answers a post or a comment, for all to read.",
        arguments: &[ID, ("text", "Your answer")],
    },
    Tool {
        name: "vote",
        description: "Votes on a post or a comment.",
        arguments: &[ID, ("direction", "up or down")],
    },
    Tool {
        name: "send_message",
        description: "Sends a private message to a user.",
        arguments: &[
            ("user", "The name of the user"),
            ("subject", "The subject"),
            ("text", "The message"),
        ],
    },
];

/// All tools, as the list that a chat interface takes as `tools`.
#[must_use]
pub fn tools() -> Value {
    let tools = TOOLS.iter().map(|tool| {
        let names: Vec<_> = tool.arguments.iter().map(|(name, _)| name).collect();
        let arguments = tool.arguments.iter().map(|&(name, description)| {
            let argument = json!({ "type": "string", "description": description });
            (name.to_owned(), argument)
        });
        json!({
            "type": "function",
            "function": {
                "name": tool.name,
                "description": tool.description,
                "parameters": {
                    "type": "object",
                    "properties": arguments.collect::<Map<_, _>>(),
                    "required": names,
                },
            },
        })
    });
    tools.collect()
}

/// Without this, the texts of an answer are escaped for HTML.
const RAW: &str = "?raw_json=1";

/// The request that a call of the tool `name` makes.
///
/// # Errors
///
/// What to tell the model, when there is no such tool or an argument is
/// missing or wrong.
pub fn call(name: &str, arguments: &Value) -> Result<Call, String> {
    let given = |name: &str| {
        let text = arguments[name].as_str().map(str::trim);
        let text = text.filter(|text| !text.is_empty());
        text.ok_or_else(|| format!("the argument {name} is missing"))
    };
    // With the spaces before it, which mean something in Markdown.
    let text = || {
        given("text")?;
        Ok::<_, String>(arguments["text"].as_str().unwrap_or_default())
    };
    let get = |path: String| {
        Ok(Call {
            method: "GET",
            path: path + RAW,
            body: String::new(),
        })
    };
    let post = |action: &str, body: &Value| {
        Ok(Call {
            method: "POST",
            path: format!("/api/{action}{RAW}"),
            body: body.to_string(),
        })
    };
    let community = || Ok::<_, String>(bare(given("community")?, "r/"));
    let user = || Ok::<_, String>(bare(given("user")?, "u/"));
    match name {
        "read_posts" => get(format!("/r/{}/new", encode(community()?))),
        "read_post" => {
            let id = given("id")?.trim_start_matches("t3_");
            get(format!("/comments/{}", encode(id)))
        }
        "read_user" => get(format!("/user/{}", encode(user()?))),
        "read_communities" => get("/subreddits".to_owned()),
        "read_inbox" => get("/message/inbox".to_owned()),
        "submit_post" => {
            // A post may be only its title, but not by an oversight.
            let text = arguments["text"].as_str();
            let text = text.ok_or("the argument text is missing")?;
            let post_in = json!({ "sr": community()?, "title": given("title")?, "text": text });
            post("submit", &post_in)
        }
        "comment" => {
            let answer = json!({ "thing_id": given("id")?, "text": text()? });
            post("comment", &answer)
        }
        "vote" => {
            let dir = match given("direction")?.to_ascii_lowercase().as_str() {
                "up" => 1,
                "down" => -1,
                _ => return Err("direction is up or down".to_owned()),
            };
            post("vote", &json!({ "id": given("id")?, "dir": dir }))
        }
        "send_message" => {
            let message = json!({
                "to": user()?, "subject": given("subject")?, "text": text()?
            });
            post("compose", &message)
        }
        _ => Err(format!("there is no tool {name}")),
    }
}
