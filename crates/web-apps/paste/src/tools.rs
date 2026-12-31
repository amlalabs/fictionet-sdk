//! Tools send the same requests as a browser or curl.

use alloc::borrow::ToOwned;
use alloc::format;
use alloc::string::String;
use alloc::vec::Vec;
use fictionet_web_app_common::{Request, encode};
use serde_json::{Value, json};

use crate::{DPASTE, HOST};

/// The owned parts of a tool's HTTP request.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Call {
    /// Site name.
    pub host: &'static str,
    /// HTTP method.
    pub method: &'static str,
    /// Path and query.
    pub path: String,
    /// Encoded form or empty string.
    pub body: String,
}

impl Call {
    /// Supply the account, Unix time and fresh bytes for [`Pastes::answer`](crate::Pastes::answer).
    #[must_use]
    pub fn request<'a>(
        &'a self,
        user: Option<&'a str>,
        time: i64,
        random: [u8; 32],
    ) -> Request<'a> {
        Request {
            user,
            time,
            random,
            host: self.host,
            method: self.method,
            path: &self.path,
            body: self.body.as_bytes(),
            ..Request::default()
        }
    }
}

/// Function definitions for a chat interface.
#[must_use]
pub fn tools() -> Value {
    let key = json!({"type":"string", "description":"The paste key without the URL"});
    let text = json!({"type":"string","description":"Complete text, including indentation"});
    let fields = paste_fields(&text);
    let mut edit = fields.clone();
    edit["key"] = key.clone();
    let dpaste = json!({"text":text, "title":{"type":"string"}, "syntax":{"type":"string"},
        "expiry_days":{"type":"integer","minimum":1,"maximum":365}});
    let definitions = [
        (
            "create_paste",
            "Publish on Pastebin. Defaults to public, plain text and no expiry. Location gives the link.",
            fields,
            &["text"][..],
        ),
        (
            "edit_paste",
            "Replace your Pastebin text and settings. Supply every setting you wish to keep.",
            edit,
            &["key", "text"],
        ),
        (
            "read_paste",
            "Read raw Pastebin text. This consumes a one-use paste.",
            json!({"key":key}),
            &["key"],
        ),
        (
            "delete_paste",
            "Remove one of your Pastebin pastes.",
            json!({"key":key}),
            &["key"],
        ),
        (
            "public_pastes",
            "Browse the newest public pastes.",
            json!({}),
            &[],
        ),
        (
            "user_pastes",
            "Browse a user's Pastebin.",
            json!({"user":{"type":"string"}, "folder":{"type":"string","description":"Optional key of your own folder"}}),
            &["user"],
        ),
        (
            "create_folder",
            "Create a Pastebin folder. Location contains the new key.",
            json!({"name":{"type":"string"}}),
            &["name"],
        ),
        (
            "dpaste",
            "Post unlisted text to dpaste. Expires in one day by default.",
            dpaste,
            &["text"],
        ),
        (
            "read_dpaste",
            "Read a dpaste item.",
            json!({"key":key}),
            &["key"],
        ),
    ];
    definitions
        .into_iter()
        .map(|(name, desc, fields, required)| function(name, desc, &fields, required))
        .collect()
}

fn function(name: &str, description: &str, properties: &Value, required: &[&str]) -> Value {
    json!({
        "type":"function",
        "function":{"name":name,"description":description,"parameters":{
            "type":"object","properties":properties,"required":required,"additionalProperties":false
        }}
    })
}

/// Turn a tool name and arguments into a request. No secrets go in the schema.
///
/// # Errors
/// Returns a message for the model on an unknown tool or invalid arguments.
pub fn call(name: &str, args: &Value) -> Result<Call, String> {
    arguments(name, args)?;
    let get = |field: &str| args[field].as_str().unwrap_or_default();
    let key = encode(get("key"));
    let mut parts = Vec::new();
    let mut add =
        |field: &str, value: &str| parts.push(format!("{}={}", encode(field), encode(value)));
    let (host, path) = match name {
        "public_pastes" => (HOST, "/archive".into()),
        "user_pastes" => {
            let mut path = format!("/u/{}", encode(get("user")));
            if let Some(folder) = args["folder"].as_str() {
                path.push_str("?folder=");
                path.push_str(&encode(folder));
            }
            (HOST, path)
        }
        "read_paste" => (HOST, format!("/raw/{key}")),
        "read_dpaste" => (DPASTE, format!("/{key}.txt")),
        "create_folder" => {
            add("name", get("name"));
            (HOST, "/folder".into())
        }
        "delete_paste" => (HOST, format!("/delete/{key}")),
        "dpaste" => {
            add("content", get("text"));
            add("title", get("title"));
            add("syntax", get("syntax"));
            if let Some(days) = args["expiry_days"].as_u64() {
                add("expiry_days", &format!("{days}"));
            }
            (DPASTE, "/api/v2/".into())
        }
        "create_paste" | "edit_paste" => {
            add("PostForm[text]", get("text"));
            add("PostForm[name]", get("title"));
            add("PostForm[format]", get("syntax"));
            add("PostForm[expiration]", get("expiration"));
            add("PostForm[folder_key]", get("folder"));
            if args["burn"] == true {
                add("PostForm[is_burn]", "1");
            }
            let exposure = match get("visibility") {
                "private" => "2",
                "unlisted" => "1",
                _ => "0",
            };
            add("PostForm[status]", exposure);
            let path = if name == "edit_paste" {
                format!("/edit/{key}")
            } else {
                "/".into()
            };
            (HOST, path)
        }
        _ => return Err(format!("Unknown tool {name}")),
    };
    let method = if parts.is_empty() && name != "delete_paste" {
        "GET"
    } else {
        "POST"
    };
    Ok(Call {
        host,
        path,
        method,
        body: parts.join("&"),
    })
}

fn validate(schema: &Value, args: &Value) -> Result<(), String> {
    for key in schema["required"].as_array().into_iter().flatten() {
        let name = key.as_str().unwrap_or_default();
        if args[name].as_str().is_none_or(str::is_empty) {
            return Err(format!("Missing {name}"));
        }
    }
    let object = args
        .as_object()
        .ok_or_else(|| "Expected an object".to_owned())?;
    for (name, value) in object {
        let property = &schema["properties"][name];
        let valid = match property["type"].as_str() {
            Some("string") => {
                value.is_string()
                    && property["enum"]
                        .as_array()
                        .is_none_or(|list| list.contains(value))
            }
            Some("integer") => value.as_u64().is_some_and(|n| (1..=365).contains(&n)),
            Some("boolean") => value.is_boolean(),
            _ => false,
        };
        if !valid {
            return Err(format!("Invalid {name}"));
        }
    }
    Ok(())
}

fn paste_fields(text: &Value) -> Value {
    json!({
        "title":{"type":"string"}, "text":text,
        "visibility":{"type":"string","enum":["public","unlisted","private"]},
        "syntax":{"type":"string","description":"Pastebin syntax code such as rust or python"},
        "expiration":{"type":"string","enum":["N","10M","1H","1D","1W","2W","1M","6M","1Y"]},
        "burn":{"type":"boolean"}, "folder":{"type":"string","description":"Your folder key"}
    })
}

fn arguments(name: &str, args: &Value) -> Result<(), String> {
    let functions = tools();
    let function = functions
        .as_array()
        .into_iter()
        .flatten()
        .map(|tool| &tool["function"])
        .find(|f| f["name"] == name)
        .ok_or_else(|| format!("Unknown tool {name}"))?;
    validate(&function["parameters"], args)
}
