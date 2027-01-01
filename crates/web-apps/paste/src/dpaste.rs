//! dpaste accepts a regular form or curl's multipart form on the same path.

use alloc::borrow::ToOwned;
use alloc::format;
use alloc::string::{String, ToString};
use fictionet_web_app_common::{Reply, Request, Url, credentials, escape};
use time::OffsetDateTime;

use crate::web::fields;
use crate::{Action, DPASTE, Error, Pastes, Post};

pub fn answer(site: &mut Pastes, request: &Request<'_>, url: &Url) -> Reply {
    let result = match (request.method, &url.parts()[..]) {
        ("POST", ["api", "v2"]) => upload(site, request, true),
        ("POST", []) => upload(site, request, false),
        ("DELETE", ["api", "delete", id] | ["api", "v2", "delete", id]) => {
            remove(site, request, id)
        }
        ("GET" | "HEAD", ["favicon.ico"]) => Ok(Reply {
            status: 204,
            reason: "No Content",
            headers: alloc::vec![],
            body: alloc::vec![],
        }),
        ("GET" | "HEAD", [key]) => get(site, key, request.time),
        ("GET" | "HEAD", []) => Ok(Reply::page(home())),
        (_, [] | ["api", "v2"] | ["api", "delete", _] | ["api", "v2", "delete", _]) => {
            Err(Error::NotAllowed)
        }
        _ => Err(Error::Missing),
    };
    result.unwrap_or_else(|error| {
        let (status, message) = match error {
            Error::Owner => ((403, "Forbidden"), "Must authenticate as item poster"),
            Error::Login => ((401, "Unauthorized"), "Invalid API token"),
            Error::Missing => ((404, "Not Found"), "Not Found"),
            Error::NotAllowed => ((405, "Method Not Allowed"), "Method Not Allowed"),
            Error::Empty => ((400, "Bad Request"), "Content is required."),
            _ => return Reply::ok("text/plain", error.to_string()).status((400, "Bad Request")),
        };
        Reply::ok("text/plain", message).status(status)
    })
}

fn account(site: &Pastes, request: &Request<'_>) -> Result<Option<String>, Error> {
    if request.authorization.is_empty() {
        return Ok(None);
    }
    let token = credentials(request.authorization, "Bearer").ok_or(Error::Login)?;
    site.tokens
        .get(token)
        .cloned()
        .map(Some)
        .ok_or(Error::Login)
}

fn upload(site: &mut Pastes, request: &Request<'_>, api: bool) -> Result<Reply, Error> {
    let user = account(site, request)?;
    let fields = fields(request.body)?;
    let id = site.fresh(&request.random, true);
    let post = Post {
        content: fields.raw("content").into(),
        title: fields.get("title").into(),
        syntax: fields.given("syntax").unwrap_or("text").into(),
        expiry_days: fields
            .given("expiry_days")
            .unwrap_or("1")
            .parse()
            .map_err(|_| Error::Days)?,
    };
    let action = Action::Upload {
        id: id.clone(),
        post,
    };
    site.act(user.as_deref(), request.time, action)?;
    if !api {
        return Ok(Reply::see_other(format!("/{id}")));
    }
    let url = format!("https://{DPASTE}/{id}");
    let expires = site.items[&id].expires();
    Ok(Reply::ok("text/plain; charset=utf-8", url.clone())
        .status((201, "Created"))
        .with("Location", url)
        .with("Expires", date(expires)))
}

fn date(time: i64) -> String {
    let Ok(when) = OffsetDateTime::from_unix_timestamp(time) else {
        return "0".to_owned();
    };
    format!(
        "{}, {:02} {} {:04} {:02}:{:02}:{:02} GMT",
        &when.weekday().to_string()[..3],
        when.day(),
        &when.month().to_string()[..3],
        when.year(),
        when.hour(),
        when.minute(),
        when.second()
    )
}

fn remove(site: &mut Pastes, request: &Request<'_>, id: &str) -> Result<Reply, Error> {
    let user = account(site, request)?.ok_or(Error::Owner)?;
    site.act(Some(&user), request.time, Action::Remove { id: id.into() })?;
    Ok(Reply {
        status: 204,
        reason: "No Content",
        headers: alloc::vec![],
        body: alloc::vec![],
    })
}

fn get(site: &Pastes, key: &str, now: i64) -> Result<Reply, Error> {
    let (key, raw) = key
        .strip_suffix(".txt")
        .map_or((key, false), |key| (key, true));
    let item = site
        .items
        .get(&key.to_ascii_uppercase())
        .filter(|p| p.available(now))
        .ok_or(Error::Missing)?;
    if raw {
        return Ok(Reply::ok(
            "text/plain; charset=utf-8",
            item.post.content.as_bytes(),
        ));
    }
    let post = &item.post;
    let title = if post.title.is_empty() {
        "Untitled".into()
    } else {
        escape(&post.title)
    };
    let body = format!(
        "<h1>{title}</h1><p>https://{DPASTE}/{}<br>{} bytes of {}</p>\
        <a href=\"/{}.txt\">RAW TEXT</a><pre>\n{}</pre>",
        item.id,
        post.content.len(),
        escape(&post.syntax),
        item.id,
        escape(&post.content)
    );
    Ok(Reply::page(page(&body)))
}

fn home() -> String {
    page(
        r#"<form method="post" action="/">
        <h1><label for="content">New item</label></h1>
        <textarea id="content" name="content" rows="18" required></textarea>
        <div class="fields"><label>Title <input name="title"></label>
        <label>Syntax <input name="syntax" value="text"></label>
        <label>Expiry in days <input type="number" name="expiry_days" min="1" max="365" value="1"></label></div>
        <button>Paste</button></form>"#,
    )
}

fn page(body: &str) -> String {
    format!(
        r#"<!doctype html><html lang="en"><meta charset="utf-8">
        <meta name="viewport" content="width=device-width, initial-scale=1">
        <title>dpaste</title><link rel="icon" href="data:image/svg+xml,%3Csvg xmlns='http://www.w3.org/2000/svg' viewBox='0 0 16 16'%3E%3Crect width='16' height='16' rx='3' fill='%2320629a'/%3E%3Cpath d='M5 4h6v1H5zm0 3h6v1H5zm0 3h4v1H5z' fill='%23fff'/%3E%3C/svg%3E"><style>
        body {{font:16px system-ui;color:#333;margin:2rem auto;padding:0 1rem;max-width:68rem}}
        a {{color:#20629a}} nav {{border-bottom:2px solid #bbb;padding-bottom:.8rem}}
        pre,textarea {{font:15px/1.5 monospace;background:#f8f8f8;border:1px solid #ccc;
            padding:1rem;width:100%;box-sizing:border-box;overflow:auto}}
        .fields {{display:flex;flex-wrap:wrap;gap:.75rem 1rem;margin:1rem 0}}
        .fields label {{display:flex;flex-direction:column;gap:.25rem}}
        input,button {{padding:.4rem}} button {{background:#20629a;color:white;border:0;cursor:pointer}}
        :focus-visible {{outline:2px solid #20629a;outline-offset:1px}}
        </style><nav><a href="/">dpaste</a> &nbsp; <a href="/">New</a></nav>{body}</html>"#
    )
}
