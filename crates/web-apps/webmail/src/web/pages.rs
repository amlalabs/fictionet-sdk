//! Render plain text only. Attachments are downloaded as opaque bytes.
use super::{Response, Session, Webmail, folder};
use crate::{Folder, Letter};
use alloc::{format, string::String, vec, vec::Vec};
use core::fmt::Write;
use fictionet_interface_http::Bytes;
use fictionet_proto_message::{Address, Limits, Message, addresses};
use fictionet_web_app_common::{Url, encode, escape};

fn page_status(status: u16, title: &str, content: &str) -> Response {
    let html = format!(
        r#"<!doctype html><html lang="en"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width, initial-scale=1"><title>{} · Postbox</title><style>{}</style></head><body><main>{content}</main></body></html>"#,
        escape(title),
        include_str!("style.css")
    );
    Response {
        status,
        fields: vec![("Content-Type".into(), b"text/html; charset=utf-8".to_vec())],
        body: Bytes::new(html.into_bytes().into()),
    }
}

fn page(title: &str, content: &str) -> Response {
    page_status(200, title, content)
}

pub(super) fn login(notice: Option<&str>) -> Response {
    let alert = notice
        .map(|text| format!(r#"<p role="alert">{}</p>"#, escape(text)))
        .unwrap_or_default();
    let status = if notice.is_some() { 401 } else { 200 };
    page_status(
        status,
        "Sign in",
        &format!(
            r#"<section class="login"><strong>Postbox</strong><h1>Sign in</h1>{alert}<form action="/login" method="post"><label>Email <input type="email" name="address" autocomplete="username" required></label><label>Password <input type="password" name="password" autocomplete="current-password" required></label><button>Open inbox</button></form></section>"#
        ),
    )
}

pub(super) fn error(status: u16, signed_in: bool) -> Response {
    let (title, detail) = match status {
        400 => ("Bad request", "The submitted form could not be accepted."),
        401 => ("Sign in required", "Your credentials were not accepted."),
        403 => ("Request refused", "The form token was missing or expired."),
        404 => ("Not found", "That page or message does not exist."),
        405 => ("Method not allowed", "That request method is not allowed."),
        413 => ("Too large", "The submission exceeded the size limit."),
        415 => ("Unsupported format", "The request format is not supported."),
        421 => ("Wrong host", "This mailbox is served at mail.test."),
        422 => ("Unreadable message", "The message could not be decoded."),
        503 => ("Unavailable", "Please try again."),
        _ => ("Error", "The request could not be completed."),
    };
    let (href, label) = if signed_in {
        ("/", "Back to inbox")
    } else {
        ("/login", "Back to sign in")
    };
    page_status(
        status,
        title,
        &format!(
            r#"<section class="login"><strong>Postbox</strong><h1>{title}</h1><p role="alert">{detail}</p><p><a href="{href}">{label}</a></p></section>"#
        ),
    )
}

const FOLDERS: &str = r#"<select name="folder" aria-label="Folder"><option value="inbox">Inbox</option><option value="archive">Archive</option><option value="spam">Spam</option><option value="trash">Trash</option></select>"#;

fn frame(session: &Session, csrf: &str) -> String {
    format!(
        r#"<header><strong>Postbox</strong><span>{}</span><form method="post" action="/logout">{csrf}<button>Sign out</button></form></header>
    <nav><a href="/compose">Compose</a><a href="/">Inbox</a><a href="/sent">Sent</a><a href="/archive">Archive</a><a href="/spam">Spam</a><a href="/trash">Trash</a><a href="/filters">Filters</a></nav>
    <form role="search" action="/search"><label><span class="sr">Search sender or subject</span><input type="search" title="Search sender or subject" name="q" placeholder="Search sender or subject"></label><button>Search</button></form>"#,
        escape(&session.user)
    )
}

fn first_mailbox(header: &str) -> Option<String> {
    let list = addresses(header).ok()?;
    let Address::Mailbox(a) = list.first()? else {
        return None;
    };
    Some(format!("{}@{}", a.local, a.domain))
}

fn editor(out: &mut String, csrf: &str, user: &str, parent: Option<&Letter>) {
    let mut to = String::new();
    let mut subject = String::new();
    let reply = if let Some(m) = parent {
        if let Some(sender) = first_mailbox(&m.from) {
            if sender.eq_ignore_ascii_case(user)
                && let Ok(raw) = parsed(m)
                && let Some(field) = raw.field("To")
                && let Some(recipient) = first_mailbox(&field.unfolded())
            {
                to = recipient;
            } else {
                to = sender;
            }
        }
        let trimmed = m.subject.trim_start();
        if trimmed
            .as_bytes()
            .get(..3)
            .is_some_and(|prefix| prefix.eq_ignore_ascii_case(b"re:"))
        {
            subject = String::from(trimmed);
        } else {
            subject = format!("Re: {}", m.subject);
        }
        format!(r#"<input type="hidden" name="reply_to" value="{}">"#, m.uid)
    } else {
        String::new()
    };
    let _ = write!(
        out,
        r#"<h2>{}</h2><form method="post" action="/send" enctype="multipart/form-data">{csrf}{reply}
    <label>To <input type="email" required name="to" value="{}"></label>
    <label>Subject <input name="subject" value="{}"></label>
    <label>Message <textarea name="text" rows="8"></textarea></label>
    <label>Attach file <input type="file" name="file"></label>
    <label>Send file as <input name="filename" placeholder="attachment.bin"></label><button>Send</button></form>"#,
        if parent.is_some() {
            "Reply"
        } else {
            "New message"
        },
        escape(&to),
        escape(&subject)
    );
}

fn parts<'a>(m: &'a Message<'a>, out: &mut Vec<&'a Message<'a>>) {
    if m.filename().is_some() || m.parts.is_empty() {
        out.push(m);
    } else {
        for part in &m.parts {
            parts(part, out);
        }
    }
}

fn parsed(letter: &Letter) -> Result<Message<'_>, u16> {
    Message::parse(letter.raw.as_ref(), Limits::default()).map_err(|_| 422)
}

fn show(out: &mut String, letter: &Letter, csrf: &str) -> Result<(), u16> {
    let _ = write!(
        out,
        "<article><h2>{}</h2><p>{}</p>",
        escape(&letter.subject),
        escape(&letter.from)
    );
    let m = parsed(letter)?;
    let mut items = Vec::new();
    parts(&m, &mut items);
    for (index, part) in items.iter().enumerate() {
        if part.media.kind == "text/plain" && part.filename().is_none() {
            if let Ok(data) = part.decoded() {
                let _ = write!(
                    out,
                    "<pre>{}</pre>",
                    escape(&String::from_utf8_lossy(&data))
                );
            }
        } else {
            let _ = write!(
                out,
                r#"<a href="/attachment/{}/{index}">Download {}</a>"#,
                letter.uid,
                escape(part.filename().unwrap_or("part"))
            );
        }
    }
    let _ = write!(
        out,
        r#"<form class="move" method="post" action="/file">{csrf}<input type="hidden" name="uid" value="{}"><label class="inline">Folder {FOLDERS}</label><button>Move</button></form></article>"#,
        letter.uid
    );
    Ok(())
}

fn disposition(raw: Option<&str>) -> String {
    let base = raw
        .and_then(|s| s.rsplit(['/', '\\']).next())
        .unwrap_or("part");
    let clean: String = base.chars().filter(|c| !c.is_control()).collect();
    let clean = clean.trim();
    let name = if clean.is_empty() || clean == "." || clean == ".." {
        "part"
    } else {
        clean
    };
    let fallback: String = name
        .chars()
        .map(|c| {
            if c.is_ascii_graphic() && c != '"' && c != '\\' && c != ';' {
                c
            } else if c == ' ' {
                ' '
            } else {
                '_'
            }
        })
        .collect();
    format!(
        r#"attachment; filename="{fallback}"; filename*=UTF-8''{}"#,
        encode(name)
    )
}

fn download(letter: &Letter, index: usize) -> Result<Response, u16> {
    let m = parsed(letter)?;
    let mut items = Vec::new();
    parts(&m, &mut items);
    let part = items.get(index).ok_or(404u16)?;
    let bytes = part.decoded().map_err(|_| 422u16)?;
    Ok(Response {
        status: 200,
        fields: vec![
            ("Content-Type".into(), b"application/octet-stream".to_vec()),
            (
                "Content-Disposition".into(),
                disposition(part.filename()).into_bytes(),
            ),
        ],
        body: Bytes::new(bytes.into()),
    })
}

impl Webmail {
    pub(super) fn page(&mut self, s: &Session, url: &Url, mark: bool) -> Result<Response, u16> {
        let user = &s.user;
        let csrf = format!(r#"<input type="hidden" name="csrf" value="{}">"#, s.csrf);
        let mut out = frame(s, &csrf);
        let parts = url.parts();
        let title = match parts.as_slice() {
            ["compose"] => {
                editor(&mut out, &csrf, user, None);
                "Compose"
            }
            ["filters"] => {
                filters(
                    &mut out,
                    &csrf,
                    &self.accounts.get(user).ok_or(404u16)?.rules,
                );
                "Filters"
            }
            ["message", number] => {
                let id = number.parse().map_err(|_| 404u16)?;
                let letter = self.letter(user, id).ok_or(404u16)?;
                let mut shown = Vec::new();
                for message in self.thread(user, id) {
                    shown.push(message.uid);
                    show(&mut out, message, &csrf)?;
                }
                editor(&mut out, &csrf, user, Some(letter));
                if mark && let Some(account) = self.accounts.get_mut(user) {
                    for uid in shown {
                        if let Some(m) = account.letters.get_mut(&uid) {
                            m.seen = true;
                        }
                    }
                }
                "Conversation"
            }
            ["attachment", number, index] => {
                let m = self
                    .letter(user, number.parse().map_err(|_| 404u16)?)
                    .ok_or(404u16)?;
                return download(m, index.parse().map_err(|_| 404u16)?);
            }
            _ => {
                let (where_, title) = match parts.as_slice() {
                    [] => (Some(Folder::Inbox), "Inbox"),
                    ["search"] => (None, "Search"),
                    [name] => (Some(folder(name).ok_or(404u16)?), *name),
                    _ => return Err(404),
                };
                let _ = write!(out, "<h1>{}</h1>", escape(title));
                let mut count = 0;
                for m in self.search(user, where_, url.query.get("q")) {
                    let _ = write!(
                        out,
                        r#"<a class="row {}" href="/message/{}"><span>{}</span><span>{}</span></a>"#,
                        if m.seen { "read" } else { "new" },
                        m.uid,
                        escape(&m.from),
                        escape(&m.subject)
                    );
                    count += 1;
                }
                if count == 0 {
                    out.push_str("<p>No messages here.</p>");
                }
                title
            }
        };
        Ok(page(title, &out))
    }
}

fn filters(out: &mut String, csrf: &str, rules: &[crate::Filter]) {
    out.push_str("<h1>Filters</h1>");
    for rule in rules {
        let _ = write!(
            out,
            "<p>{} → {:?} {}</p>",
            escape(&rule.contains),
            rule.folder,
            escape(rule.forward.as_deref().unwrap_or_default())
        );
    }
    let _ = write!(
        out,
        r#"<form action="/filter" method="post">{csrf}<label>Sender or subject contains <input name="contains"></label><label>Move to folder {FOLDERS}</label><label>Forward a copy to <input type="email" name="forward"></label><button>Add filter</button></form>"#
    );
}
