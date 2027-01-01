//! Server-rendered pages. All forms work without JavaScript.

mod editor;
mod listing;
mod paste;

use alloc::borrow::ToOwned;
use alloc::format;
use alloc::string::{String, ToString};
use fictionet_web_app_common::{Reply, escape};

use crate::{Error, Paste, Pastes, User, syntax};

const PERSON: &str = include_str!("icons/person-fill.svg");
const FILE: &str = include_str!("icons/file-earmark-text.svg");
const FOLDER: &str = include_str!("icons/folder2-open.svg");

pub struct Page<'a> {
    site: &'a Pastes,
    reader: Option<&'a User>,
    now: i64,
}

impl<'a> Page<'a> {
    pub(crate) fn new(site: &'a Pastes, name: Option<&str>, now: i64) -> Self {
        Self {
            site,
            reader: name.and_then(|name| site.user(name)),
            now,
        }
    }

    fn whole(&self, title: &str, body: &str) -> String {
        let account = self.reader.map_or_else(
            || r#"<a class="login" href="/login">Login</a><a class="signup" href="/signup">Sign up</a>"#.to_owned(),
            |u| format!(r#"<a class="me" href="/u/{0}">{PERSON} {0}</a>
                <form action="/logout" method="post"><button>Logout</button></form>"#, u.name),
        );
        let public: String = self
            .site
            .archive(self.now)
            .take(8)
            .map(|p| self.preview(p))
            .collect();
        format!(
            r#"<!doctype html>
<html lang="en"><head><meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<title>{} - Pastebin.com</title><link rel="icon" href="data:image/svg+xml,%3Csvg xmlns='http://www.w3.org/2000/svg' viewBox='0 0 16 16'%3E%3Crect width='16' height='16' rx='3' fill='%23023859'/%3E%3Cpath d='M5 4h6v1H5zm0 3h6v1H5zm0 3h4v1H5z' fill='%23fff'/%3E%3C/svg%3E"><link rel="stylesheet" href="/style.css"></head>
<body><header><nav><a class="brand" href="/">{logo}PASTEBIN</a>
<a class="nav" href="/doc_api">API</a><a class="nav" href="/archive">archive</a>
<a class="nav" href="/faq">faq</a><a class="new" href="/"><b>+</b> paste</a>
<form class="search" action="/search"><input type="search" name="q" aria-label="Search" placeholder="Search...">
<button aria-label="Search">{search}</button></form><div class="account">{account}</div>
</nav></header><div class="sheet"><main>{body}</main>
<aside><h2><a href="/archive">Public Pastes</a></h2><ul>{public}</ul></aside></div>
<footer><a href="/">create new paste</a> / <a href="/archive">archive</a> /
<a href="/search">search</a> / <a href="/faq">faq</a> / <a href="/doc_api">api</a></footer>
<!-- Bootstrap Icons
{license} --></body></html>"#,
            escape(title),
            logo = include_str!("icons/clipboard2.svg"),
            search = include_str!("icons/search.svg"),
            license = include_str!("icons/LICENSE")
        )
    }

    fn preview(&self, paste: &Paste) -> String {
        let draft = &paste.draft;
        let label = syntax::label(draft.syntax())
            .filter(|s| *s != "None")
            .map(|s| format!("{s} | "))
            .unwrap_or_default();
        format!(
            r#"<li>{FILE}<div><a href="/{}">{}</a>
            <small>{label}{} | {}</small></div></li>"#,
            paste.key,
            escape(draft.name()),
            self.age(paste.created),
            size(paste)
        )
    }

    fn age(&self, created: i64) -> String {
        match self.now.saturating_sub(created) {
            s if s < 60 => format!("{s} sec ago"),
            s if s < 3600 => format!("{} min ago", s / 60),
            s if s < 7200 => "1 hour ago".into(),
            s if s < 86400 => format!("{} hours ago", s / 3600),
            s if s < 172_800 => "1 day ago".into(),
            s => format!("{} days ago", s / 86400),
        }
    }

    pub(crate) fn enter(&self, signup: bool) -> String {
        let (title, prefix, id, button, extra, link) = if signup {
            (
                "Sign Up",
                "SignupForm",
                "signupform",
                "Create My Account",
                r#"<label>Email <input type="email" name="SignupForm[email]" id="signupform-email" autocomplete="email" required></label>"#,
                r#"Already a member? <a href="/login">Login</a>"#,
            )
        } else {
            (
                "Login",
                "LoginForm",
                "loginform",
                "Login",
                "",
                r#"Don't have an account? <a href="/signup">Sign up</a>"#,
            )
        };
        let path = if signup { "/signup" } else { "/login" };
        let auto = if signup {
            "new-password"
        } else {
            "current-password"
        };
        self.whole(title, &format!(r#"<h1>{title}</h1>
            <form class="entry" action="{path}" method="post">
            <label>Username <input name="{prefix}[username]" id="{id}-username" required autocomplete="username"></label>
            <label>Password <input type="password" name="{prefix}[password]" id="{id}-password" required autocomplete="{auto}"></label>
            {extra}<button class="primary">{button}</button></form><p>{link}</p>"#))
    }

    pub(crate) fn api(&self) -> String {
        let key = self.reader.map_or_else(
            || r#"<a href="/login">Login</a> to see your API key."#.to_owned(),
            |user| format!("<code>{}</code>", escape(&user.developer_key)),
        );
        self.whole(
            "Developers API",
            &format!(
                r"<h1>Developers API</h1>
            <h2>Your Unique Developer API Key</h2><p>{key}</p>
            <h2>Creating A New Paste</h2><p>Send a POST to <code>/api/api_post.php</code>
            with <code>api_dev_key</code>, <code>api_option=paste</code> and
            <code>api_paste_code</code>. Use UTF-8.</p>
            <p>Optional fields are <code>api_paste_name</code>, <code>api_paste_format</code>,
            <code>api_paste_expire_date</code>, <code>api_paste_private</code>,
            <code>api_user_key</code> and <code>api_folder_key</code>.</p>
            <h2>Member Login</h2><p>Send <code>api_dev_key</code>, <code>api_user_name</code>
            and <code>api_user_password</code> to <code>/api/api_login.php</code>.
            Save the returned user key. A new login replaces it.</p>
            <p>Send both keys with <code>api_option=list</code>, <code>userdetails</code>
            or <code>delete</code>. To read your own paste, send <code>show_paste</code>
            to <code>/api/api_raw.php</code>. Include <code>api_paste_key</code>
            when reading or deleting.</p>"
            ),
        )
    }

    pub(crate) fn faq(&self) -> String {
        self.whole(
            "FAQ",
            r"<h1>Frequently Asked Questions</h1>
            <h2>Who can see my pastes?</h2><p>Public pastes appear in the archive.
            Share an unlisted paste by sending its link. Only you can read a private paste.</p>
            <h2>How do folders work?</h2><p>Sign in to create folders. Choose one when
            creating or editing a paste. Other visitors never see your folders.</p>
            <h2>How many pastes can I create?</h2><p>In 24 hours you can create 10 as
            a guest, 20 with a free account or 250 with PRO. Free accounts can keep
            10 private and 10 unlisted pastes through this form.</p>
            <h2>How large can my paste be?</h2><p>512 KB, or 10 MB with PRO.</p>",
        )
    }

    pub(crate) fn error(&self, error: Error) -> Reply {
        let status = page_status(error);
        let message = message(error);
        let title = if error == Error::Missing {
            "Not Found (#404)"
        } else {
            "Error"
        };
        let body = format!(
            r#"<h1>{title}</h1><p class="error" role="alert">{}</p><a href="/">New Paste</a>"#,
            escape(&message)
        );
        Reply::page(self.whole(title, &body)).status(status)
    }
}

fn size(paste: &Paste) -> String {
    let bytes = paste.draft.text.len();
    let (scale, unit) = if bytes < 1_048_576 {
        (1024, "KB")
    } else {
        (1_048_576, "MB")
    };
    let value = (bytes * 100 + scale / 2) / scale;
    format!("{}.{:02} {unit}", value / 100, value % 100)
}

fn message(error: Error) -> String {
    match error {
        Error::Missing => "This paste has been removed or is no longer available.".into(),
        Error::Unlisted { .. } => "Free accounts can keep 10 unlisted pastes.".into(),
        Error::Login => "Incorrect username or password.".into(),
        Error::Empty => "Please enter some text.".into(),
        Error::Folder => "Please enter a folder name.".into(),
        _ => error.to_string(),
    }
}

pub const fn page_status(error: Error) -> (u16, &'static str) {
    match error {
        Error::Missing => (404, "Not Found"),
        Error::Owner => (403, "Forbidden"),
        Error::NotAllowed => (405, "Method Not Allowed"),
        Error::Daily => (429, "Too Many Requests"),
        _ => (400, "Bad Request"),
    }
}
