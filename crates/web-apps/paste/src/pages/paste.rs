//! Reading a paste.

use alloc::format;
use alloc::string::{String, ToString};
use core::fmt::Write;
use fictionet_web_app_common::escape;
use time::OffsetDateTime;

use super::{PERSON, Page, size};
use crate::{Paste, syntax};

impl Page<'_> {
    pub(crate) fn confirm(&self, paste: &Paste) -> String {
        self.whole(
            "Burn after read",
            &format!(
                r#"<h1>Burn after read</h1>
            <p>You can only read this paste once. It will be deleted as soon as you open it.</p>
            <form method="post" action="/{}"><button class="primary">View Paste</button></form>"#,
                paste.key
            ),
        )
    }

    pub(crate) fn paste(&self, paste: &Paste) -> String {
        let draft = &paste.draft;
        let key = &paste.key;
        let author = paste.author.as_ref().map_or_else(
            || "A Guest".into(),
            |name| format!(r#"<a href="/u/{name}">{name}</a>"#),
        );
        let owned = self
            .reader
            .is_some_and(|user| paste.owned_by(Some(&user.name)));
        let mut actions = String::new();
        let expiry = if draft.burn {
            "Burn after read".into()
        } else {
            let _ = write!(
                actions,
                r#"<a href="/raw/{key}">raw</a><a href="/dl/{key}">download</a>"#
            );
            if owned {
                let _ = write!(
                    actions,
                    r#"<a href="/edit/{key}">edit</a><a href="/delete/{key}">delete</a>"#
                );
            }
            paste.expires().map_or_else(|| "Never".into(), date)
        };
        let name = draft.name();
        let code = draft.syntax();
        let body = format!(
            r#"<div class="byline"><div class="avatar">{PERSON}</div>
            <div><h1>{}</h1><div class="meta">
            <span>{PERSON} {author}</span><span>{calendar} {}</span>
            <span>{eye} {}</span><span>{clock} {expiry}</span><span>{}</span>
            </div></div></div>
            <div class="source"><div class="bar"><b>{}</b> {}<div>{actions}</div></div>
            <div class="scroll lines">{}<pre class="{}">
{}</pre></div></div>
            <h2><label for="paste_code">RAW Paste Data</label></h2>
            <textarea id="paste_code" readonly rows="9">
{}</textarea>"#,
            escape(name),
            date(paste.created),
            paste.hits,
            draft.visibility.label(),
            syntax::label(code).unwrap_or("None"),
            size(paste),
            numbers(&draft.text, code),
            code,
            highlight(&draft.text, code),
            escape(&draft.text),
            calendar = include_str!("icons/calendar3.svg"),
            eye = include_str!("icons/eye.svg"),
            clock = include_str!("icons/clock.svg")
        );
        self.whole(name, &body)
    }
}

fn date(time: i64) -> String {
    let Ok(when) = OffsetDateTime::from_unix_timestamp(time) else {
        return time.to_string();
    };
    let day = when.day();
    let suffix = match day {
        1 | 21 | 31 => "st",
        2 | 22 => "nd",
        3 | 23 => "rd",
        _ => "th",
    };
    format!(
        "{} {day}{suffix}, {}",
        &when.month().to_string()[..3],
        when.year()
    )
}

fn numbers(text: &str, syntax: &str) -> String {
    if syntax == "text" {
        return String::new();
    }
    let mut numbers = String::from(r#"<div aria-hidden="true" class="numbers">"#);
    for n in 1..=text.lines().count() {
        let _ = writeln!(numbers, "{n}");
    }
    numbers.push_str("</div>");
    numbers
}

/// Color common code tokens. Never put the input into markup verbatim.
fn highlight(text: &str, syntax: &str) -> String {
    if syntax == "text" {
        return escape(text);
    }
    let hash = matches!(syntax, "bash" | "python" | "ruby" | "yaml" | "perl" | "php");
    let mut output = String::with_capacity(text.len());
    let mut plain = text;
    let mut rest = text;
    while let Some(first) = rest.chars().next() {
        let (end, class) = if rest.starts_with("//") || (hash && first == '#') {
            (rest.find(['\r', '\n']).unwrap_or(rest.len()), "comment")
        } else if first == '"' || first == '\'' {
            (quoted(rest, first), "str")
        } else if first.is_ascii_alphanumeric() || first == '_' {
            let end = rest
                .find(|c: char| !c.is_ascii_alphanumeric() && c != '_')
                .unwrap_or(rest.len());
            let class = match &rest[..end] {
                "fn" | "const" | "def" | "function" | "class" | "let" | "return" | "if"
                | "else" | "for" | "in" | "from" | "import" | "use" | "pub" | "while" | "match"
                | "var" | "int" | "void" | "static" | "true" | "false" | "null" | "SELECT"
                | "FROM" | "WHERE" | "echo" => "kw",
                _ if first.is_ascii_digit() => "num",
                _ => "",
            };
            (end, class)
        } else {
            (first.len_utf8(), "")
        };
        if !class.is_empty() {
            if rest.len() < plain.len() {
                output.push_str(&escape(&plain[..plain.len() - rest.len()]));
            }
            let _ = write!(
                output,
                r#"<span class="{class}">{}</span>"#,
                escape(&rest[..end])
            );
            plain = &rest[end..];
        }
        rest = &rest[end..];
    }
    output.push_str(&escape(plain));
    output
}

fn quoted(text: &str, quote: char) -> usize {
    let mut escaped = false;
    for (i, ch) in text.char_indices().skip(1) {
        if ch == '\r' || ch == '\n' {
            return i;
        }
        if !escaped && ch == quote {
            return i + 1;
        }
        escaped = ch == '\\' && !escaped;
    }
    text.len()
}
