//! One upload is private to one exchange. Credentials come only from the
//! head, even if the same field names appear again in the trailers.

use crate::Reddit;
use crate::accounts::SESSION;
use crate::reply::{Reply, Respond};
use alloc::format;
use alloc::string::String;
use core::str;
use fictionet_interface_http::{Bytes, Field, Request, Scheme, Site, Visit};
use fictionet_web_app_common::{FormBody, cookie};

/// Room for a 20,000,000 byte picture, the other fields and their boundaries.
const MAX_FORM: usize = 20 * 1024 * 1024;
const REMEMBERED: &str = "reddit_username";

impl Site for Reddit {
    type Upload = FormBody;
    type Body = Bytes;

    fn begin(&self, request: Request<'_>) -> Result<FormBody, Reply> {
        FormBody::new(request.length, MAX_FORM)
    }

    fn receive(&self, upload: &mut FormBody, bytes: &[u8]) -> Result<usize, Reply> {
        upload.receive(bytes)
    }

    fn finish(
        &mut self,
        request: Request<'_>,
        upload: FormBody,
        _trailers: &[Field],
        visit: Visit<'_>,
    ) -> Reply {
        let Some(exchange) = Exchange::read(request, upload.as_ref(), visit) else {
            return Reply::empty(400);
        };
        self.serve(&exchange)
    }
}

/// A completed request and the credentials for this visit.
pub struct Exchange<'a> {
    pub head: Request<'a>,
    pub body: &'a [u8],
    pub visit: Visit<'a>,
    pub authorization: &'a str,
    pub session: Option<&'a str>,
    pub remembered: &'a str,
}

impl<'a> Exchange<'a> {
    fn read(head: Request<'a>, body: &'a [u8], visit: Visit<'a>) -> Option<Self> {
        let auth = head.one("authorization").ok()?.unwrap_or_default();
        let authorization = str::from_utf8(auth).ok()?;
        let mut session = None;
        let mut remembered = None;
        for line in head.values("cookie") {
            let line = str::from_utf8(line).ok()?;
            session = session.or_else(|| cookie(line, SESSION));
            remembered = remembered.or_else(|| cookie(line, REMEMBERED));
        }
        Some(Self {
            head,
            body,
            visit,
            authorization,
            session,
            remembered: remembered.unwrap_or_default(),
        })
    }

    /// Only a program serving plain HTTP, such as the local demo, opts out
    /// of Secure. The session token and the optional name have separate paths.
    fn set_cookie(&self, name: &str, path: &str, value: Option<&str>) -> String {
        let secure = if self.head.origin.scheme == Scheme::Https {
            "; Secure"
        } else {
            ""
        };
        let age = if value.is_some() { 31_536_000 } else { 0 };
        let value = value.unwrap_or_default();
        format!("{name}={value}; Path={path}; Max-Age={age}{secure}; HttpOnly; SameSite=Lax")
    }

    pub fn browser(&self, reply: Reply, token: Option<&str>) -> Reply {
        reply.with("Set-Cookie", self.set_cookie(SESSION, "/", token))
    }

    pub fn remember(&self, reply: Reply, user: Option<&str>) -> Reply {
        reply.with("Set-Cookie", self.set_cookie(REMEMBERED, "/login", user))
    }

    /// An explicit preference for JSON also works on a browser listing.
    /// Missing, wildcard or tied preferences keep HTML as the default.
    pub fn prefers_json(&self) -> bool {
        let mut json = (0, 0.0_f32);
        let mut html = (0, 0.0_f32);
        for line in self
            .head
            .values("accept")
            .filter_map(|raw| str::from_utf8(raw).ok())
        {
            for item in line.split(',') {
                let mut parts = item.split(';');
                let kind = parts.next().unwrap_or_default().trim();
                let q = parts
                    .filter_map(|param| param.trim().split_once('='))
                    .find(|(name, _)| name.eq_ignore_ascii_case("q"))
                    .map_or(1.0, |(_, num)| num.trim().parse().unwrap_or(0.0));
                if !(0.0..=1.0).contains(&q) {
                    continue;
                }
                // A more specific range sets the quality for that type.
                for (exact, group, score) in [
                    ("application/json", "application/*", &mut json),
                    ("text/html", "text/*", &mut html),
                ] {
                    let rank = if kind.eq_ignore_ascii_case(exact) {
                        3
                    } else if kind.eq_ignore_ascii_case(group) {
                        2
                    } else if kind == "*/*" {
                        1
                    } else {
                        continue;
                    };
                    if (rank, q) > *score {
                        *score = (rank, q);
                    }
                }
            }
        }
        json.1 > html.1
    }

    /// The static files are fixed at compile time, so their validators
    /// can be computed once with the application.
    pub fn asset(&self, kind: &str, text: &str, tag: u64) -> Reply {
        let tag = format!("\"{tag:x}\"");
        let any =
            matches!(self.head.one("if-none-match"), Ok(Some(raw)) if raw.trim_ascii() == b"*");
        let current = any
            || self.head.values("if-none-match").any(|raw| {
                raw.split(|&b| b == b',').any(|entry| {
                    let entry = entry.trim_ascii();
                    entry.strip_prefix(b"W/").unwrap_or(entry) == tag.as_bytes()
                })
            });
        let reply = if current {
            Reply::empty(304)
        } else {
            Reply::ok(kind, text)
        };
        reply
            .with("ETag", tag)
            .with("Cache-Control", "public, max-age=3600")
    }
}

/// FNV-1a of a static file.
pub const fn tag(text: &str) -> u64 {
    let mut hash = 0xcbf2_9ce4_8422_2325_u64;
    let mut rest = text.as_bytes();
    while let [byte, after @ ..] = rest {
        hash = (hash ^ *byte as u64).wrapping_mul(0x0100_0000_01b3);
        rest = after;
    }
    hash
}
