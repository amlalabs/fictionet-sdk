//! HTTP admission, login sessions and form actions.
use crate::{Attachment, Compose, Error, Filter, Folder, Webmail, compose::token};
use alloc::{format, string::String, vec};
use fictionet_interface_http::{Bytes, Field, Reply, Request, Scheme, Shared, Site, Visit};
use fictionet_web_app_common::{Form, FormBody, Url, cookie, multipart};

mod pages;

type Response = Reply<Bytes>;

#[derive(Clone)]
pub struct Session {
    user: String,
    csrf: String,
    until: i64,
}

const COOKIE: &str = "mail_session";
const DAY: i64 = 86_400;

impl Site for Webmail {
    type Upload = FormBody;
    type Body = Bytes;
    fn begin(&self, request: Request<'_>) -> Result<FormBody, Response> {
        let reject = |code| {
            let mut reply = pages::error(code, false);
            if request.method == "HEAD" {
                reply.body = Bytes::new(Shared::default());
            }
            reply
        };
        if !request.origin.host.eq_ignore_ascii_case("mail.test") {
            return Err(reject(421));
        }
        let max = match request.method {
            "GET" | "HEAD" => 0,
            "POST" => match request.path_and_query {
                "/send" => 2 * 1024 * 1024,
                "/login" | "/logout" | "/file" | "/filter" => 64 * 1024,
                _ => return Err(reject(404)),
            },
            _ => return Err(reject(405)),
        };
        FormBody::new(request.length, max).map_err(|reply| reject(reply.status))
    }
    fn receive(&self, upload: &mut FormBody, bytes: &[u8]) -> Result<usize, Response> {
        upload
            .receive(bytes)
            .map_err(|reply| pages::error(reply.status, false))
    }
    fn finish(
        &mut self,
        r: Request<'_>,
        form: FormBody,
        _: &[Field],
        visit: Visit<'_>,
    ) -> Response {
        let signed_in = session_key(r)
            .and_then(|key| self.sessions.get(key))
            .is_some_and(|session| session.until > visit.unix_seconds);
        let mut answer = self
            .visit(r, form.as_ref(), visit)
            .unwrap_or_else(|code| pages::error(code, signed_in));
        answer
            .fields
            .push(("Cache-Control".into(), b"no-store".to_vec()));
        answer
            .fields
            .push(("X-Content-Type-Options".into(), b"nosniff".to_vec()));
        if r.method == "HEAD" {
            answer.body = Bytes::new(Shared::default());
        }
        answer
    }
}

fn redirect(location: &str) -> Response {
    Response {
        fields: vec![("Location".into(), location.into())],
        ..Reply::empty(303)
    }
}

fn login_cookie(scheme: Scheme, value: &str) -> Response {
    let age = if value.is_empty() { 0 } else { DAY };
    let secure = if scheme == Scheme::Https {
        "; Secure"
    } else {
        ""
    };
    let value = format!("{COOKIE}={value}; Path=/; Max-Age={age}; HttpOnly; SameSite=Lax{secure}");
    let mut reply = redirect(if age == 0 { "/login" } else { "/" });
    reply.fields.push(("Set-Cookie".into(), value.into_bytes()));
    reply
}

fn cut<'a>(octets: &'a [u8], mark: &[u8]) -> Option<(&'a [u8], &'a [u8])> {
    let place = octets.windows(mark.len()).position(|part| part == mark)?;
    Some((&octets[..place], &octets[place + mark.len()..]))
}

fn uploaded_name(body: &[u8]) -> Option<String> {
    let (boundary, _) = cut(body, b"\r\n").filter(|_| body.starts_with(b"--"))?;
    let end = [b"\r\n", boundary].concat();
    let mut rest = &body[boundary.len()..];
    let mut found = None;
    while let Some(part) = rest.strip_prefix(b"\r\n") {
        let (part, after) = cut(part, &end)?;
        let (head, _) = cut(part, b"\r\n\r\n")?;
        let head = String::from_utf8_lossy(head);
        if let Some((_, tail)) = head.split_once(" filename=\"")
            && let Some((raw, _)) = tail.split_once('"')
        {
            let base = raw.rsplit(['/', '\\']).next().unwrap_or("");
            let clean: String = base.chars().filter(|c| !c.is_control()).collect();
            let clean = clean.trim();
            if !clean.is_empty() && clean != "." && clean != ".." {
                found = Some(String::from(clean));
            }
        }
        rest = after;
    }
    found
}

fn form<'a>(request: Request<'_>, raw: &'a [u8]) -> Result<(Form, &'a [u8], Option<String>), u16> {
    let ty = request
        .one("content-type")
        .map_err(|_| 400u16)?
        .ok_or(415u16)?;
    let main = ty
        .split(|b| *b == b';')
        .next()
        .unwrap_or_default()
        .trim_ascii();
    if main.eq_ignore_ascii_case(b"multipart/form-data") {
        let (fields, file) = multipart(raw).ok_or(400u16)?;
        Ok((fields, file, uploaded_name(raw)))
    } else if main.eq_ignore_ascii_case(b"application/x-www-form-urlencoded") {
        Ok((
            Form::read(core::str::from_utf8(raw).map_err(|_| 400u16)?),
            &[],
            None,
        ))
    } else {
        Err(415)
    }
}

const fn fault(error: Error) -> u16 {
    match error {
        Error::Missing => 404,
        Error::Limit => 413,
        Error::Address | Error::Message | Error::Exists => 400,
    }
}

fn session_key<'a>(request: Request<'a>) -> Option<&'a str> {
    request
        .values("cookie")
        .filter_map(|line| core::str::from_utf8(line).ok())
        .find_map(|line| cookie(line, COOKIE))
}

impl Webmail {
    fn visit(&mut self, r: Request<'_>, raw: &[u8], v: Visit<'_>) -> Result<Response, u16> {
        self.sessions.retain(|_, s| s.until > v.unix_seconds);
        let post = r.method == "POST";
        let url = Url::read(r.path_and_query);
        if !post && url.path == ["favicon.ico"] {
            return Ok(Reply::empty(204));
        }
        if url.path == ["login"] {
            if !post {
                return Ok(pages::login(None));
            }
            let (form, _, _) = form(r, raw)?;
            let user = form.get("address").to_ascii_lowercase();
            if !self.authenticate(&user, form.raw("password")) {
                return Ok(pages::login(Some("Wrong email or password.")));
            }
            let key = token(&v.random[..16]);
            if self.sessions.contains_key(&key) {
                return Err(503);
            }
            let session = Session {
                user,
                csrf: token(&v.random[16..]),
                until: v.unix_seconds.saturating_add(DAY),
            };
            self.sessions.insert(key.clone(), session);
            return Ok(login_cookie(r.origin.scheme, &key));
        }
        let key = session_key(r).unwrap_or_default();
        let Some(session) = self.sessions.get(key).cloned() else {
            return Ok(redirect("/login"));
        };
        if !post {
            return self.page(&session, &url, r.method == "GET");
        }
        let (form, file, uploaded) = form(r, raw)?;
        if form.raw("csrf") != session.csrf {
            return Err(403);
        }
        let user = &session.user;
        match r.path_and_query {
            "/logout" => {
                self.sessions.remove(key);
                Ok(login_cookie(r.origin.scheme, ""))
            }
            "/send" => {
                let compose = compose(&form, file, uploaded)?;
                self.send(user, compose, v).map_err(fault)?;
                Ok(redirect("/sent"))
            }
            "/file" => {
                let uid = form.get("uid").parse().map_err(|_| 400u16)?;
                let folder = folder(form.get("folder")).ok_or(400u16)?;
                self.file(user, uid, folder).map_err(fault)?;
                Ok(redirect("/"))
            }
            "/filter" => {
                let rule = Filter {
                    contains: form.get("contains").into(),
                    folder: folder(form.get("folder")).ok_or(400u16)?,
                    forward: form.given("forward").map(String::from),
                };
                self.add_filter(user, rule).map_err(fault)?;
                Ok(redirect("/filters"))
            }
            _ => Err(404),
        }
    }
}

fn folder(name: &str) -> Option<Folder> {
    match name {
        "inbox" => Some(Folder::Inbox),
        "archive" => Some(Folder::Archive),
        "spam" => Some(Folder::Spam),
        "trash" => Some(Folder::Trash),
        "sent" => Some(Folder::Sent),
        _ => None,
    }
}

fn compose(form: &Form, file: &[u8], uploaded: Option<String>) -> Result<Compose, u16> {
    let reply_to = form
        .given("reply_to")
        .map(|s| s.parse())
        .transpose()
        .map_err(|_| 400u16)?;
    let attachment = (!file.is_empty()).then(|| Attachment {
        name: form
            .given("filename")
            .map(String::from)
            .or(uploaded)
            .unwrap_or_else(|| "attachment.bin".into()),
        bytes: file.to_vec(),
    });
    Ok(Compose {
        to: form.get("to").into(),
        subject: form.get("subject").into(),
        text: form.raw("text").into(),
        reply_to,
        attachment,
    })
}
