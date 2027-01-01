//! Host selection, authentication and transport.

use crate::{
    API, Action, Change, Credential, Error, GitHub, HOST, RAW, Repository, Role, Scope,
    git::{self, Git, Push},
};
use alloc::{
    borrow::ToOwned,
    format,
    string::{String, ToString},
    vec::Vec,
};
use base64::{Engine, engine::general_purpose::STANDARD};
use fictionet_interface_http::{Bytes, Field, Request, Shared, Site, Visit};
use fictionet_web_app_common::reply::{Reply, Respond};
use fictionet_web_app_common::{FormBody, Url, cookie, credentials, is_site};
use serde_json::json;
use sha1::{Digest, Sha1};

/// Whether the site handles this host, with or without a port.
#[must_use]
pub fn serves(host: &str) -> bool {
    [HOST, API, RAW, crate::GIST, crate::GIST_RAW]
        .iter()
        .any(|name| is_site(host, name))
}

/// A complete request with the account, time and random input for its visit.
pub struct Exchange<'a> {
    pub head: Request<'a>,
    pub body: &'a [u8],
    pub visit: Visit<'a>,
    authorization: &'a str,
    pub session: Option<&'a str>,
}

impl<'a> Exchange<'a> {
    fn read(head: Request<'a>, body: &'a [u8], visit: Visit<'a>) -> Option<Self> {
        let authorization =
            str::from_utf8(head.one("authorization").ok()?.unwrap_or_default()).ok()?;
        let mut session = None;
        for line in head.values("cookie") {
            let line = str::from_utf8(line).ok()?;
            session = session.or_else(|| cookie(line, "user_session"));
        }
        Some(Self {
            head,
            body,
            visit,
            authorization,
            session,
        })
    }

    pub fn accepts(&self, matches: impl Fn(&str) -> bool) -> bool {
        self.head
            .values("accept")
            .filter_map(|v| str::from_utf8(v).ok())
            .any(matches)
    }
}

impl Credential {
    pub(crate) fn has(&self, scope: Scope) -> bool {
        self.scopes
            .as_ref()
            .is_none_or(|scopes| scopes.contains(&scope))
    }

    pub(crate) fn may_read(&self, repo: &Repository) -> bool {
        !repo.private || self.has(Scope::Repo)
    }

    fn check(&self, method: &str, url: &Url) -> Result<(), Error> {
        if self.scopes.is_none() {
            return Ok(());
        }
        let allowed = match url.parts().as_slice() {
            ["notifications", ..] => self.has(Scope::Notifications) || self.has(Scope::Repo),
            ["gists", ..] => self.has(Scope::Gist) || matches!(method, "GET" | "HEAD"),
            ["user"] => matches!(method, "GET" | "HEAD") || self.has(Scope::User),
            ["repos", _, _] if method == "DELETE" => self.has(Scope::DeleteRepo),
            ["repos", _, _, "hooks", ..] if self.has(Scope::Hooks) => true,
            ["graphql"] => true,
            _ => {
                matches!(method, "GET" | "HEAD")
                    || self.has(Scope::Repo)
                    || self.has(Scope::PublicRepo)
            }
        };
        if allowed {
            Ok(())
        } else {
            Err(Error::Forbidden)
        }
    }
}

impl Site for GitHub {
    type Upload = FormBody;
    type Body = Bytes;

    fn begin(&self, request: Request<'_>) -> Result<FormBody, Reply> {
        // Match the default server limit, including multi-object Git pushes.
        FormBody::new(request.length, 1 << 30)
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
        let Some(req) = Exchange::read(request, upload.as_ref(), visit) else {
            return Reply::empty(400);
        };
        let url = Url::read(request.path_and_query);
        let Ok(who) = self.authenticate(&req) else {
            return failure(&Error::Unauthorized);
        };
        if is_site(request.origin.host, API) {
            return self.program(&req, &url, &who);
        }
        let reply = self
            .other(&req, &url, &who)
            .unwrap_or_else(|error| failure(&error));
        if matches!(request.method, "HEAD" | "GET") && reply.status == 200 {
            conditional(reply, request)
        } else {
            reply
        }
    }
}

impl GitHub {
    fn authenticate(&self, req: &Exchange<'_>) -> Result<Credential, Error> {
        let now = self.events.last().map_or(req.visit.unix_seconds, |e| {
            req.visit.unix_seconds.max(e.time)
        });
        let lookup = |s: &str| {
            self.tokens
                .get(s)
                .filter(|c| !c.revoked && c.expires.is_none_or(|t| now < t))
        };
        if !req.authorization.is_empty() {
            let decoded;
            let secret = if let Some(value) = credentials(req.authorization, "basic") {
                decoded = STANDARD.decode(value).map_err(|_| Error::Unauthorized)?;
                str::from_utf8(&decoded)
                    .ok()
                    .and_then(|s| s.split_once(':'))
                    .map(|(_, s)| s)
                    .ok_or(Error::Unauthorized)?
            } else {
                credentials(req.authorization, "token")
                    .or_else(|| credentials(req.authorization, "bearer"))
                    .ok_or(Error::Unauthorized)?
            };
            return lookup(secret)
                .filter(|c| c.scopes.is_some())
                .cloned()
                .ok_or(Error::Unauthorized);
        }
        if is_site(req.head.origin.host, HOST)
            && let Some(session) = req.session.and_then(lookup).filter(|c| c.scopes.is_none())
        {
            return Ok(session.clone());
        }
        let user = req
            .visit
            .user
            .map(|u| self.person(u))
            .transpose()?
            .unwrap_or_default()
            .to_owned();
        Ok(Credential {
            user,
            scopes: None,
            expires: None,
            revoked: false,
        })
    }

    fn program(&mut self, req: &Exchange<'_>, url: &Url, who: &Credential) -> Reply {
        let (resource, period, limit) = if url.parts().first() == Some(&"search") {
            ("search", 60, if who.user.is_empty() { 10 } else { 30 })
        } else if url.parts() == ["graphql"] {
            ("graphql", 3600, 5000)
        } else {
            ("core", 3600, if who.user.is_empty() { 60 } else { 5000 })
        };
        let window = req.visit.unix_seconds.div_euclid(period);
        let key = (who.user.clone(), resource);
        let used = self
            .counts
            .get(&key)
            .filter(|(w, _)| *w == window)
            .map_or(0, |(_, n)| *n);
        let reset = window.saturating_add(1).saturating_mul(period);
        let rate = json!({"limit":limit,"remaining":limit-used,"used":used,"reset":reset,"resource":resource});
        let free = url.parts() == ["rate_limit"];
        let mut reply = if free {
            Reply::json(&json!({"resources":{"core":rate},"rate":rate}))
        } else if used >= limit {
            Reply::json(&json!({"message":"API rate limit exceeded"})).status(403)
        } else {
            who.check(req.head.method, url)
                .and_then(|()| self.api(req, url, who))
                .unwrap_or_else(|e| failure(&e))
        };
        if matches!(req.head.method, "GET" | "HEAD") && reply.status == 200 {
            reply = conditional(reply, req.head);
        }
        let charge = !free && used < limit && (reply.status != 304 || who.user.is_empty());
        let used = used + u32::from(charge);
        self.counts.insert(key, (window, used));
        if let Some(scopes) = &who.scopes {
            let names: Vec<_> = scopes
                .iter()
                .map(|scope| json!(scope).as_str().unwrap_or_default().to_owned())
                .collect();
            reply = reply.with("X-OAuth-Scopes", names.join(", "));
        }
        reply
            .with("X-RateLimit-Limit", limit.to_string())
            .with("X-RateLimit-Used", used.to_string())
            .with("X-RateLimit-Remaining", (limit - used).to_string())
            .with("X-RateLimit-Reset", reset.to_string())
            .with("X-RateLimit-Resource", resource)
    }

    fn other(&mut self, req: &Exchange<'_>, url: &Url, who: &Credential) -> Result<Reply, Error> {
        let parts = url.parts();
        if matches!(req.head.method, "GET" | "HEAD") {
            if is_site(req.head.origin.host, crate::GIST_RAW) {
                return self.gist_file(&parts);
            }
            if is_site(req.head.origin.host, crate::GIST) {
                let path = match parts.as_slice() {
                    [] => String::new(),
                    [id] | [_, id] if self.gists.get(*id).is_some_and(|g| g.deleted.is_none()) => {
                        format!("/{id}")
                    }
                    _ => return Err(Error::Missing),
                };
                return Ok(Reply::see_other(format!("https://{HOST}/gists{path}")));
            }
        }
        if is_site(req.head.origin.host, RAW)
            && let [owner, name, rest @ ..] = parts.as_slice()
        {
            if !matches!(req.head.method, "GET" | "HEAD") {
                return Err(Error::Missing);
            }
            let repo = self.visible(&format!("{owner}/{name}"), &who.user)?;
            if !who.may_read(repo) {
                return Err(Error::Missing);
            }
            let (tip, _, path) = repo.file_ref(rest)?;
            let file = repo
                .git
                .files(tip)?
                .get(&path)
                .copied()
                .ok_or(Error::Missing)?;
            let data = &repo.git.object(file.id).ok_or(Error::Missing)?.data;
            return Ok(Reply::ok("text/plain; charset=utf-8", data.as_ref())
                .with("X-Content-Type-Options", "nosniff"));
        }
        if !is_site(req.head.origin.host, HOST) {
            return Err(Error::Missing);
        }
        if let [owner, name, rest @ ..] = parts.as_slice()
            && matches!(
                rest,
                ["info", "refs"] | ["git-upload-pack" | "git-receive-pack"]
            )
        {
            let name = name.strip_suffix(".git").unwrap_or(name);
            return self.smart(
                req,
                &format!("{owner}/{name}"),
                rest,
                url.query.get("service"),
                who,
            );
        }
        Ok(self.pages(req, url, who))
    }

    fn gist_file(&self, parts: &[&str]) -> Result<Reply, Error> {
        let [user, id, "raw", name] = parts else {
            return Err(Error::Missing);
        };
        let file = self
            .gists
            .get(*id)
            .filter(|g| g.deleted.is_none() && g.author.login.eq_ignore_ascii_case(user))
            .and_then(|g| g.files.get(*name))
            .ok_or(Error::Missing)?;
        Ok(Reply::ok("text/plain; charset=utf-8", file.as_bytes())
            .with("X-Content-Type-Options", "nosniff"))
    }

    fn smart(
        &mut self,
        req: &Exchange<'_>,
        name: &str,
        path: &[&str],
        service: &str,
        who: &Credential,
    ) -> Result<Reply, Error> {
        let service = if let [rpc] = path { *rpc } else { service };
        let push = service == "git-receive-pack";
        let repo = self.visible(name, &who.user);
        if who.user.is_empty() && (push || repo.is_err()) {
            return Ok(Reply::ok("text/plain", "Repository not found.")
                .status(401)
                .with("WWW-Authenticate", "Basic realm=\"GitHub\""));
        }
        let repo = repo?;
        if !who.may_read(repo) {
            return Err(Error::Missing);
        }
        if push
            && (self.role(repo, &who.user) < Some(Role::Write)
                || !(who.has(Scope::Repo) || who.has(Scope::PublicRepo)))
        {
            return Err(Error::Forbidden);
        }
        let (suffix, data) = match (req.head.method, path, service) {
            ("GET", ["info", "refs"], "git-upload-pack") => {
                ("advertisement", Git::upload_advertisement())
            }
            ("GET", ["info", "refs"], "git-receive-pack") => {
                ("advertisement", repo.git.receive_advertisement())
            }
            ("POST", ["git-upload-pack"], _) => {
                let decoded;
                let body = if req
                    .head
                    .one("content-encoding")
                    .map_err(|_| Error::Invalid("Repeated Content-Encoding"))?
                    .is_some_and(|s| s.eq_ignore_ascii_case(b"gzip"))
                {
                    decoded = upload_body(req.body)?;
                    &decoded
                } else {
                    req.body
                };
                ("result", repo.git.upload(&repo.default_branch, body)?)
            }
            ("POST", ["git-receive-pack"], _) => {
                let push = Push::read(req.body)?;
                let action = Action::Repository {
                    repo: name.into(),
                    change: Change::Push(push.clone()),
                };
                let result = self
                    .act(&who.user, req.visit.unix_seconds, action)
                    .map(|_| ())
                    .map_err(|e| match e {
                        Error::Git(e) => e,
                        _ => git::Error::Invalid,
                    });
                ("result", push.report(&result))
            }
            _ => return Err(Error::Missing),
        };
        Ok(
            Reply::ok(&format!("application/x-{service}-{suffix}"), data)
                .with("Cache-Control", "no-cache"),
        )
    }
}

impl Repository {
    pub(crate) fn file_ref(&self, parts: &[&str]) -> Result<(git::Oid, String, String), Error> {
        for end in (1..parts.len()).rev() {
            let branch = parts[..end].join("/");
            if let Some(tip) = self.git.resolve(&branch) {
                return Ok((tip, branch, parts[end..].join("/")));
            }
        }
        Err(Error::Missing)
    }
}

// Git uses a single gzip member without optional fields for long lists of wants.
fn upload_body(input: &[u8]) -> Result<Vec<u8>, Error> {
    let invalid = Error::Invalid("Invalid compressed Git request");
    if input.len() < 18 || !input.starts_with(&[31, 139, 8, 0]) {
        return Err(invalid);
    }
    let (payload, trailer) = input.split_at(input.len() - 8);
    let data =
        miniz_oxide::inflate::decompress_to_vec_with_limit(&payload[10..], 100 * 1024 * 1024)
            .map_err(|_| invalid.clone())?;
    if trailer[..4] != fictionet_codec::checksum::crc32(&data).to_le_bytes()
        || trailer[4..] != (data.len() as u32).to_le_bytes()
    {
        return Err(invalid);
    }
    Ok(data)
}

fn conditional(mut reply: Reply, request: Request<'_>) -> Reply {
    let etag = format!("\"{}\"", STANDARD.encode(Sha1::digest(reply.body.bytes())));
    if request.values("if-none-match").any(|field| {
        field.split(|&b| b == b',').any(|v| {
            let v = v.trim_ascii();
            v == b"*" || v.strip_prefix(b"W/").unwrap_or(v) == etag.as_bytes()
        })
    }) {
        reply.body = Bytes::new(Shared::default());
        reply.status = 304;
    }
    reply.with("ETag", etag)
}

pub fn failure(error: &Error) -> Reply {
    let status = match error {
        Error::Missing | Error::Git(git::Error::Missing) => 404,
        Error::Unauthorized => 401,
        Error::Forbidden | Error::Git(git::Error::Protected) => 403,
        Error::Conflict | Error::Git(git::Error::Stale) => 409,
        Error::Blocked | Error::Git(git::Error::Conflicts(_)) => 405,
        _ => 422,
    };
    Reply::json(&json!({"message":error.to_string(),"documentation_url":"https://docs.github.com/rest","status":status.to_string()})).status(status)
}
