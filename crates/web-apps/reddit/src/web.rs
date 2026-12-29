//! The site as something that answers HTTP requests.

use crate::accounts::{self, Role, SESSION};
use crate::form::{Form, Url, encode, multipart, next};
use crate::limit::Count;
use crate::mail::conversation_id;
use crate::pictures::media_type;
use crate::{
    API, Action, AppKind, Fault, GUEST, MailChange, Mistake, Reddit, api, is_site, oauth, pages,
    serves,
};
use alloc::borrow::ToOwned;
use alloc::format;
use alloc::string::{String, ToString};
use alloc::vec;
use alloc::vec::Vec;

const STYLE: &str = include_str!("pages/style.css");
const SCRIPT: &str = include_str!("pages/script.js");

/// One request to the site.
///
/// A browser that logged in sends a cookie, and a program sends the token that
/// it got from `/api/v1/access_token`. Where each machine is of one person, like
/// that of an agent, [`user`](Self::user) can say who it is instead.
#[derive(Clone, Copy, Debug, Default)]
pub struct Request<'a> {
    /// The account that makes it when it has no log-in of its own. It is made
    /// if there is none, but not for a file of the pages: a picture or the
    /// style. `None` is a visitor, who can read, and must log in for the rest.
    pub user: Option<&'a str>,
    /// When, in seconds since 1970.
    pub time: i64,
    /// The name of the site: one that [`serves`](crate::serves) knows.
    pub host: &'a str,
    /// The method.
    pub method: &'a str,
    /// The path, with its query.
    pub path: &'a str,
    /// The field `Cookie` of its head, or nothing.
    pub cookie: &'a str,
    /// The field `Authorization` of its head, or nothing.
    pub authorization: &'a str,
    /// Octets that nobody can guess, new for each request. The token of a
    /// log-in and the secret of an app are made from them.
    pub random: [u8; 32],
    /// The body.
    pub body: &'a [u8],
}

/// What the site says to one request.
#[derive(Debug)]
pub struct Reply {
    /// The status.
    pub status: u16,
    /// The words after it.
    pub reason: &'static str,
    /// The fields of its head, but for the length of the body.
    pub headers: Vec<(&'static str, String)>,
    /// The body.
    pub body: Vec<u8>,
}

impl Reply {
    /// The field `name` of its head.
    #[must_use]
    pub fn header(&self, name: &str) -> Option<&str> {
        let mut headers = self.headers.iter();
        let found = headers.find(|(its, _)| its.eq_ignore_ascii_case(name))?;
        Some(&found.1)
    }

    /// One that has a body.
    pub(crate) fn ok(content_type: &str, body: impl Into<Vec<u8>>) -> Self {
        Self {
            status: 200,
            reason: "OK",
            headers: vec![("Content-Type", content_type.to_owned())],
            body: body.into(),
        }
    }

    fn page(body: String) -> Self {
        Self::ok("text/html; charset=utf-8", body)
    }

    pub(crate) fn json(body: &serde_json::Value) -> Self {
        Self::ok("application/json; charset=UTF-8", body.to_string())
    }

    /// The answer to a form that was taken: the page to look at next.
    pub(crate) fn see_other(location: String) -> Self {
        Self {
            status: 303,
            reason: "See Other",
            headers: vec![("Location", location)],
            body: Vec::new(),
        }
    }

    pub(crate) fn status(self, (status, reason): (u16, &'static str)) -> Self {
        Self {
            status,
            reason,
            ..self
        }
    }

    pub(crate) fn with(mut self, name: &'static str, value: impl Into<String>) -> Self {
        self.headers.push((name, value.into()));
        self
    }
}

/// The path at which somebody logs in to see `path`.
fn login(path: &str) -> String {
    format!("/login?dest={}", encode(path))
}

/// The field `Set-Cookie` for a browser that is known by `token` from now on, or
/// by nothing any more.
fn session(token: Option<&str>) -> String {
    let (token, age) = token.map_or(("", "; Max-Age=0"), |token| (token, "; Max-Age=31536000"));
    format!("{SESSION}={token}; Path=/{age}; Secure; HttpOnly; SameSite=Lax")
}

impl Reddit {
    /// The reply to `request`.
    pub fn answer(&mut self, request: &Request<'_>) -> Reply {
        let mut url = Url::read(request.path);
        let json = url.take_json();
        // One page of a browser is among what is for programs.
        let program = json
            || is_site(request.host, API)
            || url.parts().first() == Some(&"api") && !oauth::is_page(&url);
        let count = match self.count(request) {
            Some(Err(count)) => {
                let mistake = Mistake::new(Fault::TooManyRequests, "wait before you ask again");
                return count.on(self.told(GUEST, request, true, &mistake));
            }
            Some(Ok(count)) => Some(count),
            None => None,
        };
        let mut reply = match self.file(request, &url, program) {
            Some(file) => {
                file.unwrap_or_else(|mistake| self.told(GUEST, request, program, &mistake))
            }
            None => match self.reader(request, program) {
                Ok(reader) => oauth::may(self, request, &url)
                    .and_then(|()| self.reply(&reader, request, &url, program))
                    .unwrap_or_else(|mistake| self.told(&reader, request, program, &mistake)),
                Err(mistake) => self.told(GUEST, request, program, &mistake),
            },
        };
        if request.method == "HEAD" {
            reply.body.clear();
        }
        match count {
            Some(count) => count.on(reply),
            None => reply,
        }
    }

    /// Counts `request` when it is of a program, and those are limited.
    fn count(&mut self, request: &Request<'_>) -> Option<Result<Count, Count>> {
        if !is_site(request.host, API) {
            return None;
        }
        let token = accounts::credentials(request.authorization, "bearer");
        let holder = token.and_then(|token| self.holder(token, request.time));
        let who = match holder {
            Some(holder) => {
                let app = holder.role.app().unwrap_or_default();
                format!("{} {app}", holder.user.as_deref().unwrap_or_default())
            }
            None => request.user?.to_owned(),
        };
        Some(self.limit.as_mut()?.count(who, request.time))
    }

    /// The answer to a `request` of `reader` that was not done.
    fn told(&self, reader: &str, request: &Request<'_>, program: bool, mistake: &Mistake) -> Reply {
        if program {
            return api::mistake(request.method == "POST", mistake);
        }
        if mistake.fault == Fault::UserRequired {
            let reads = matches!(request.method, "GET" | "HEAD");
            return Reply::see_other(login(if reads { request.path } else { "/" }));
        }
        Reply::page(pages::mistake(self, reader, mistake)).status(mistake.fault.status())
    }

    /// What is the same for everybody, so that nobody arrives for it: a file of
    /// the pages, and what is not here at all.
    fn file(
        &self,
        request: &Request<'_>,
        url: &Url,
        program: bool,
    ) -> Option<Result<Reply, Mistake>> {
        if !serves(request.host) {
            let message = format!("there is no site {} here", request.host);
            return Some(Err(Mistake::missing(message)));
        }
        if program || !matches!(request.method, "GET" | "HEAD") {
            return None;
        }
        match url.parts()[..] {
            ["media", name] => {
                let picture = self.picture(name);
                Some(picture.map(|picture| Reply::ok(media_type(name), &**picture)))
            }
            ["static", "style.css"] => Some(Ok(Reply::ok("text/css; charset=utf-8", STYLE))),
            ["static", "script.js"] => {
                Some(Ok(Reply::ok("text/javascript; charset=utf-8", SCRIPT)))
            }
            _ => None,
        }
    }

    /// The name of the account that makes `request`, or [`GUEST`].
    fn reader(&mut self, request: &Request<'_>, program: bool) -> Result<String, Mistake> {
        let guest = || GUEST.to_owned();
        if is_site(request.host, API) {
            if let Some(token) = accounts::credentials(request.authorization, "bearer") {
                let holder = self.holder(token, request.time);
                let holder = holder.filter(|holder| matches!(holder.role, Role::Access { .. }));
                let holder = holder.ok_or_else(|| {
                    Mistake::new(
                        Fault::Unauthorized,
                        "the token is not good, or not any more",
                    )
                })?;
                return Ok(holder.user.clone().unwrap_or_else(guest));
            }
        } else {
            let token = accounts::cookie(request.cookie, SESSION);
            let holder = token.and_then(|token| self.holder(token, request.time));
            let holder = holder.filter(|holder| holder.role == Role::Browser);
            if let Some(user) = holder.and_then(|holder| holder.user.clone()) {
                return Ok(user);
            }
        }
        // To ask for a token or an account is not to use the one there is.
        let asks = matches!(
            Url::read(request.path).parts()[..],
            ["api", "v1", "access_token" | "revoke_token"]
                | ["api", "login" | "register" | "username_available"]
                | ["post", "login" | "register"]
        );
        match request.user {
            Some(user) if !asks => self.arrive(user, request.time),
            None if program && is_site(request.host, API) => Err(Mistake::new(
                Fault::Unauthorized,
                "a request needs the token of an app, as Authorization: bearer",
            )),
            _ => Ok(guest()),
        }
    }

    fn reply(
        &mut self,
        reader: &str,
        request: &Request<'_>,
        url: &Url,
        program: bool,
    ) -> Result<Reply, Mistake> {
        match request.method {
            "GET" | "HEAD" => {
                let (site, now) = (self.begun(request.time), request.time);
                let reply = if program {
                    api::get(&site, reader, now, url)?
                } else {
                    Reply::page(pages::get(&site, reader, now, url)?)
                };
                let seen = self.seen_at(reader, url, program);
                if let Some(seen) = seen {
                    self.act(reader, now, seen)?;
                }
                Ok(reply)
            }
            "DELETE" => match url.parts()[..] {
                ["api", "mod", "conversations", id, "highlight"] if reader != GUEST => {
                    let action = format!("mod/conversations/{id}/unhighlight");
                    let form = Form::default();
                    api::take(self, reader, request.time, &action, &form, &url.query)
                }
                _ => Err(not_taken()),
            },
            "POST" => self.take(reader, request, url, program),
            "PATCH" if url.parts() == ["api", "v1", "subreddit", "update_settings"] => {
                let form = api::form(request.body)?;
                let action = "update_settings";
                api::take(self, reader, request.time, action, &form, &url.query)
            }
            _ => Err(not_taken()),
        }
    }

    /// What is not new to `reader` any more once it was shown `url`.
    fn seen_at(&self, reader: &str, url: &Url, program: bool) -> Option<Action> {
        let parts = url.parts();
        let id = match (program, &parts[..]) {
            (false, ["message", "inbox"]) => {
                return (self.unread(reader) > 0).then_some(Action::Read);
            }
            (false, ["mail", _, id]) => id,
            (true, ["api", "mod", "conversations", id]) if url.query.yes("markRead") => id,
            _ => return None,
        };
        let conversation = self.conversation(conversation_id(id)?)?;
        let id = conversation.id;
        let new = conversation.unread.contains(reader);
        new.then_some(Action::Mail(MailChange::See { id, read: true }))
    }

    /// Does what a POST asks for.
    #[expect(clippy::too_many_lines, reason = "one arm for each path")]
    fn take(
        &mut self,
        reader: &str,
        request: &Request<'_>,
        url: &Url,
        program: bool,
    ) -> Result<Reply, Mistake> {
        let (mut form, file) = match multipart(request.body) {
            None => (api::form(request.body)?, None),
            Some((form, file)) => (form, Some(file).filter(|file| !file.is_empty())),
        };
        let now = request.time;
        let parts = url.parts();
        match (program, &parts[..]) {
            (true, ["api", "v1", "access_token"]) => return oauth::token(self, request, &form),
            (true, ["api", "v1", "revoke_token"]) => return oauth::revoke(self, request, &form),
            (_, [_, action @ ("login" | "register")]) => {
                let logged = self.enter(action, request, &form, program);
                return Ok(match logged {
                    Ok((_, token)) if program => {
                        api::entered(&token).with("Set-Cookie", session(Some(&token)))
                    }
                    Ok((_, token)) => {
                        Reply::see_other(next(&form, "dest").unwrap_or("/").to_owned())
                            .with("Set-Cookie", session(Some(&token)))
                    }
                    Err(mistake) if program => return Err(mistake),
                    Err(mistake) => {
                        let page = pages::enter(self, action, &form, &mistake);
                        Reply::page(page).status(mistake.fault.status())
                    }
                });
            }
            (false, ["post", "logout"]) => {
                if let Some(token) = accounts::cookie(request.cookie, SESSION)
                    && self.holder(token, now).is_some()
                {
                    let token = token.to_owned();
                    self.act(reader, now, Action::LogOut { token })?;
                }
                return Ok(Reply::see_other("/".to_owned()).with("Set-Cookie", session(None)));
            }
            _ => {}
        }
        if reader == GUEST {
            return Err(must_log_in());
        }
        if oauth::is_page(url) {
            return oauth::allowed(self, reader, request, &form);
        }
        if let (false, ["post", "app"]) = (program, &parts[..]) {
            self.act(reader, now, new_app(&form, request.random)?)?;
            return Ok(Reply::see_other("/prefs/apps".to_owned()));
        }
        let place = match (program, &parts[..]) {
            (true, ["api", action @ ..]) | (false, ["post", action @ ..]) => {
                Some((action.join("/"), None))
            }
            // Moderators do some of it under the path of their community.
            (true, ["r", name, "api", action @ ..]) => Some((action.join("/"), Some(*name))),
            (true, ["r", name, "wiki", "settings", page @ ..]) => {
                form.0.insert("page".to_owned(), page.join("/"));
                Some(("wiki/settings".to_owned(), Some(*name)))
            }
            _ => None,
        };
        let (action, community) = place
            .ok_or_else(|| Mistake::missing(format!("nothing takes a POST at {}", url.shown())))?;
        if let Some(community) = community {
            form.0.insert("r".to_owned(), community.to_owned());
        }
        if let Some(file) = file {
            let name = self.picture_name(file)?;
            form.0.insert("url".to_owned(), name.clone());
            let file = file.to_owned();
            self.act(reader, now, Action::Upload { name, file })?;
        }
        if program {
            return api::take(self, reader, now, &action, &form, &url.query);
        }
        let made = api::does(self, reader, now, &action, &form)?;
        Ok(Reply::see_other(match (made, next(&form, "back")) {
            (Some(id), Some(page)) => format!("{page}#{id}"),
            (Some(id), None) => self.path(id),
            (None, page) => page.unwrap_or("/").to_owned(),
        }))
    }

    /// Logs somebody in who has an account, or who makes one with `form`. The
    /// name and the token.
    fn enter(
        &mut self,
        action: &str,
        request: &Request<'_>,
        form: &Form,
        program: bool,
    ) -> Result<(String, String), Mistake> {
        // Spaces are part of a password.
        let password = form.0.get("passwd").map_or("", String::as_str);
        let again = form.0.get("passwd2").map_or("", String::as_str);
        let user = form.get("user");
        if action == "register" {
            accounts::good_password(password)?;
            if program && again != password {
                let message = "the passwords are not the same";
                return Err(Mistake::new(Fault::BadPasswordMatch, message).of("passwd2"));
            }
            let password = password.to_owned();
            self.act(user, request.time, Action::SignUp { password })?;
        }
        let name = self.known(user, password)?;
        let token = accounts::token(&request.random);
        let holds = Action::LogIn {
            token: token.clone(),
        };
        self.act(&name, request.time, holds)?;
        Ok((name, token))
    }
}

/// That a path does not take the method of a request.
fn not_taken() -> Mistake {
    Mistake::new(Fault::MethodNotAllowed, "only GET and POST work here")
}

/// The app that `form` asks for.
fn new_app(form: &Form, random: [u8; 32]) -> Result<Action, Mistake> {
    let kind = match form.get("app_type") {
        "script" => AppKind::Script,
        "web" => AppKind::Web,
        "installed" => AppKind::Installed,
        _ => {
            let message = "app_type is script, web or installed";
            return Err(Mistake::new(Fault::InvalidOption, message).of("app_type"));
        }
    };
    let (id, secret) = random.split_at(10);
    Ok(Action::Register {
        id: accounts::token(id),
        secret: match kind {
            AppKind::Installed => String::new(),
            AppKind::Script | AppKind::Web => accounts::token(secret),
        },
        name: form.get("name").to_owned(),
        redirect: form.get("redirect_uri").to_owned(),
        kind,
    })
}

/// What somebody is told who has to log in first.
pub fn must_log_in() -> Mistake {
    Mistake::new(Fault::UserRequired, "log in to do that")
}
