//! The site as something that answers HTTP requests.

mod http;
use crate::accounts::{self, Role};
use crate::limit::Count;
use crate::mail::conversation_id;
use crate::pictures::media_type;
use crate::reply::{Reply, Respond};
use crate::{
    API, Action, AppKind, Fault, GUEST, MailChange, Mistake, Reddit, api, oauth, pages, serves,
};
use alloc::borrow::ToOwned;
use alloc::format;
use alloc::string::String;
use fictionet_interface_http::Bytes;
use fictionet_web_app_common::{Form, Url, credentials, encode, is_site, multipart, next};
pub use http::Exchange;

const STYLE: &str = include_str!("pages/style.css");
const SCRIPT: &str = include_str!("pages/script.js");
const STYLE_TAG: u64 = http::tag(STYLE);
const SCRIPT_TAG: u64 = http::tag(SCRIPT);

/// The path at which somebody logs in to see `path`.
fn login(path: &str) -> String {
    format!("/login?dest={}", encode(path))
}

impl Reddit {
    /// The reply to `request`.
    fn serve(&mut self, request: &Exchange<'_>) -> Reply {
        let mut url = Url::read(request.head.path_and_query);
        let json = take_json(&mut url);
        // One page of a browser is among what is for programs.
        let program = json
            || is_site(request.head.origin.host, API)
            || url.parts().first() == Some(&"api") && !oauth::is_page(&url);
        let count = match self.count(request) {
            Some(Err(count)) => {
                let mistake = Mistake::new(Fault::TooManyRequests, "wait before you ask again");
                return count.on(self.told(GUEST, request, true, &mistake));
            }
            Some(Ok(count)) => Some(count),
            None => None,
        };
        let mut reply = if let Some(file) = self.file(request, &url, program) {
            file.unwrap_or_else(|mistake| self.told(GUEST, request, program, &mistake))
        } else {
            let program =
                program || matches!(request.head.method, "GET" | "HEAD") && request.prefers_json();
            let reply = match self.reader(request, program) {
                Ok(reader) => oauth::may(self, request, &url)
                    .and_then(|()| self.reply(&reader, request, &url, program))
                    .unwrap_or_else(|mistake| self.told(&reader, request, program, &mistake)),
                Err(mistake) => self.told(GUEST, request, program, &mistake),
            };
            reply
                .with("Vary", "Accept")
                .with("Cache-Control", "no-store")
        };
        if request.head.method == "HEAD" {
            reply.body = Bytes::new(fictionet_interface_http::Shared::default());
        }
        match count {
            Some(count) => count.on(reply),
            None => reply,
        }
    }

    /// Counts `request` when it is of a program, and those are limited.
    fn count(&mut self, request: &Exchange<'_>) -> Option<Result<Count, Count>> {
        if !is_site(request.head.origin.host, API) {
            return None;
        }
        let token = credentials(request.authorization, "bearer");
        let holder = token.and_then(|token| self.holder(token, request.visit.unix_seconds));
        let who = match holder {
            Some(holder) => {
                let app = holder.role.app().unwrap_or_default();
                format!("{} {app}", holder.user.as_deref().unwrap_or_default())
            }
            None => request.visit.user?.to_owned(),
        };
        Some(self.limit.as_mut()?.count(who, request.visit.unix_seconds))
    }

    /// The answer to a `request` of `reader` that was not done.
    fn told(
        &self,
        reader: &str,
        request: &Exchange<'_>,
        program: bool,
        mistake: &Mistake,
    ) -> Reply {
        if program {
            return api::mistake(request.head.method == "POST", mistake);
        }
        if mistake.fault == Fault::UserRequired {
            let reads = matches!(request.head.method, "GET" | "HEAD");
            return Reply::see_other(login(if reads {
                request.head.path_and_query
            } else {
                "/"
            }));
        }
        Reply::page(pages::mistake(self, reader, mistake)).status(mistake.fault.status().0)
    }

    /// What is the same for everybody, so that nobody arrives for it: a file of
    /// the pages, and what is not here at all.
    fn file(
        &self,
        request: &Exchange<'_>,
        url: &Url,
        program: bool,
    ) -> Option<Result<Reply, Mistake>> {
        if !serves(request.head.origin.host) {
            let message = format!("there is no site {} here", request.head.origin.host);
            return Some(Err(Mistake::missing(message)));
        }
        if program || !matches!(request.head.method, "GET" | "HEAD") {
            return None;
        }
        match url.parts()[..] {
            ["media", name] => {
                let picture = self.picture(name);
                Some(picture.map(|picture| Reply {
                    status: 200,
                    fields: alloc::vec![("Content-Type".into(), media_type(name).into())],
                    body: Bytes::new(picture.clone()),
                }))
            }
            ["static", "style.css"] => Some(Ok(request.asset(
                "text/css; charset=utf-8",
                STYLE,
                STYLE_TAG,
            ))),
            ["static", "script.js"] => Some(Ok(request.asset(
                "text/javascript; charset=utf-8",
                SCRIPT,
                SCRIPT_TAG,
            ))),
            _ => None,
        }
    }

    /// The name of the account that makes `request`, or [`GUEST`].
    fn reader(&mut self, request: &Exchange<'_>, program: bool) -> Result<String, Mistake> {
        let guest = || GUEST.to_owned();
        if is_site(request.head.origin.host, API) {
            if let Some(token) = credentials(request.authorization, "bearer") {
                let holder = self.holder(token, request.visit.unix_seconds);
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
            let token = request.session;
            let holder = token.and_then(|token| self.holder(token, request.visit.unix_seconds));
            let holder = holder.filter(|holder| holder.role == Role::Browser);
            if let Some(user) = holder.and_then(|holder| holder.user.clone()) {
                return Ok(user);
            }
        }
        // To ask for a token or an account is not to use the one there is.
        let asks = matches!(
            Url::read(request.head.path_and_query).parts()[..],
            ["api", "v1", "access_token" | "revoke_token"]
                | ["api", "login" | "register" | "username_available"]
                | ["post", "login" | "register"]
        );
        match request.visit.user {
            Some(user) if !asks => self.arrive(user, request.visit.unix_seconds),
            None if program && is_site(request.head.origin.host, API) => Err(Mistake::new(
                Fault::Unauthorized,
                "a request needs the token of an app, as Authorization: bearer",
            )),
            _ => Ok(guest()),
        }
    }

    fn reply(
        &mut self,
        reader: &str,
        request: &Exchange<'_>,
        url: &Url,
        program: bool,
    ) -> Result<Reply, Mistake> {
        match request.head.method {
            "GET" | "HEAD" => {
                let (site, now) = (
                    self.begun(request.visit.unix_seconds),
                    request.visit.unix_seconds,
                );
                let reply = if program {
                    api::get(&site, reader, now, url)?
                } else {
                    Reply::page(pages::get(&site, reader, now, url, request.remembered)?)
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
                    api::take(
                        self,
                        reader,
                        request.visit.unix_seconds,
                        &action,
                        &form,
                        &url.query,
                    )
                }
                _ => Err(not_taken()),
            },
            "POST" => self.take(reader, request, url, program),
            "PATCH" if url.parts() == ["api", "v1", "subreddit", "update_settings"] => {
                let form = api::form(request.body)?;
                let action = "update_settings";
                api::take(
                    self,
                    reader,
                    request.visit.unix_seconds,
                    action,
                    &form,
                    &url.query,
                )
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
        request: &Exchange<'_>,
        url: &Url,
        program: bool,
    ) -> Result<Reply, Mistake> {
        let (mut form, file) = match multipart(request.body) {
            None => (api::form(request.body)?, None),
            Some((form, file)) => (form, Some(file).filter(|file| !file.is_empty())),
        };
        let now = request.visit.unix_seconds;
        let parts = url.parts();
        match (program, &parts[..]) {
            (true, ["api", "v1", "access_token"]) => return oauth::token(self, request, &form),
            (true, ["api", "v1", "revoke_token"]) => return oauth::revoke(self, request, &form),
            (_, [_, action @ ("login" | "register")]) => {
                let logged = self.enter(action, request, &form, program);
                return Ok(match logged {
                    Ok((_, token)) if program => {
                        request.browser(api::entered(&token), Some(&token))
                    }
                    Ok((user, token)) => {
                        let next = Reply::see_other(next(&form, "dest").unwrap_or("/").to_owned());
                        let reply = request.browser(next, Some(&token));
                        if *action == "login" {
                            request.remember(reply, form.yes("remember").then_some(&user))
                        } else {
                            reply
                        }
                    }
                    Err(mistake) if program => return Err(mistake),
                    Err(mistake) => {
                        let page = pages::enter(self, action, &form, &mistake);
                        Reply::page(page).status(mistake.fault.status().0)
                    }
                });
            }
            (false, ["post", "logout"]) => {
                if let Some(token) = request.session
                    && self.holder(token, now).is_some()
                {
                    let token = token.to_owned();
                    self.act(reader, now, Action::LogOut { token })?;
                }
                return Ok(request.browser(Reply::see_other("/".to_owned()), None));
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
            self.act(reader, now, new_app(&form, request.visit.random)?)?;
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
        request: &Exchange<'_>,
        form: &Form,
        program: bool,
    ) -> Result<(String, String), Mistake> {
        // Spaces are part of a password.
        let password = form.raw("passwd");
        let again = form.raw("passwd2");
        let user = form.get("user");
        if action == "register" {
            accounts::good_password(password)?;
            if program && again != password {
                let message = "the passwords are not the same";
                return Err(Mistake::new(Fault::BadPasswordMatch, message).of("passwd2"));
            }
            let password = password.to_owned();
            self.act(
                user,
                request.visit.unix_seconds,
                Action::SignUp { password },
            )?;
        }
        let name = self.known(user, password)?;
        let token = accounts::token(&request.visit.random);
        let holds = Action::LogIn {
            token: token.clone(),
        };
        self.act(&name, request.visit.unix_seconds, holds)?;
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

/// Whether the path ends in `.json`, which asks for what a program reads.
/// Takes that off.
fn take_json(url: &mut Url) -> bool {
    let last = url.path.last_mut();
    let Some((last, bare)) = last.and_then(|last| {
        let bare = last.strip_suffix(".json")?.to_owned();
        Some((last, bare))
    }) else {
        return false;
    };
    *last = bare;
    if last.is_empty() {
        url.path.pop();
    }
    true
}
