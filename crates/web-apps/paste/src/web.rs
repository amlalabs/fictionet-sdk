//! The HTTP boundary and browser actions.

use alloc::borrow::ToOwned;
use alloc::format;
use alloc::string::String;
use core::fmt::Write;
use fictionet_web_app_common::{Form, Reply, Request, Url, cookie, is_site, multipart, session};

use crate::pages::{Page, page_status};
use crate::{Action, DPASTE, Error, Pastes, api, dpaste, serves};

const SESSION: &str = "pastebin";

pub fn fields(body: &[u8]) -> Result<Form, Error> {
    if let Some((form, _)) = multipart(body) {
        return Ok(form);
    }
    Ok(Form::read(str::from_utf8(body).map_err(|_| Error::Fields)?))
}

pub fn secret(bytes: &[u8]) -> String {
    let mut token = String::with_capacity(bytes.len() * 2);
    for byte in bytes {
        let _ = write!(token, "{byte:02x}");
    }
    token
}

impl Pastes {
    /// Answer a browser or a program without doing any I/O.
    /// Only a successful read consumes a burn after read paste. HEAD never does.
    pub fn answer(&mut self, request: &Request<'_>) -> Reply {
        let url = Url::read(request.path);
        let request = Request {
            time: self.now(request.time),
            ..*request
        };
        let mut reply = if !serves(request.host) {
            Reply::ok("text/plain", "Not Found").status((404, "Not Found"))
        } else if is_site(request.host, DPASTE) {
            dpaste::answer(self, &request, &url)
        } else if let [
            "api",
            path @ ("api_login.php" | "api_post.php" | "api_raw.php"),
        ] = url.parts()[..]
        {
            api::answer(self, &request, path)
        } else {
            self.browser(&request, &url)
        };
        if request.method == "HEAD" {
            reply.body.clear();
        }
        reply
            .with("X-Content-Type-Options", "nosniff")
            .with("Cache-Control", "no-store")
    }

    pub(crate) fn fresh(&self, bytes: &[u8; 32], item: bool) -> String {
        let (alphabet, length): (&[u8], _) = if item {
            (b"23456789ABCDEFGHJKLMNPQRSTUVWXYZ", 9)
        } else {
            (
                b"abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ0123456789",
                8,
            )
        };
        let mut digits = [0; 9];
        for (place, byte) in bytes.iter().take(length).enumerate() {
            digits[place] = usize::from(*byte) % alphabet.len();
        }
        loop {
            let key: String = digits[..length]
                .iter()
                .map(|&i| char::from(alphabet[i]))
                .collect();
            let available = if item {
                !self.items.contains_key(&key)
            } else {
                self.check_key(&key).is_ok()
            };
            if available {
                return key;
            }
            for digit in digits[..length].iter_mut().rev() {
                *digit = (*digit + 1) % alphabet.len();
                if *digit != 0 {
                    break;
                }
            }
        }
    }

    pub(crate) fn known(&self, name: &str, password: &str) -> Result<&str, Error> {
        let user = self
            .user(name)
            .filter(|user| user.password.as_deref() == Some(password))
            .ok_or(Error::Login)?;
        if user.inactive {
            return Err(Error::Inactive);
        }
        Ok(&user.name)
    }

    fn reader(&mut self, request: &Request<'_>, parts: &[&str]) -> Result<Option<String>, Error> {
        if let Some(name) = cookie(request.cookie, SESSION).and_then(|id| self.sessions.get(id)) {
            return Ok(Some(name.clone()));
        }
        let Some(name) = request.user else {
            return Ok(None);
        };
        if matches!(parts, ["signup" | "login" | "style.css" | "logout"]) {
            return Ok(None);
        }
        if let Some(user) = self.user(name) {
            if user.inactive {
                return Err(Error::Inactive);
            }
            return Ok(Some(user.name.clone()));
        }
        let developer_key = secret(&request.random[16..]);
        self.act(Some(name), request.time, Action::Arrive { developer_key })?;
        Ok(Some(name.to_owned()))
    }

    fn browser(&mut self, request: &Request<'_>, url: &Url) -> Reply {
        let parts = url.parts();
        let user = match self.reader(request, &parts) {
            Ok(user) => user,
            Err(error) => return Page::new(self, None, request.time).error(error),
        };
        let reader = user.as_deref();
        let result = match request.method {
            "GET" | "HEAD" => self.get(request, reader, &parts, &url.query),
            "POST" => {
                fields(request.body).and_then(|form| self.submit(request, reader, &parts, &form))
            }
            _ => Err(Error::NotAllowed),
        };
        result.unwrap_or_else(|error| {
            let page = Page::new(self, reader, request.time);
            page.error(error)
        })
    }

    fn get(
        &mut self,
        request: &Request<'_>,
        user: Option<&str>,
        parts: &[&str],
        query: &Form,
    ) -> Result<Reply, Error> {
        let page = Page::new(self, user, request.time);
        let body = match parts {
            [] => page.editor(None, query.given("folder")),
            ["style.css"] => {
                return Ok(Reply::ok(
                    "text/css; charset=utf-8",
                    include_str!("pages/style.css"),
                ));
            }
            ["favicon.ico"] => {
                return Ok(Reply {
                    status: 204,
                    reason: "No Content",
                    headers: alloc::vec![],
                    body: alloc::vec![],
                });
            }
            ["login"] => page.enter(false),
            ["signup"] => page.enter(true),
            ["doc_api"] => page.api(),
            ["faq"] => page.faq(),
            ["archive"] => page.archive(None)?,
            ["archive", syntax] => page.archive(Some(syntax))?,
            ["search"] => page.search(query.get("q")),
            ["u", name] => page.profile(name, query.given("folder"), query.get("page"))?,
            ["edit" | "delete", key] => {
                let paste = self
                    .paste(key)
                    .filter(|p| p.visible(user, request.time))
                    .ok_or(Error::Missing)?;
                if !paste.owned_by(user) {
                    return Err(Error::Owner);
                }
                if parts[0] == "edit" {
                    page.editor(Some(paste), None)
                } else {
                    page.delete(paste)
                }
            }
            ["raw" | "dl", key] => return self.show(request, user, key, parts[0]),
            [key] => return self.show(request, user, key, "page"),
            _ => return Err(Error::Missing),
        };
        Ok(Reply::page(body))
    }

    fn show(
        &mut self,
        request: &Request<'_>,
        user: Option<&str>,
        key: &str,
        mode: &str,
    ) -> Result<Reply, Error> {
        let now = request.time;
        let paste = self
            .paste(key)
            .filter(|p| p.visible(user, now))
            .ok_or(Error::Missing)?;
        let raw = mode != "page";
        if !raw && paste.draft.burn && request.method != "POST" {
            return Ok(Reply::page(Page::new(self, user, now).confirm(paste)));
        }
        if request.method != "HEAD" {
            self.act(
                user,
                now,
                Action::Read {
                    key: key.into(),
                    raw,
                },
            )?;
        }
        let paste = self.paste(key).ok_or(Error::Missing)?;
        if !raw {
            return Ok(Reply::page(Page::new(self, user, now).paste(paste)));
        }
        let mut reply = Reply::ok("text/plain; charset=utf-8", paste.draft.text.as_bytes());
        if mode == "dl" {
            reply = reply.with(
                "Content-Disposition",
                format!("attachment; filename=\"{key}.txt\""),
            );
        }
        if paste
            .author
            .as_deref()
            .and_then(|name| self.user(name))
            .is_some_and(|u| u.pro)
        {
            reply = reply.with("Access-Control-Allow-Origin", "*");
        }
        Ok(reply)
    }

    fn submit(
        &mut self,
        request: &Request<'_>,
        user: Option<&str>,
        parts: &[&str],
        form: &Form,
    ) -> Result<Reply, Error> {
        let time = request.time;
        let location = match parts {
            ["login" | "signup"] => return self.enter(request, form, parts[0] == "signup"),
            ["logout"] => {
                if let Some(token) = cookie(request.cookie, SESSION)
                    && user.is_some()
                    && self.sessions.get(token).map(String::as_str) == user
                {
                    self.act(
                        user,
                        time,
                        Action::LogOut {
                            session: token.into(),
                        },
                    )?;
                }
                return Ok(Reply::see_other("/".into()).with("Set-Cookie", session(SESSION, None)));
            }
            ["folder"] => return self.folder(request, user, form),
            [] => return self.save(request, user, form, None),
            ["edit", key] => return self.save(request, user, form, Some(key)),
            ["delete", key] => {
                self.act(user, time, Action::Delete { key: (*key).into() })?;
                format!("/u/{}", user.ok_or(Error::User)?)
            }
            [key] if self.paste(key).is_some_and(|p| p.draft.burn) => {
                return self.show(request, user, key, "page");
            }
            _ => return Err(Error::Missing),
        };
        Ok(Reply::see_other(location))
    }

    fn save(
        &mut self,
        request: &Request<'_>,
        user: Option<&str>,
        form: &Form,
        edit: Option<&str>,
    ) -> Result<Reply, Error> {
        let paste = api::draft(form, false)?;
        let key = edit.map_or_else(|| self.fresh(&request.random, false), str::to_owned);
        let action = if edit.is_some() {
            Action::Edit {
                key: key.clone(),
                paste,
            }
        } else {
            Action::Create {
                key: key.clone(),
                paste,
                developer: None,
            }
        };
        match self.act(user, request.time, action) {
            Ok(()) => Ok(Reply::see_other(format!("/{key}"))),
            Err(error @ (Error::Owner | Error::Missing | Error::Visibility)) => Err(error),
            Err(error) => {
                let page = Page::new(self, user, request.time);
                let body = page.form(edit, &api::draft(form, false)?, Some(error));
                Ok(Reply::page(body).status(page_status(error)))
            }
        }
    }

    fn folder(
        &mut self,
        request: &Request<'_>,
        user: Option<&str>,
        form: &Form,
    ) -> Result<Reply, Error> {
        let key = secret(&request.random[..4]);
        let name = form.get("name").into();
        let mut draft = api::draft(form, false)?;
        let result = self.act(
            user,
            request.time,
            Action::Folder {
                key: key.clone(),
                name,
            },
        );
        if form.0.contains_key("PostForm[text]") {
            let error = match result {
                Ok(()) => {
                    draft.folder = Some(key);
                    None
                }
                Err(error @ Error::Folder) => Some(error),
                Err(error) => return Err(error),
            };
            let page = Page::new(self, user, request.time);
            let mut reply = Reply::page(page.form(None, &draft, error));
            if let Some(error) = error {
                reply = reply.status(page_status(error));
            }
            return Ok(reply);
        }
        result?;
        Ok(Reply::see_other(format!("/?folder={key}")))
    }

    fn enter(&mut self, request: &Request<'_>, form: &Form, signup: bool) -> Result<Reply, Error> {
        let token = secret(&request.random[16..]);
        let name = if signup {
            if self.used_session(&token) {
                return Err(Error::Key);
            }
            let name = form.get("SignupForm[username]");
            self.act(
                Some(name),
                request.time,
                Action::SignUp {
                    password: form.raw("SignupForm[password]").into(),
                    email: form.get("SignupForm[email]").into(),
                    developer_key: secret(&request.random[..16]),
                },
            )?;
            name.to_owned()
        } else {
            let name = form.get("LoginForm[username]");
            self.known(name, form.raw("LoginForm[password]"))?
                .to_owned()
        };
        self.act(
            Some(&name),
            request.time,
            Action::LogIn {
                session: token.clone(),
            },
        )?;
        Ok(Reply::see_other("/".into()).with("Set-Cookie", session(SESSION, Some(&token))))
    }
}
