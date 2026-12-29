//! Who is who: signing up, logging in, and the apps that act for somebody.
//!
//! Whoever logs in gets a token. A browser has it in the cookie [`SESSION`]
//! until it logs out, and a program sends it as `Authorization: bearer`, for
//! [`LASTS`] seconds. Tokens and the secrets of apps are made from the octets of
//! [`Request::random`](crate::Request::random).
//!
//! Passwords are kept as they were written. This is a simulation: have nobody
//! use one here that is used anywhere else.

use alloc::borrow::ToOwned;
use alloc::collections::BTreeSet;
use alloc::format;
use alloc::string::String;

use base64::Engine;
use base64::engine::general_purpose::{STANDARD, URL_SAFE_NO_PAD};
use serde::{Deserialize, Serialize};

use crate::act::account;
use crate::mistake::PASSWORD;
use crate::{Action, Event, Fault, Id, Mistake, Reddit, User};

/// The cookie that has the token of a browser.
pub const SESSION: &str = "reddit_session";

/// How long the token of a program is good, in seconds.
pub const LASTS: i64 = 86_400;

/// How long a program has to exchange its code for a token, in seconds.
const CODE_LASTS: i64 = 600;

/// A program that somebody registered at `/prefs/apps`, so that it can use the
/// API.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct App {
    /// Its public name, which it logs in with.
    pub id: String,
    /// Its password. Empty for an [`AppKind::Installed`], which can keep none.
    pub secret: String,
    /// What its developer calls it.
    pub name: String,
    /// The account that registered it, its developer.
    pub developer: String,
    /// What kind of program it is.
    pub kind: AppKind,
    /// Where a browser goes after its user allowed the app something, with the
    /// code for it. Empty for one that asks nobody.
    pub redirect: String,
}

/// What kind of program an [`App`] is, which says how it can log in.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum AppKind {
    /// It runs on a server.
    Web,
    /// It runs on the machines of others, and can keep no secret.
    Installed,
    /// It is for its developer alone, whose name and password it uses.
    Script,
}

/// Something that a user can allow an app, by the names that Reddit has.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
#[serde(rename_all = "lowercase")]
#[expect(missing_docs, reason = "each is said in words by `Scope::words`")]
pub enum Scope {
    Edit,
    Flair,
    History,
    Identity,
    ModConfig,
    ModContributors,
    ModFlair,
    ModMail,
    ModOthers,
    ModPosts,
    ModSelf,
    ModWiki,
    MySubreddits,
    PrivateMessages,
    Read,
    Report,
    Save,
    Submit,
    Subscribe,
    Vote,
    WikiEdit,
    WikiRead,
}

/// What an app may do: some things, or everything when there is `None`.
pub type Scopes = Option<BTreeSet<Scope>>;

/// Whom a token stands for.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Token {
    /// The account. `None` for an app that only reads what everybody can.
    pub(crate) user: Option<String>,
    pub(crate) role: Role,
    /// Until when it is good. `None` when until it is logged out.
    until: Option<i64>,
}

/// What a token is for.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Role {
    /// It is the cookie of a browser.
    Browser,
    /// The app uses the API with it.
    Access {
        app: String,
        scopes: Scopes,
        /// The [`Role::Refresh`] that it came from.
        from: Option<String>,
    },
    /// The app gets one [`Role::Access`] for it, and when `permanent` a
    /// [`Role::Refresh`] too.
    Code {
        app: String,
        scopes: Scopes,
        permanent: bool,
    },
    /// The app gets a new [`Role::Access`] for it as often as it asks.
    Refresh { app: String, scopes: Scopes },
}

impl Role {
    /// The id of the app that has the token.
    pub(crate) fn app(&self) -> Option<&str> {
        match self {
            Self::Browser => None,
            Self::Access { app, .. } | Self::Code { app, .. } | Self::Refresh { app, .. } => {
                Some(app)
            }
        }
    }
}

impl Reddit {
    /// The apps, in the order they were registered.
    #[must_use]
    pub fn apps(&self) -> &[App] {
        &self.apps
    }

    /// Makes the account `name`, which must be new.
    pub(crate) fn sign_up(&mut self, name: &str, time: i64, password: &str) -> Result<(), Mistake> {
        let of = |mistake: Mistake| mistake.of("user");
        let name = account(name).map_err(of)?;
        if name.len() < 3 {
            let message = "a username must be 3 to 20 characters";
            return Err(of(Mistake::new(Fault::UsernameTooShort, message)));
        }
        if self.user(name).is_ok() {
            let message = format!("the username {name} is already taken");
            return Err(of(Mistake::new(Fault::UsernameTaken, message)));
        }
        good_password(password)?;
        if self.events.is_empty() {
            self.begin(time);
        }
        self.users.push(User {
            password: Some(password.to_owned()),
            arrived: true,
            ..User::new(Id::User(self.users.len()), name, time)
        });
        self.events.push(Event {
            user: name.to_owned(),
            time,
            action: Action::SignUp {
                password: password.to_owned(),
            },
        });
        Ok(())
    }

    /// The name of the account that `name` and `password` are of.
    pub(crate) fn known(&self, name: &str, password: &str) -> Result<String, Mistake> {
        let user = self.user(name).ok();
        let user = user.filter(|user| user.password.as_deref() == Some(password));
        let user = user.ok_or_else(|| {
            Mistake::new(Fault::WrongPassword, "wrong username or password").of("passwd")
        })?;
        Ok(user.name.clone())
    }

    /// Registers an app of `developer`.
    pub(crate) fn add_app(&mut self, app: App) -> Result<(), Mistake> {
        crate::act::written("name", &app.name, 100)?;
        let redirect = &app.redirect;
        if !redirect.is_empty() && (crate::host(redirect).is_none() || redirect.contains('#')) {
            let message = "redirect_uri must be the address of a page";
            return Err(Mistake::new(Fault::BadUrl, message).of("redirect_uri"));
        }
        if app.id.is_empty() || self.app(&app.id).is_some() {
            return Err(Mistake::new(Fault::Conflict, "an app needs a new id"));
        }
        self.apps.push(app);
        Ok(())
    }

    /// The app `id`.
    pub(crate) fn app(&self, id: &str) -> Option<&App> {
        self.apps.iter().find(|app| app.id == id)
    }

    /// Makes `token` stand for `user` in a browser.
    pub(crate) fn log_in(&mut self, user: &str, token: &str) -> Result<(), Mistake> {
        let holder = Token {
            user: Some(user.to_owned()),
            role: Role::Browser,
            until: None,
        };
        self.add_token(token, holder)
    }

    /// Lets the app `id` do in the name of `user` what `scopes` says, once it
    /// exchanges `code`.
    pub(crate) fn allow(
        &mut self,
        user: &str,
        time: i64,
        (id, code): (&str, &str),
        (scopes, permanent): (&Scopes, bool),
    ) -> Result<(), Mistake> {
        if self.app(id).is_none() {
            return Err(Mistake::missing(format!("there is no app {id}")));
        }
        let holder = Token {
            user: Some(user.to_owned()),
            role: Role::Code {
                app: id.to_owned(),
                scopes: scopes.clone(),
                permanent,
            },
            until: Some(time.saturating_add(CODE_LASTS)),
        };
        self.add_token(code, holder)
    }

    /// Gives an app `token`, to act for `user`, for what it was `given`: a code,
    /// or the `refresh` of one.
    pub(crate) fn exchange(
        &mut self,
        user: &str,
        time: i64,
        given: &str,
        (token, refresh): (&str, Option<&str>),
    ) -> Result<(), Mistake> {
        let bad = || Mistake::forbidden("this is no code of yours, or not any more");
        let old = self.holder(given, time).ok_or_else(bad)?.clone();
        if old.user.as_deref() != Some(user) || token == given || refresh == Some(token) {
            return Err(bad());
        }
        let holder = |role: Role, until: Option<i64>| Token {
            user: Some(user.to_owned()),
            role,
            until,
        };
        let (app, scopes, from) = match old.role {
            Role::Code {
                app,
                scopes,
                permanent,
            } if permanent == refresh.is_some() => {
                if let Some(refresh) = refresh {
                    let role = Role::Refresh {
                        app: app.clone(),
                        scopes: scopes.clone(),
                    };
                    self.add_token(refresh, holder(role, None))?;
                }
                self.tokens.remove(given);
                (app, scopes, refresh)
            }
            Role::Refresh { app, scopes } if refresh.is_none() => (app, scopes, Some(given)),
            _ => return Err(bad()),
        };
        let role = Role::Access {
            app,
            scopes,
            from: from.map(str::to_owned),
        };
        self.add_token(token, holder(role, Some(time.saturating_add(LASTS))))
    }

    /// Gives the app `id` of `developer` the `token`: for all that its developer
    /// can do, or only to read what everybody can.
    pub(crate) fn authorize(
        &mut self,
        developer: &str,
        time: i64,
        (id, token): (&str, &str),
        (scopes, reads): (&Scopes, bool),
    ) -> Result<(), Mistake> {
        let app = self.app(id).filter(|app| app.developer == developer);
        if app.is_none() {
            let message = format!("{developer} has no app {id}");
            return Err(Mistake::forbidden(message));
        }
        let holder = Token {
            user: (!reads).then(|| developer.to_owned()),
            role: Role::Access {
                app: id.to_owned(),
                scopes: scopes.clone(),
                from: None,
            },
            until: Some(time.saturating_add(LASTS)),
        };
        self.add_token(token, holder)
    }

    fn add_token(&mut self, token: &str, holder: Token) -> Result<(), Mistake> {
        if token.is_empty() || self.tokens.contains_key(token) {
            return Err(Mistake::new(Fault::Conflict, "a log-in needs a new token"));
        }
        self.tokens.insert(token.to_owned(), holder);
        Ok(())
    }

    /// Makes `token` stand for nobody. It must be of `user`, or of an app of
    /// `user`.
    pub(crate) fn log_out(&mut self, user: &str, token: &str) -> Result<(), Mistake> {
        let holder = self.tokens.get(token);
        let app = holder.and_then(|holder| self.app(holder.role.app()?));
        let own = holder.is_some_and(|holder| holder.user.as_deref() == Some(user))
            || app.is_some_and(|app| app.developer == user);
        if !own {
            return Err(Mistake::forbidden("this is no log-in of yours"));
        }
        self.tokens.remove(token);
        // What came from it goes with it.
        self.tokens.retain(|_, holder| match &holder.role {
            Role::Access { from, .. } => from.as_deref() != Some(token),
            _ => true,
        });
        Ok(())
    }

    /// Whom `token` stands for at `time`, if it is good then.
    pub(crate) fn holder(&self, token: &str, time: i64) -> Option<&Token> {
        let time = self.not_before(time);
        let token = self.tokens.get(token)?;
        token
            .until
            .is_none_or(|until| time < until)
            .then_some(token)
    }
}

/// That `password` can be one.
pub fn good_password(password: &str) -> Result<(), Mistake> {
    if password.chars().count() < PASSWORD {
        let message = format!("a password must have at least {PASSWORD} characters");
        return Err(Mistake::new(Fault::ShortPassword, message).of("passwd"));
    }
    Ok(())
}

/// The token that the octets `random` make.
pub fn token(random: &[u8]) -> String {
    URL_SAFE_NO_PAD.encode(random)
}

/// The value of the cookie `name` in `cookies`, the field `Cookie` of a
/// request.
pub fn cookie<'a>(cookies: &'a str, name: &str) -> Option<&'a str> {
    let mut cookies = cookies
        .split(';')
        .filter_map(|pair| pair.trim().split_once('='));
    let (_, value) = cookies.find(|(its, _)| *its == name)?;
    Some(value)
}

/// What `authorization`, the field `Authorization` of a request, has after the
/// word `scheme`.
pub fn credentials<'a>(authorization: &'a str, scheme: &str) -> Option<&'a str> {
    let (its, rest) = authorization.trim().split_once(' ')?;
    its.eq_ignore_ascii_case(scheme).then(|| rest.trim())
}

/// The name and the password that `authorization` has, as `Basic`.
pub fn basic(authorization: &str) -> Option<(String, String)> {
    let octets = STANDARD.decode(credentials(authorization, "basic")?).ok()?;
    let text = String::from_utf8(octets).ok()?;
    let (name, password) = text.split_once(':')?;
    Some((name.to_owned(), password.to_owned()))
}
