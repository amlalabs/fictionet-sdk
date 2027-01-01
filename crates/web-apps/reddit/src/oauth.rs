//! How a program logs in, as RFC 6749 and Reddit have it.
//!
//! `POST /api/v1/access_token` on [`HOST`](crate::HOST), with the id and the
//! secret of an [`App`] as `Authorization: Basic`, gives a token that is good
//! for a day. What it stands for is said by `grant_type`:
//!
//! - `password`: the account whose `username` and `password` the form has, which
//!   must be the developer of the app.
//! - `client_credentials`, or [`INSTALLED`] with a `device_id`: nobody. It only
//!   reads.
//! - `authorization_code`: whoever allowed it on the page `/api/v1/authorize`,
//!   from which the browser went to the address of the app with the `code`.
//! - `refresh_token`: the same account once more.
//!
//! A token can be for some [`Scope`]s only, and [`may`] holds it to them.

use alloc::borrow::ToOwned;
use alloc::collections::BTreeSet;
use alloc::format;
use alloc::string::String;
use alloc::vec::Vec;

use serde_json::{Value, json};

use crate::accounts::{self, LASTS, Role};
use crate::reply::{Reply, Respond};
use crate::web::Exchange;
use crate::{API, Action, App, AppKind, Fault, Mistake, Reddit, Scope, Scopes, api, is_site};
use fictionet_web_app_common::{Form, Url, credentials, encode};

/// The grant for an app on the machine of somebody who is not logged in.
const INSTALLED: &str = "https://oauth.reddit.com/grants/installed_client";

impl Scope {
    /// What the user is told that it allows.
    const fn words(self) -> &'static str {
        match self {
            Self::Edit => "Edit and delete my comments and submissions.",
            Self::Flair => "Select flair for my submissions.",
            Self::History => "Access my voting history and what I’ve saved or hidden.",
            Self::Identity => "Access my username and signup date.",
            Self::ModConfig => "Manage the settings of communities I moderate.",
            Self::ModContributors => "Ban and unban users in communities I moderate.",
            Self::ModFlair => "Manage flair in communities I moderate.",
            Self::ModMail => "Access and manage modmail in communities I moderate.",
            Self::ModOthers => "Invite or remove other moderators in communities I moderate.",
            Self::ModPosts => {
                "Approve, remove, mark nsfw, and distinguish content in communities I moderate."
            }
            Self::ModSelf => "Accept invitations to moderate a community.",
            Self::ModWiki => {
                "Change editors and visibility of wiki pages in communities I moderate."
            }
            Self::MySubreddits => "Access the list of communities I moderate and subscribe to.",
            Self::PrivateMessages => "Access my inbox and send private messages to other users.",
            Self::Read => "Access posts and comments through my account.",
            Self::Report => "Report content for rules violations, and hide submissions.",
            Self::Save => "Save and unsave comments and submissions.",
            Self::Submit => "Submit links and comments from my account.",
            Self::Subscribe => "Manage my community subscriptions.",
            Self::Vote => "Submit and change my votes on comments and submissions.",
            Self::WikiEdit => "Edit wiki pages on my behalf.",
            Self::WikiRead => "Read wiki pages through my account.",
        }
    }
}

/// The scopes that `text` has the names of, or `None` for one that is not there.
fn scopes(text: &str) -> Option<Scopes> {
    let names = text.split([' ', ',']).filter(|name| !name.is_empty());
    let names: Vec<_> = names.collect();
    if names.is_empty() || names.contains(&"*") {
        return Some(None);
    }
    let scopes = names
        .into_iter()
        .map(Value::from)
        .map(serde_json::from_value);
    scopes.collect::<Result<BTreeSet<_>, _>>().ok().map(Some)
}

/// `scopes`, as an answer has them.
fn named(scopes: &Scopes) -> String {
    let Some(scopes) = scopes else {
        return "*".to_owned();
    };
    let names = scopes.iter().map(|scope| json!(scope));
    let names: Vec<_> = names
        .filter_map(|name| name.as_str().map(str::to_owned))
        .collect();
    names.join(" ")
}

/// Whether the app that makes `request` was allowed what that does.
pub fn may(site: &Reddit, request: &Exchange<'_>, url: &Url) -> Result<(), Mistake> {
    let token = credentials(request.authorization, "bearer");
    let holder = token.and_then(|token| site.holder(token, request.visit.unix_seconds));
    let scopes = holder.and_then(|holder| match &holder.role {
        Role::Access { scopes, .. } if is_site(request.head.origin.host, API) => scopes.as_ref(),
        _ => None,
    });
    let (Some(scopes), Some(needed)) = (scopes, needed(request, url)) else {
        return Ok(());
    };
    if scopes.contains(&needed) {
        return Ok(());
    }
    let message = format!("the token is not for {}", named(&Some([needed].into())));
    Err(Mistake::new(Fault::InsufficientScope, message))
}

/// What an app must be allowed to make `request`.
fn needed(request: &Exchange<'_>, url: &Url) -> Option<Scope> {
    let parts = url.parts();
    if matches!(request.head.method, "GET" | "HEAD") {
        return Some(match parts[..] {
            ["api", "username_available"] => return None,
            ["api", "v1", "me", "karma"] | ["subreddits", "mine", ..] => Scope::MySubreddits,
            ["api", "me"] | ["api", "v1", "me", ..] => Scope::Identity,
            ["api", "mod", "conversations", ..] => Scope::ModMail,
            ["message", ..] => Scope::PrivateMessages,
            ["r", _, "about", "edit"] => Scope::ModConfig,
            ["r", _, "api", "flairlist"] => Scope::ModFlair,
            ["r", _, "wiki", "settings", ..] => Scope::ModWiki,
            ["r", _, "wiki", ..] => Scope::WikiRead,
            ["user" | "u", _, "about" | "moderated_subreddits"] => Scope::Read,
            ["user" | "u", ..] => Scope::History,
            _ => Scope::Read,
        });
    }
    let action = match parts[..] {
        ["api", "mod", "conversations", ..] => return Some(Scope::ModMail),
        ["api", "wiki", "edit"] | ["r", _, "api", "wiki", "edit"] => return Some(Scope::WikiEdit),
        ["api", "wiki", ..] | ["r", _, "api" | "wiki", "wiki" | "settings", ..] => {
            return Some(Scope::ModWiki);
        }
        ["api", action] | ["r", _, "api", action] | ["api", "v1", "subreddit", action] => action,
        _ => return None,
    };
    Some(match action {
        "submit" | "comment" => Scope::Submit,
        "editusertext" | "del" => Scope::Edit,
        "vote" => Scope::Vote,
        "save" | "unsave" => Scope::Save,
        "report" | "hide" | "unhide" => Scope::Report,
        "compose" | "read_message" | "unread_message" | "read_all_messages" => {
            Scope::PrivateMessages
        }
        "subscribe" => Scope::Subscribe,
        "selectflair" | "flairselector" => Scope::Flair,
        "flair" | "flaircsv" | "deleteflair" => Scope::ModFlair,
        "marknsfw"
        | "unmarknsfw"
        | "spoiler"
        | "unspoiler"
        | "lock"
        | "unlock"
        | "remove"
        | "approve"
        | "distinguish"
        | "set_subreddit_sticky" => Scope::ModPosts,
        "friend" | "unfriend" => match api::form(request.body).ok()?.get("type") {
            "banned" | "contributor" | "muted" => Scope::ModContributors,
            "wikibanned" | "wikicontributor" => Scope::ModWiki,
            _ => Scope::ModOthers,
        },
        "setpermissions" => Scope::ModOthers,
        "accept_moderator_invite" | "leavecontributor" | "leavemoderator" => Scope::ModSelf,
        "site_admin" | "update_settings" => Scope::ModConfig,
        "morechildren" | "search_reddit_names" => Scope::Read,
        _ => return None,
    })
}

/// What an app asks a user for, with the query of `/api/v1/authorize`.
pub struct Asked {
    /// The id of the app.
    id: String,
    scopes: Scopes,
    /// Whether it is for longer than a day.
    pub permanent: bool,
    /// Whether it gets the token at once, and not a code for one.
    implicit: bool,
    /// What the app wants to be told again.
    state: String,
}

/// Whether `url` is the page where a user allows an app something.
pub fn is_page(url: &Url) -> bool {
    matches!(
        url.parts()[..],
        ["api", "v1", "authorize" | "authorize.compact"]
    )
}

/// What `form` asks for.
pub fn asked(site: &Reddit, form: &Form) -> Result<Asked, Mistake> {
    let app = site.app(form.get("client_id"));
    let app = app.ok_or_else(|| Mistake::bad("you sent an invalid client id"))?;
    if app.redirect.is_empty() || app.redirect != form.get("redirect_uri") {
        return Err(Mistake::bad("the redirect_uri is not that of the app"));
    }
    let implicit = match form.get("response_type") {
        "code" => false,
        // Whoever has the address then has the token, so it is only for apps
        // that can keep no secret, and not for long.
        "token" if app.kind != AppKind::Installed => {
            return Err(Mistake::bad(
                "only an installed app can get a token at once",
            ));
        }
        "token" if form.get("duration") == "permanent" => {
            return Err(Mistake::bad("a token at once is only temporary"));
        }
        "token" => true,
        _ => return Err(Mistake::bad("response_type must be code or token")),
    };
    let scopes = scopes(form.get("scope")).filter(|_| !form.get("scope").is_empty());
    let scopes = scopes.ok_or_else(|| Mistake::bad("you sent an invalid scope"))?;
    Ok(Asked {
        id: app.id.clone(),
        scopes,
        permanent: match form.get("duration") {
            "" | "temporary" => false,
            "permanent" => true,
            _ => return Err(Mistake::bad("duration must be temporary or permanent")),
        },
        implicit,
        state: form.get("state").to_owned(),
    })
}

impl Asked {
    /// The app that asks.
    pub fn app<'a>(&self, site: &'a Reddit) -> Result<&'a App, Mistake> {
        let app = site.app(&self.id);
        app.ok_or_else(|| Mistake::missing(format!("there is no app {}", self.id)))
    }

    /// What it asks for, in words for the user.
    pub fn words(&self) -> impl Iterator<Item = &'static str> {
        let everything = self.scopes.is_none().then_some("Everything you can do.");
        let scopes = self.scopes.iter().flatten().map(|scope| scope.words());
        everything.into_iter().chain(scopes)
    }
}

/// The answer to `user`, who allowed an app what `form` asks for, or did not.
pub fn allowed(
    site: &mut Reddit,
    user: &str,
    request: &Exchange<'_>,
    form: &Form,
) -> Result<Reply, Mistake> {
    let asked = asked(site, form)?;
    let redirect = asked.app(site)?.redirect.clone();
    let state = encode(&asked.state);
    let answer = if form.get("authorize") == "Allow" {
        let (first, second) = request.visit.random.split_at(16);
        let code = if asked.implicit {
            accounts::token(second)
        } else {
            accounts::token(&request.visit.random)
        };
        let scope = encode(&named(&asked.scopes));
        let action = Action::Allow {
            app: asked.id,
            code: code.clone(),
            scopes: asked.scopes,
            permanent: asked.permanent,
        };
        site.act(user, request.visit.unix_seconds, action)?;
        if asked.implicit {
            let token = accounts::token(first);
            let action = Action::Exchange {
                given: code,
                token: token.clone(),
                refresh: None,
            };
            site.act(user, request.visit.unix_seconds, action)?;
            format!(
                "access_token={token}&token_type=bearer&state={state}&expires_in={LASTS}&scope={scope}"
            )
        } else {
            format!("state={state}&code={code}#_")
        }
    } else {
        format!(
            "state={state}&error=access_denied{}",
            if asked.implicit { "" } else { "#_" }
        )
    };
    if asked.implicit {
        return Ok(Reply::see_other(format!("{redirect}#{answer}")));
    }
    let sign = if redirect.contains('?') { '&' } else { '?' };
    Ok(Reply::see_other(format!("{redirect}{sign}{answer}")))
}

/// The answer to a request for a token.
pub fn token(site: &mut Reddit, request: &Exchange<'_>, form: &Form) -> Result<Reply, Mistake> {
    let Some(app) = client(site, request) else {
        return Ok(stranger());
    };
    let (id, developer, kind) = (app.id.clone(), app.developer.clone(), app.kind);
    let redirect = app.redirect.clone();
    // What is wrong comes as a good answer that says so.
    let wrong = |error: &str| Ok(Reply::json(&json!({ "error": error })));
    let not_for = |words: &str| {
        let error = json!({ "error": "unauthorized_client", "error_description": words });
        Ok(Reply::json(&error))
    };
    let device = form.get("device_id");
    let reads = match form.get("grant_type") {
        "authorization_code" if form.get("redirect_uri") != redirect => {
            return wrong("invalid_grant");
        }
        "authorization_code" => {
            let answer = exchange(site, request, &id, form.get("code"))?;
            return answer.map_or_else(|| wrong("invalid_grant"), Ok);
        }
        "refresh_token" => {
            let answer = exchange(site, request, &id, form.get("refresh_token"))?;
            return answer.ok_or_else(|| Mistake::bad("the refresh_token is not good"));
        }
        "password" => {
            if kind != AppKind::Script {
                return not_for("Only script apps may use password auth");
            }
            let password = form.raw("password");
            let user = site.known(form.get("username"), password);
            if user.ok().as_deref() != Some(&*developer) {
                return wrong("invalid_grant");
            }
            false
        }
        "client_credentials" if kind == AppKind::Installed => {
            return not_for("Only confidential clients may use client_credentials auth");
        }
        "client_credentials" => true,
        INSTALLED if (20..=30).contains(&device.len()) => true,
        INSTALLED => return wrong("invalid_request"),
        _ => return wrong("unsupported_grant_type"),
    };
    let Some(scopes) = scopes(form.get("scope")) else {
        return wrong("invalid_scope");
    };
    let token = accounts::token(&request.visit.random);
    let mut answer = given(&token, &scopes);
    if !device.is_empty() {
        answer["device_id"] = Value::from(device);
    }
    let action = Action::Authorize {
        app: id,
        token,
        reads,
        scopes,
    };
    site.act(&developer, request.visit.unix_seconds, action)?;
    Ok(Reply::json(&answer))
}

/// The answer that gives a program `token`.
fn given(token: &str, scopes: &Scopes) -> Value {
    json!({
        "access_token": token,
        "token_type": "bearer",
        "expires_in": LASTS,
        "scope": named(scopes),
    })
}

/// The answer to the app `id`, which has the code or the refresh token `old`.
/// `None` when that is not good for it.
fn exchange(
    site: &mut Reddit,
    request: &Exchange<'_>,
    id: &str,
    old: &str,
) -> Result<Option<Reply>, Mistake> {
    let holder = site.holder(old, request.visit.unix_seconds);
    let Some(holder) = holder.filter(|holder| holder.role.app() == Some(id)) else {
        return Ok(None);
    };
    let (first, second) = request.visit.random.split_at(16);
    let (scopes, refresh) = match &holder.role {
        Role::Code {
            scopes, permanent, ..
        } => (scopes, permanent.then(|| accounts::token(second))),
        Role::Refresh { scopes, .. } => (scopes, None),
        Role::Browser | Role::Access { .. } => return Ok(None),
    };
    let token = accounts::token(first);
    let mut answer = given(&token, scopes);
    let again = matches!(holder.role, Role::Refresh { .. }).then(|| old.to_owned());
    if let Some(refresh) = refresh.clone().or(again) {
        answer["refresh_token"] = Value::from(refresh);
    }
    let user = holder.user.clone().unwrap_or_default();
    let action = Action::Exchange {
        given: old.to_owned(),
        token,
        refresh,
    };
    site.act(&user, request.visit.unix_seconds, action)?;
    Ok(Some(Reply::json(&answer)))
}

/// The answer to a request that a token be good no more.
pub fn revoke(site: &mut Reddit, request: &Exchange<'_>, form: &Form) -> Result<Reply, Mistake> {
    let Some(app) = client(site, request) else {
        return Ok(stranger());
    };
    let (id, developer) = (app.id.clone(), app.developer.clone());
    let token = form.get("token");
    // One that is not good any more needs nothing.
    if let Some(holder) = site.holder(token, request.visit.unix_seconds) {
        if holder.role.app() != Some(&*id) {
            return Err(Mistake::bad("this token is not of this app"));
        }
        let token = token.to_owned();
        site.act(
            &developer,
            request.visit.unix_seconds,
            Action::LogOut { token },
        )?;
    }
    Ok(Reply::empty(204))
}

/// The app that `request` is of, when it knows the secret of the app.
fn client<'a>(site: &'a Reddit, request: &Exchange<'_>) -> Option<&'a App> {
    let (id, secret) = accounts::basic(request.authorization)?;
    site.app(&id).filter(|app| app.secret == secret)
}

/// The answer to a program that is no app.
fn stranger() -> Reply {
    Reply::json(&json!({ "message": "Unauthorized", "error": 401 }))
        .status(401)
        .with("WWW-Authenticate", "Basic realm=\"reddit\"")
}
