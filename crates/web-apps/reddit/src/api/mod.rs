//! The site for programs: JSON at the paths and in the forms that Reddit has.
//!
//! The names and the kinds of all values are those of what Reddit answered to
//! PRAW, its best known client, whose tests keep it. What this site has no
//! notion of, like awards, has the value it has where there is none.

use alloc::borrow::ToOwned;
use alloc::format;
use alloc::string::{String, ToString};
use alloc::vec;
use alloc::vec::Vec;
mod mail;
mod show;
mod take;
mod wiki;

use serde_json::{Map, Value, json};

use crate::act::account;
use crate::find::{Thing, View};
use crate::web::must_log_in;
use crate::{
    API, Action, Community, Fault, GUEST, Id, Mistake, Permit, Permits, Reddit, WikiChange,
};
use fictionet_web_app_common::{Form, Reply, Url, encode};

pub use mail::{PLACE as MAIL, chosen as conversations};
use show::Show;
pub use show::reasons;
pub use take::{does, take};

/// The fields of the body of a POST: an HTML form, or a JSON object when it
/// starts with `{`.
pub fn form(body: &[u8]) -> Result<Form, Mistake> {
    let text = String::from_utf8_lossy(body);
    if !text.trim_start().starts_with('{') {
        return Ok(Form::read(text.trim()));
    }
    let object: Map<String, Value> = serde_json::from_str(&text)
        .map_err(|error| Mistake::bad(format!("the body is not a JSON object: {error}")))?;
    let fields = object.into_iter().map(|(name, value)| match value {
        Value::String(text) => Ok((name, text)),
        Value::Null => Ok((name, String::new())),
        Value::Bool(_) | Value::Number(_) => Ok((name, value.to_string())),
        Value::Array(_) | Value::Object(_) => Err(Mistake::bad(format!("{name} must be a text"))),
    });
    Ok(Form(fields.collect::<Result<_, _>>()?))
}

/// The answer to a request that was not done. A form that was filled in wrong
/// gets a good status, and what is wrong in the body. For all else there is the
/// status, and `explanation` says more.
pub fn mistake(is_form: bool, mistake: &Mistake) -> Reply {
    if let Some((code, words)) = mistake.fault.code().filter(|_| is_form) {
        let error = json!([code, words, mistake.field]);
        return Reply::json(&json!({ "json": { "errors": [error] } }));
    }
    let (status, reason) = mistake.fault.status();
    let mut answer = json!({
        "message": reason,
        "error": status,
        "explanation": mistake.message,
    });
    if let Some(reason) = mistake.fault.reason() {
        answer["reason"] = json!(reason);
    }
    if status == 400 {
        let code = mistake.fault.code().map(|(code, _)| code);
        let reason = mistake.fault.reason().or(code);
        answer["reason"] = json!(reason.unwrap_or("BAD_REQUEST"));
        if let Some(field) = mistake.field {
            answer["fields"] = json!([field]);
        }
    }
    let reply = Reply::json(&answer).status((status, reason));
    let error = match mistake.fault {
        Fault::Unauthorized => "invalid_token",
        Fault::InsufficientScope => "insufficient_scope",
        _ => return reply,
    };
    let challenge = format!("Bearer realm=\"reddit\", error=\"{error}\"");
    reply.with("WWW-Authenticate", challenge)
}

/// The answer to somebody who logged in with a form and has `token` now.
pub fn entered(token: &str) -> Reply {
    Reply::json(&json!({
        "json": { "errors": [], "data": { "need_https": true, "modhash": "", "cookie": token } },
    }))
}

/// `answer`, as it is sent for a request with `query`: without `raw_json=1`, the
/// signs of HTML in its texts are written out.
pub fn sent(mut answer: Value, query: &Form) -> Reply {
    if query.get("raw_json") != "1" {
        escape(&mut answer);
    }
    Reply::json(&answer)
}

fn escape(value: &mut Value) {
    match value {
        Value::String(text) if text.contains(['&', '<', '>']) => {
            let escaped = text.replace('&', "&amp;").replace('<', "&lt;");
            *text = escaped.replace('>', "&gt;");
        }
        Value::Array(values) => values.iter_mut().for_each(escape),
        Value::Object(fields) => fields.values_mut().for_each(escape),
        _ => {}
    }
}

/// The answer to a GET of `reader`.
pub fn get(site: &Reddit, reader: &str, now: i64, url: &Url) -> Result<Reply, Mistake> {
    let show = Show { site, reader };
    let mut url = url.clone();
    let query = &mut url.query.0;
    // The defaults of a program are not those of the pages.
    if query.get("t").is_none_or(String::is_empty) && query.get("q").is_none() {
        query.insert("t".to_owned(), "day".to_owned());
    }
    if query.get("limit").is_none_or(String::is_empty)
        && url.path.iter().any(|part| part == "comments")
        && url.path.last().is_none_or(|part| part != "comments")
    {
        query.insert("limit".to_owned(), "200".to_owned());
    }
    let parts = url.parts();
    if let ["r", name, "about", "sticky"] = parts[..] {
        return sticky(site, site.open_to(reader, name)?, &url.query);
    }
    match answer(&show, now, &parts, &url) {
        Ok(answer) => Ok(sent(answer, &url.query)),
        // As Reddit does, which looks for one with a name like it.
        Err(mistake) if mistake.fault == Fault::SubredditNoexist => match parts[..] {
            ["r", name, ..] => Ok(found(&format!("/subreddits/search?q={}", encode(name)))),
            _ => Err(mistake),
        },
        Err(mistake) => Err(mistake),
    }
}

/// The answer that something is at `path`.
fn found(path: &str) -> Reply {
    Reply {
        status: 302,
        reason: "Found",
        headers: vec![("Location", format!("https://{API}{path}"))],
        body: Vec::new(),
    }
}

/// Where the pinned post of `community` is that the field `num` counts to.
fn sticky(site: &Reddit, community: &Community, query: &Form) -> Result<Reply, Mistake> {
    let num: usize = query.get("num").parse().unwrap_or(1);
    let posts = site.posts().iter();
    let mut pinned = posts.filter(|post| {
        post.pinned
            && post.community == community.name
            && !post.changes.deleted
            && !post.changes.removed
    });
    let post = pinned.nth(num.saturating_sub(1));
    let post = post.ok_or_else(|| Mistake::missing("no such post is pinned here"))?;
    Ok(found(&format!("{}.json", site.path(post.id))))
}

/// Whether a list of users with this `query` has `name`: all, or the one that the
/// field `user` names.
fn asks_for(query: &Form, name: &str) -> bool {
    let user = query.given("user");
    user.is_none_or(|user| user.eq_ignore_ascii_case(name))
}

/// When `name` last came to the list `part` of `community`.
fn listed_at(site: &Reddit, community: &Community, name: &str, part: &str) -> i64 {
    let events = site.events().iter().rev();
    let mut listed = events.filter_map(|event| match &event.action {
        Action::Ban {
            community: place,
            user,
            banned: true,
        } if part == "banned" => Some((event.time, place, user)),
        Action::Admit {
            community: place,
            user,
            admitted: true,
        } if part == "contributors" => Some((event.time, place, user)),
        Action::Mute {
            community: place,
            user,
            hours: Some(_),
            ..
        } if part == "muted" => Some((event.time, place, user)),
        Action::Wiki {
            community: place,
            change: WikiChange::Ban { user, banned: true },
        } if part == "wikibanned" => Some((event.time, place, user)),
        Action::Wiki {
            community: place,
            change:
                WikiChange::Contributor {
                    user,
                    allowed: true,
                },
        } if part == "wikicontributors" => Some((event.time, place, user)),
        _ => None,
    });
    let last = listed.find(|(_, place, user)| {
        place.eq_ignore_ascii_case(&community.name) && user.eq_ignore_ascii_case(name)
    });
    last.map_or(community.created, |(time, ..)| time)
}

/// What a moderator may do, by name.
fn permits(permits: &Permits) -> Vec<&'static str> {
    match permits {
        None => vec!["all"],
        Some(permits) => permits.iter().map(|permit| permit.name()).collect(),
    }
}

#[expect(clippy::too_many_lines, reason = "one arm for each path")]
fn answer(show: &Show<'_>, now: i64, parts: &[&str], url: &Url) -> Result<Value, Mistake> {
    let Show { site, reader } = *show;
    let query = &url.query;
    Ok(match parts {
        ["api", "mod", "conversations", path @ ..] => return mail::get(show, now, path, query),
        ["api", rest @ ..] => return api(show, rest, query),
        ["by_id", names] => {
            let things = ids(names).filter(|id| matches!(id, Id::Post(_)));
            show.children(things.filter_map(|id| show.seen(id)))
        }
        ["user" | "u", name, "about"] => show.thing(Thing::User(site.user(name)?)),
        ["user" | "u", name, "moderated_subreddits"] => {
            let user = site.user(name)?;
            let own = site.communities().iter();
            let own = own.filter(|c| c.is_moderator(&user.name));
            let own = own.filter(|c| site.open_to(reader, &c.name).is_ok());
            let own = own.map(|community| show.moderated(community, &user.name));
            json!({ "kind": "ModeratedList", "data": own.collect::<Vec<_>>() })
        }
        ["r", name, "about"] => show.thing(Thing::Community(site.open_to(reader, name)?)),
        ["r", name, "about", "moderators"] => {
            let community = site.open_to(reader, name)?;
            let moderators = community.moderators.iter();
            let moderators = moderators
                .filter(|its| asks_for(query, &its.name))
                .filter_map(|its| Some((site.user(&its.name).ok()?, &its.permits)))
                .map(|(user, may)| {
                    json!({
                        "name": user.name,
                        "id": user.id.to_string(),
                        "date": show::seconds(community.created.max(user.created)),
                        "mod_permissions": permits(may),
                        "author_flair_text": community.flairs.get(&user.name),
                        "author_flair_css_class": null,
                    })
                });
            json!({ "kind": "UserList", "data": { "children": moderators.collect::<Vec<_>>() } })
        }
        [
            "r",
            name,
            "about",
            part @ ("banned" | "contributors" | "muted" | "wikibanned" | "wikicontributors"),
        ] => {
            let permit = if part.starts_with("wiki") {
                Permit::Wiki
            } else {
                Permit::Access
            };
            let community = site.moderated_by(reader, name, permit)?;
            let bans = part.ends_with("banned");
            let names = match *part {
                "banned" => community.banned.iter().collect(),
                "contributors" => community.contributors.iter().collect(),
                "wikibanned" => community.wiki.banned.iter().collect(),
                "wikicontributors" => community.wiki.contributors.iter().collect(),
                _ => community.muted_at(now),
            };
            let users = names
                .into_iter()
                .filter_map(|name| site.user(name).ok())
                .map(|user| {
                    let date = listed_at(site, community, &user.name, part);
                    let mut shown = json!({
                        "name": user.name,
                        "id": user.id.to_string(),
                        "date": show::seconds(date),
                    });
                    if bans {
                        shown["note"] = json!("");
                        shown["days_left"] = json!(null);
                    }
                    shown
                });
            show::listing(users.collect(), None, None)
        }
        ["r", name, "api", "flairlist"] => {
            let community = site.moderated_by(reader, name, Permit::Flair)?;
            let one = query.get("name");
            let flairs = community.flairs.iter();
            let flairs =
                flairs.filter(|(user, _)| one.is_empty() || user.eq_ignore_ascii_case(one));
            let users = flairs.map(
                |(user, text)| json!({ "user": user, "flair_text": text, "flair_css_class": "" }),
            );
            json!({ "users": users.collect::<Vec<_>>() })
        }
        ["r", name, "about", "edit"] => {
            let community = site.moderated_by(reader, name, Permit::Config)?;
            json!({ "kind": "subreddit_settings", "data": show::settings(community) })
        }
        ["r", name, "wiki", page @ ..] => return wiki::get(show, name, page, query),
        ["r", name, "about", "rules"] => show::rules(site.open_to(reader, name)?),
        ["message", "messages", id] => {
            let id = Id::read(&format!("t4_{id}"));
            let message = id.and_then(|id| site.message(id));
            let message = message.filter(|its| its.is_of(reader));
            // Whether there is one is not told.
            show.conversation(message.ok_or_else(|| Mistake::forbidden("this is not yours"))?)
        }
        _ => match site.view(reader, now, url)? {
            View::Posts { list, .. }
            | View::User { list, .. }
            | View::Communities { list }
            | View::Inbox { list }
            | View::Mail { list, .. }
            | View::Sent { list }
            | View::Queue { list, .. }
            | View::Latest { list }
            | View::Search { list } => show.list(&list),
            View::Comments { post, threads, .. } => {
                let answers = show.replies(post.id, &threads);
                json!([show.children(core::iter::once(Thing::Post(&post))), answers])
            }
        },
    })
}

/// What is at `/api/` and `parts`.
#[expect(clippy::too_many_lines, reason = "one arm for each path")]
fn api(show: &Show<'_>, parts: &[&str], query: &Form) -> Result<Value, Mistake> {
    let Show { site, reader } = *show;
    let itself = || site.itself(reader);
    Ok(match parts {
        ["info"] => {
            let things = ids(query.get("id"))
                .filter(|id| matches!(id, Id::Post(_) | Id::Comment(_) | Id::Community(_)))
                .filter_map(|id| show.seen(id));
            let names = query.get("sr_name").split(',');
            let communities = names.filter_map(|name| site.open_to(reader, name).ok());
            let url = query.get("url");
            let posts = site.posts().iter();
            let posts = posts.filter(|post| !url.is_empty() && show.url(post) == url);
            let posts = posts.filter_map(|post| show.seen(post.id));
            show.children(things.chain(communities.map(Thing::Community)).chain(posts))
        }
        ["morechildren"] => show.more(query)?,
        ["username_available"] => {
            let name = query.get("user");
            match account(name) {
                Ok(name) if name.len() >= 3 => json!(site.user(name).is_err()),
                _ => {
                    json!({ "json": { "errors": [["BAD_USERNAME", "invalid user name", "user"]] } })
                }
            }
        }
        ["search_reddit_names" | "subreddit_autocomplete"] => {
            let start = query.get("query").to_lowercase();
            let exact = matches!(query.get("exact"), "true" | "True");
            let names = site
                .largest(reader)
                .into_iter()
                .map(|c| &c.name)
                .filter(|name| {
                    let name = name.to_lowercase();
                    name == start || !exact && name.starts_with(&start)
                });
            json!({ "names": names.take(10).collect::<Vec<_>>() })
        }
        ["v1", "me"] => show.me(itself()?),
        ["me"] => json!({ "kind": "t2", "data": show.me(itself()?) }),
        ["v1", "me", "karma"] => show.karma(itself()?),
        ["v1", "me", "prefs"] => {
            itself()?;
            json!({ "lang": "en", "over_18": false, "nightmode": false, "num_comments": 200 })
        }
        ["v1", "me", "friends" | "blocked" | "trusted"] => {
            itself()?;
            json!({ "kind": "UserList", "data": { "children": [] } })
        }
        ["v1", "me", "trophies"] => {
            itself()?;
            json!({ "kind": "TrophyList", "data": { "trophies": [] } })
        }
        ["v1", name, "moderators_invited"] => {
            let community = site.moderated_by(reader, name, Permit::Access)?;
            let invited = community.invited.iter();
            let invited = invited.filter_map(|(name, may)| Some((site.user(name).ok()?, may)));
            let invited: Vec<_> = invited.collect();
            let ids: Vec<_> = invited
                .iter()
                .map(|(user, _)| user.id.to_string())
                .collect();
            let users = invited.into_iter().map(|(user, may)| {
                let mut names: Map<_, _> = Permit::ALL
                    .iter()
                    .map(|(permit, name)| {
                        let given = may.as_ref().is_none_or(|may| may.contains(permit));
                        ((*name).to_owned(), json!(given))
                    })
                    .collect();
                names.insert("all".to_owned(), json!(may.is_none()));
                let id = user.id.to_string();
                let shown = json!({
                    "id": id, "username": user.name, "modPermissions": names,
                });
                (id, shown)
            });
            json!({
                "moderators": users.collect::<Map<_, _>>(),
                "moderatorIds": ids,
                "allUsersLoaded": true,
                "subredditId": community.id.to_string(),
                "before": null,
                "after": null,
            })
        }
        ["v1", "user", name, "trophies"] => {
            site.user(name)?;
            json!({ "kind": "TrophyList", "data": { "trophies": [] } })
        }
        _ => {
            let message = format!("nothing answers a GET at /api/{}", parts.join("/"));
            return Err(Mistake::missing(message));
        }
    })
}

/// The ids in `names`, with commas between them.
fn ids(names: &str) -> impl Iterator<Item = Id> {
    names.split(',').filter_map(|name| Id::read(name.trim()))
}

/// That whoever asks has an account.
fn known(reader: &str) -> Result<(), Mistake> {
    if reader == GUEST {
        return Err(must_log_in());
    }
    Ok(())
}
