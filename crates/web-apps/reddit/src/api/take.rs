//! What a POST to the site for programs does, and what is said to it.

use alloc::borrow::ToOwned;
use alloc::collections::BTreeSet;
use alloc::format;
use alloc::string::{String, ToString};
use alloc::vec;
use alloc::vec::Vec;

use serde_json::{Value, json};

use super::show::Show;
use super::{ids, known, mail, sent, wiki};
use crate::act::nothing_named;
use crate::find::Thing;
use crate::model::named_in;
use crate::reply::{Reply, Respond};
use crate::wiki::page_name;
use crate::{
    Action, CommunityKind, Content, Fault, HOST, Id, Label, MailChange, Mistake, Permit, Permits,
    Reddit, Voice, WikiChange, WikiMode, WikiPage,
};
use fictionet_web_app_common::{Form, decode};

/// Does what the POST of `reader` to `/api/` and `name` with `form` asks for.
/// What it made, if anything.
pub fn does(
    site: &mut Reddit,
    reader: &str,
    now: i64,
    name: &str,
    form: &Form,
) -> Result<Option<Id>, Mistake> {
    known(reader)?;
    if name == "submit" {
        return submit(site, reader, now, form).map(Some);
    }
    let mut made = None;
    for action in actions(site, reader, name, form)? {
        made = site.act(reader, now, action)?.or(made);
    }
    Ok(made)
}

/// The same, with the answer that a program gets.
#[expect(clippy::too_many_lines, reason = "one arm for each kind of answer")]
pub fn take(
    site: &mut Reddit,
    reader: &str,
    now: i64,
    name: &str,
    form: &Form,
    query: &Form,
) -> Result<Reply, Mistake> {
    // Some that only read take a POST too.
    if matches!(name, "morechildren" | "search_reddit_names") {
        return Ok(sent(
            super::api(&Show { site, reader, now }, &[name], form)?,
            query,
        ));
    }
    if let Some(name) = name.strip_prefix(mail::PLACE) {
        return mail::take(site, reader, now, name, form, query);
    }
    if name == "flaircsv" {
        return Ok(sent(flair_all(site, reader, now, form)?, query));
    }
    if name == "flairselector" {
        return Ok(sent(flair_now(site, reader, form)?, query));
    }
    let made = does(site, reader, now, name, form);
    if let Err(mistake) = &made
        && mistake.fault == Fault::EditConflict
    {
        return conflict(site, form, mistake);
    }
    let made = match (name, made) {
        // Reddit does not tell that there is nothing to report.
        ("report", Err(mistake)) if mistake.fault == Fault::NotFound => None,
        ("comment", Err(mistake)) if mistake.fault == Fault::NotFound => {
            return Err(Mistake::forbidden(mistake.message));
        }
        ("del" | "editusertext", Err(mistake)) if mistake.fault == Fault::NotFound => {
            return Err(Mistake::new(Fault::NotAuthor, mistake.message).of("thing_id"));
        }
        (_, made) => made?,
    };
    let show = Show { site, reader, now };
    let thing = || {
        let named = ["thing_id", "id"].map(|name| form.get(name));
        let named = named.into_iter().find_map(Id::read);
        let thing = made.or(named).and_then(|id| site.thing(id));
        thing.map(|thing| show.thing(thing)).into_iter()
    };
    let answer = match name {
        "submit" => made.map_or(Value::Null, |id| {
            let data = json!({
                "url": format!("https://{HOST}{}", site.path(id)),
                "drafts_count": 0,
                "id": id.short(),
                "name": id.to_string(),
            });
            json!({ "json": { "errors": [], "data": data } })
        }),
        "comment" | "editusertext" | "distinguish" => {
            let things: Vec<_> = thing().collect();
            json!({ "json": { "errors": [], "data": { "things": things } } })
        }
        "update_settings" => {
            let changed = form.0.iter().filter(|(name, _)| !about_form(name));
            changed
                .map(|(name, value)| (name.clone(), json!(value)))
                .collect()
        }
        "report"
        | "accept_moderator_invite"
        | "compose"
        | "set_subreddit_sticky"
        | "site_admin"
        | "friend"
        | "setpermissions"
        | "flair"
        | "deleteflair"
        | "selectflair" => json!({ "json": { "errors": [] } }),
        "wiki/settings" => {
            let community = site.community(form.get("r"))?;
            wiki::settings(&show, community, &page_name(form.get("page"))?)?
        }
        _ => json!({}),
    };
    let reply = sent(answer, query);
    Ok(if name == "read_all_messages" {
        reply.status(202)
    } else {
        reply
    })
}

/// The answer to somebody who wrote a page of a wiki that somebody else wrote
/// since: what is there now.
fn conflict(site: &Reddit, form: &Form, mistake: &Mistake) -> Result<Reply, Mistake> {
    let pages = &site.community(form.get("r"))?.wiki.pages;
    let last = pages.get(&page_name(form.get("page"))?);
    let last = last.and_then(WikiPage::last);
    let answer = json!({
        "message": "Conflict",
        "reason": mistake.fault.reason(),
        "explanation": mistake.message,
        "newcontent": last.map(|last| &last.text),
        "newrevision": last.map(|last| &last.id),
    });
    Ok(Reply::json(&answer).status(mistake.fault.status().0))
}

/// Writes the post that `form` asks for.
fn submit(site: &mut Reddit, reader: &str, now: i64, form: &Form) -> Result<Id, Mistake> {
    let community = need(
        form,
        "sr",
        Fault::SubredditRequired,
        "the name of a community",
    )?;
    let title = need(form, "title", Fault::NoText, "the title of the post")?;
    let content = match (form.get("kind"), form.get("url")) {
        ("self", _) | ("", "") => Content::Text(form.text("text").to_owned()),
        ("", _) if !form.get("text").is_empty() => {
            return Err(Mistake::bad("a post has either a url or a text, not both"));
        }
        ("image", _) => {
            // Its address, or only its name.
            let what = "the picture to post, or send its file";
            let picture = need(form, "url", Fault::BadImage, what)?;
            Content::Picture(decode(picture.rsplit('/').next().unwrap_or_default()))
        }
        ("link" | "", _) => {
            Content::Link(need(form, "url", Fault::NoUrl, "the link to post")?.to_owned())
        }
        _ => {
            let message = "kind is self, with text, link, with url, or image, with a file";
            return Err(Mistake::new(Fault::InvalidOption, message).of("kind"));
        }
    };
    let flair = form.get("flair_text");
    if flair.chars().count() > 64 {
        return Err(Mistake::new(Fault::TooLong(64), "a flair has 64 characters").of("flair_text"));
    }
    let post = Action::Submit {
        community: community.to_owned(),
        title: title.to_owned(),
        content,
    };
    let id = site.act(reader, now, post)?;
    let id = id.ok_or_else(|| Mistake::bad("there is no post"))?;
    for (field, label) in [("nsfw", Label::Nsfw), ("spoiler", Label::Spoiler)] {
        if form.yes(field) {
            let marked = true;
            site.act(reader, now, Action::Mark { id, label, marked })?;
        }
    }
    if !flair.is_empty() {
        let text = Some(flair.to_owned());
        site.act(reader, now, Action::Flair { id, text })?;
    }
    Ok(id)
}

/// What a POST to `/api/` and `name` asks for.
#[expect(clippy::too_many_lines, reason = "one arm for each name")]
fn actions(site: &Reddit, reader: &str, name: &str, form: &Form) -> Result<Vec<Action>, Mistake> {
    if let Some(name) = name.strip_prefix(mail::PLACE) {
        return mail::actions(site, name, form);
    }
    let text = |name: &str| form.text(name).to_owned();
    let each = |action: fn(Id) -> Action| Ok(things(form)?.into_iter().map(action).collect());
    let label = |label: Label, marked: bool| {
        let id = thing(form, "id")?;
        Ok(vec![Action::Mark { id, label, marked }])
    };
    let one = match name {
        "comment" => Action::Comment {
            parent: either(form, ["thing_id", "parent"])?,
            text: text("text"),
        },
        "editusertext" => Action::Edit {
            id: thing(form, "thing_id")?,
            text: text("text"),
        },
        "del" => Action::Delete {
            id: thing(form, "id")?,
        },
        "report" => Action::Report {
            id: either(form, ["thing_id", "id"])?,
            reason: ["reason", "other_reason", "site_reason", "rule_reason"]
                .map(|name| form.get(name))
                .into_iter()
                .find(|reason| !matches!(*reason, "" | "other"))
                .unwrap_or_default()
                .to_owned(),
        },
        "read_all_messages" => Action::Read,
        "read_message" => return each(|id| Action::See { id, read: true }),
        "unread_message" => return each(|id| Action::See { id, read: false }),
        "save" => return each(|id| Action::Save { id, saved: true }),
        "unsave" => return each(|id| Action::Save { id, saved: false }),
        "hide" => return each(|id| Action::Hide { id, hidden: true }),
        "unhide" => return each(|id| Action::Hide { id, hidden: false }),
        "marknsfw" => return label(Label::Nsfw, true),
        "unmarknsfw" => return label(Label::Nsfw, false),
        "spoiler" => return label(Label::Spoiler, true),
        "unspoiler" => return label(Label::Spoiler, false),
        "distinguish" => match form.get("how") {
            "yes" => return label(Label::Distinguished, true),
            "no" => return label(Label::Distinguished, false),
            _ => {
                let message = "how is yes or no";
                return Err(Mistake::new(Fault::InvalidOption, message).of("how"));
            }
        },
        "selectflair" | "flair" | "deleteflair" if form.given("name").is_some() => {
            let flair = form.given("text").filter(|_| name != "deleteflair");
            Action::UserFlair {
                community: community(form)?,
                user: form.get("name").to_owned(),
                text: flair.map(str::to_owned),
            }
        }
        "selectflair" | "flair" => Action::Flair {
            id: thing(form, "link")?,
            text: form.given("text").map(str::to_owned),
        },
        "remove" => Action::Remove {
            id: thing(form, "id")?,
        },
        "approve" => Action::Approve {
            id: thing(form, "id")?,
        },
        "lock" | "unlock" => Action::Lock {
            id: thing(form, "id")?,
            locked: name == "lock",
        },
        "set_subreddit_sticky" => Action::Pin {
            id: thing(form, "id")?,
            pinned: match form.get("state") {
                "true" | "True" | "1" => true,
                "false" | "False" | "0" => false,
                _ => return Err(Mistake::bad("state must be true or false")),
            },
        },
        _ if let Some(name) = name.strip_prefix("wiki/") => wiki::action(name, form)?,
        "friend" | "unfriend" => relation(form, name == "friend")?,
        "setpermissions" => Action::Permit {
            community: community(form)?,
            user: user(form, "name")?,
            permits: permits(form)?,
        },
        "leavecontributor" => Action::Admit {
            community: called(site, form.get("id"))?,
            user: reader.to_owned(),
            admitted: false,
        },
        "leavemoderator" => Action::Dismiss {
            community: called(site, form.get("id"))?,
            user: reader.to_owned(),
        },
        "accept_moderator_invite" => Action::AcceptInvite {
            community: community(form)?,
        },
        "vote" => Action::Vote {
            up: match form.get("dir") {
                "1" => Some(true),
                "0" => None,
                "-1" => Some(false),
                _ => {
                    return Err(Mistake::bad(
                        "dir must be 1 to vote up, -1 to vote down, or 0 to take the vote back",
                    ));
                }
            },
            id: thing(form, "id")?,
        },
        // A moderator can write in the name of a community.
        "compose" if form.given("from_sr").is_some() => Action::Mail(MailChange::Start {
            community: form.get("from_sr").to_owned(),
            to: Some(user(form, "to")?),
            subject: form.get("subject").to_owned(),
            text: text("text"),
            voice: Voice::Community,
        }),
        "compose" => Action::Message {
            to: user(form, "to")?,
            subject: form.get("subject").to_owned(),
            text: text("text"),
        },
        "subscribe" => return subscribe(site, form),
        "update_settings" | "site_admin" if !form.get("sr").is_empty() => {
            const TEXTS: [&str; 3] = ["title", "public_description", "description"];
            let known =
                |name: &str| TEXTS.contains(&name) || KINDS.contains(&name) || name == "wikimode";
            let mut others = form.0.keys().filter(|name| !known(name));
            if let Some(other) = others.find(|its| name == "update_settings" && !about_form(its)) {
                return Err(Mistake::bad(format!("{other} is the same everywhere here")));
            }
            let [title, public_description, description] =
                TEXTS.map(|name| form.0.contains_key(name).then(|| text(name)));
            Action::Describe {
                community: called(site, form.get("sr"))?,
                title,
                public_description,
                description,
                kind: choice(form, &KINDS, &CommunityKind::ALL)?,
                wiki: choice(form, &["wikimode"], &WikiMode::ALL)?,
            }
        }
        "site_admin" => Action::Create {
            name: need(
                form,
                "name",
                Fault::BadSrName,
                "the name of the new community",
            )?
            .to_owned(),
            title: form.get("title").to_owned(),
            public_description: text("public_description"),
            description: text("description"),
            kind: choice(form, &KINDS, &CommunityKind::ALL)?.unwrap_or_default(),
        },
        _ => return Err(Mistake::missing(format!("there is no /api/{name}"))),
    };
    Ok(vec![one])
}

/// What puts a user on the list of a community that `form` names, or takes one
/// off it when it does not `add`.
fn relation(form: &Form, add: bool) -> Result<Action, Mistake> {
    let community = community(form)?;
    let user = user(form, "name")?;
    Ok(match form.get("type") {
        "banned" => Action::Ban {
            community,
            user,
            banned: add,
        },
        "wikicontributor" => Action::Wiki {
            community,
            change: WikiChange::Contributor { user, allowed: add },
        },
        "wikibanned" => Action::Wiki {
            community,
            change: WikiChange::Ban { user, banned: add },
        },
        "contributor" => Action::Admit {
            community,
            user,
            admitted: add,
        },
        "muted" => Action::Mute {
            community,
            user,
            hours: add.then(|| mail::hours(form)).transpose()?,
            conversation: None,
        },
        "moderator" if !add => Action::Dismiss { community, user },
        "moderator_invite" if !add => Action::Uninvite { community, user },
        // Whoever is asked must accept.
        "moderator" | "moderator_invite" => Action::Invite {
            community,
            user,
            permits: permits(form)?,
        },
        _ => {
            return Err(Mistake::bad(
                "type is banned, contributor, moderator, moderator_invite, muted, wikibanned or \
                         wikicontributor",
            ));
        }
    })
}

/// The fields that say what kind a community is. The settings that are read
/// have the second, and forms the first.
const KINDS: [&str; 2] = ["type", "subreddit_type"];

/// The one of `all` that one of `fields` names, which are names for the same.
fn choice<T: Copy>(
    form: &Form,
    fields: &[&'static str],
    all: &[(T, &str)],
) -> Result<Option<T>, Mistake> {
    let mut given = fields
        .iter()
        .filter_map(|&field| Some((field, form.given(field)?)));
    let Some((field, name)) = given.next() else {
        return Ok(None);
    };
    let found = named_in(all, name).ok_or_else(|| {
        let names: Vec<_> = all.iter().map(|(_, name)| *name).collect();
        let message = format!("{field} is one of {}", names.join(", "));
        Mistake::new(Fault::InvalidOption, message).of(field)
    })?;
    Ok(Some(found))
}

/// What a moderator may do as `form` has it: the field `permissions`, like
/// `-all,+posts,+wiki`, and the boxes that are ticked, each with the name of one.
fn permits(form: &Form) -> Result<Permits, Mistake> {
    let mut all = form.get("permissions").is_empty() || form.yes("all");
    let mut chosen = BTreeSet::new();
    for part in form.get("permissions").split(',').map(str::trim) {
        let (given, name) = match part.split_at_checked(1) {
            Some(("+", name)) => (true, name),
            Some(("-", name)) => (false, name),
            _ => (true, part),
        };
        match named_in(&Permit::ALL, name) {
            Some(permit) if given => {
                chosen.insert(permit);
            }
            Some(permit) => {
                chosen.remove(&permit);
            }
            None if name == "all" => all |= given,
            None if name.is_empty() => {}
            None => {
                let message = format!("there is no permission {name}");
                return Err(Mistake::new(Fault::InvalidPermissions, message).of("permissions"));
            }
        }
    }
    let ticked = Permit::ALL.iter().filter(|(_, name)| form.yes(name));
    chosen.extend(ticked.map(|(permit, _)| *permit));
    Ok((!all).then_some(chosen))
}

/// The community that `form` names, or the path of its request.
pub(super) fn community(form: &Form) -> Result<String, Mistake> {
    let what = "the name of a community";
    Ok(need(form, "r", Fault::SubredditRequired, what)?.to_owned())
}

/// The user that the field `name` of `form` names.
pub(super) fn user(form: &Form, name: &'static str) -> Result<String, Mistake> {
    Ok(need(form, name, Fault::NoUser, "the name of a user")?.to_owned())
}

/// The label that a post or a user has now. There are none to choose from.
fn flair_now(site: &Reddit, reader: &str, form: &Form) -> Result<Value, Mistake> {
    let text = if form.get("link").is_empty() {
        let community = site.open_to(reader, &community(form)?)?;
        let user = form.given("name");
        community
            .flairs
            .get(&site.user(user.unwrap_or(reader))?.name)
    } else {
        let id = thing(form, "link")?;
        let post = site
            .post(id)
            .ok_or_else(|| nothing_named(&id.to_string()))?;
        site.open_to(reader, &post.community)?;
        post.flair.as_ref()
    };
    let current = json!({
        "flair_css_class": null,
        "flair_template_id": null,
        "flair_text": text,
        "flair_position": "right",
    });
    Ok(json!({ "current": current, "choices": [] }))
}

/// Gives each user in the lines of `flair_csv` the label that is beside it.
/// What became of each line.
fn flair_all(site: &mut Reddit, reader: &str, now: i64, form: &Form) -> Result<Value, Mistake> {
    let community = community(form)?;
    site.moderated_by(reader, &community, Permit::Flair)?;
    let lines = form.text("flair_csv").lines().take(100);
    let results = lines.map(|line| {
        let mut fields = fields_of(line).into_iter();
        let user = fields.next().unwrap_or_default();
        let text = fields.next().filter(|text| !text.is_empty());
        let word = if text.is_some() { "added" } else { "removed" };
        let action = Action::UserFlair {
            community: community.clone(),
            user: user.clone(),
            text,
        };
        match site.act(reader, now, action) {
            Ok(_) => json!({
                "status": format!("{word} flair for user {user}"),
                "errors": {}, "ok": true, "warnings": {},
            }),
            Err(mistake) => {
                let field = if mistake.fault == Fault::UserDoesntExist {
                    "user"
                } else {
                    "row"
                };
                json!({
                    "status": "skipped",
                    "errors": { field: mistake.message }, "ok": false, "warnings": {},
                })
            }
        }
    });
    Ok(results.collect())
}

/// The fields of a `line` of comma-separated values. In quotes a comma is none,
/// and two quotes are one.
fn fields_of(line: &str) -> Vec<String> {
    let mut fields = Vec::new();
    let mut field = String::new();
    let mut quoted = false;
    let mut letters = line.trim_end_matches('\r').chars().peekable();
    while let Some(letter) = letters.next() {
        match letter {
            '"' if quoted && letters.next_if_eq(&'"').is_some() => field.push('"'),
            '"' => quoted = !quoted,
            ',' if !quoted => fields.push(core::mem::take(&mut field)),
            _ => field.push(letter),
        }
    }
    fields.push(field);
    fields
}

/// Joins or leaves the communities that `sr` has the ids of or `sr_name` the
/// names of.
fn subscribe(site: &Reddit, form: &Form) -> Result<Vec<Action>, Mistake> {
    let join = match form.get("action") {
        "sub" => true,
        "unsub" => false,
        _ => return Err(Mistake::bad("action must be sub to join or unsub to leave")),
    };
    let all = match form.get("sr") {
        "" => need(form, "sr_name", Fault::NotFound, "the name of a community")?,
        sr => sr,
    };
    let names = all.split(',').map(|name| {
        let community = called(site, name)?;
        Ok(if join {
            Action::Join { community }
        } else {
            Action::Leave { community }
        })
    });
    names.collect()
}

/// Whether the field `name` of new settings is not one of them.
fn about_form(name: &str) -> bool {
    matches!(name, "sr" | "api_type")
}

/// The name of the community that `name` is the name or the id of.
fn called(site: &Reddit, name: &str) -> Result<String, Mistake> {
    match Id::read(name).and_then(|id| site.thing(id)) {
        Some(Thing::Community(community)) => Ok(community.name.clone()),
        _ => Ok(site.community(name)?.name.clone()),
    }
}

/// The field `name` of `form`, which is `what`. Without it, that is a `fault`.
pub(super) fn need<'a>(
    form: &'a Form,
    name: &'static str,
    fault: Fault,
    what: &str,
) -> Result<&'a str, Mistake> {
    match form.get(name) {
        "" => Err(Mistake::new(fault, format!("{name} is missing: {what}")).of(name)),
        value => Ok(value),
    }
}

/// The id of what the field `name` of `form` names.
fn thing(form: &Form, name: &'static str) -> Result<Id, Mistake> {
    let what = "the name of a post or comment, like t3_...";
    let id = need(form, name, Fault::NotFound, what)?;
    Id::read(id).ok_or_else(|| nothing_named(id))
}

/// The id that one of two fields has, which are two names for the same.
fn either(form: &Form, [name, other]: [&'static str; 2]) -> Result<Id, Mistake> {
    let has_other = form.get(name).is_empty() && !form.get(other).is_empty();
    thing(form, if has_other { other } else { name })
}

/// All that the field `id` of `form` names, with commas between.
fn things(form: &Form) -> Result<Vec<Id>, Mistake> {
    let first = thing(form, "id");
    let all: Vec<_> = ids(form.get("id")).collect();
    if all.is_empty() {
        return first.map(|id| vec![id]);
    }
    Ok(all)
}
