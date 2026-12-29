//! The mail of the moderators, for programs: what is at
//! `/api/mod/conversations`.

use alloc::borrow::ToOwned;
use alloc::format;
use alloc::string::{String, ToString};
use alloc::vec;
use alloc::vec::Vec;
use core::cmp::Reverse;

use serde_json::{Map, Value, json};
use time::OffsetDateTime;

use super::sent;
use super::show::Show;
use super::take::{community, does};
use crate::find::page_size;
use crate::form::Form;
use crate::mail::{Folder, Recent, conversation_id, must_read};
use crate::web::Reply;
use crate::{
    Action, Community, Conversation, Entry, Fault, Id, Mail, MailChange, Message, Mistake, Post,
    Reddit, Step, Voice,
};

/// Where all of it is, below `/api/`.
pub const PLACE: &str = "mod/conversations";

/// The answer to a GET of `path` in it at `now`.
pub fn get(show: &Show<'_>, now: i64, path: &[&str], query: &Form) -> Result<Value, Mistake> {
    let Show { site, reader } = *show;
    must_read(site, reader)?;
    match path {
        [] => list(show, query),
        ["subreddits"] => {
            let all = site.mailed(reader).map(|community| {
                let last = site.conversations().iter().rev();
                let mut last = last.filter(|its| its.community == community.name);
                let shown = json!({
                    "id": community.id.to_string(),
                    "name": community.name,
                    "display_name": community.name,
                    "icon": null,
                    "subscribers": community.subscribers(),
                    "lastUpdated": last.next().and_then(|its| last_of(site, its, |_| true)),
                });
                (community.id.to_string(), shown)
            });
            Ok(json!({ "subreddits": all.collect::<Map<_, _>>() }))
        }
        ["unread", "count"] => {
            let folders = Folder::ALL.iter().skip(1);
            let counts =
                folders.map(|(its, name)| ((*name).to_owned(), json!(site.new_mail(reader, *its))));
            Ok(Value::Object(counts.collect()))
        }
        [id] => {
            let conversation = site.mail(reader, named(id)?)?;
            let mut answer = whole(show, conversation);
            answer["user"] = participant(show, conversation, now);
            Ok(answer)
        }
        _ => Err(Mistake::missing("the mail of moderators has no such page")),
    }
}

/// What the action `name` below [`PLACE`] with `form` does.
pub fn actions(site: &Reddit, name: &str, form: &Form) -> Result<Vec<Action>, Mistake> {
    let text = || form.text("body").to_owned();
    let voice = if form.yes("isInternal") {
        Voice::Note
    } else if form.yes("isAuthorHidden") {
        Voice::Community
    } else {
        Voice::Own
    };
    let see = |read: bool| -> Result<Vec<Action>, Mistake> {
        let ids = form.get("conversationIds").split(',').map(str::trim);
        ids.filter(|id| !id.is_empty())
            .map(|id| {
                Ok(Action::Mail(MailChange::See {
                    id: named(id)?,
                    read,
                }))
            })
            .collect()
    };
    let path = parts(name);
    let one = match path[..] {
        [] => Action::Mail(MailChange::Start {
            community: match form.given("srName") {
                Some(name) => name.to_owned(),
                None => community(form)?,
            },
            to: form.given("to").map(str::to_owned),
            subject: form.get("subject").to_owned(),
            text: text(),
            voice,
        }),
        ["read"] | ["bulk", "read"] => return see(true),
        ["unread"] => return see(false),
        [id] => Action::Mail(MailChange::Reply {
            id: named(id)?,
            text: text(),
            voice,
        }),
        [id, action] => {
            let id = named(id)?;
            match action {
                "archive" | "unarchive" => Action::Mail(MailChange::Archive {
                    id,
                    archived: action == "archive",
                }),
                "highlight" | "unhighlight" => Action::Mail(MailChange::Highlight {
                    id,
                    highlighted: action == "highlight",
                }),
                "mute" | "unmute" => {
                    let conversation = site.conversation(id);
                    let conversation = conversation.ok_or_else(|| nothing(name))?;
                    let user = conversation.participant.clone();
                    Action::Mute {
                        community: conversation.community.clone(),
                        user: user.ok_or_else(|| Mistake::bad("there is no user to mute"))?,
                        hours: if action == "mute" {
                            Some(hours(form)?)
                        } else {
                            None
                        },
                        conversation: Some(id),
                    }
                }
                _ => return Err(nothing(name)),
            }
        }
        _ => return Err(nothing(name)),
    };
    Ok(vec![one])
}

/// For how many hours `form` mutes a user.
pub fn hours(form: &Form) -> Result<u32, Mistake> {
    let hours = form.given("num_hours").unwrap_or("72").parse();
    hours.map_err(|_| Mistake::new(Fault::InvalidOption, "num_hours is a number").of("num_hours"))
}

/// Does the same for `reader`, with the answer that a program gets.
pub fn take(
    site: &mut Reddit,
    reader: &str,
    now: i64,
    name: &str,
    form: &Form,
    query: &Form,
) -> Result<Reply, Mistake> {
    // Some of the fields come in the path.
    let mut form = form.clone();
    for (field, value) in &query.0 {
        form.0.entry(field.clone()).or_insert_with(|| value.clone());
    }
    let path = parts(name);
    if path == ["bulk", "read"] {
        let new = chosen(site, reader, &form)?;
        let new = new.into_iter().filter(|its| its.unread.contains(reader));
        let new: Vec<_> = new.map(|its| its.id.short()).collect();
        form.0.insert("conversationIds".to_owned(), new.join(","));
    }
    let made = does(site, reader, now, &format!("{PLACE}/{name}"), &form)?;
    let show = Show { site, reader };
    let created = (201, "Created");
    let shown = |id| Ok::<_, Mistake>(whole(&show, site.mail(reader, id)?));
    Ok(match path[..] {
        [] => {
            let made = made.ok_or_else(|| Mistake::missing("nothing was made"))?;
            sent(shown(made)?, query).status(created)
        }
        ["read"] | [_, "archive"] => Reply {
            status: 204,
            reason: "No Content",
            headers: Vec::new(),
            body: Vec::new(),
        },
        ["unread"] => sent(json!({}), query),
        ["bulk", "read"] => {
            let ids = form.get("conversationIds").split(',');
            let ids: Vec<_> = ids.filter(|id| !id.is_empty()).collect();
            sent(json!({ "conversation_ids": ids }), query)
        }
        [id, ref rest @ ..] => {
            let id = named(id)?;
            let mut answer = shown(id)?;
            answer["user"] = participant(&show, site.mail(reader, id)?, now);
            let reply = sent(answer, query);
            if rest.is_empty() {
                reply.status(created)
            } else {
                reply
            }
        }
    })
}

/// The conversation that `id` names.
fn named(id: &str) -> Result<Id, Mistake> {
    conversation_id(id).ok_or_else(|| Mistake::missing(format!("there is no conversation {id}")))
}

/// The parts of the path `name` below [`PLACE`].
fn parts(name: &str) -> Vec<&str> {
    name.split('/').filter(|part| !part.is_empty()).collect()
}

fn nothing(name: &str) -> Mistake {
    Mistake::missing(format!("there is no /api/{PLACE}/{name}"))
}

/// The conversations in the folder and of the communities that `query` names.
pub fn chosen<'a>(
    site: &'a Reddit,
    reader: &str,
    query: &Form,
) -> Result<Vec<&'a Conversation>, Mistake> {
    let folder = Folder::read(query.get("state"))?;
    let mut all = folder.map_or_else(Vec::new, |folder| site.folder(reader, folder));
    if let Some(names) = query.given("entity") {
        let names: Vec<_> = names.split(',').map(str::trim).collect();
        all.retain(|its| {
            names
                .iter()
                .any(|name| name.eq_ignore_ascii_case(&its.community))
        });
    }
    let last = |its: &Conversation, of: fn(Mail) -> bool| last_at(site, its, of);
    all.sort_by_key(|its| {
        let new = query.get("sort") == "unread" && its.unread.contains(reader);
        let time = match query.get("sort") {
            "user" => last(its, |mail| mail.voice.is_none()),
            "mod" => last(its, |mail| mail.voice.is_some()),
            _ => last(its, |_| true),
        };
        Reverse((new, time, its.id))
    });
    Ok(all)
}

/// A page of the list of conversations.
fn list(show: &Show<'_>, query: &Form) -> Result<Value, Mistake> {
    let Show { site, reader } = *show;
    let all = chosen(site, reader, query)?;
    let after = query.given("after").map(named).transpose()?;
    let start = all.iter().position(|its| Some(its.id) == after);
    let start = start.map_or(0, |place| place + 1);
    let limit = page_size(query);
    let shown: Vec<_> = all.into_iter().skip(start).take(limit).collect();
    let ids: Vec<_> = shown.iter().map(|its| its.id.short()).collect();
    let (mut conversations, mut messages) = (Map::new(), Map::new());
    // Each comes with its last message alone.
    for its in shown {
        let mut data = conversation(show, its);
        let last = site.letters(its).next_back();
        let last = last.map(|(last, mail)| (last.id.short(), message(show, last, mail)));
        let names = last
            .iter()
            .map(|(id, _)| json!({ "id": id, "key": "messages" }));
        data["objIds"] = names.collect();
        conversations.insert(its.id.short(), data);
        messages.extend(last);
    }
    let me = site.itself(reader)?;
    Ok(json!({
        "conversations": conversations,
        "messages": messages,
        "viewerId": me.id.to_string(),
        "conversationIds": ids,
    }))
}

/// `its` with everything in it.
fn whole(show: &Show<'_>, its: &Conversation) -> Value {
    let messages = show.site.letters(its);
    let messages = messages.map(|(its, mail)| (its.id.short(), message(show, its, mail)));
    let steps = its.entries.iter().enumerate();
    let steps = steps.filter_map(|(place, entry)| match entry {
        Entry::Message(_) => None,
        Entry::Step { by, time, step } => {
            let id = step_id(its, place);
            let shown = json!({
                "id": id,
                "date": date(*time),
                "actionTypeId": match step {
                    Step::Highlight => 0,
                    Step::Unhighlight => 1,
                    Step::Archive => 2,
                    Step::Unarchive => 3,
                    Step::Mute => 5,
                    Step::Unmute => 6,
                },
                "author": author(show, its, by, false),
            });
            Some((id, shown))
        }
    });
    json!({
        "conversation": conversation(show, its),
        "messages": messages.collect::<Map<_, _>>(),
        "modActions": steps.collect::<Map<_, _>>(),
    })
}

/// The id of the entry of `its` at `place`, which is a [`Entry::Step`].
fn step_id(its: &Conversation, place: usize) -> String {
    format!("{}{place}", its.id.short())
}

fn conversation(show: &Show<'_>, its: &Conversation) -> Value {
    let Show { site, reader } = *show;
    let entries = its.entries.iter().enumerate();
    let entries = entries.map(|(place, entry)| match entry {
        Entry::Message(id) => json!({ "id": id.short(), "key": "messages" }),
        Entry::Step { .. } => json!({ "id": step_id(its, place), "key": "modActions" }),
    });
    let mut authors = Vec::new();
    for (message, mail) in site.letters(its) {
        let one = author(
            show,
            its,
            &message.from,
            mail.voice == Some(Voice::Community),
        );
        if !authors.contains(&one) {
            authors.push(one);
        }
    }
    let first = site.letters(its).next().map(|(first, _)| first.id.short());
    let new = its.unread.contains(reader);
    let participant = its.participant.as_ref();
    json!({
        "id": its.id.short(),
        "subject": its.subject,
        "owner": {
            "type": "subreddit",
            "displayName": its.community,
            "id": site.community(&its.community).ok().map(|c| c.id.to_string()),
        },
        "participant": participant.map_or_else(|| json!({}), |name| author(show, its, name, false)),
        "authors": authors,
        "objIds": entries.collect::<Vec<_>>(),
        "numMessages": site.letters(its).count(),
        "state": if its.archived { 2 } else { u8::from(site.is_answered(its)) },
        "isAuto": its.automatic,
        "isHighlighted": its.highlighted,
        "isInternal": participant.is_none(),
        "isRepliable": true,
        "lastUpdated": last_of(site, its, |_| true),
        "lastUserUpdate": last_of(site, its, |mail| mail.voice.is_none()),
        "lastModUpdate": last_of(site, its, |mail| mail.voice.is_some()),
        "lastUnread": new.then(|| last_of(site, its, |_| true)),
        "legacyFirstMessageId": first,
    })
}

fn message(show: &Show<'_>, its: &Message, mail: Mail) -> Value {
    let hidden = mail.voice == Some(Voice::Community);
    let conversation = show.site.conversation(mail.conversation);
    json!({
        "id": its.id.short(),
        "author": conversation.map(|conversation| author(show, conversation, &its.from, hidden)),
        "date": date(its.created),
        "body": show.html(&its.text),
        "bodyMarkdown": its.text,
        "isInternal": its.is_note(),
        "participatingAs": match mail.voice {
            None => "participant_user",
            Some(_) => "moderator",
        },
    })
}

/// The account `name` in `its`. `hidden` says whether the user is told who it is.
fn author(show: &Show<'_>, its: &Conversation, name: &str, hidden: bool) -> Value {
    let site = show.site;
    let community = site.community(&its.community).ok();
    let is = |such: fn(&Community, &str) -> bool| community.is_some_and(|c| such(c, name));
    let first = site.letters(its).next();
    let participant = its.participant.as_deref() == Some(name);
    json!({
        "id": site.user(name).ok().map(|user| user.id.number()),
        "name": name,
        "isAdmin": false,
        "isApproved": is(|community, name| community.contributors.contains(name)),
        "isDeleted": false,
        "isHidden": hidden,
        "isMod": is(Community::is_moderator),
        "isOp": first.is_some_and(|(first, _)| first.from == name),
        "isParticipant": participant,
    })
}

/// The user whom `its` is with, as the moderators see it next to the
/// conversation.
fn participant(show: &Show<'_>, its: &Conversation, now: i64) -> Value {
    let site = show.site;
    let user = its
        .participant
        .as_ref()
        .and_then(|name| site.user(name).ok());
    let (Some(user), Ok(community)) = (user, site.community(&its.community)) else {
        return json!({});
    };
    let banned = community.banned.contains(&user.name);
    let muted = community.is_muted(&user.name, now);
    let until = community.muted.get(&user.name).filter(|_| muted);
    let about = |post: &Post| {
        json!({
            "title": post.title,
            "permalink": format!("https://www.reddit.com{}", site.path(post.id)),
            "date": date(post.created),
        })
    };
    let recent = Recent::of(site, community, user);
    let posts = recent
        .posts
        .iter()
        .map(|post| (post.id.to_string(), about(post)));
    let comments = recent.comments.iter().filter_map(|comment| {
        let mut shown = about(site.post(comment.post)?);
        shown["comment"] = json!(comment.text);
        shown["date"] = json!(date(comment.created));
        shown["permalink"] = json!(format!("https://www.reddit.com{}", site.path(comment.id)));
        Some((comment.id.to_string(), shown))
    });
    let others = recent.conversations.iter().map(|its| {
        let id = its.id.short();
        let shown = json!({
            "id": id,
            "subject": its.subject,
            "date": last_of(site, its, |_| true),
            "permalink": format!("https://mod.reddit.com/mail/all/{id}"),
        });
        (id, shown)
    });
    json!({
        "id": user.id.to_string(),
        "name": user.name,
        "created": date(user.created),
        "isSuspended": false,
        "isShadowBanned": false,
        "banStatus": {
            "isBanned": banned, "isPermanent": banned, "endDate": null, "reason": "",
        },
        "muteStatus": {
            "isMuted": muted, "endDate": until.map(|until| date(*until)), "reason": "",
        },
        "recentPosts": posts.collect::<Map<_, _>>(),
        "recentComments": comments.collect::<Map<_, _>>(),
        "recentConvos": others.collect::<Map<_, _>>(),
    })
}

/// When a message was last said in `its` that is such `mail`.
fn last_at(site: &Reddit, its: &Conversation, such: fn(Mail) -> bool) -> Option<i64> {
    let mut last = site.letters(its).rev();
    let last = last.find(|(_, mail)| such(*mail));
    last.map(|(last, _)| last.created)
}

/// The same, as an answer has it.
fn last_of(site: &Reddit, its: &Conversation, such: fn(Mail) -> bool) -> Option<String> {
    last_at(site, its, such).map(date)
}

/// `time`, like `2026-12-28T15:28:19+00:00`.
fn date(time: i64) -> String {
    let Ok(time) = OffsetDateTime::from_unix_timestamp(time) else {
        return String::new();
    };
    let (year, month, day) = time.to_calendar_date();
    let (hour, minute, second) = time.to_hms();
    let month = u8::from(month);
    format!("{year:04}-{month:02}-{day:02}T{hour:02}:{minute:02}:{second:02}+00:00")
}
