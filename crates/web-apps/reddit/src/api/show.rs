//! What is on the site, as Reddit writes it in JSON.

use alloc::borrow::ToOwned;
use alloc::collections::BTreeMap;
use alloc::format;
use alloc::string::{String, ToString};
use alloc::vec;
use alloc::vec::Vec;

use serde_json::{Map, Value, json};

use crate::find::{Listing, Replies, Shown, Thing};
use crate::pages::{self, markdown};
use crate::{
    Changes, Comment, Community, Content, DELETED, HOST, Id, Label, Message, Mistake, Permit, Post,
    Reddit, User, Voice, WikiMode, host,
};
use fictionet_web_app_common::Form;

/// The site as `reader` is shown it.
#[derive(Clone, Copy)]
pub struct Show<'a> {
    pub site: &'a Reddit,
    pub reader: &'a str,
    pub now: i64,
}

/// All fields of the kind of thing that `neutral` has, each with the value it
/// has when there is nothing to say, and then `fields` with their own.
fn whole(neutral: &str, fields: Value) -> Value {
    let mut all: Map<String, Value> = serde_json::from_str(neutral).unwrap_or_default();
    if let Value::Object(fields) = fields {
        all.extend(fields);
    }
    Value::Object(all)
}

/// A time as Reddit writes it.
#[expect(clippy::cast_precision_loss, reason = "a time is far below 2^52")]
pub fn seconds(time: i64) -> Value {
    json!(time as f64)
}

fn kind(kind: &str, data: &Value) -> Value {
    json!({ "kind": kind, "data": data })
}

/// A listing of `children`.
pub fn listing(children: Vec<Value>, before: Option<Id>, after: Option<Id>) -> Value {
    let name = |id: Option<Id>| id.map(|id| id.to_string());
    let data = json!({
        "after": name(after),
        "before": name(before),
        "dist": children.len(),
        "modhash": "",
        "geo_filter": "",
        "children": Value::Array(children),
    });
    kind("Listing", &data)
}

/// The id as it is in a path, without what says its kind.
fn short(id: Id) -> String {
    id.short()
}

/// The reasons that `changes` was reported for, each with how many gave it.
pub fn reasons(changes: &Changes) -> BTreeMap<&str, usize> {
    let mut reasons = BTreeMap::new();
    for reason in changes.reports.values() {
        *reasons.entry(reason.as_str()).or_default() += 1;
    }
    reasons
}

impl Show<'_> {
    /// `text` as HTML, the way Reddit puts it in a field.
    pub fn html(&self, text: &str) -> String {
        let html = markdown(self.site, text);
        format!("<!-- SC_OFF --><div class=\"md\">{html}</div><!-- SC_ON -->")
    }

    /// The full name of the account `name`, if it still has one.
    fn author(&self, name: &str) -> Value {
        let user = self.site.user(name).ok().filter(|_| name != DELETED);
        json!(user.map(|user| user.id.to_string()))
    }

    pub fn list(&self, list: &Listing<'_>) -> Value {
        let things = list.things.iter().map(|&thing| self.thing(thing));
        listing(things.collect(), list.before, list.after)
    }

    pub fn children<'a>(&self, things: impl Iterator<Item = Thing<'a>>) -> Value {
        listing(things.map(|thing| self.thing(thing)).collect(), None, None)
    }

    pub fn thing(&self, thing: Thing<'_>) -> Value {
        match thing {
            Thing::Post(post) => {
                let post = self.site.post_for(self.reader, post);
                kind("t3", &self.post(&post))
            }
            Thing::Comment(comment) => {
                let comment = self.site.comment_for(self.reader, comment);
                kind("t1", &self.listed(&comment))
            }
            Thing::Message(message) => kind("t4", &self.message(message)),
            Thing::Community(community) => kind("t5", &self.community(community)),
            Thing::User(user) => kind("t2", &self.user(user)),
        }
    }

    /// The address that `post` leads to.
    pub fn url(&self, post: &Post) -> String {
        match &post.content {
            Content::Text(_) => format!("https://{HOST}{}", self.site.path(post.id)),
            Content::Link(url) => url.clone(),
            Content::Picture(name) => format!("https://{HOST}/media/{name}"),
        }
    }

    fn post(&self, post: &Post) -> Value {
        let community = self.site.community(&post.community).ok();
        let (ups, downs) = (f64::from(post.votes.ups()), f64::from(post.votes.downs()));
        let ratio = if ups + downs == 0.0 {
            1.0
        } else {
            ups / (ups + downs)
        };
        let url = self.url(post);
        let (text, domain, thumbnail) = match &post.content {
            Content::Text(text) => (text.as_str(), format!("self.{}", post.community), "self"),
            Content::Link(url) => ("", host(url).unwrap_or_default().to_owned(), "default"),
            Content::Picture(_) => ("", HOST.to_owned(), url.as_str()),
        };
        let is_self = matches!(post.content, Content::Text(_));
        let labels = &post.changes.labels;
        let me = self.site.user(self.reader).ok();
        let shown = self.site.shown(self.reader, post.id);
        let mut data = whole(
            include_str!("post.json"),
            json!({
                "author": post.author,
                "author_flair_text": community.and_then(|c| c.flairs.get(&post.author)),
                "author_fullname": self.author(&post.author),
                "clicked": false,
                "created": seconds(self.site.date_at(self.now, post.created)),
                "created_utc": seconds(self.site.date_at(self.now, post.created)),
                "domain": domain,
                "hidden": me.is_some_and(|me| me.hidden.contains(&post.id)),
                "id": short(post.id),
                "is_self": is_self,
                "link_flair_richtext": post.flair.iter().map(|flair| {
                    json!({ "e": "text", "t": flair })
                }).collect::<Vec<_>>(),
                "link_flair_text": post.flair,
                "locked": post.locked,
                "name": post.id.to_string(),
                "num_comments": post.comments,
                "over_18": labels.contains(&Label::Nsfw),
                "permalink": self.site.path(post.id),
                "removed_by_category": match shown {
                    Shown::Whole => None,
                    Shown::Deleted | Shown::Nothing => Some("deleted"),
                    Shown::Removed => Some("moderator"),
                },
                "selftext": text,
                "selftext_html": (!text.is_empty()).then(|| self.html(text)),
                "spoiler": labels.contains(&Label::Spoiler),
                "stickied": post.pinned,
                "subreddit": post.community,
                "subreddit_id": community.map(|c| c.id.to_string()),
                "subreddit_name_prefixed": format!("r/{}", post.community),
                "subreddit_subscribers": community.map(Community::subscribers),
                "thumbnail": thumbnail,
                "title": post.title,
                "upvote_ratio": libm::round(ratio * 100.0) / 100.0,
                "url": url,
            }),
        );
        if !is_self {
            data["url_overridden_by_dest"] = json!(url);
        }
        if matches!(post.content, Content::Picture(_)) {
            data["post_hint"] = json!("image");
        }
        self.changed(post.id, &post.changes, &mut data);
        data
    }

    /// `comment` with what a page of its post does not repeat.
    fn listed(&self, comment: &Comment) -> Value {
        let mut data = self.comment(comment);
        if let Some(post) = self.site.post(comment.post) {
            data["link_author"] = json!(post.author);
            data["link_permalink"] = json!(format!("https://{HOST}{}", self.site.path(post.id)));
            data["link_title"] = json!(post.title);
            data["link_url"] = json!(self.url(post));
            data["num_comments"] = json!(post.comments);
            data["over_18"] = json!(post.changes.labels.contains(&Label::Nsfw));
            data["quarantine"] = json!(false);
        }
        // What came to the inbox says so.
        let user = self.site.user(self.reader).ok();
        let answers = self.site.author(comment.parent) == Some(self.reader);
        let named = comment.mentions.contains(self.reader);
        let told = named || answers && comment.author != self.reader;
        if let Some(user) = user.filter(|_| told) {
            let (what, subject) = match comment.parent {
                _ if !answers => ("username_mention", "username mention"),
                Id::Post(_) => ("post_reply", "post reply"),
                _ => ("comment_reply", "comment reply"),
            };
            data["context"] = json!(format!("{}?context=3", self.site.path(comment.id)));
            data["dest"] = json!(user.name);
            data["new"] = json!(user.unread.contains(&comment.id));
            data["subject"] = json!(subject);
            data["type"] = json!(what);
            data["was_comment"] = json!(true);
        }
        data
    }

    fn comment(&self, comment: &Comment) -> Value {
        let post = self.site.post(comment.post);
        let community = post.and_then(|post| self.site.community(&post.community).ok());
        let name = community.map(|community| community.name.as_str());
        let mut data = whole(
            include_str!("comment.json"),
            json!({
                "author": comment.author,
                "author_flair_text": community.and_then(|c| c.flairs.get(&comment.author)),
                "author_fullname": self.author(&comment.author),
                "body": comment.text,
                "body_html": self.html(&comment.text),
                "created": seconds(self.site.date_at(self.now, comment.created)),
                "created_utc": seconds(self.site.date_at(self.now, comment.created)),
                "id": short(comment.id),
                "is_submitter": post.is_some_and(|post| post.author == comment.author),
                "link_id": comment.post.to_string(),
                "locked": post.is_some_and(|post| post.locked),
                "name": comment.id.to_string(),
                "parent_id": comment.parent.to_string(),
                "permalink": self.site.path(comment.id),
                "replies": "",
                "subreddit": name,
                "subreddit_id": community.map(|c| c.id.to_string()),
                "subreddit_name_prefixed": name.map(|name| format!("r/{name}")),
            }),
        );
        self.changed(comment.id, &comment.changes, &mut data);
        data
    }

    /// Adds to `data` the votes on `id` and what happened to it, which is
    /// `changes`. Only moderators are told that it was removed or reported.
    fn changed(&self, id: Id, changes: &Changes, data: &mut Value) {
        if let Some(votes) = self.site.votes(id) {
            data["likes"] = json!(votes.of(self.reader));
            data["score"] = json!(votes.score());
            data["ups"] = json!(votes.score());
        }
        let me = self.site.user(self.reader).ok();
        data["saved"] = json!(me.is_some_and(|me| me.saved.contains(&id)));
        if let Some(edited) = changes.edited {
            data["edited"] = seconds(edited);
        }
        if changes.labels.contains(&Label::Distinguished) {
            data["distinguished"] = json!("moderator");
        }
        if self.site.may_moderate(self.reader, id, Permit::Posts) {
            let reasons = reasons(changes).into_iter();
            let reasons = reasons.map(|(reason, count)| json!([reason, count, false, true]));
            data["can_mod_post"] = json!(true);
            data["num_reports"] = json!(changes.reports.len());
            data["user_reports"] = reasons.collect();
            data["removed"] = json!(changes.removed);
            data["spam"] = json!(false);
            data["approved"] = json!(false);
            data["ignore_reports"] = json!(false);
            if changes.removed {
                data["banned_by"] = json!(true);
            }
        }
    }

    /// What answers `parent` on the page of its post.
    pub fn replies(&self, parent: Id, replies: &Replies<'_>) -> Value {
        let depth = replies.shown.first().map_or(0, |thread| thread.depth);
        let threads = replies.shown.iter().map(|thread| {
            let comment = &*thread.comment;
            let mut data = self.comment(comment);
            data["depth"] = json!(thread.depth);
            let below = &thread.replies;
            if !below.shown.is_empty() || !below.left.is_empty() {
                data["replies"] = self.replies(comment.id, below);
            }
            kind("t1", &data)
        });
        let mut children: Vec<_> = threads.collect();
        if let Some(&first) = replies.left.first() {
            // Those that are too deep are told only by where to go on.
            let (id, name, count) = if replies.deep {
                ("_".to_owned(), "t1__".to_owned(), 0)
            } else {
                (short(first), first.to_string(), replies.count)
            };
            let left = replies.left.iter().filter(|_| !replies.deep);
            let more = json!({
                "children": left.map(|&id| short(id)).collect::<Vec<_>>(),
                "count": count,
                "depth": if replies.deep { self.depth(first) } else { depth },
                "id": id,
                "name": name,
                "parent_id": parent.to_string(),
            });
            children.push(kind("more", &more));
        }
        listing(children, None, None)
    }

    /// What `id` names, when the reader can see it.
    pub fn seen(&self, id: Id) -> Option<Thing<'_>> {
        let thing = self.site.thing(id)?;
        let place = match thing {
            Thing::Community(community) => Some(&community.name),
            _ => self.site.post_of(id).map(|post| &post.community),
        };
        let open = place.is_none_or(|place| self.site.open_to(self.reader, place).is_ok());
        open.then_some(thing)
    }

    /// How many comments the comment `id` is below.
    fn depth(&self, id: Id) -> usize {
        let above = self.site.comment(id).map(|comment| comment.parent);
        match above {
            Some(parent @ Id::Comment(_)) => 1 + self.depth(parent),
            _ => 0,
        }
    }

    /// The comments that a `more` stood for, with all that is below them, in one
    /// list.
    pub fn more(&self, query: &Form) -> Result<Value, Mistake> {
        let post = Id::read(query.get("link_id")).and_then(|id| self.site.post(id));
        let post = post.ok_or_else(|| Mistake::bad("link_id names no post"))?;
        self.site.open_to(self.reader, &post.community)?;
        let children = query.get("children").split(',');
        let named: Vec<_> = children
            .filter_map(|id| Id::read(&format!("t1_{}", id.trim().trim_start_matches("t1_"))))
            .collect();
        let mut found: Vec<Id> = Vec::new();
        // An answer has a later place than what it answers.
        for comment in self.site.on_post(post.id) {
            if named.contains(&comment.id) || found.contains(&comment.parent) {
                found.push(comment.id);
            }
        }
        let things = found.iter().filter_map(|&id| self.site.comment(id));
        let things = things.map(|comment| {
            let shown = self.site.comment_for(self.reader, comment);
            let mut data = self.comment(&shown);
            data["depth"] = json!(self.depth(comment.id));
            kind("t1", &data)
        });
        let things: Vec<_> = things.collect();
        Ok(json!({ "json": { "errors": [], "data": { "things": things } } }))
    }

    /// The message that `message` answers in the end, or itself.
    fn root<'a>(&'a self, message: &'a Message) -> &'a Message {
        let above = message.parent.and_then(|id| self.site.message(id));
        above.map_or(message, |above| self.root(above))
    }

    pub fn message(&self, message: &Message) -> Value {
        let root = self.root(message);
        let first = (root.id != message.id).then_some(root.id);
        let me = self.site.user(self.reader).ok();
        let mail = message.mail.as_ref();
        let conversation = mail.and_then(|mail| self.site.conversation(mail.conversation));
        let community = conversation.map(|its| its.community.as_str());
        let voice = mail.and_then(|mail| mail.voice);
        let from = (voice != Some(Voice::Community)).then_some(&message.from);
        let to = message.to.clone();
        whole(
            include_str!("message.json"),
            json!({
                "author": from,
                "author_fullname": from.map(|from| self.author(from)),
                "body": message.text,
                "body_html": self.html(&message.text),
                "created": seconds(self.site.date_at(self.now, message.created)),
                "created_utc": seconds(self.site.date_at(self.now, message.created)),
                "dest": to.or_else(|| community.map(|name| format!("#{name}"))),
                "distinguished": voice.map(|_| "moderator"),
                "first_message": first.map(|id| id.number()),
                "first_message_name": first.map(|id| id.to_string()),
                "id": short(message.id),
                "name": message.id.to_string(),
                "new": me.is_some_and(|me| me.unread.contains(&message.id)),
                "parent_id": message.parent.map(|id| id.to_string()),
                "subject": message.subject,
                "subreddit": community,
                "subreddit_name_prefixed": community.map(|name| format!("r/{name}")),
            }),
        )
    }

    /// The first message of those that `message` is among, with the others as
    /// its replies.
    pub fn conversation(&self, message: &Message) -> Value {
        let root = self.root(message);
        let others = self.site.messages().iter();
        let others = others.filter(|other| other.id != root.id && self.root(other).id == root.id);
        let replies = self.children(others.map(Thing::Message));
        let mut data = self.message(root);
        data["replies"] = replies;
        listing(vec![kind("t4", &data)], None, None)
    }

    fn user(&self, user: &User) -> Value {
        let (link, comment) = self.site.karma(user);
        let communities = self.site.communities().iter();
        let profile = whole(
            include_str!("profile.json"),
            json!({
                "display_name": format!("u_{}", user.name),
                "display_name_prefixed": format!("u/{}", user.name),
                "url": format!("/user/{}/", user.name),
                "user_is_moderator": user.name == self.reader,
            }),
        );
        whole(
            include_str!("account.json"),
            json!({
                "comment_karma": comment,
                "created": seconds(self.site.date_at(self.now, user.created)),
                "created_utc": seconds(self.site.date_at(self.now, user.created)),
                "id": short(user.id),
                "is_mod": communities.into_iter().any(|c| c.is_moderator(&user.name)),
                "link_karma": link,
                "name": user.name,
                "subreddit": profile,
                "total_karma": link + comment,
            }),
        )
    }

    /// `user` as it sees itself.
    pub fn me(&self, user: &User) -> Value {
        let unread = self.site.unread(&user.name);
        let mut data = whole(include_str!("own.json"), self.user(user));
        data["has_mail"] = json!(unread > 0);
        data["inbox_count"] = json!(unread);
        data
    }

    /// The karma of `user`, by community.
    pub fn karma(&self, user: &User) -> Value {
        let mut karma: BTreeMap<&str, (i64, i64)> = BTreeMap::new();
        for post in self.site.posts().iter().filter(|p| p.author == user.name) {
            karma.entry(&post.community).or_default().0 += post.votes.karma(&user.name);
        }
        for comment in self
            .site
            .comments()
            .iter()
            .filter(|c| c.author == user.name)
        {
            if let Some(post) = self.site.post(comment.post) {
                karma.entry(&post.community).or_default().1 += comment.votes.karma(&user.name);
            }
        }
        let karma = karma.into_iter().map(|(name, (link, comment))| {
            json!({ "sr": name, "link_karma": link, "comment_karma": comment })
        });
        kind("KarmaList", &karma.collect())
    }

    fn community(&self, community: &Community) -> Value {
        let is = |names: &alloc::collections::BTreeSet<String>| names.contains(self.reader);
        let picture = |name: &Option<String>| {
            let name = name.as_ref();
            name.map_or_else(String::new, |name| format!("https://{HOST}/media/{name}"))
        };
        let html = |text: &str| (!text.is_empty()).then(|| self.html(text));
        whole(
            include_str!("community.json"),
            json!({
                "banner_background_image": picture(&community.banner),
                "community_icon": picture(&community.icon),
                "created": seconds(self.site.date_at(self.now, community.created)),
                "created_utc": seconds(self.site.date_at(self.now, community.created)),
                "description": community.description,
                "description_html": html(&community.description),
                "display_name": community.name,
                "display_name_prefixed": format!("r/{}", community.name),
                "id": short(community.id),
                "name": community.id.to_string(),
                "public_description": community.public_description,
                "public_description_html": html(&community.public_description),
                "subreddit_type": community.kind.name(),
                "subscribers": community.subscribers(),
                "title": community.title,
                "url": format!("/r/{}/", community.name),
                "user_flair_text": community.flairs.get(self.reader),
                "user_is_banned": is(&community.banned),
                "user_is_contributor": is(&community.contributors),
                "user_is_moderator": community.is_moderator(self.reader),
                "user_is_subscriber": is(&community.members),
                "wiki_enabled": community.wiki.mode != WikiMode::Disabled,
            }),
        )
    }

    /// `community` in the list of what a user moderates, which is shorter.
    pub fn moderated(&self, community: &Community, user: &str) -> Value {
        let may = community.moderator(user).map(|its| &its.permits);
        let mut whole = self.community(community);
        let mut own = json!({
            "sr": community.name,
            "sr_display_name_prefixed": whole["display_name_prefixed"],
            "name": whole["name"],
            "mod_permissions": may.map_or_else(Vec::new, super::permits),
            "over_18": whole["over18"],
            "user_can_crosspost": true,
        });
        for name in [
            "banner_img",
            "banner_size",
            "community_icon",
            "created",
            "created_utc",
            "icon_img",
            "icon_size",
            "key_color",
            "primary_color",
            "subreddit_type",
            "subscribers",
            "title",
            "url",
            "whitelist_status",
        ] {
            own[name] = whole[name].take();
        }
        own
    }
}

/// What the moderators of `community` can change, and the rest that Reddit
/// has, which is the same for all here.
pub fn settings(community: &Community) -> Value {
    json!({
        "subreddit_id": community.id.to_string(),
        "title": community.title,
        "public_description": community.public_description,
        "description": community.description,
        "subreddit_type": community.kind.name(),
        "content_options": "any",
        "language": "en",
        "over_18": false,
        "spoilers_enabled": true,
        "allow_images": true,
        "wikimode": community.wiki.mode.name(),
    })
}

/// The rules of `community`, which are in its description.
pub fn rules(show: &Show<'_>, community: &Community) -> Value {
    let (_, rules) = pages::rules(&community.description);
    let rules = rules.iter().enumerate();
    let rules = rules.map(|(place, (rule, longer))| {
        json!({
            "kind": "all",
            "description": longer,
            "short_name": rule,
            "violation_reason": rule,
            "created_utc": seconds(show.site.date_at(show.now, community.created)),
            "priority": place,
        })
    });
    json!({
        "rules": rules.collect::<Vec<_>>(),
        "site_rules": ["Spam", "Personal and confidential information", "Threatening, harassing, or inciting violence"],
        "site_rules_flow": [],
    })
}
