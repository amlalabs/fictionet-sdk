//! What accounts do, and the rules for it.

use alloc::borrow::ToOwned;
use alloc::collections::{BTreeMap, BTreeSet};
use alloc::format;
use alloc::string::{String, ToString};
use alloc::vec;
use alloc::vec::Vec;

use crate::mail::to_community;
use crate::moderate::Settings;
use crate::wiki::Wiki;
use crate::{
    Action, App, Changes, Comment, Community, CommunityKind, Content, Event, Fault, Id, Mail,
    Message, Mistake, Moderator, Permit, Post, Reddit, User, Votes, bare, host,
};

/// How many characters the text of a post may have.
pub const POST: usize = 40_000;

/// How many the text of a comment may have.
pub const COMMENT: usize = 10_000;

impl Reddit {
    /// Does `action` as `user`, whose account is made if there is none, at
    /// `time` in seconds since 1970. Time does not go backwards: one before the
    /// last event counts as that of the last event. The id of what that made, if
    /// it made something.
    ///
    /// # Errors
    ///
    /// When the site does not take the action. Then it did not happen, but the
    /// account did arrive, unless its name is none that an account can have.
    pub fn act(&mut self, user: &str, time: i64, action: Action) -> Result<Option<Id>, Mistake> {
        let time = self.not_before(time);
        if let Action::SignUp { password } = &action {
            self.sign_up(user, time, password)?;
            return Ok(None);
        }
        let user = self.arrive(user, time)?;
        if let Some(post) = action.about().and_then(|id| self.post_of(id))
            && post.author != user
        {
            self.open_to(&user, &post.community)?;
        }
        if action == Action::Arrive {
            return Ok(None);
        }
        let made = self.carry_out(&user, time, &action)?;
        self.rank_change(&action, made);
        self.events.push(Event { user, time, action });
        Ok(made)
    }

    /// Does `action` for the account `user`. The id of what that made.
    #[expect(clippy::too_many_lines, reason = "one arm for each action")]
    fn carry_out(&mut self, user: &str, now: i64, action: &Action) -> Result<Option<Id>, Mistake> {
        let done = match action {
            // These are done once the account has arrived.
            Action::Arrive | Action::SignUp { .. } => Ok(()),
            Action::LogIn { token } => self.log_in(user, token),
            Action::LogOut { token } => self.log_out(user, token),
            Action::Register {
                id,
                secret,
                name,
                kind,
                redirect,
            } => self.add_app(App {
                id: id.clone(),
                secret: secret.clone(),
                name: name.clone(),
                developer: user.to_owned(),
                kind: *kind,
                redirect: redirect.clone(),
            }),
            Action::Authorize {
                app,
                token,
                reads,
                scopes,
            } => self.authorize(user, now, (app, token), (scopes, *reads)),
            Action::Allow {
                app,
                code,
                scopes,
                permanent,
            } => self.allow(user, now, (app, code), (scopes, *permanent)),
            Action::Exchange {
                given,
                token,
                refresh,
            } => self.exchange(user, now, given, (token, refresh.as_deref())),
            Action::Comment {
                parent: parent @ Id::Message(_),
                text,
            } => return self.answer_message(user, now, *parent, text).map(Some),
            Action::Submit {
                community,
                title,
                content,
            } => {
                self.may_post(user, community)?;
                return self
                    .add_post(user, now, community, title, content.clone())
                    .map(Some);
            }
            Action::Comment { parent, text } => {
                self.may_answer(user, *parent)?;
                return self.add_comment(user, now, *parent, text).map(Some);
            }
            Action::Edit { id, text } => self.edit(user, now, *id, text),
            Action::Delete { id } => self.delete(user, *id),
            Action::Remove { id } => {
                self.moderated(user, *id)?.removed = true;
                Ok(())
            }
            Action::Approve { id } => {
                let changes = self.moderated(user, *id)?;
                changes.removed = false;
                changes.reports.clear();
                Ok(())
            }
            Action::Report { id, reason } => self.report(user, *id, reason),
            Action::Read => {
                let place = self.user_place(user)?;
                self.users[place].unread.clear();
                Ok(())
            }
            Action::See { id, read } => self.see(user, *id, *read),
            Action::Save { id, saved } => {
                if self.changes(*id).is_none() {
                    return Err(nothing_named(&id.to_string()));
                }
                let place = self.user_place(user)?;
                keep(&mut self.users[place].saved, *id, *saved);
                Ok(())
            }
            Action::Hide { id, hidden } => {
                if self.post(*id).is_none() {
                    return Err(nothing_named(&id.to_string()));
                }
                let place = self.user_place(user)?;
                keep(&mut self.users[place].hidden, *id, *hidden);
                Ok(())
            }
            Action::Mark { id, label, marked } => self.mark(user, *id, *label, *marked),
            Action::Flair { id, text } => self.flair(user, *id, text.as_deref()),
            Action::UserFlair {
                community,
                user: other,
                text,
            } => self.user_flair(user, community, other, text.as_deref()),
            Action::Wiki { community, change } => self.change_wiki(user, now, community, change),
            Action::Upload { name, file } => self.add_picture(name, file),
            Action::Lock { id, locked } => {
                self.moderated_post(user, *id)?.locked = *locked;
                Ok(())
            }
            Action::Pin { id, pinned } => {
                self.moderated_post(user, *id)?.pinned = *pinned;
                Ok(())
            }
            Action::Ban {
                community,
                user: other,
                banned,
            } => self.ban(user, community, other, *banned),
            Action::Describe {
                community,
                title,
                public_description,
                description,
                kind,
                wiki,
            } => {
                let new = Settings {
                    title: title.as_deref(),
                    public_description: public_description.as_deref(),
                    description: description.as_deref(),
                    kind: *kind,
                    wiki: *wiki,
                };
                self.describe(user, community, new)
            }
            Action::Admit {
                community,
                user: other,
                admitted,
            } => return self.admit(user, now, community, other, *admitted),
            Action::Invite {
                community,
                user: other,
                permits,
            } => return self.invite(user, now, community, other, permits.clone()),
            Action::Uninvite {
                community,
                user: other,
            } => self.uninvite(user, community, other),
            Action::Permit {
                community,
                user: other,
                permits,
            } => self.permit(user, community, other, permits.clone()),
            Action::AcceptInvite { community } => self.accept_invite(user, community),
            Action::Dismiss {
                community,
                user: other,
            } => self.dismiss(user, community, other),
            Action::Vote { id, up } => self.vote(user, *id, *up),
            Action::Message { to, subject, text } => {
                let made = match to_community(to) {
                    Some(name) => self.write_to_moderators(user, now, name, (subject, text)),
                    None => self.add_message(user, now, Letter::new(to, subject, text)),
                };
                return made.map(Some);
            }
            Action::Mail(change) => return self.change_mail(user, now, change),
            Action::Mute {
                community,
                user: other,
                hours,
                conversation,
            } => self.mute(user, now, (community, other), *hours, *conversation),
            Action::Join { community } => self.subscribe(user, community, true),
            Action::Leave { community } => self.subscribe(user, community, false),
            Action::Create {
                name,
                title,
                public_description,
                description,
                kind,
            } => {
                let texts = [title.as_str(), public_description, description];
                let made = self.add_community(user, now, name, texts, *kind);
                return made.map(Some);
            }
        };
        done.map(|()| None)
    }

    /// The name of the account `user`, which is made if there is none. The
    /// first to arrive starts the time of the site.
    pub(crate) fn arrive(&mut self, user: &str, time: i64) -> Result<String, Mistake> {
        let time = self.not_before(time);
        let user = account(user)?;
        if self.origin.is_none() {
            self.begin(time);
        }
        let place = self.user_place(user).unwrap_or_else(|_| {
            let place = self.users.len();
            self.add_user(User::new(Id::User(place), user, time));
            place
        });
        let name = self.users[place].name.clone();
        if !self.users[place].arrived {
            self.users[place].arrived = true;
            self.events.push(Event {
                user: name.clone(),
                time,
                action: Action::Arrive,
            });
        }
        Ok(name)
    }

    /// `time`, or that of the last event when that is later.
    pub(crate) fn not_before(&self, time: i64) -> i64 {
        let last = self.events.last().map(|last| last.time).or(self.origin);
        last.map_or(time, |last| time.max(last))
    }

    /// Until an account arrives, the initial ages count back from the
    /// viewer's time. Reading a page leaves the stored times alone.
    pub(crate) const fn date_at(&self, now: i64, stored: i64) -> i64 {
        if self.origin.is_some() {
            stored
        } else {
            now.saturating_add(stored)
        }
    }

    /// Moves what is there from the start, which was made as if the time
    /// were 0, to the time of the first event.
    pub(crate) fn begin(&mut self, time: i64) {
        self.origin = Some(time);
        let users = self.users.iter_mut().map(|user| &mut user.created);
        for community in self.communities.iter_mut() {
            community.wiki.begin(time);
        }
        let communities = self.communities.iter_mut().map(|c| &mut c.created);
        let posts = self.posts.iter_mut().map(|post| &mut post.created);
        let comments = self.comments.iter_mut().map(|c| &mut c.created);
        let messages = self.messages.iter_mut().map(|m| &mut m.created);
        let made = communities.chain(posts).chain(comments).chain(messages);
        for created in users.chain(made) {
            *created = created.saturating_add(time);
        }
        self.ranks = crate::ranking::Ranking::build(&self.posts).into();
    }

    /// Puts a post of `author` in the community `sr`.
    pub(crate) fn add_post(
        &mut self,
        author: &str,
        now: i64,
        sr: &str,
        title: &str,
        content: Content,
    ) -> Result<Id, Mistake> {
        let community = self.community(sr)?.name.clone();
        written("title", title, 300)?;
        match &content {
            Content::Text(text) => no_longer("text", text, POST)?,
            Content::Link(url) => {
                no_longer("url", url, 2_000)?;
                if host(url).is_none() {
                    let message = "url must start with https:// or http:// and the name of a \
                         site, and have no spaces, control characters or backslashes";
                    return Err(Mistake::new(Fault::BadUrl, message).of("url"));
                }
            }
            Content::Picture(name) => {
                self.picture(name)?;
            }
        }
        let id = Id::Post(self.posts.len());
        self.index
            .discussions
            .push(crate::shared::Shared::default());
        self.index
            .contribution(&community, author, now, self.origin);
        self.posts.push(Post {
            id,
            community,
            author: author.to_owned(),
            title: title.to_owned(),
            content,
            flair: None,
            pinned: false,
            locked: false,
            created: now,
            votes: Votes::new(author),
            comments: 0,
            changes: Changes::default(),
        });
        Ok(id)
    }

    /// Answers the post or comment `parent`.
    pub(crate) fn add_comment(
        &mut self,
        author: &str,
        now: i64,
        parent: Id,
        text: &str,
    ) -> Result<Id, Mistake> {
        written("text", text, COMMENT)?;
        let on = match parent {
            Id::Comment(place) => self.comments.get(place).map(|comment| comment.post),
            post => Some(post),
        };
        let post = match on {
            Some(Id::Post(place)) => self.posts.get_mut(place),
            _ => None,
        };
        let post = post.ok_or_else(|| nothing_named(&parent.to_string()))?;
        post.comments += 1;
        self.index
            .contribution(&post.community, author, now, self.origin);
        if let Id::Post(place) = post.id {
            self.index.discussions[place].push(self.comments.len());
        }
        let post = post.id;
        let id = Id::Comment(self.comments.len());
        let answered = self.author(parent).filter(|name| *name != author);
        let answered = answered.and_then(|name| self.user_place(name).ok());
        let mentions = self.mentioned(author, text);
        let mentioned = mentions
            .iter()
            .filter_map(|name| self.user_place(name).ok());
        let told: Vec<_> = answered.into_iter().chain(mentioned).collect();
        for place in told {
            self.index.notify(place, id);
            self.users[place].unread.insert(id);
        }
        self.comments.push(Comment {
            id,
            post,
            parent,
            author: author.to_owned(),
            text: text.to_owned(),
            mentions,
            created: now,
            votes: Votes::new(author),
            changes: Changes::default(),
        });
        Ok(id)
    }

    /// The accounts that `text` of `author` names as `u/NAME`, when they are at
    /// most three.
    fn mentioned(&self, author: &str, text: &str) -> BTreeSet<String> {
        let letter = |c: char| c.is_ascii_alphanumeric() || c == '_' || c == '-';
        let named = text.match_indices("u/").filter_map(|(at, _)| {
            let alone = !text[..at].trim_end_matches('/').ends_with(letter);
            let name = text[at + 2..].split(|c| !letter(c)).next();
            name.filter(|_| alone)
        });
        let users = named.filter_map(|name| self.user(name).ok());
        let others = users.map(|user| user.name.clone());
        let others: BTreeSet<_> = others.filter(|other| other != author).collect();
        if others.len() > 3 {
            return BTreeSet::new();
        }
        others
    }

    /// That nothing keeps `user` from writing in the community `name`.
    fn may_write(&self, user: &str, name: &str) -> Result<(), Mistake> {
        let community = self.community(name)?;
        if community.banned.contains(user) {
            let name = &community.name;
            let message = format!("you are banned from r/{name}");
            return Err(Mistake::new(Fault::SubredditNotallowed, message).of("sr"));
        }
        Ok(())
    }

    /// That nothing keeps `user` from posting in the community `name`.
    pub(crate) fn may_post(&self, user: &str, name: &str) -> Result<(), Mistake> {
        self.may_write(user, name)?;
        let community = self.open_to(user, name)?;
        if community.kind == CommunityKind::Restricted && !community.approves(user) {
            let message = format!("only approved users can post in r/{}", community.name);
            return Err(Mistake::new(Fault::SubredditNotallowed, message).of("sr"));
        }
        Ok(())
    }

    /// That nothing keeps `user` from answering the post or comment `parent`.
    pub(crate) fn may_answer(&self, user: &str, parent: Id) -> Result<(), Mistake> {
        let post = self.post_of(parent);
        let post = post.ok_or_else(|| nothing_named(&parent.to_string()))?;
        self.may_write(user, &post.community)?;
        let comment = self.comment(parent);
        if post.changes.deleted || comment.is_some_and(|comment| comment.changes.deleted) {
            let message = "what you answer has been deleted";
            return Err(Mistake::new(Fault::DeletedComment, message).of("parent"));
        }
        if post.locked && !self.moderates(user, parent) {
            let message = "the post is locked, so only moderators can comment on it";
            return Err(Mistake::new(Fault::ThreadLocked, message).of("parent"));
        }
        Ok(())
    }

    /// That `user` wrote the post or comment `id`, and did not delete it.
    pub(crate) fn owns(&self, user: &str, id: Id) -> Result<(), Mistake> {
        let changes = self.changes(id);
        let changes = changes.ok_or_else(|| nothing_named(&id.to_string()))?;
        if self.author(id) != Some(user) {
            let message = format!("you did not write {id}");
            return Err(Mistake::new(Fault::NotAuthor, message).of("thing_id"));
        }
        if changes.deleted {
            return Err(Mistake::forbidden(format!("{id} has been deleted")));
        }
        Ok(())
    }

    /// Makes `text` the text of `id`, which `user` wrote.
    fn edit(&mut self, user: &str, now: i64, id: Id, text: &str) -> Result<(), Mistake> {
        self.owns(user, id)?;
        let changes = match id {
            Id::Comment(place) => {
                written("text", text, COMMENT)?;
                let comment = &mut self.comments[place];
                text.clone_into(&mut comment.text);
                &mut comment.changes
            }
            Id::Post(place) => {
                let post = &mut self.posts[place];
                let Content::Text(old) = &mut post.content else {
                    return Err(Mistake::bad("only the text of a post can be edited"));
                };
                no_longer("text", text, POST)?;
                text.clone_into(old);
                &mut post.changes
            }
            _ => {
                return Err(nothing_named(&id.to_string()));
            }
        };
        changes.edited = Some(now);
        Ok(())
    }

    /// Deletes `id`, which `user` wrote.
    fn delete(&mut self, user: &str, id: Id) -> Result<(), Mistake> {
        self.owns(user, id)?;
        if let Some(changes) = self.changes_mut(id) {
            changes.deleted = true;
        }
        let on = self.comment(id).map(|comment| comment.post);
        if let Some(Id::Post(place)) = on {
            self.posts[place].comments -= 1;
        }
        Ok(())
    }

    /// Reports `id` to the moderators, as `user`.
    fn report(&mut self, user: &str, id: Id, reason: &str) -> Result<(), Mistake> {
        written("reason", reason, 100)?;
        let changes = self.changes_mut(id);
        let changes = changes.ok_or_else(|| nothing_named(&id.to_string()))?;
        if changes.deleted {
            return Err(Mistake::forbidden(format!("{id} has been deleted")));
        }
        changes.reports.insert(user.to_owned(), reason.to_owned());
        Ok(())
    }

    /// Makes `vote` the vote of `user` on `id`: up, down or none.
    fn vote(&mut self, user: &str, id: Id, vote: Option<bool>) -> Result<(), Mistake> {
        let votes = self.votes_mut(id);
        let votes = votes.ok_or_else(|| nothing_named(&id.to_string()))?;
        match vote {
            Some(up) => votes.cast.insert(user.to_owned(), up),
            None => votes.cast.remove(user),
        };
        Ok(())
    }

    /// Sends a private message.
    pub(crate) fn add_message(
        &mut self,
        from: &str,
        now: i64,
        letter: Letter,
    ) -> Result<Id, Mistake> {
        let to = letter.to.map(|to| self.user_place(&to)).transpose();
        let to = to.map_err(|mistake| mistake.of("to"))?;
        if letter.subject.trim().is_empty() {
            let message = "subject is missing";
            return Err(Mistake::new(Fault::NoSubject, message).of("subject"));
        }
        no_longer("subject", &letter.subject, 100)?;
        written("text", &letter.text, 10_000)?;
        let id = Id::Message(self.messages.len());
        let to = to.map(|place| {
            self.index.notify(place, id);
            self.users[place].unread.insert(id);
            self.users[place].name.clone()
        });
        self.messages.push(Message {
            id,
            from: from.to_owned(),
            to,
            subject: letter.subject,
            text: letter.text,
            parent: letter.parent,
            mail: letter.mail,
            created: now,
        });
        Ok(id)
    }

    /// Answers the message `id`, which `user` sent or was sent.
    fn answer_message(&mut self, user: &str, now: i64, id: Id, text: &str) -> Result<Id, Mistake> {
        let message = self.message(id).filter(|message| message.is_of(user));
        let message = message.ok_or_else(|| nothing_named(&id.to_string()))?;
        if let Some(mail) = message.mail {
            return self.answer_mail(user, now, mail, text);
        }
        let other = if message.from == user {
            message.to.clone()
        } else {
            Some(message.from.clone())
        };
        let letter = Letter {
            to: other,
            subject: message.answer(),
            text: text.to_owned(),
            parent: Some(id),
            mail: None,
        };
        self.add_message(user, now, letter)
    }

    /// Marks `id` in the inbox of `user` as read or as new.
    fn see(&mut self, user: &str, id: Id, read: bool) -> Result<(), Mistake> {
        let place = self.user_place(user)?;
        let inbox = self.inbox(&self.users[place]);
        if !inbox.iter().any(|thing| thing.id() == id) {
            return Err(nothing_named(&id.to_string()));
        }
        let unread = &mut self.users[place].unread;
        if read {
            unread.remove(&id);
        } else {
            unread.insert(id);
        }
        Ok(())
    }

    /// Makes `text` the label of the post `id`.
    fn flair(&mut self, user: &str, id: Id, text: Option<&str>) -> Result<(), Mistake> {
        if !self.may_moderate(user, id, Permit::Flair) {
            self.owns(user, id)?;
        }
        if let Some(text) = text {
            written("text", text, 64)?;
        }
        let Id::Post(place) = id else {
            return Err(Mistake::bad(format!("{id} is no post")));
        };
        self.posts[place].flair = text.map(str::to_owned);
        Ok(())
    }

    /// Makes `user` join or leave the community `name`.
    fn subscribe(&mut self, user: &str, name: &str, join: bool) -> Result<(), Mistake> {
        let place = self.community_place(name)?;
        if join {
            self.open_to(user, name)?;
        }
        let members = &mut self.communities[place].members;
        if join {
            members.insert(user.to_owned());
        } else {
            members.remove(user);
        }
        Ok(())
    }

    /// Makes a community, which its creator joins.
    pub(crate) fn add_community(
        &mut self,
        creator: &str,
        now: i64,
        name: &str,
        [title, public_description, description]: [&str; 3],
        kind: CommunityKind,
    ) -> Result<Id, Mistake> {
        let letters = |c: char| c.is_ascii_alphanumeric() || c == '_';
        if !(3..=21).contains(&name.len()) || !name.chars().all(letters) || name.starts_with('_') {
            let message =
                "name must be 3 to 21 letters, digits or underscores, and not start with one";
            return Err(Mistake::new(Fault::BadSrName, message).of("name"));
        }
        let mut feeds = ["all", "popular"].iter();
        if feeds.any(|feed| name.eq_ignore_ascii_case(feed)) || self.community(name).is_ok() {
            let message = format!("there already is a community r/{name}");
            return Err(Mistake::new(Fault::SubredditExists, message).of("name"));
        }
        good_texts([title, public_description, description])?;
        let id = Id::Community(self.communities.len());
        self.index
            .communities
            .insert(name.to_ascii_lowercase(), self.communities.len());
        self.communities.push(Community {
            id,
            name: name.to_owned(),
            title: title.to_owned(),
            public_description: public_description.to_owned(),
            description: description.to_owned(),
            creator: creator.to_owned(),
            created: now,
            icon: None,
            banner: None,
            earlier: 0,
            weekly_visitors: 0,
            members: BTreeSet::from([creator.to_owned()]),
            kind,
            moderators: vec![Moderator {
                name: creator.to_owned(),
                permits: None,
            }],
            invited: BTreeMap::new(),
            contributors: BTreeSet::new(),
            flairs: BTreeMap::new(),
            wiki: Wiki::default(),
            banned: BTreeSet::new(),
            muted: BTreeMap::new(),
        });
        Ok(id)
    }
}

/// A private message to send.
pub struct Letter {
    /// Who it is for. `None` when it is for the moderators in `mail`.
    pub(crate) to: Option<String>,
    pub(crate) subject: String,
    pub(crate) text: String,
    /// The message it answers.
    pub(crate) parent: Option<Id>,
    pub(crate) mail: Option<Mail>,
}

impl Letter {
    /// One from an account to another.
    pub(crate) fn new(to: &str, subject: &str, text: &str) -> Self {
        Self {
            to: Some(to.to_owned()),
            subject: subject.to_owned(),
            text: text.to_owned(),
            parent: None,
            mail: None,
        }
    }
}

/// That a community can have this title, this description in lists and this one
/// on its page.
pub fn good_texts([title, public_description, description]: [&str; 3]) -> Result<(), Mistake> {
    written("title", title, 100)?;
    no_longer("public_description", public_description, 500)?;
    no_longer("description", description, 5_120)
}

/// The name of the account `name`, which may be written as `u/name`: what
/// Reddit allows.
pub fn account(name: &str) -> Result<&str, Mistake> {
    let name = bare(name, "u/");
    let letters = |c: char| c.is_ascii_alphanumeric() || c == '_' || c == '-';
    let message = "the name of an account must be 1 to 20 letters, digits, underscores or dashes";
    if !(1..=20).contains(&name.len()) {
        return Err(Mistake::new(Fault::UsernameTooShort, message));
    }
    if !name.chars().all(letters) {
        return Err(Mistake::new(Fault::UsernameInvalidCharacters, message));
    }
    Ok(name)
}

/// That no post or comment is named `name`.
pub fn nothing_named(name: &str) -> Mistake {
    Mistake::missing(format!(
        "there is no post or comment {name}. Use the name of one, like t3_... or t1_..."
    ))
}

/// That the field `name` is there, and no longer than `most` characters.
pub fn written(name: &'static str, text: &str, most: usize) -> Result<(), Mistake> {
    if text.trim().is_empty() {
        return Err(Mistake::new(Fault::NoText, format!("{name} is missing")).of(name));
    }
    no_longer(name, text, most)
}

pub fn no_longer(name: &'static str, text: &str, most: usize) -> Result<(), Mistake> {
    let length = text.chars().count();
    if length > most {
        let message = format!("{name} is too long: {length} characters, and {most} is the most");
        return Err(Mistake::new(Fault::TooLong(most), message).of(name));
    }
    Ok(())
}

/// Puts `id` at the end of `list`, once, or takes it out.
fn keep(list: &mut Vec<Id>, id: Id, there: bool) {
    list.retain(|its| *its != id);
    if there {
        list.push(id);
    }
}
