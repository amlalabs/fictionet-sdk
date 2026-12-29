//! What users write to the moderators of a community, and what those answer.
//! Reddit calls it modmail.

use alloc::borrow::ToOwned;
use alloc::collections::BTreeSet;
use alloc::format;
use alloc::string::{String, ToString};
use alloc::vec::Vec;

use serde::{Deserialize, Serialize};

use crate::act::{Letter, nothing_named};
use crate::model::named_in;
use crate::{Comment, Community, Fault, Id, Message, Mistake, Permit, Post, Reddit, User, bare};

/// Messages between the moderators of a community and one user, or among the
/// moderators alone.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Conversation {
    /// What names it.
    pub id: Id,
    /// The name of the community.
    pub community: String,
    /// What it is about.
    pub subject: String,
    /// The user it is with. `None` when the moderators are among themselves.
    pub participant: Option<String>,
    /// Whether the site began it, to tell the user what a moderator did.
    pub automatic: bool,
    /// Whether the moderators are done with it.
    pub archived: bool,
    /// Whether a moderator marked it as important.
    pub highlighted: bool,
    /// What was said and done in it, the newest last. There is always a
    /// message.
    pub entries: Vec<Entry>,
    /// The moderators to whom something in it is new.
    pub unread: BTreeSet<String>,
}

/// Something in a [`Conversation`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Entry {
    /// The message with this id.
    Message(Id),
    /// Something that a moderator did.
    Step {
        /// Who did it.
        by: String,
        /// When.
        time: i64,
        /// What.
        step: Step,
    },
}

/// What a moderator does with a conversation or the user it is with.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Step {
    /// Marks it as important.
    Highlight,
    /// Takes that back.
    Unhighlight,
    /// Is done with it.
    Archive,
    /// Takes that back.
    Unarchive,
    /// Keeps the user from writing to the moderators.
    Mute,
    /// Takes that back.
    Unmute,
}

/// What makes a [`Message`] part of a [`Conversation`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Mail {
    /// The conversation.
    pub conversation: Id,
    /// How a moderator says it. `None` when the user does whom the conversation
    /// is with.
    pub voice: Option<Voice>,
}

/// How a moderator says something in a conversation.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum Voice {
    /// In its own name.
    Own,
    /// In the name of the community. The user is not told who it was.
    Community,
    /// To the other moderators. The user does not see it.
    Note,
}

/// Something that a moderator does with the mail of a community.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum MailChange {
    /// Begins a conversation.
    Start {
        /// The name of the community.
        community: String,
        /// The account it is with. `None` for one among the moderators.
        to: Option<String>,
        /// What it is about.
        subject: String,
        /// The first message, in Markdown.
        text: String,
        /// How it is said.
        voice: Voice,
    },
    /// Says something in one.
    Reply {
        /// The conversation.
        id: Id,
        /// The message, in Markdown.
        text: String,
        /// How it is said.
        voice: Voice,
    },
    /// Is done with one, or takes that back.
    Archive {
        /// The conversation.
        id: Id,
        /// Whether it is archived from now on.
        archived: bool,
    },
    /// Marks one as important, or takes that back.
    Highlight {
        /// The conversation.
        id: Id,
        /// Whether it is highlighted from now on.
        highlighted: bool,
    },
    /// Marks one as read, or as new, for this moderator alone.
    See {
        /// The conversation.
        id: Id,
        /// Whether it is read from now on.
        read: bool,
    },
}

/// The lists that the conversations of a community are in.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Folder {
    /// Those with users that the moderators are not done with.
    All,
    /// Those of them that no moderator has answered.
    New,
    /// Those of them that one has.
    InProgress,
    /// Those that the moderators are done with.
    Archived,
    /// Those marked as important.
    Highlighted,
    /// Those among the moderators.
    Discussions,
    /// Those that the site began.
    Notifications,
}

impl Folder {
    /// All of them, each with the name that Reddit has for it.
    pub(crate) const ALL: [(Self, &str); 7] = [
        (Self::All, "all"),
        (Self::New, "new"),
        (Self::InProgress, "inprogress"),
        (Self::Archived, "archived"),
        (Self::Highlighted, "highlighted"),
        (Self::Discussions, "mod"),
        (Self::Notifications, "notifications"),
    ];

    /// The one that `name` names. `None` for one that Reddit has and in which
    /// there never is anything here.
    pub(crate) fn read(name: &str) -> Result<Option<Self>, Mistake> {
        match name {
            "" | "default" | "filtered" | "inbox" => Ok(Some(Self::All)),
            "appeals" | "join_requests" => Ok(None),
            name => named_in(&Self::ALL, name).map(Some).ok_or_else(|| {
                let message = format!("the mail has no folder {name}");
                Mistake::new(Fault::InvalidOption, message).of("state")
            }),
        }
    }
}

/// The id of the conversation that `name` names, with its prefix or without.
pub fn conversation_id(name: &str) -> Option<Id> {
    let (prefix, ..) = Id::Conversation(0).parts();
    let name = name.strip_prefix(prefix).unwrap_or(name);
    Id::read(&format!("{prefix}{name}"))
}

/// That `reader` can read the mail of a community.
pub fn must_read(site: &Reddit, reader: &str) -> Result<(), Mistake> {
    match site.mailed(reader).next() {
        Some(_) => Ok(()),
        None => Err(Mistake::forbidden("you read the mail of no community")),
    }
}

/// The hours that a user can be muted for.
pub const MUTES: [u32; 3] = [72, 168, 672];

/// The conversations.
impl Reddit {
    /// The conversations with moderators, in the order they began.
    #[must_use]
    pub fn conversations(&self) -> &[Conversation] {
        &self.conversations
    }

    /// The conversation `id`.
    #[must_use]
    pub fn conversation(&self, id: Id) -> Option<&Conversation> {
        match id {
            Id::Conversation(place) => self.conversations.get(place),
            _ => None,
        }
    }

    /// The conversation `id`, for its moderator `reader`.
    pub(crate) fn mail(&self, reader: &str, id: Id) -> Result<&Conversation, Mistake> {
        let found = self.conversation(id);
        let found =
            found.ok_or_else(|| Mistake::missing(format!("there is no conversation {id}")))?;
        self.moderated_by(reader, &found.community, Permit::Mail)?;
        Ok(found)
    }

    /// The communities whose mail `reader` can read.
    pub(crate) fn mailed(&self, reader: &str) -> impl Iterator<Item = &Community> {
        let all = self.communities.iter();
        all.filter(move |community| community.lets(reader, Permit::Mail))
    }

    /// The conversations in `folder` that `reader` can read.
    pub(crate) fn folder(&self, reader: &str, folder: Folder) -> Vec<&Conversation> {
        let names: BTreeSet<_> = self.mailed(reader).map(|c| c.name.as_str()).collect();
        let all = self.conversations.iter();
        all.filter(|its| names.contains(its.community.as_str()) && self.is_in(its, folder))
            .collect()
    }

    /// How many of the conversations in `folder` are new to `reader`.
    pub(crate) fn new_mail(&self, reader: &str, folder: Folder) -> usize {
        let all = self.folder(reader, folder).into_iter();
        all.filter(|its| its.unread.contains(reader)).count()
    }

    fn is_in(&self, conversation: &Conversation, folder: Folder) -> bool {
        let open = !conversation.archived;
        let with_user = open && conversation.participant.is_some() && !conversation.automatic;
        match folder {
            Folder::All => with_user,
            Folder::New => with_user && !self.is_answered(conversation),
            Folder::InProgress => with_user && self.is_answered(conversation),
            Folder::Archived => conversation.archived,
            Folder::Highlighted => open && conversation.highlighted,
            Folder::Discussions => open && conversation.participant.is_none(),
            Folder::Notifications => open && conversation.automatic,
        }
    }

    /// Whether a moderator said something in `conversation` that its user sees.
    pub(crate) fn is_answered(&self, conversation: &Conversation) -> bool {
        self.letters(conversation)
            .any(|(_, mail)| mail.voice.is_some_and(|voice| voice != Voice::Note))
    }

    /// The messages of `conversation`, the newest last.
    pub(crate) fn letters(
        &self,
        conversation: &Conversation,
    ) -> impl DoubleEndedIterator<Item = (&Message, Mail)> {
        let entries = conversation.entries.iter();
        entries.filter_map(|entry| match entry {
            Entry::Message(id) => self.message(*id).and_then(|its| Some((its, its.mail?))),
            Entry::Step { .. } => None,
        })
    }
}

/// What is done with them.
impl Reddit {
    /// Sends the moderators of the community `name` a message of `user`. Its id.
    pub(crate) fn write_to_moderators(
        &mut self,
        user: &str,
        now: i64,
        name: &str,
        (subject, text): (&str, &str),
    ) -> Result<Id, Mistake> {
        let community = self.community(name).map_err(|mistake| mistake.of("to"))?;
        may_write(community, user, now)?;
        let name = community.name.clone();
        self.begin_mail(user, now, (&name, Some(user)), (subject, text), None)
    }

    /// Answers the message `answered`, which is `mail`, as `user`, who sent it or
    /// was sent it.
    pub(crate) fn answer_mail(
        &mut self,
        user: &str,
        now: i64,
        mail: Mail,
        text: &str,
    ) -> Result<Id, Mistake> {
        let id = mail.conversation;
        let found = self.conversation(id);
        let found = found.ok_or_else(|| nothing_named(&id.to_string()))?;
        if found.participant.as_deref() != Some(user) {
            self.mail(user, id)?;
            return self.say(user, now, id, text, Some(Voice::Own));
        }
        may_write(self.community(&found.community)?, user, now)?;
        self.say(user, now, id, text, None)
    }

    /// Changes the mail of a community as `user`. What that made.
    pub(crate) fn change_mail(
        &mut self,
        user: &str,
        now: i64,
        change: &MailChange,
    ) -> Result<Option<Id>, Mistake> {
        match change {
            MailChange::Start {
                community,
                to,
                subject,
                text,
                voice,
            } => {
                let community = self.moderated_by(user, community, Permit::Mail)?;
                let name = community.name.clone();
                let to = match to {
                    Some(to) => Some(self.user(to).map_err(|mistake| mistake.of("to"))?),
                    None => None,
                };
                let to = to.map(|to| to.name.clone());
                let place = (&*name, to.as_deref());
                let first = self.begin_mail(user, now, place, (subject, text), Some(*voice))?;
                let mail = self.message(first).and_then(|first| first.mail);
                Ok(mail.map(|mail| mail.conversation))
            }
            MailChange::Reply { id, text, voice } => {
                self.mail(user, *id)?;
                self.say(user, now, *id, text, Some(*voice)).map(Some)
            }
            MailChange::Archive { id, archived } => {
                let step = if *archived {
                    Step::Archive
                } else {
                    Step::Unarchive
                };
                self.step(user, now, *id, step)?.archived = *archived;
                Ok(None)
            }
            MailChange::Highlight { id, highlighted } => {
                let step = if *highlighted {
                    Step::Highlight
                } else {
                    Step::Unhighlight
                };
                self.step(user, now, *id, step)?.highlighted = *highlighted;
                Ok(None)
            }
            MailChange::See { id, read } => {
                self.mail(user, *id)?;
                let conversation = self.mail_mut(*id)?;
                if *read {
                    conversation.unread.remove(user);
                } else {
                    conversation.unread.insert(user.to_owned());
                }
                Ok(None)
            }
        }
    }

    /// Keeps `other` from writing to the moderators of the community `name` for
    /// so many `hours`, and tells it so in the conversation `id` or a new one.
    /// With no hours it can write again.
    pub(crate) fn mute(
        &mut self,
        user: &str,
        now: i64,
        (name, other): (&str, &str),
        hours: Option<u32>,
        id: Option<Id>,
    ) -> Result<(), Mistake> {
        let other = self.user(other)?.name.clone();
        let community = self.moderated_by(user, name, Permit::Access)?;
        community.may_restrict(&other)?;
        let name = community.name.clone();
        if let Some(id) = id {
            let conversation = self.mail(user, id)?;
            if conversation.community != name || conversation.participant.as_ref() != Some(&other) {
                let message = format!("{id} is not between r/{name} and {other}");
                return Err(Mistake::bad(message));
            }
        }
        let place = self.community_place(&name)?;
        let Some(hours) = hours else {
            self.communities[place].muted.remove(&other);
            if let Some(id) = id {
                self.step(user, now, id, Step::Unmute)?;
            }
            return Ok(());
        };
        if !MUTES.contains(&hours) {
            let message = "a user is muted for 72, 168 or 672 hours";
            return Err(Mistake::new(Fault::InvalidOption, message).of("num_hours"));
        }
        let until = now.saturating_add(i64::from(hours) * 3600);
        self.communities[place].muted.insert(other.clone(), until);
        let text = format!(
            "You have been temporarily muted from r/{name}. You will not be able to message the \
             moderators of r/{name} for {} days.",
            hours / 24
        );
        let voice = Some(Voice::Community);
        if let Some(id) = id {
            self.step(user, now, id, Step::Mute)?;
            self.say(user, now, id, &text, voice)?;
            return Ok(());
        }
        let subject = format!("You have been temporarily muted from r/{name}");
        let place = (&*name, Some(&*other));
        self.begin_mail(user, now, place, (&subject, &text), voice)?;
        if let Some(conversation) = self.conversations.last_mut() {
            conversation.automatic = true;
            conversation.unread.clear();
        }
        Ok(())
    }

    /// Begins a conversation of the community `name`, in which `user` says the
    /// first message. The id of that.
    fn begin_mail(
        &mut self,
        user: &str,
        now: i64,
        (name, participant): (&str, Option<&str>),
        (subject, text): (&str, &str),
        voice: Option<Voice>,
    ) -> Result<Id, Mistake> {
        let id = Id::Conversation(self.conversations.len());
        self.conversations.push(Conversation {
            id,
            community: name.to_owned(),
            subject: subject.to_owned(),
            participant: participant.map(str::to_owned),
            automatic: false,
            archived: false,
            highlighted: false,
            entries: Vec::new(),
            unread: BTreeSet::new(),
        });
        let said = self.say(user, now, id, text, voice);
        if said.is_err() {
            self.conversations.pop();
        }
        said
    }

    /// Says `text` in the conversation `id`. The id of the message.
    fn say(
        &mut self,
        user: &str,
        now: i64,
        id: Id,
        text: &str,
        voice: Option<Voice>,
    ) -> Result<Id, Mistake> {
        let nothing = || nothing_named(&id.to_string());
        let conversation = self.conversation(id).ok_or_else(nothing)?;
        let participant = conversation.participant.as_ref();
        // Among moderators everything is a note.
        let voice = voice.map(|voice| participant.map_or(Voice::Note, |_| voice));
        let to = participant.filter(|_| !matches!(voice, None | Some(Voice::Note)));
        let last = self
            .letters(conversation)
            .rev()
            .find(|(its, _)| !its.is_note() && voice != Some(Voice::Note));
        let letter = Letter {
            to: to.cloned(),
            subject: last.map_or_else(|| conversation.subject.clone(), |(last, _)| last.answer()),
            text: text.to_owned(),
            parent: last.map(|(last, _)| last.id),
            mail: Some(Mail {
                conversation: id,
                voice,
            }),
        };
        let community = self.community(&conversation.community)?;
        let moderators = community.moderators.iter().map(|its| &its.name);
        let told = moderators.filter(|name| *name != user && community.lets(name, Permit::Mail));
        let told: Vec<_> = told.cloned().collect();
        let said = self.add_message(user, now, letter)?;
        let conversation = self.mail_mut(id)?;
        conversation.entries.push(Entry::Message(said));
        conversation.unread.extend(told);
        conversation.unread.remove(user);
        if voice.is_none() {
            conversation.archived = false;
        }
        Ok(said)
    }

    /// Notes in the conversation `id` that its moderator `user` does `step`.
    fn step(
        &mut self,
        user: &str,
        now: i64,
        id: Id,
        step: Step,
    ) -> Result<&mut Conversation, Mistake> {
        self.mail(user, id)?;
        let conversation = self.mail_mut(id)?;
        conversation.entries.push(Entry::Step {
            by: user.to_owned(),
            time: now,
            step,
        });
        Ok(conversation)
    }

    fn mail_mut(&mut self, id: Id) -> Result<&mut Conversation, Mistake> {
        let found = match id {
            Id::Conversation(place) => self.conversations.get_mut(place),
            _ => None,
        };
        found.ok_or_else(|| Mistake::missing(format!("there is no conversation {id}")))
    }
}

/// What a user did last in a community, the newest first.
pub struct Recent<'a> {
    pub(crate) posts: Vec<&'a Post>,
    pub(crate) comments: Vec<&'a Comment>,
    pub(crate) conversations: Vec<&'a Conversation>,
}

impl<'a> Recent<'a> {
    pub(crate) fn of(site: &'a Reddit, community: &Community, user: &User) -> Self {
        const MOST: usize = 3;
        let (name, user) = (&community.name, &user.name);
        let posts = site.posts.iter().rev();
        let posts = posts.filter(|its| its.author == *user && its.community == *name);
        let comments = site.comments.iter().rev().filter(|its| {
            let on = site.post(its.post);
            its.author == *user && on.is_some_and(|post| post.community == *name)
        });
        let conversations = site.conversations.iter().rev();
        let conversations = conversations
            .filter(|its| its.community == *name && its.participant.as_ref() == Some(user));
        Self {
            posts: posts.take(MOST).collect(),
            comments: comments.take(MOST).collect(),
            conversations: conversations.take(MOST).collect(),
        }
    }
}

impl Message {
    /// Whether it is a [`Voice::Note`].
    pub(crate) fn is_note(&self) -> bool {
        self.mail
            .is_some_and(|mail| mail.voice == Some(Voice::Note))
    }

    /// The subject of an answer to it.
    pub(crate) fn answer(&self) -> String {
        let subject = self.subject.trim_start_matches("re: ");
        format!("re: {subject}").chars().take(100).collect()
    }
}

/// The community that a message to `to` is for, when it is for no account:
/// `r/name`, or `#name` as the API writes it.
pub fn to_community(to: &str) -> Option<&str> {
    let name = bare(to, "r/");
    let named = name.len() < to.trim_start_matches('/').len();
    to.strip_prefix('#').or_else(|| named.then_some(name))
}

/// That `user` can write to the moderators of `community` at `now`.
fn may_write(community: &Community, user: &str, now: i64) -> Result<(), Mistake> {
    if community.is_muted(user, now) {
        let message = format!("you have been muted from r/{}", community.name);
        return Err(Mistake::new(Fault::UserMuted, message).of("to"));
    }
    Ok(())
}
