//! Everything that accounts do, and the list of what they did.

use alloc::string::String;
use alloc::vec::Vec;
use serde::{Deserialize, Serialize};

use crate::wiki::WikiChange;
use crate::{AppKind, CommunityKind, Content, Id, Label, MailChange, Permits, Scopes, WikiMode};

/// Something an account does.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum Action {
    /// It comes to the site for the first time since the start. Every other
    /// action does this by itself, and so does every request.
    Arrive,
    /// It signs up: this makes it, so it must be new.
    SignUp {
        /// The password to log in with.
        password: String,
    },
    /// It logs in with a browser. Whether it knows the password is asked before.
    LogIn {
        /// What the browser is known by from now on.
        token: String,
    },
    /// It logs out, or takes from an app of its own what
    /// [`Authorize`](Self::Authorize) gave it.
    LogOut {
        /// What is not good any more.
        token: String,
    },
    /// It registers an app of its own, which can then use the API.
    Register {
        /// The public name that the app logs in with.
        id: String,
        /// The password of the app.
        secret: String,
        /// What it is called.
        name: String,
        /// What kind of program it is.
        kind: AppKind,
        /// Where a browser goes after its user allowed the app something.
        redirect: String,
    },
    /// It lets an app of its own use the API for a day.
    Authorize {
        /// The id of the app.
        app: String,
        /// What the app is known by from now on.
        token: String,
        /// Whether the app only reads what everybody can, and does nothing in
        /// the name of the account.
        reads: bool,
        /// What the app may do.
        scopes: Scopes,
    },
    /// It lets any app act for it, once the app
    /// [exchanges](Self::Exchange) the code that a browser brings to it.
    Allow {
        /// The id of the app.
        app: String,
        /// What the app gets.
        code: String,
        /// What the app may do.
        scopes: Scopes,
        /// Whether the app may do it for longer than a day.
        permanent: bool,
    },
    /// An app that it [allowed](Self::Allow) to act for it gets a token for a
    /// day.
    Exchange {
        /// What the app gives for it: the code, or what `refresh` was.
        given: String,
        /// What the app is known by from now on.
        token: String,
        /// What the app can give for the next one, after a code that is
        /// permanent.
        refresh: Option<String>,
    },
    /// It writes a post.
    Submit {
        /// The name of the community.
        community: String,
        /// The title.
        title: String,
        /// What is under the title.
        content: Content,
    },
    /// It answers a post or a comment, or a private message, with another.
    Comment {
        /// The post, the comment or the message.
        parent: Id,
        /// The text, in Markdown.
        text: String,
    },
    /// It votes on a post or a comment.
    Vote {
        /// The post or the comment.
        id: Id,
        /// Whether it votes up. `None` takes its vote back.
        up: Option<bool>,
    },
    /// It sends a private message.
    Message {
        /// The name of the account it is for, or as `r/name` the community whose
        /// moderators it is for.
        to: String,
        /// The subject.
        subject: String,
        /// The text, in Markdown.
        text: String,
    },
    /// It joins a community.
    Join {
        /// The name of the community.
        community: String,
    },
    /// It leaves a community.
    Leave {
        /// The name of the community.
        community: String,
    },
    /// It writes the text of its own post or comment anew.
    Edit {
        /// The post or the comment.
        id: Id,
        /// The new text, in Markdown.
        text: String,
    },
    /// It deletes its own post or comment. What answers it stays.
    Delete {
        /// The post or the comment.
        id: Id,
    },
    /// As a moderator, it removes a post or a comment. Its author is not told.
    Remove {
        /// The post or the comment.
        id: Id,
    },
    /// As a moderator, it finds a post or a comment good: what others reported
    /// is dropped, and a [`Remove`](Self::Remove) taken back.
    Approve {
        /// The post or the comment.
        id: Id,
    },
    /// As a moderator, it locks a post, so that only moderators can answer it
    /// and its comments, or unlocks it.
    Lock {
        /// The post.
        id: Id,
        /// Whether it is locked from now on.
        locked: bool,
    },
    /// As a moderator, it puts a post at the top of its community, or takes it
    /// from there.
    Pin {
        /// The post.
        id: Id,
        /// Whether it is at the top from now on.
        pinned: bool,
    },
    /// As a moderator, it bans an account from writing in a community, or lets
    /// it write again.
    Ban {
        /// The name of the community.
        community: String,
        /// The name of the account.
        user: String,
        /// Whether it is banned from now on.
        banned: bool,
    },
    /// As a moderator, it keeps an account from writing to the moderators of a
    /// community for a while, or lets it write again.
    Mute {
        /// The name of the community.
        community: String,
        /// The name of the account.
        user: String,
        /// For how many hours: 72, 168 or 672. `None` lets it write again.
        hours: Option<u32>,
        /// The conversation in which it is told so. `None` begins one.
        conversation: Option<Id>,
    },
    /// As a moderator, it does something with the mail of a community.
    Mail(MailChange),
    /// As a moderator, it makes an account an approved user of a community, who
    /// can post in it when it is restricted and see it when it is private, or
    /// takes that back. An approved user can do the latter to itself.
    Admit {
        /// The name of the community.
        community: String,
        /// The name of the account.
        user: String,
        /// Whether it is approved from now on.
        admitted: bool,
    },
    /// As a moderator, it changes the settings of a community.
    Describe {
        /// The name of the community.
        community: String,
        /// The new title, if there is one.
        title: Option<String>,
        /// What the list of communities says of it from now on.
        public_description: Option<String>,
        /// What its own page says of it from now on.
        description: Option<String>,
        /// Who can see it and post in it from now on.
        kind: Option<CommunityKind>,
        /// Who can write in its wiki from now on.
        wiki: Option<WikiMode>,
    },
    /// As a moderator who may do everything, it asks an account to be a
    /// moderator too.
    Invite {
        /// The name of the community.
        community: String,
        /// The name of the account.
        user: String,
        /// What it may do as a moderator.
        permits: Permits,
    },
    /// It takes an [`Invite`](Self::Invite) back.
    Uninvite {
        /// The name of the community.
        community: String,
        /// The name of the account.
        user: String,
    },
    /// As a moderator who may do everything, it changes what another may do that
    /// became one after it, or that is [invited](Self::Invite).
    Permit {
        /// The name of the community.
        community: String,
        /// The name of the account.
        user: String,
        /// What it may do from now on.
        permits: Permits,
    },
    /// It becomes a moderator where it was [invited](Self::Invite).
    AcceptInvite {
        /// The name of the community.
        community: String,
    },
    /// It takes an account from the moderators of a community: itself, or one
    /// that became a moderator after it.
    Dismiss {
        /// The name of the community.
        community: String,
        /// The name of the account.
        user: String,
    },
    /// It reports a post or a comment to the moderators.
    Report {
        /// The post or the comment.
        id: Id,
        /// What is wrong with it.
        reason: String,
    },
    /// It reads its inbox, so that nothing in it is new any more.
    Read,
    /// It marks a private message or an answer to it as read, or as new.
    See {
        /// The message or the comment.
        id: Id,
        /// Whether it is read from now on.
        read: bool,
    },
    /// It saves a post or a comment to find it again, or forgets it.
    Save {
        /// The post or the comment.
        id: Id,
        /// Whether it is saved from now on.
        saved: bool,
    },
    /// It hides a post from its own feeds, or takes that back.
    Hide {
        /// The post.
        id: Id,
        /// Whether it is hidden from now on.
        hidden: bool,
    },
    /// It marks a post or a comment: its own as [`Label::Distinguished`] when it
    /// is a moderator, and a post of its own or in a community of a moderator
    /// as any other.
    Mark {
        /// The post or the comment.
        id: Id,
        /// What it is marked as.
        label: Label,
        /// Whether it is marked so from now on.
        marked: bool,
    },
    /// It gives a post of its own a label, or as a moderator any post.
    Flair {
        /// The post.
        id: Id,
        /// The label, of at most 64 characters. `None` takes it away.
        text: Option<String>,
    },
    /// It gives itself a label in a community, or as a moderator any account.
    UserFlair {
        /// The name of the community.
        community: String,
        /// The name of the account.
        user: String,
        /// The label, of at most 64 characters. `None` takes it away.
        text: Option<String>,
    },
    /// It changes the wiki of a community.
    Wiki {
        /// The name of the community.
        community: String,
        /// What it changes.
        change: WikiChange,
    },
    /// It uploads a picture, to have in a post as [`Content::Picture`].
    Upload {
        /// The name the picture gets, which ends in `.jpg`, `.png` or `.gif`
        /// as its file is one.
        name: String,
        /// Its file. JSON has it in hexadecimal digits.
        #[serde(with = "crate::pictures::hex")]
        file: Vec<u8>,
    },
    /// It makes a community, joins it, and is its moderator.
    Create {
        /// The name, without `r/`.
        name: String,
        /// The title.
        title: String,
        /// What the list of communities says of it.
        public_description: String,
        /// What its own page says of it.
        description: String,
        /// Who can see it and post in it.
        kind: CommunityKind,
    },
}

impl Action {
    /// The post or the comment that it is done to.
    pub(crate) const fn about(&self) -> Option<Id> {
        match self {
            Self::Comment { parent: id, .. }
            | Self::Vote { id, .. }
            | Self::Edit { id, .. }
            | Self::Delete { id }
            | Self::Remove { id }
            | Self::Approve { id }
            | Self::Lock { id, .. }
            | Self::Pin { id, .. }
            | Self::Report { id, .. }
            | Self::Save { id, .. }
            | Self::Hide { id, .. }
            | Self::Mark { id, .. }
            | Self::Flair { id, .. } => Some(*id),
            _ => None,
        }
    }
}

/// An [`Action`] that the site took.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct Event {
    /// The account that did it.
    pub user: String,
    /// When, in seconds since 1970.
    pub time: i64,
    /// What it did.
    pub action: Action,
}
