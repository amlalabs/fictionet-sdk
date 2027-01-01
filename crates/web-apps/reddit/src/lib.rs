//! Reddit as a value: a simulation to put people, programs and language models
//! on.
//!
//! [`Reddit`] is the whole site. It does no input or output of its own: no
//! network, files, clock, threads or random numbers. Whoever has it says who
//! does what at what time, so the same actions always give the same site, and it
//! fits behind any server, in any simulation and in any training loop.
//!
//! ```
//! use fictionet_web_app_reddit::{Action, Content, NewCommunity, NewUser, Reddit, Start};
//!
//! let mut site = Reddit::new(Start {
//!     users: vec![NewUser { name: "maya".into(), ..NewUser::default() }],
//!     communities: vec![NewCommunity {
//!         name: "BirdTable".into(),
//!         title: "Bird table".into(),
//!         creator: "maya".into(),
//!         ..NewCommunity::default()
//!     }],
//!     ..Start::default()
//! })?;
//! let now = 1_798_000_000;
//! let post = site.act("ann", now, Action::Submit {
//!     community: "BirdTable".into(),
//!     title: "First visitor".into(),
//!     content: Content::Text("A blue tit.".into()),
//! })?.unwrap();
//! site.act("bob", now + 60, Action::Vote { id: post, up: Some(true) })?;
//! assert_eq!(site.votes(post).unwrap().score(), 2);
//! # Ok::<(), Box<dyn std::error::Error>>(())
//! ```
//!
//! # What is there from the start
//!
//! A site begins empty, or with what a [`Start`] has: accounts, communities,
//! posts with their comments, private messages and pictures. It is a plain
//! value, so a program can write it out or make it in a loop, with ages and
//! votes as if people had been there for years:
//!
//! ```
//! use fictionet_web_app_reddit::{
//!     Content, NewComment, NewCommunity, NewPost, NewUser, Reddit, Start,
//! };
//!
//! let mut start = Start::default();
//! for name in ["ann", "bob"] {
//!     start.users.push(NewUser {
//!         name: name.into(),
//!         hours_ago: 900.0,
//!         ..NewUser::default()
//!     });
//! }
//! start.communities.push(NewCommunity {
//!     name: "kites".into(),
//!     title: "Kites".into(),
//!     creator: "ann".into(),
//!     hours_ago: 800.0,
//!     subscribers: 1200,
//!     ..NewCommunity::default()
//! });
//! start.posts.push(NewPost {
//!     community: "kites".into(),
//!     author: "ann".into(),
//!     title: "It flies".into(),
//!     content: Content::Text("Third try.".into()),
//!     hours_ago: 5.5,
//!     ups: 41,
//!     comments: vec![NewComment {
//!         author: "bob".into(),
//!         text: "What is the tail made of?".into(),
//!         hours_ago: 4.0,
//!         ..NewComment::default()
//!     }],
//!     ..NewPost::default()
//! });
//! let site = Reddit::new(start)?;
//! assert_eq!(site.comments().len(), 1);
//! # Ok::<(), Box<dyn std::error::Error>>(())
//! ```
//!
//! A [`Start`] can be read from JSON with the same names, too. The example
//! `serve` does that: it runs a site with a few hundred people, whose texts and
//! photos are in `examples/sample` and not in this crate.
//!
//! # Taking part
//!
//! There are three ways in, and all that they change is an [`Action`]:
//!
//! - [`Reddit::act`] does an [`Action`] as any account, for a script that plays
//!   people.
//! - [`Site`](fictionet_interface_http::Site) accepts the head, then the body
//!   in pieces, then commits the request and gives the reply. As on Reddit,
//!   programs and browsers have sites of their own: [`API`] answers with JSON, and
//!   [`HOST`] with pages. The paths, the fields and the errors of the API are
//!   those of Reddit, so that a client like PRAW works with it.
//! - [`tools`] are for a language model, and [`call`] gives the request that a
//!   call of one makes:
//!
//! ```
//! # use fictionet_web_app_reddit::{NewCommunity, NewUser, Reddit, Start, call};
//! # let start = Start {
//! #     users: vec![NewUser { name: "maya".into(), ..NewUser::default() }],
//! #     communities: vec![NewCommunity {
//! #         name: "BirdTable".into(),
//! #         title: "Bird table".into(),
//! #         creator: "maya".into(),
//! #         ..NewCommunity::default()
//! #     }],
//! #     ..Start::default()
//! # };
//! # let mut site = Reddit::new(start)?;
//! # let now = 1_798_000_000;
//! let call = call("read_posts", &serde_json::json!({"community": "BirdTable"}))?;
//! use fictionet_core::{Address, Endpoint};
//! use fictionet_interface_http::{Site, Visit};
//! let request = call.request(Endpoint::new(Address::V4([192, 0, 2, 1]), 50000));
//! let mut upload = site.begin(request).unwrap();
//! let body = call.body.as_bytes();
//! assert_eq!(site.receive(&mut upload, body).unwrap(), body.len());
//! let visit = Visit { user: Some("ann"), unix_seconds: now, random: [7; 32] };
//! let reply = site.finish(request, upload, &[], visit);
//! assert_eq!(reply.status, 200);
//! # Ok::<(), Box<dyn std::error::Error>>(())
//! ```
//!
//! # Accounts
//!
//! [`Visit::user`](fictionet_interface_http::Visit::user) says who makes a
//! request, for a world where each machine is of one person. Without it, the site knows people as Reddit does. In a browser
//! they sign up at `/register`, or log in at `/login`, and have a cookie from
//! then on; until then they can only read. A program needs an [`App`], which its
//! developer registers at `/prefs/apps`. It gets a token at
//! `/api/v1/access_token`, with the password of its developer or after a user
//! allowed it some [`Scope`]s at `/api/v1/authorize`.
//!
//! An account of the start can log in when its [`NewUser`] has a password:
//!
//! ```
//! use fictionet_core::{Address, Endpoint};
//! use fictionet_interface_http::{Origin, Request, Scheme, Site, Visit};
//! use fictionet_web_app_reddit::{HOST, NewUser, Reddit, Start};
//!
//! let mut start = Start::default();
//! start.users.push(NewUser {
//!     name: "ann".into(),
//!     password: Some("a kite in May".into()),
//!     ..NewUser::default()
//! });
//! let mut site = Reddit::new(start)?;
//! let request = Request {
//!     origin: Origin { scheme: Scheme::Https, host: HOST, port: 443 },
//!     peer: Endpoint::new(Address::V4([192, 0, 2, 1]), 50000),
//!     method: "POST",
//!     path_and_query: "/post/login",
//!     fields: &[],
//!     length: None,
//! };
//! let mut upload = site.begin(request).unwrap();
//! for part in b"user=ann&passwd=a+kite+in+May&remember=on".chunks(7) {
//!     assert_eq!(site.receive(&mut upload, part).unwrap(), part.len());
//! }
//! let visit = Visit { user: None, unix_seconds: 1_798_000_000, random: [7; 32] };
//! let reply = site.finish(request, upload, &[], visit);
//! assert_eq!(reply.status, 303);
//! let cookies = reply.fields.iter().filter(|(key, _)| key == "Set-Cookie");
//! assert_eq!(cookies.count(), 2);
//! # Ok::<(), Box<dyn std::error::Error>>(())
//! ```
//!
//! The browser gets a session token. With “Remember my username” it also gets
//! the name for the next login form. Only the token grants access. On an HTTPS
//! origin both cookies require HTTPS. Choose a plain HTTP origin only for
//! local demonstrations. Draw fresh bytes for each [`Visit`](fictionet_interface_http::Visit).
//!
//! Requests may include up to 20 MiB of content, including form fields and
//! multipart boundaries. The picture limit remains 20,000,000 bytes. A rejected
//! or abandoned upload makes no change to the site.
//!
//! # Communities
//!
//! A [`Community`] is public, restricted or private, and has [`Moderator`]s, each
//! with the [`Permits`] to do some things or all. They remove, lock and pin, ban
//! and mute, give labels, and write the [`Wiki`]. What users write to them is a
//! [`Conversation`], in which they answer in their own name or in that of the
//! community, or leave each other a note:
//!
//! ```
//! # use fictionet_web_app_reddit::{NewCommunity, NewUser, Start};
//! use fictionet_web_app_reddit::{Action, MailChange, Reddit, Voice};
//!
//! # let start = Start {
//! #     users: vec![NewUser { name: "maya".into(), ..NewUser::default() }],
//! #     communities: vec![NewCommunity {
//! #         name: "BirdTable".into(),
//! #         title: "Bird table".into(),
//! #         creator: "maya".into(),
//! #         ..NewCommunity::default()
//! #     }],
//! #     ..Start::default()
//! # };
//! let mut site = Reddit::new(start)?;
//! let now = 1_798_000_000;
//! site.act("ann", now, Action::Message {
//!     to: "r/BirdTable".into(),
//!     subject: "My post".into(),
//!     text: "Why is it gone?".into(),
//! })?;
//! let mail = site.conversations()[0].id;
//! let moderator = site.community("BirdTable")?.moderators[0].name.clone();
//! site.act(&moderator, now + 60, Action::Mail(MailChange::Reply {
//!     id: mail,
//!     text: "It was a repost.".into(),
//!     voice: Voice::Community,
//! }))?;
//! assert_eq!(site.inbox(site.user("ann")?).len(), 1);
//! # Ok::<(), Box<dyn std::error::Error>>(())
//! ```
//!
//! # Looking at it from outside
//!
//! To score what an agent did, read the site itself: [`Reddit::posts`],
//! [`Reddit::comments`], [`Reddit::messages`], [`Reddit::karma`] and so on have
//! all of it, private messages too. [`Reddit::feed`] has the posts in the order
//! that a reader sees them, and [`Reddit::inbox`] what somebody was sent.
//! [`Reddit::events`] has every action that was taken, in order, and so every
//! text that was edited since. What was deleted or removed is still in
//! [`Reddit::posts`] and [`Reddit::comments`], and its [`Changes`] say so; no
//! reader of the pages is shown it. [`Reddit::reported`] and
//! [`Reddit::removed`] have what the moderators of a community look at. A clone
//! is a second site that goes on by itself, to try several ways from one moment.
//! It shares the collections until a branch changes one.
//!
//! # Storing it
//!
//! A site is its [`Start`] and its events, and nothing else. So where it is
//! stored is not the business of this crate: put new events wherever you like,
//! a file or a table, and do them again to get the site back. Only the count for
//! [`Start::requests`] begins anew.
//!
//! ```
//! # use fictionet_web_app_reddit::{NewCommunity, NewUser, Start};
//! use fictionet_web_app_reddit::{Action, Event, Reddit};
//!
//! # let start = Start {
//! #     users: vec![NewUser { name: "maya".into(), ..NewUser::default() }],
//! #     communities: vec![NewCommunity {
//! #         name: "BirdTable".into(),
//! #         title: "Bird table".into(),
//! #         creator: "maya".into(),
//! #         ..NewCommunity::default()
//! #     }],
//! #     ..Start::default()
//! # };
//! let mut site = Reddit::new(start.clone())?;
//! let mut stored = Vec::new(); // One line for each event.
//!
//! site.act("ann", 1_798_000_000, Action::Join { community: "BirdTable".into() })?;
//! for event in &site.events()[stored.len()..] {
//!     stored.push(serde_json::to_string(event)?);
//! }
//!
//! let mut again = Reddit::new(start)?;
//! for line in &stored {
//!     let Event { user, time, action } = serde_json::from_str(line)?;
//!     again.act(&user, time, action)?;
//! }
//! assert_eq!(again.events(), site.events());
//! # Ok::<(), Box<dyn std::error::Error>>(())
//! ```
//!
//! # Where it comes from
//!
//! This is no product of Reddit, which has nothing to do with it. The names of
//! the fields in the API's answers are from the replies that
//! [PRAW](https://github.com/praw-dev/praw) recorded for its tests, without
//! what anybody wrote in them.

#![no_std]

extern crate alloc;

use alloc::borrow::ToOwned;
use alloc::format;
use alloc::string::String;
use alloc::vec::Vec;
mod accounts;
mod act;
mod action;
mod api;
mod comments;
mod find;
mod index;
mod limit;
mod mail;
mod mistake;
mod model;
mod moderate;
mod oauth;
mod pages;
mod pictures;
mod ranking;
mod read;
mod shared;
use fictionet_web_app_common::reply;
mod start;
mod tools;
mod web;
mod wiki;

use alloc::collections::BTreeMap;
use fictionet_interface_http::Shared as Picture;
use shared::Shared;

use accounts::Token;
pub use accounts::{App, AppKind, Scope, Scopes};
pub use action::{Action, Event};
use fictionet_web_app_common::is_site;
pub use find::{CommentSort, Listing, Place, Replies, Sort, Thing, Thread};
use limit::Limit;
pub use mail::{Conversation, Entry, Mail, MailChange, Step, Voice};
pub use mistake::{Fault, Mistake};
pub use model::{
    Changes, Comment, Community, CommunityKind, Content, Id, Label, Message, Moderator, Permit,
    Permits, Post, User, Votes,
};
pub use read::{Discussion, Page, Reader, Search};
pub use start::{NewComment, NewCommunity, NewMessage, NewPost, NewUser, NewWikiPage, Start};
pub use tools::{Call, call, tools};
pub use wiki::{Revision, Wiki, WikiChange, WikiLevel, WikiMode, WikiPage};

/// The name of the site for browsers.
pub const HOST: &str = "www.reddit.com";

/// The name of the site for programs.
pub const API: &str = "oauth.reddit.com";

/// The reader that is not logged in. No account has this name.
const GUEST: &str = "";

/// The author of what is left of an account that is gone.
const DELETED: &str = "[deleted]";

/// Whether [`Reddit`] answers for the site `name`: [`API`], or [`HOST`] with or
/// without its `www`.
#[must_use]
pub fn serves(name: &str) -> bool {
    [HOST, "reddit.com", API]
        .iter()
        .any(|site| is_site(name, site))
}

/// `name` without the `u/` or `r/` that `prefix` is, and without a slash
/// before it.
fn bare<'a>(name: &'a str, prefix: &str) -> &'a str {
    let name = name.trim_start_matches('/');
    name.strip_prefix(prefix).unwrap_or(name)
}

/// All of the site. Times are in seconds since 1970. Without [`Start::time`]
/// and before the first arrival, they count from that arrival.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Reddit {
    index: index::Index,
    ranks: Shared<ranking::Ranking>,
    users: Shared<Vec<User>>,
    communities: Shared<Vec<Community>>,
    posts: Shared<Vec<Post>>,
    comments: comments::Comments,
    messages: Shared<Vec<Message>>,
    conversations: Shared<Vec<Conversation>>,
    /// The programs that can use the API.
    apps: Shared<Vec<App>>,
    /// Whom each token of a log-in stands for.
    tokens: Shared<BTreeMap<String, Token>>,
    /// When the initial ages were anchored, if known.
    origin: Option<i64>,
    /// How many of the events were supplied with the start.
    prehistory: usize,
    /// Everything that happened, including the supplied history.
    events: Shared<Vec<Event>>,
    /// The files of the pictures, by name.
    pictures: Shared<BTreeMap<String, Picture>>,
    /// How many requests programs can make, if that is limited.
    limit: Option<Limit>,
}

impl Reddit {
    /// The accounts: those of the [`Start`], then the others as they came.
    #[must_use]
    pub fn users(&self) -> &[User] {
        &self.users
    }

    /// The communities: those of the [`Start`], then the others as they were
    /// made.
    #[must_use]
    pub fn communities(&self) -> &[Community] {
        &self.communities
    }

    /// The posts, in the order they were made.
    #[must_use]
    pub fn posts(&self) -> &[Post] {
        &self.posts
    }

    /// The comments on all posts: those of the [`Start`], post by post, then
    /// the others as they were made. This builds a contiguous slice once
    /// after a change. Use [`Self::comment`] for one or [`Reader::thread`]
    /// for a discussion without building it.
    #[must_use]
    pub fn comments(&self) -> &[Comment] {
        self.comments.as_slice()
    }

    /// The private messages of all accounts, in the order they were sent.
    #[must_use]
    pub fn messages(&self) -> &[Message] {
        &self.messages
    }

    /// Every action since the start that the site took, in order.
    #[must_use]
    pub fn events(&self) -> &[Event] {
        &self.events[self.prehistory..]
    }

    /// The account `name`, which may be written as `u/name`.
    ///
    /// # Errors
    ///
    /// When there is none.
    pub fn user(&self, name: &str) -> Result<&User, Mistake> {
        Ok(&self.users[self.user_place(name)?])
    }

    fn user_place(&self, name: &str) -> Result<usize, Mistake> {
        let bare = bare(name, "u/");
        self.index
            .users
            .get(&bare.to_ascii_lowercase())
            .copied()
            .ok_or_else(|| {
                let message = format!("there is no user {bare}");
                Mistake::new(Fault::UserDoesntExist, message).of("name")
            })
    }

    /// The community `name`, which may be written as `r/name`.
    ///
    /// # Errors
    ///
    /// When there is none.
    pub fn community(&self, name: &str) -> Result<&Community, Mistake> {
        Ok(&self.communities[self.community_place(name)?])
    }

    fn community_place(&self, name: &str) -> Result<usize, Mistake> {
        let bare = bare(name, "r/");
        self.index
            .communities
            .get(&bare.to_ascii_lowercase())
            .copied()
            .ok_or_else(|| {
                let message = format!("there is no community r/{bare}");
                Mistake::new(Fault::SubredditNoexist, message).of("sr")
            })
    }

    /// The post `id`.
    #[must_use]
    pub fn post(&self, id: Id) -> Option<&Post> {
        match id {
            Id::Post(place) => self.posts.get(place),
            _ => None,
        }
    }

    /// The comment `id`.
    #[must_use]
    pub fn comment(&self, id: Id) -> Option<&Comment> {
        match id {
            Id::Comment(place) => self.comments.get(place),
            _ => None,
        }
    }

    /// The private message `id`.
    #[must_use]
    pub fn message(&self, id: Id) -> Option<&Message> {
        match id {
            Id::Message(place) => self.messages.get(place),
            _ => None,
        }
    }

    /// The path of the page on [`HOST`] that shows `id`.
    #[must_use]
    pub fn path(&self, id: Id) -> String {
        let post = |post: &Post| {
            format!(
                "/r/{}/comments/{}/{}/",
                post.community,
                post.id.short(),
                slug(&post.title)
            )
        };
        let path = match id {
            Id::Post(_) => self.post(id).map(post),
            Id::Comment(_) => self.comment(id).and_then(|comment| {
                let on = post(self.post(comment.post)?);
                Some(format!("{on}{}/", id.short()))
            }),
            Id::Message(_) => Some("/message/sent/".to_owned()),
            Id::Conversation(_) => Some(format!("/mail/all/{}/", id.short())),
            Id::Community(place) => {
                let community = self.communities.get(place);
                community.map(|community| format!("/r/{}/", community.name))
            }
            Id::User(place) => {
                let user = self.users.get(place);
                user.map(|user| format!("/user/{}/", user.name))
            }
        };
        path.unwrap_or_else(|| "/".to_owned())
    }

    /// The post karma and the comment karma of `user`.
    #[must_use]
    pub fn karma(&self, user: &User) -> (i64, i64) {
        let name = &user.name;
        let posts = self.posts.iter().filter(|post| post.author == *name);
        let comments = self.comments.iter().filter(|c| c.author == *name);
        (
            user.link_karma + posts.map(|post| post.votes.karma(name)).sum::<i64>(),
            user.comment_karma + comments.map(|c| c.votes.karma(name)).sum::<i64>(),
        )
    }

    /// Who wrote the post or comment `id`.
    fn author(&self, id: Id) -> Option<&str> {
        let post = self.post(id).map(|post| &post.author);
        let author = post.or_else(|| self.comment(id).map(|comment| &comment.author));
        author.map(String::as_str)
    }

    /// What happened to the post or comment `id` after it was written.
    fn changes(&self, id: Id) -> Option<&Changes> {
        let post = self.post(id).map(|post| &post.changes);
        post.or_else(|| self.comment(id).map(|comment| &comment.changes))
    }

    fn changes_mut(&mut self, id: Id) -> Option<&mut Changes> {
        match id {
            Id::Post(place) => self.posts.get_mut(place).map(|post| &mut post.changes),
            Id::Comment(place) => self.comments.get_mut(place).map(|c| &mut c.changes),
            _ => None,
        }
    }

    /// The post `id`, or the post that the comment `id` is on.
    fn post_of(&self, id: Id) -> Option<&Post> {
        self.post(self.comment(id).map_or(id, |comment| comment.post))
    }

    /// Whether `user` is a moderator where the post or comment `id` is.
    fn moderates(&self, user: &str, id: Id) -> bool {
        let community = self.post_of(id).map(|post| self.community(&post.community));
        community.is_some_and(|c| c.is_ok_and(|c| c.is_moderator(user)))
    }

    /// The community `name`, which `reader` must be able to see.
    fn open_to(&self, reader: &str, name: &str) -> Result<&Community, Mistake> {
        let community = self.community(name)?;
        if community.kind == CommunityKind::Private && !community.approves(reader) {
            return Err(Mistake::new(
                Fault::PrivateCommunity,
                format!(
                    "the moderators of r/{} have set this community as private. Only approved \
                     members can view and take part in its discussions",
                    community.name
                ),
            ));
        }
        Ok(community)
    }

    /// The votes on the post or comment `id`.
    #[must_use]
    pub fn votes(&self, id: Id) -> Option<&Votes> {
        let post = self.post(id).map(|post| &post.votes);
        post.or_else(|| self.comment(id).map(|comment| &comment.votes))
    }

    fn votes_mut(&mut self, id: Id) -> Option<&mut Votes> {
        match id {
            Id::Post(place) => self.posts.get_mut(place).map(|post| &mut post.votes),
            Id::Comment(place) => self.comments.get_mut(place).map(|c| &mut c.votes),
            _ => None,
        }
    }
}

/// Whether `letter` has no place in an address. Browsers leave some of these
/// out and read others as a slash, which leads to another site.
const fn no_address(letter: char) -> bool {
    letter.is_whitespace() || letter.is_control() || letter == '\\'
}

/// The site that `url` is on. `None` when it is no address of a site.
fn host(url: &str) -> Option<&str> {
    let rest = url.strip_prefix("https://");
    let rest = rest.or_else(|| url.strip_prefix("http://"))?;
    let name = rest.split(['/', '?', '#']).next()?;
    (!name.is_empty() && !url.contains(no_address)).then_some(name)
}

/// A title as paths have it.
fn slug(title: &str) -> String {
    let words = title.split(|c: char| !c.is_ascii_alphanumeric());
    let mut slug = String::new();
    for word in words.filter(|word| !word.is_empty()) {
        if slug.len() + word.len() >= 50 {
            break;
        }
        if !slug.is_empty() {
            slug.push('_');
        }
        slug.push_str(&word.to_ascii_lowercase());
    }
    if slug.is_empty() {
        "_".to_owned()
    } else {
        slug
    }
}
