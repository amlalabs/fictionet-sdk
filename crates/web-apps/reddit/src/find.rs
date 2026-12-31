//! What a reader finds on the site, and in what order.

use alloc::borrow::Cow;
use alloc::borrow::ToOwned;
use alloc::boxed::Box;
use alloc::collections::{BTreeMap, BTreeSet};
use alloc::format;
use alloc::string::String;
use alloc::vec;
use alloc::vec::Vec;
use core::cmp::{Ordering, Reverse};

use crate::model::{confidence, controversy, hot, named_in, rising};
use crate::moderate::may;
use crate::web::must_log_in;
use crate::{
    Changes, Comment, Community, Content, DELETED, GUEST, Id, Message, Mistake, Permit, Post,
    Reddit, User, Votes,
};
use fictionet_web_app_common::{Form, Url};

/// How many levels of replies one page shows. The rest are on the pages of
/// the comments above them.
pub const DEPTH: usize = 10;

/// The order of posts.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Sort {
    /// Reddit's own: by votes and age. In a community the pinned come first.
    Hot,
    /// The newest first.
    New,
    /// The most liked first.
    Top,
    /// Those that were voted up lately first.
    Rising,
    /// Those that divide their voters most first.
    Controversial,
}

impl Sort {
    pub(crate) fn read(name: &str) -> Option<Self> {
        match name {
            "hot" | "best" => Some(Self::Hot),
            "new" => Some(Self::New),
            "top" => Some(Self::Top),
            "rising" => Some(Self::Rising),
            "controversial" => Some(Self::Controversial),
            _ => None,
        }
    }

    /// Whether a list in this order has only what is of the time that its
    /// query says.
    pub(crate) const fn has_span(self) -> bool {
        matches!(self, Self::Top | Self::Controversial)
    }

    /// The order of `a` and `b`, by their votes and when they were made.
    fn order(self, (a, made_a): (&Votes, i64), (b, made_b): (&Votes, i64)) -> Ordering {
        let by = |worth: fn(u32, u32, i64) -> f64| {
            let worth = |votes: &Votes, made| worth(votes.ups(), votes.downs(), made);
            worth(b, made_b).total_cmp(&worth(a, made_a))
        };
        match self {
            Self::Hot => by(hot),
            Self::New => made_b.cmp(&made_a),
            Self::Top => b.score().cmp(&a.score()),
            Self::Rising => by(rising),
            Self::Controversial => by(|ups, downs, _| controversy(ups, downs)),
        }
    }
}

/// The order of comments.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CommentSort {
    Best,
    Top,
    New,
    Controversial,
    Old,
}

impl CommentSort {
    /// All of them, each with its name.
    pub(crate) const ALL: [(Self, &str); 5] = [
        (Self::Best, "best"),
        (Self::Top, "top"),
        (Self::New, "new"),
        (Self::Controversial, "controversial"),
        (Self::Old, "old"),
    ];
}

/// Since when a list has the most liked posts, as the field `t` of its query
/// says: its values, their names, and how many seconds each is.
pub const SPANS: [(&str, &str, i64); 6] = [
    ("hour", "Now", 3_600),
    ("day", "Today", 86_400),
    ("week", "This Week", 7 * 86_400),
    ("month", "This Month", 30 * 86_400),
    ("year", "This Year", 365 * 86_400),
    ("", "All Time", i64::MAX),
];

/// Whose posts a list has.
#[derive(Clone, Debug)]
pub enum Place<'a> {
    /// Those of the communities the reader joined, or of all when there are
    /// none.
    Front,
    /// Those of every community, at `/r/all`.
    All,
    /// The same, at `/r/popular`.
    Popular,
    /// Those of one community.
    Community(&'a Community),
    /// Those of several communities, at a path like `/r/BreadFails+BirdTable`.
    Several(Vec<&'a Community>),
}

impl Place<'_> {
    /// Whether what is in the community `name` is here.
    fn has(&self, name: &str) -> bool {
        match self {
            Self::Front | Self::All | Self::Popular => true,
            Self::Community(community) => community.name == name,
            Self::Several(communities) => communities.iter().any(|c| c.name == name),
        }
    }
}

/// Anything a list can have in it.
#[derive(Clone, Copy, Debug)]
pub enum Thing<'a> {
    /// A comment.
    Comment(&'a Comment),
    /// A post.
    Post(&'a Post),
    /// A private message.
    Message(&'a Message),
    /// A community.
    Community(&'a Community),
    /// An account.
    User(&'a User),
}

impl Thing<'_> {
    /// What names it.
    #[must_use]
    pub const fn id(self) -> Id {
        match self {
            Self::Comment(comment) => comment.id,
            Self::Post(post) => post.id,
            Self::Message(message) => message.id,
            Self::Community(community) => community.id,
            Self::User(user) => user.id,
        }
    }

    /// When it was made.
    #[must_use]
    pub const fn created(self) -> i64 {
        match self {
            Self::Comment(comment) => comment.created,
            Self::Post(post) => post.created,
            Self::Message(message) => message.created,
            Self::Community(community) => community.created,
            Self::User(user) => user.created,
        }
    }
}

/// One page of a list.
#[derive(Debug)]
pub struct Listing<'a> {
    pub(crate) things: Vec<Thing<'a>>,
    /// What to ask the next page with, as `?after=`. `None` on the last.
    pub(crate) after: Option<Id>,
    /// What to ask the page before with, as `?before=`. `None` on the first.
    pub(crate) before: Option<Id>,
}

/// A comment with what was replied to it.
#[derive(Debug)]
pub struct Thread<'a> {
    /// As the reader is shown it.
    pub(crate) comment: Cow<'a, Comment>,
    /// Its level on the page, from 0.
    pub(crate) depth: usize,
    pub(crate) replies: Replies<'a>,
}

/// What answers one post or one comment.
#[derive(Debug, Default)]
pub struct Replies<'a> {
    pub(crate) shown: Vec<Thread<'a>>,
    /// The answers that this page has no room for.
    pub(crate) left: Vec<Id>,
    /// How many comments those are, with all that is below them.
    pub(crate) count: usize,
    /// Whether they are left out because they are too deep, so that the page of
    /// the comment above has them.
    pub(crate) deep: bool,
}

/// How much of a post or a comment a reader is shown.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Shown {
    /// All of it.
    Whole,
    /// Only that its author deleted it.
    Deleted,
    /// Only that a moderator removed it.
    Removed,
    /// Nothing: it is in a community that the reader cannot see.
    Nothing,
}

/// What a page shows.
#[derive(Debug)]
pub enum View<'a> {
    /// `/`, `/r/NAME`, each with `/hot`, `/new` or `/top` too.
    Posts {
        place: Place<'a>,
        sort: Sort,
        list: Listing<'a>,
    },
    /// `/r/NAME/comments/ID`, and with `/SLUG/ID` one comment and its replies
    /// alone.
    Comments {
        /// As the reader is shown it.
        post: Box<Cow<'a, Post>>,
        sort: CommentSort,
        threads: Replies<'a>,
        /// Whether that is one comment alone.
        only: bool,
    },
    /// `/user/NAME`: posts and comments, newest first, and with `/submitted`,
    /// `/comments`, and for the account itself `/saved`, `/hidden`, `/upvoted`
    /// or `/downvoted`, a part of them.
    User {
        user: &'a User,
        part: UserPart,
        list: Listing<'a>,
    },
    /// `/subreddits`: the largest first.
    Communities { list: Listing<'a> },
    /// `/message/inbox`: messages to the reader, and replies to what the
    /// reader wrote, newest first.
    Inbox { list: Listing<'a> },
    /// `/message/sent`: messages of the reader, newest first.
    Sent { list: Listing<'a> },
    /// The rest of `/message/`: a part of what the inbox has.
    Mail {
        title: &'static str,
        list: Listing<'a>,
    },
    /// `/comments` and `/r/NAME/comments`: the newest comments.
    Latest { list: Listing<'a> },
    /// `/search?q=`, and `/r/NAME/search`: what has every word of `q`.
    Search { list: Listing<'a> },
    /// `/r/NAME/about/modqueue`: what was reported, for its moderators, and
    /// `/r/NAME/about/spam`: what they removed.
    Queue {
        community: &'a Community,
        list: Listing<'a>,
    },
}

/// A part of what an account wrote or marked.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum UserPart {
    Overview,
    Submitted,
    Comments,
    Saved,
    Hidden,
    Upvoted,
    Downvoted,
}

impl UserPart {
    /// All of them, each with its name in a path.
    pub(crate) const ALL: [(Self, &str); 7] = [
        (Self::Overview, "overview"),
        (Self::Submitted, "submitted"),
        (Self::Comments, "comments"),
        (Self::Saved, "saved"),
        (Self::Hidden, "hidden"),
        (Self::Upvoted, "upvoted"),
        (Self::Downvoted, "downvoted"),
    ];

    fn read(name: &str) -> Option<Self> {
        named_in(&Self::ALL, name)
    }

    /// Whether only the account itself sees it.
    pub(crate) const fn is_private(self) -> bool {
        !matches!(self, Self::Overview | Self::Submitted | Self::Comments)
    }
}

impl Reddit {
    /// What `reader` finds at `url` at the time `now`.
    #[expect(clippy::too_many_lines, reason = "one arm for each path")]
    pub(crate) fn view<'a>(
        &'a self,
        reader: &str,
        now: i64,
        url: &Url,
    ) -> Result<View<'a>, Mistake> {
        let query = &url.query;
        let feed = |place, sort: Sort| {
            let mut posts = self.feed(reader, &place, sort);
            if sort.has_span() {
                let since = since(now, query)?;
                posts.retain(|post| post.created >= since);
            }
            let list = listing(posts.into_iter().map(Thing::Post).collect(), query)?;
            Ok(View::Posts { place, sort, list })
        };
        let mail = |title, chosen: fn(&Self, &User, Thing<'_>) -> bool| {
            let user = self.itself(reader)?;
            let mut list = self.inbox(user);
            list.retain(|&thing| chosen(self, user, thing));
            let list = listing(list, query)?;
            Ok(View::Mail { title, list })
        };
        let communities = |communities: Vec<&'a Community>| {
            let communities = communities.into_iter().map(Thing::Community);
            let list = listing(communities.collect(), query)?;
            Ok(View::Communities { list })
        };
        let search = |kind: &str, inside: Option<&str>| {
            let mut query = query.clone();
            for (name, value) in [("type", Some(kind)), ("sr", inside)] {
                if let Some(value) = value.filter(|value| !value.is_empty()) {
                    query.0.insert(name.to_owned(), value.to_owned());
                }
            }
            let list = listing(self.search(reader, now, &query)?, &query)?;
            Ok(View::Search { list })
        };
        let parts = url.parts();
        match parts[..] {
            [] => feed(Place::Front, Sort::Hot),
            ["r", name] => feed(self.place(reader, name)?, Sort::Hot),
            ["comments"] => self.latest(reader, &Place::All, query),
            ["r", name, "comments"] => self.latest(reader, &self.place(reader, name)?, query),
            ["comments", post] | ["r", _, "comments", post] | ["r", _, "comments", post, _] => {
                self.discussion(reader, post, None, query)
            }
            ["comments", post, _] => self.discussion(reader, post, None, query),
            ["comments", post, _, comment] | ["r", _, "comments", post, _, comment] => {
                self.discussion(reader, post, Some(comment), query)
            }
            ["user" | "u", name] => self.wrote(reader, now, name, UserPart::Overview, query),
            ["user" | "u", name, part] if let Some(part) = UserPart::read(part) => {
                self.wrote(reader, now, name, part, query)
            }
            ["r", name, "about", part @ ("modqueue" | "reports" | "spam")] => {
                let community = self.moderated_by(reader, name, Permit::Posts)?;
                let list = match part {
                    "spam" => self.removed(community),
                    _ => self.reported(community),
                };
                let list = listing(list, query)?;
                Ok(View::Queue { community, list })
            }
            ["subreddits"] | ["subreddits", "popular" | "default"] => {
                communities(self.largest(reader))
            }
            ["subreddits", "new"] => {
                let mut newest = self.largest(reader);
                newest.sort_by_key(|community| Reverse((community.created, community.id)));
                communities(newest)
            }
            ["subreddits", "mine"] | ["subreddits", "mine", "subscriber"] => {
                self.itself(reader)?;
                let mut mine = self.largest(reader);
                mine.retain(|community| community.members.contains(reader));
                communities(mine)
            }
            ["subreddits", "mine", "contributor"] => {
                self.itself(reader)?;
                let mut mine = self.largest(reader);
                mine.retain(|community| community.contributors.contains(reader));
                communities(mine)
            }
            ["subreddits", "mine", "moderator"] => {
                self.itself(reader)?;
                let mut mine = self.largest(reader);
                mine.retain(|community| community.is_moderator(reader));
                communities(mine)
            }
            ["subreddits", "search"] => search("communities", None),
            ["users", "search"] => search("people", None),
            ["message", "inbox"] => {
                let list = listing(self.inbox(self.itself(reader)?), query)?;
                Ok(View::Inbox { list })
            }
            ["message", "sent"] => {
                self.itself(reader)?;
                let messages = self.messages.iter();
                let messages = messages.filter(|its| its.from == reader && !its.is_note());
                let list = listing(newest(messages.map(Thing::Message).collect()), query)?;
                Ok(View::Sent { list })
            }
            ["message", "unread"] => {
                mail("Unread", |_, user, thing| user.unread.contains(&thing.id()))
            }
            ["message", "messages"] => {
                mail("Messages", |_, _, thing| matches!(thing, Thing::Message(_)))
            }
            ["message", "comments"] => mail("Comment Replies", |site, user, thing| {
                let own = |parent| site.author(parent) == Some(&*user.name);
                matches!(thing, Thing::Comment(c)
                        if matches!(c.parent, Id::Comment(_)) && own(c.parent))
            }),
            ["message", "selfreply"] => mail("Post Replies", |site, user, thing| {
                let own = |parent| site.author(parent) == Some(&*user.name);
                matches!(thing, Thing::Comment(c)
                        if matches!(c.parent, Id::Post(_)) && own(c.parent))
            }),
            ["message", "mentions"] => {
                let user = self.itself(reader)?;
                let list = listing(self.mentions(user), query)?;
                Ok(View::Mail {
                    title: "Username Mentions",
                    list,
                })
            }
            ["search"] => search("", None),
            ["r", name, "search"] => {
                let place = self.place(reader, name)?;
                let inside = matches!(query.get("restrict_sr"), "1" | "true" | "on" | "True");
                match place {
                    Place::Community(community) if inside => search("", Some(&community.name)),
                    _ => search("", None),
                }
            }
            [sort] | ["r", _, sort] if let Some(sort) = Sort::read(sort) => match parts[..] {
                ["r", name, _] => feed(self.place(reader, name)?, sort),
                _ => feed(Place::Front, sort),
            },
            _ => Err(Mistake::missing(format!(
                "there is no page {}",
                url.shown()
            ))),
        }
    }

    /// The account `reader`, which must be one.
    pub(crate) fn itself(&self, reader: &str) -> Result<&User, Mistake> {
        if reader == GUEST {
            return Err(must_log_in());
        }
        self.user(reader)
    }

    /// The community `name`, when it lets its moderator `reader` do `permit`.
    pub(crate) fn moderated_by(
        &self,
        reader: &str,
        name: &str,
        permit: Permit,
    ) -> Result<&Community, Mistake> {
        let community = self.community(name)?;
        may(community, reader, permit)?;
        Ok(community)
    }

    /// The newest comments in `place` that `reader` is shown.
    fn latest(&self, reader: &str, place: &Place<'_>, query: &Form) -> Result<View<'_>, Mistake> {
        let comments = self.comments.iter().filter(|comment| {
            let post = self.post(comment.post);
            post.is_some_and(|post| place.has(&post.community))
                && self.shown(reader, comment.id) == Shown::Whole
        });
        let list = listing(newest(comments.map(Thing::Comment).collect()), query)?;
        Ok(View::Latest { list })
    }

    /// The `part` of what the account `name` wrote or marked.
    fn wrote(
        &self,
        reader: &str,
        now: i64,
        name: &str,
        part: UserPart,
        query: &Form,
    ) -> Result<View<'_>, Mistake> {
        let user = self.user(name)?;
        if part.is_private() && user.name != reader {
            let message = format!("only u/{} sees this", user.name);
            return Err(Mistake::forbidden(message));
        }
        let voted = |up: bool| {
            let posts = self
                .feed_of_all(reader)
                .filter(|post| post.votes.of(&user.name) == Some(up));
            newest(posts.map(Thing::Post).collect())
        };
        let kept = |ids: &[Id]| {
            let things = ids.iter().rev().filter_map(|&id| self.thing(id));
            let things = things.filter(|thing| self.shown(reader, thing.id()) == Shown::Whole);
            things.collect::<Vec<_>>()
        };
        let mut list = match part {
            UserPart::Overview => {
                let mut list = self.posts_by(reader, user);
                list.extend(self.comments_by(reader, user));
                newest(list)
            }
            UserPart::Submitted => newest(self.posts_by(reader, user)),
            UserPart::Comments => newest(self.comments_by(reader, user)),
            UserPart::Saved => kept(&user.saved),
            UserPart::Hidden => kept(&user.hidden),
            UserPart::Upvoted => voted(true),
            UserPart::Downvoted => voted(false),
        };
        if let Some(sort) = Sort::read(query.get("sort")).filter(|_| !part.is_private()) {
            if sort.has_span() {
                let since = since(now, query)?;
                list.retain(|thing| thing.created() >= since);
            }
            list.sort_by(|a, b| match (self.votes(a.id()), self.votes(b.id())) {
                (Some(first), Some(second)) => {
                    sort.order((first, a.created()), (second, b.created()))
                }
                _ => Ordering::Equal,
            });
        }
        let list = listing(list, query)?;
        Ok(View::User { user, part, list })
    }

    /// The thing that `id` names.
    pub(crate) fn thing(&self, id: Id) -> Option<Thing<'_>> {
        match id {
            Id::Post(_) => self.post(id).map(Thing::Post),
            Id::Comment(_) => self.comment(id).map(Thing::Comment),
            Id::Message(_) => self.message(id).map(Thing::Message),
            Id::Conversation(_) => None,
            Id::Community(place) => self.communities.get(place).map(Thing::Community),
            Id::User(place) => self.users.get(place).map(Thing::User),
        }
    }

    /// The comments of others that name `user`, the newest first.
    fn mentions(&self, user: &User) -> Vec<Thing<'_>> {
        let comments = self.comments.iter().filter(|comment| {
            comment.mentions.contains(&user.name)
                && self.shown(&user.name, comment.id) == Shown::Whole
        });
        newest(comments.map(Thing::Comment).collect())
    }

    /// How much of the post or comment `id` the account `reader` is shown. A
    /// moderator still sees what was removed. So does its author, who is not
    /// told.
    pub(crate) fn shown(&self, reader: &str, id: Id) -> Shown {
        let Some(changes) = self.changes(id) else {
            return Shown::Whole;
        };
        let place = self.post_of(id).map(|post| &post.community);
        let closed = place.is_some_and(|place| self.open_to(reader, place).is_err());
        if closed && self.author(id) != Some(reader) {
            Shown::Nothing
        } else if changes.deleted {
            Shown::Deleted
        } else if changes.removed && self.author(id) != Some(reader) && !self.moderates(reader, id)
        {
            Shown::Removed
        } else {
            Shown::Whole
        }
    }

    /// `post` as `reader` is shown it. Its title always stays.
    pub(crate) fn post_for<'a>(&self, reader: &str, post: &'a Post) -> Cow<'a, Post> {
        let (author, text) = match self.shown(reader, post.id) {
            Shown::Whole => return Cow::Borrowed(post),
            Shown::Deleted | Shown::Nothing => (DELETED, "[deleted]"),
            Shown::Removed => (&*post.author, "[removed]"),
        };
        Cow::Owned(Post {
            author: author.to_owned(),
            content: Content::Text(text.to_owned()),
            ..post.clone()
        })
    }

    /// `comment` as `reader` is shown it.
    pub(crate) fn comment_for<'a>(&self, reader: &str, comment: &'a Comment) -> Cow<'a, Comment> {
        let text = match self.shown(reader, comment.id) {
            Shown::Whole => return Cow::Borrowed(comment),
            Shown::Deleted | Shown::Nothing => "[deleted]",
            Shown::Removed => "[removed]",
        };
        Cow::Owned(Comment {
            author: DELETED.to_owned(),
            text: text.to_owned(),
            ..comment.clone()
        })
    }

    /// The posts of `user` that `reader` is shown.
    pub(crate) fn posts_by(&self, reader: &str, user: &User) -> Vec<Thing<'_>> {
        let posts = self.posts.iter().filter(|post| post.author == user.name);
        let posts = posts.filter(|post| self.shown(reader, post.id) == Shown::Whole);
        posts.map(Thing::Post).collect()
    }

    /// The comments of `user` that `reader` is shown.
    pub(crate) fn comments_by(&self, reader: &str, user: &User) -> Vec<Thing<'_>> {
        let comments = self.comments.iter().filter(|c| c.author == user.name);
        let comments = comments.filter(|c| self.shown(reader, c.id) == Shown::Whole);
        comments.map(Thing::Comment).collect()
    }

    fn place(&self, reader: &str, name: &str) -> Result<Place<'_>, Mistake> {
        if name.eq_ignore_ascii_case("all") {
            return Ok(Place::All);
        }
        if name.eq_ignore_ascii_case("popular") {
            return Ok(Place::Popular);
        }
        if name.contains('+') {
            let names = name.split('+').filter(|name| !name.is_empty());
            let communities = names.map(|name| self.open_to(reader, name));
            return communities.collect::<Result<_, _>>().map(Place::Several);
        }
        self.open_to(reader, name).map(Place::Community)
    }

    /// The posts of `place` for `reader`, in the order `sort`. No feed has what
    /// was deleted or removed, or what `reader` hid.
    #[must_use]
    pub fn feed(&self, reader: &str, place: &Place<'_>, sort: Sort) -> Vec<&Post> {
        let joined = self
            .communities
            .iter()
            .filter(|c| c.members.contains(reader));
        let joined: BTreeSet<_> = joined.map(|c| c.name.as_str()).collect();
        let hidden = self.user(reader).map_or(&[][..], |user| &user.hidden);
        let posts = self
            .feed_of_all(reader)
            .filter(|post| !hidden.contains(&post.id));
        let posts = posts.filter(|post| match place {
            Place::Front => joined.is_empty() || joined.contains(post.community.as_str()),
            place => place.has(&post.community),
        });
        let mut posts: Vec<_> = posts.collect();
        let first =
            |post: &Post| post.pinned && sort == Sort::Hot && matches!(place, Place::Community(_));
        posts.sort_by(|a, b| {
            let order = sort.order((&a.votes, a.created), (&b.votes, b.created));
            let order = first(b).cmp(&first(a)).then(order);
            order.then((b.created, b.id).cmp(&(a.created, a.id)))
        });
        posts
    }

    /// The posts that are neither deleted nor removed, where `reader` can see
    /// them.
    fn feed_of_all(&self, reader: &str) -> impl Iterator<Item = &Post> {
        let open = self.largest(reader).into_iter();
        let open: BTreeSet<_> = open.map(|community| community.name.as_str()).collect();
        let posts = self.posts.iter();
        posts
            .filter(|post| !post.changes.deleted && !post.changes.removed)
            .filter(move |post| open.contains(post.community.as_str()))
    }

    /// What `user` was sent, the newest first: private messages, replies to its
    /// posts and comments, and comments that name it.
    #[must_use]
    pub fn inbox(&self, user: &User) -> Vec<Thing<'_>> {
        let name = user.name.as_str();
        let messages = self
            .messages
            .iter()
            .filter(|message| message.to.as_deref() == Some(name));
        let replies = self
            .comments
            .iter()
            .filter(|comment| {
                let answers = comment.author != name && self.author(comment.parent) == Some(name);
                answers || comment.mentions.contains(name)
            })
            .filter(|comment| self.shown(name, comment.id) == Shown::Whole);
        let messages = messages.map(Thing::Message);
        newest(messages.chain(replies.map(Thing::Comment)).collect())
    }

    /// What was reported in `community` and has not been looked at, the newest
    /// first.
    #[must_use]
    pub fn reported(&self, community: &Community) -> Vec<Thing<'_>> {
        self.changed(community, |c| !c.reports.is_empty() && !c.removed)
    }

    /// What the moderators of `community` removed, the newest first.
    #[must_use]
    pub fn removed(&self, community: &Community) -> Vec<Thing<'_>> {
        self.changed(community, |changes| changes.removed)
    }

    /// What is in `community` with such changes, but for what is deleted.
    fn changed(&self, community: &Community, such: fn(&Changes) -> bool) -> Vec<Thing<'_>> {
        let such = |changes: &Changes| !changes.deleted && such(changes);
        let inside = |post: &Post| post.community == community.name;
        let posts = self
            .posts
            .iter()
            .filter(|post| such(&post.changes) && inside(post));
        let comments = self.comments.iter().filter(|comment| {
            such(&comment.changes) && self.post(comment.post).is_some_and(inside)
        });
        newest(
            posts
                .map(Thing::Post)
                .chain(comments.map(Thing::Comment))
                .collect(),
        )
    }

    /// Whether `thing` came to the inbox of `user` since it last read it.
    pub(crate) fn is_new(user: &User, thing: Thing<'_>) -> bool {
        user.unread.contains(&thing.id())
    }

    /// How much in the inbox of `reader` is new.
    pub(crate) fn unread(&self, reader: &str) -> usize {
        self.user(reader).map_or(0, |user| {
            let inbox = self.inbox(user).into_iter();
            inbox.filter(|&thing| Self::is_new(user, thing)).count()
        })
    }

    /// The community that a search with `query` stays in. Other communities and
    /// accounts are in none.
    pub(crate) fn scope(&self, query: &Form) -> Option<&Community> {
        let inside = !matches!(query.get("type"), "communities" | "people");
        inside
            .then(|| self.community(query.get("sr")).ok())
            .flatten()
    }

    /// What has every word of the field `q` of `query`: posts, the most liked
    /// first, or with `type` communities, comments or people.
    fn search(&self, reader: &str, now: i64, query: &Form) -> Result<Vec<Thing<'_>>, Mistake> {
        let since = since(now, query)?;
        let words = query.get("q").split_whitespace();
        let words: Vec<_> = words.map(str::to_lowercase).collect();
        // A word is found where a word begins, and in a name anywhere.
        let found = |name: &str, texts: &[&str]| {
            let name = name.to_lowercase();
            let text = texts.join("\n").to_lowercase();
            let begins = |word: &String| {
                let mut places = text.match_indices(word.as_str());
                places.any(|(at, _)| !text[..at].ends_with(char::is_alphanumeric))
            };
            let all = words.iter().all(|word| name.contains(word) || begins(word));
            !words.is_empty() && all
        };
        let place = self.scope(query).map_or(Place::All, Place::Community);
        Ok(match query.get("type") {
            "communities" | "sr" => {
                let communities = self.largest(reader).into_iter();
                let communities =
                    communities.filter(|c| found(&c.name, &[&c.title, &c.public_description]));
                communities.map(Thing::Community).collect()
            }
            "people" | "user" => {
                let users = self.users.iter().filter(|user| found(&user.name, &[]));
                users.map(Thing::User).collect()
            }
            "comments" => {
                let comments = self.comments.iter().filter(|comment| {
                    let post = self.post(comment.post);
                    let inside = post.is_some_and(|post| place.has(&post.community));
                    let shown = self.shown(reader, comment.id) == Shown::Whole;
                    let shown = shown && comment.created >= since;
                    inside && shown && found("", &[&comment.text])
                });
                newest(comments.map(Thing::Comment).collect())
            }
            _ => {
                let sort = Sort::read(query.get("sort")).unwrap_or(Sort::Top);
                let posts = self.feed(reader, &place, sort).into_iter();
                let posts = posts.filter(|post| {
                    if post.created < since {
                        return false;
                    }
                    let text = match &post.content {
                        Content::Text(text) | Content::Link(text) => text,
                        Content::Picture(_) => "",
                    };
                    found(&post.community, &[&post.title, text])
                });
                posts.map(Thing::Post).collect()
            }
        })
    }

    /// The communities that `reader` can see, the largest first.
    pub(crate) fn largest(&self, reader: &str) -> Vec<&Community> {
        let communities = self.communities.iter();
        let mut communities: Vec<_> = communities
            .filter(|community| self.open_to(reader, &community.name).is_ok())
            .collect();
        communities.sort_by_key(|community| Reverse(community.subscribers()));
        communities
    }

    /// The post whose id is `post`, with its comments, or with the comment
    /// `only` and its replies.
    fn discussion(
        &self,
        reader: &str,
        post: &str,
        only: Option<&str>,
        query: &Form,
    ) -> Result<View<'_>, Mistake> {
        let named = Id::read(&format!("t3_{post}"));
        let found = self.posts.iter().find(|found| Some(found.id) == named);
        let post = found.ok_or_else(|| not_there("there is no post", "t3_", post))?;
        self.open_to(reader, &post.community)?;
        let sort = match query.get("sort") {
            "" | "confidence" | "qa" | "random" | "live" => CommentSort::Best,
            name => named_in(&CommentSort::ALL, name)
                .ok_or_else(|| Mistake::bad("sort is best, top, new, controversial or old"))?,
        };

        let mut comments: Vec<_> = self.comments.iter().filter(|c| c.post == post.id).collect();
        let best = |comment: &Comment| confidence(comment.votes.ups(), comment.votes.downs());
        let divides = |comment: &Comment| controversy(comment.votes.ups(), comment.votes.downs());
        comments.sort_by(|a, b| {
            let order = match sort {
                CommentSort::Best => best(b).total_cmp(&best(a)),
                CommentSort::Top => b.votes.score().cmp(&a.votes.score()),
                CommentSort::New => (b.created, b.id).cmp(&(a.created, a.id)),
                CommentSort::Controversial => divides(b).total_cmp(&divides(a)),
                CommentSort::Old => Ordering::Equal,
            };
            order.then((a.created, a.id).cmp(&(b.created, b.id)))
        });
        let only = match only {
            None => None,
            Some(id) => {
                let named = Id::read(&format!("t1_{id}"));
                let found = comments.iter().copied().find(|c| Some(c.id) == named);
                Some(found.ok_or_else(|| not_there("this post has no comment", "t1_", id))?)
            }
        };
        // A deleted comment stays only for what answers it. An answer has a
        // later place than what it answers, so the last are looked at first.
        let mut answered = BTreeSet::new();
        let stays = |comment: &Comment, answered: &BTreeSet<Id>| {
            !comment.changes.deleted || answered.contains(&comment.id)
        };
        for comment in self.comments.iter().rev().filter(|c| c.post == post.id) {
            if stays(comment, &answered) {
                answered.insert(comment.parent);
            }
        }
        comments.retain(|comment| stays(comment, &answered));
        let mut replies: BTreeMap<Id, Vec<&Comment>> = BTreeMap::new();
        for comment in comments {
            replies.entry(comment.parent).or_default().push(comment);
        }
        if let Some(comment) = only {
            replies.insert(post.id, vec![comment]);
        }
        let number = |name: &str| query.get(name).parse::<usize>().ok();
        let levels = number("depth").filter(|&depth| depth > 0);
        let limit = number("limit").filter(|&limit| limit > 0);
        let tree = Tree {
            levels: levels.map_or(DEPTH, |depth| depth.min(DEPTH)),
            room: limit.map(|limit| first_of(limit, post.id, &replies)),
            replies,
        };
        let threads = tree.below(post.id, 0, &|comment| self.comment_for(reader, comment));
        Ok(View::Comments {
            post: Box::new(self.post_for(reader, post)),
            sort,
            threads,
            only: only.is_some(),
        })
    }
}

/// That a path has an `id` that is `not` there. Lists have ids only with
/// their prefix, and paths have them without.
fn not_there(not: &str, prefix: &str, id: &str) -> Mistake {
    Mistake::missing(match id.strip_prefix(prefix) {
        Some(bare) => format!("{not} {id}: a path has an id without its {prefix}, like {bare}"),
        None => format!("{not} {id}"),
    })
}

/// `things` with the newest first.
pub fn newest(mut things: Vec<Thing<'_>>) -> Vec<Thing<'_>> {
    things.sort_by_key(|thing| Reverse((thing.created(), thing.id())));
    things
}

/// Since when a list has things, as the field `t` of its `query` says.
fn since(now: i64, query: &Form) -> Result<i64, Mistake> {
    let chosen = query.get("t");
    let chosen = if chosen == "all" { "" } else { chosen };
    let span = SPANS.iter().find(|(value, ..)| *value == chosen);
    let &(.., seconds) =
        span.ok_or_else(|| Mistake::bad("t is hour, day, week, month, year or all"))?;
    Ok(now.saturating_sub(seconds))
}

/// How many things a page of a list has when `query` asks for it.
pub fn page_size(query: &Form) -> usize {
    query.get("limit").parse().unwrap_or(25).clamp(1, 100)
}

/// The page of `things` that `query` asks for with `limit`, and `after` or
/// `before`. As on Reddit, a limit that is none is as good as none.
pub fn listing<'a>(mut things: Vec<Thing<'a>>, query: &Form) -> Result<Listing<'a>, Mistake> {
    let limit = page_size(query);
    let place = |name: &str| {
        let named = query.get(name);
        if named.is_empty() {
            return Ok(None);
        }
        let id = Id::read(named);
        let place = things.iter().position(|thing| Some(thing.id()) == id);
        let place = place.ok_or_else(|| {
            Mistake::bad(format!(
                "nothing in this list is named {named}, as {name} says"
            ))
        });
        place.map(Some)
    };
    let (start, end) = match (place("after")?, place("before")?) {
        (Some(after), _) => (after + 1, things.len().min(after + 1 + limit)),
        (None, Some(before)) => (before.saturating_sub(limit), before),
        (None, None) => (0, things.len().min(limit)),
    };
    let more = end < things.len();
    things.truncate(end);
    things.drain(..start);
    Ok(Listing {
        after: things.last().filter(|_| more).map(|thing| thing.id()),
        before: things.first().filter(|_| start > 0).map(|thing| thing.id()),
        things,
    })
}

/// The comments of a page.
struct Tree<'a> {
    /// What answers each post and comment, in order.
    replies: BTreeMap<Id, Vec<&'a Comment>>,
    /// How many levels of them the page has.
    levels: usize,
    /// Those that the page has room for. `None` when for all.
    room: Option<BTreeSet<Id>>,
}

impl<'a> Tree<'a> {
    /// What answers `id`, at the level `depth`, each as `as_shown` has it.
    fn below(
        &self,
        id: Id,
        depth: usize,
        as_shown: &impl Fn(&'a Comment) -> Cow<'a, Comment>,
    ) -> Replies<'a> {
        let all = self.replies.get(&id).map_or(&[][..], Vec::as_slice);
        let deep = depth >= self.levels;
        let fits = |comment: &&&Comment| {
            !deep
                && self
                    .room
                    .as_ref()
                    .is_none_or(|room| room.contains(&comment.id))
        };
        let left: Vec<_> = all.iter().filter(|c| !fits(c)).map(|c| c.id).collect();
        let shown = all.iter().filter(fits).map(|comment| Thread {
            comment: as_shown(comment),
            depth,
            replies: self.below(comment.id, depth + 1, as_shown),
        });
        Replies {
            shown: shown.collect(),
            count: left.iter().map(|&id| self.size(id)).sum(),
            left,
            deep,
        }
    }

    /// How many comments `id` is with all that is below it.
    fn size(&self, id: Id) -> usize {
        let below = self.replies.get(&id).into_iter().flatten();
        1 + below.map(|comment| self.size(comment.id)).sum::<usize>()
    }
}

/// The first `limit` comments below `post`: every level before the next.
fn first_of(limit: usize, post: Id, replies: &BTreeMap<Id, Vec<&Comment>>) -> BTreeSet<Id> {
    let mut found = BTreeSet::new();
    let mut level = vec![post];
    while !level.is_empty() && found.len() < limit {
        let below = level.iter().filter_map(|id| replies.get(id)).flatten();
        level = below.map(|comment| comment.id).collect();
        level.truncate(limit - found.len());
        found.extend(&level);
    }
    found
}
