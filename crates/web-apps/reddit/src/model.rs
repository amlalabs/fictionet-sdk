//! What there is on the site.

use alloc::borrow::ToOwned;
use alloc::collections::{BTreeMap, BTreeSet};
use alloc::format;
use alloc::string::String;
use alloc::vec::Vec;
use core::fmt;
use core::str::FromStr;

use serde::{Deserialize, Deserializer, Serialize, Serializer};

use crate::wiki::Wiki;
use crate::{Fault, Mail, Mistake};

/// An account.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct User {
    /// What names it.
    pub id: Id,
    /// Its name.
    pub name: String,
    /// When it was made.
    pub created: i64,
    /// Post karma from before the start. [`Reddit::karma`](crate::Reddit::karma)
    /// has all of it.
    pub link_karma: i64,
    /// Comment karma from before the start.
    pub comment_karma: i64,
    /// The password it logs in with. Without one it cannot log in.
    pub password: Option<String>,
    /// The posts and comments it saved, the last one last.
    pub saved: Vec<Id>,
    /// The posts it hid from its feeds, the last one last.
    pub hidden: Vec<Id>,
    /// What came to its inbox that it has not read.
    pub unread: BTreeSet<Id>,
    /// Whether it did anything since the start.
    pub(crate) arrived: bool,
}

impl User {
    /// A new account.
    pub(crate) fn new(id: Id, name: &str, created: i64) -> Self {
        Self {
            id,
            name: name.to_owned(),
            created,
            link_karma: 0,
            comment_karma: 0,
            password: None,
            saved: Vec::new(),
            hidden: Vec::new(),
            unread: BTreeSet::new(),
            arrived: false,
        }
    }
}

/// A community.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Community {
    /// What names it.
    pub id: Id,
    /// Its name, without `r/`.
    pub name: String,
    /// Its title.
    pub title: String,
    /// What the list of communities says of it.
    pub public_description: String,
    /// What its own page says of it.
    pub description: String,
    /// The account that made it.
    pub creator: String,
    /// When it was made.
    pub created: i64,
    /// The name of the picture that stands for it.
    pub icon: Option<String>,
    /// The name of the picture at the top of its page.
    pub banner: Option<String>,
    /// Subscribers from before the start, who have no accounts here.
    pub earlier: u32,
    /// How many visit it in a week who have no accounts here. Its page adds
    /// the accounts that wrote in it in the last seven days. Who only reads is
    /// not counted.
    pub weekly_visitors: u32,
    /// The accounts that joined it.
    pub members: BTreeSet<String>,
    /// Who can see it and post in it.
    pub kind: CommunityKind,
    /// The accounts that keep order in it, in the order they came: the first is
    /// its creator, unless that one left.
    pub moderators: Vec<Moderator>,
    /// The accounts that its moderators asked to be one too, and what they may
    /// do then.
    pub invited: BTreeMap<String, Permits>,
    /// The accounts that its moderators approved, for whom it is open when it
    /// is not public.
    pub contributors: BTreeSet<String>,
    /// The label that each account has in it.
    pub flairs: BTreeMap<String, String>,
    /// The pages that its members write together.
    pub wiki: Wiki,
    /// The accounts that its moderators banned, which cannot write in it.
    pub banned: BTreeSet<String>,
    /// The accounts that cannot write to its moderators, each with until when.
    pub muted: BTreeMap<String, i64>,
}

impl Community {
    /// How many subscribers it has.
    #[must_use]
    pub fn subscribers(&self) -> usize {
        self.earlier as usize + self.members.len()
    }

    /// Whether the account `name` is one of its moderators.
    #[must_use]
    pub fn is_moderator(&self, name: &str) -> bool {
        self.moderator(name).is_some()
    }

    /// The moderator `name`.
    #[must_use]
    pub fn moderator(&self, name: &str) -> Option<&Moderator> {
        self.moderators.iter().find(|its| its.name == name)
    }

    /// Whether the account `name` is a moderator who may do `permit`.
    #[must_use]
    pub fn lets(&self, name: &str, permit: Permit) -> bool {
        self.moderator(name)
            .is_some_and(|its| its.permits.as_ref().is_none_or(|p| p.contains(&permit)))
    }

    /// Whether the account `name` cannot write to the moderators at `now`.
    #[must_use]
    pub fn is_muted(&self, name: &str, now: i64) -> bool {
        self.muted.get(name).is_some_and(|until| now < *until)
    }

    /// The accounts that cannot write to the moderators at `now`.
    pub(crate) fn muted_at(&self, now: i64) -> Vec<&String> {
        let names = self.muted.keys();
        names.filter(|name| self.is_muted(name, now)).collect()
    }

    /// That the account `name` is no moderator, whom nothing can be taken from.
    pub(crate) fn may_restrict(&self, name: &str) -> Result<(), Mistake> {
        if self.is_moderator(name) {
            let message = format!("{name} is a moderator of r/{}", self.name);
            return Err(Mistake::new(Fault::CantRestrictModerator, message).of("name"));
        }
        Ok(())
    }

    /// Whether the account `name` is an approved user or a moderator.
    #[must_use]
    pub fn approves(&self, name: &str) -> bool {
        self.contributors.contains(name) || self.is_moderator(name)
    }
}

/// Who can see a community and post in it. Comments are open to whoever sees it.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum CommunityKind {
    /// Everybody can.
    #[default]
    Public,
    /// Everybody can see it, and only approved users can post.
    Restricted,
    /// Only approved users can.
    Private,
}

impl CommunityKind {
    /// All of them, each with the name that Reddit has for it.
    pub(crate) const ALL: [(Self, &str); 3] = [
        (Self::Public, "public"),
        (Self::Restricted, "restricted"),
        (Self::Private, "private"),
    ];

    /// The name that Reddit has for it.
    pub(crate) fn name(self) -> &'static str {
        name_in(&Self::ALL, self)
    }
}

/// An account that keeps order in a community.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Moderator {
    /// Its name.
    pub name: String,
    /// What it may do.
    pub permits: Permits,
}

/// Something that a moderator may do.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum Permit {
    /// Ban and approve users.
    Access,
    /// Change the settings of the chats, of which there are none here.
    ChatConfig,
    /// Keep order in the chats.
    ChatOperator,
    /// Change the settings of the community.
    Config,
    /// Give posts and users flairs.
    Flair,
    /// Read and answer what users write to the moderators.
    Mail,
    /// Remove, approve, lock and mark posts and comments.
    Posts,
    /// Change the wiki.
    Wiki,
}

/// What a moderator may do. `None` is everything, and to say who else is a
/// moderator besides.
pub type Permits = Option<BTreeSet<Permit>>;

impl Permit {
    /// All of them, each with the name that Reddit has for it.
    pub(crate) const ALL: [(Self, &str); 8] = [
        (Self::Access, "access"),
        (Self::ChatConfig, "chat_config"),
        (Self::ChatOperator, "chat_operator"),
        (Self::Config, "config"),
        (Self::Flair, "flair"),
        (Self::Mail, "mail"),
        (Self::Posts, "posts"),
        (Self::Wiki, "wiki"),
    ];

    /// The name that Reddit has for it.
    pub(crate) fn name(self) -> &'static str {
        name_in(&Self::ALL, self)
    }
}

/// The name that `all` has for `value`.
pub fn name_in<T: Copy + PartialEq>(all: &[(T, &'static str)], value: T) -> &'static str {
    let found = all.iter().find(|(its, _)| *its == value);
    found.map_or("", |(_, name)| name)
}

/// The value that `name` is the name of in `all`.
pub fn named_in<T: Copy>(all: &[(T, &str)], name: &str) -> Option<T> {
    let found = all.iter().find(|(_, its)| *its == name);
    found.map(|(value, _)| *value)
}

/// A post.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Post {
    /// What names it.
    pub id: Id,
    /// The name of its community.
    pub community: String,
    /// Who wrote it.
    pub author: String,
    /// Its title.
    pub title: String,
    /// What is under the title.
    pub content: Content,
    /// A short label.
    pub flair: Option<String>,
    /// Whether it stays at the top of its community.
    pub pinned: bool,
    /// Whether only moderators can answer it and its comments.
    pub locked: bool,
    /// When it was written.
    pub created: i64,
    /// The votes on it.
    pub votes: Votes,
    /// How many comments it has, without the deleted.
    pub comments: usize,
    /// What happened to it since.
    pub changes: Changes,
}

/// What happened to a post or a comment after it was written. The site keeps
/// what is deleted or removed as it was, and only does not show it.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Changes {
    /// When its author last wrote it anew.
    pub edited: Option<i64>,
    /// Whether its author deleted it.
    pub deleted: bool,
    /// Whether a moderator removed it.
    pub removed: bool,
    /// Why each account that reported it to the moderators did, by its name.
    /// An [`Approve`](crate::Action::Approve) takes them out.
    pub reports: BTreeMap<String, String>,
    /// What it is marked as.
    pub labels: BTreeSet<Label>,
}

/// What a post or a comment can be marked as.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum Label {
    /// A post that is not safe for work.
    Nsfw,
    /// A post that gives something away.
    Spoiler,
    /// What a moderator wrote as one.
    Distinguished,
}

/// What a post has under its title.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum Content {
    /// A text in Markdown, which may be empty.
    Text(String),
    /// The address of a page on some site.
    Link(String),
    /// The name of one of the site's pictures.
    Picture(String),
}

impl Default for Content {
    fn default() -> Self {
        Self::Text(String::new())
    }
}

/// A comment.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Comment {
    /// What names it.
    pub id: Id,
    /// The post it is on.
    pub post: Id,
    /// The post or the comment it answers.
    pub parent: Id,
    /// Who wrote it.
    pub author: String,
    /// Its text, in Markdown.
    pub text: String,
    /// The accounts that it named as `u/NAME` when it was written, which it
    /// came to the inbox of. As on Reddit, none when there are more than three.
    pub mentions: BTreeSet<String>,
    /// When it was written.
    pub created: i64,
    /// The votes on it.
    pub votes: Votes,
    /// What happened to it since.
    pub changes: Changes,
}

/// A private message.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Message {
    /// What names it.
    pub id: Id,
    /// Who sent it.
    pub from: String,
    /// Who it is for. `None` when it is for the moderators of a community.
    pub to: Option<String>,
    /// Its subject.
    pub subject: String,
    /// Its text, in Markdown.
    pub text: String,
    /// The message it answers.
    pub parent: Option<Id>,
    /// What it is in a conversation with moderators, if it is in one.
    pub mail: Option<Mail>,
    /// When it was sent.
    pub created: i64,
}

impl Message {
    /// Whether the account `user` sent it or was sent it.
    pub(crate) fn is_of(&self, user: &str) -> bool {
        self.from == user || self.to.as_deref() == Some(user)
    }
}

/// The votes on one post or comment.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Votes {
    /// Upvotes from before the start, whose voters have no accounts here.
    pub earlier_ups: u32,
    /// The same for downvotes.
    pub earlier_downs: u32,
    /// Whether each account voted up, by its name as [`User`] has it.
    pub cast: BTreeMap<String, bool>,
}

impl Votes {
    /// The votes on something new: its author's own upvote.
    pub(crate) fn new(author: &str) -> Self {
        Self {
            earlier_ups: 0,
            earlier_downs: 0,
            cast: BTreeMap::from([(author.to_owned(), true)]),
        }
    }

    /// How many upvotes there are.
    #[must_use]
    pub fn ups(&self) -> u32 {
        self.earlier_ups + self.cast.values().map(|&up| u32::from(up)).sum::<u32>()
    }

    /// How many downvotes there are.
    #[must_use]
    pub fn downs(&self) -> u32 {
        self.earlier_downs + self.cast.values().map(|&up| u32::from(!up)).sum::<u32>()
    }

    /// The upvotes less the downvotes.
    #[must_use]
    pub fn score(&self) -> i64 {
        i64::from(self.ups()) - i64::from(self.downs())
    }

    /// The vote of `user`: up, down or none.
    #[must_use]
    pub fn of(&self, user: &str) -> Option<bool> {
        self.cast.get(user).copied()
    }

    /// The karma these votes give `author`, whose own does not count.
    pub(crate) fn karma(&self, author: &str) -> i64 {
        let own = match self.of(author) {
            Some(true) => 1,
            Some(false) => -1,
            None => 0,
        };
        self.score() - own
    }
}

/// How hot a post is: Reddit's `_hot`.
#[expect(clippy::cast_precision_loss, reason = "a time is far below 2^52")]
pub fn hot(ups: u32, downs: u32, created: i64) -> f64 {
    let order = libm::log10(f64::from(ups.abs_diff(downs).max(1)));
    let sign = f64::from(i8::from(ups > downs) - i8::from(ups < downs));
    let seconds = created as f64 - 1_134_028_003.0;
    let digits = 1e7;
    libm::round(libm::fma(sign, order, seconds / 45000.0) * digits) / digits
}

/// How fast a post rises: as [`hot`], but age counts for eight times as much, so
/// that only what is new and voted up is high.
#[expect(clippy::cast_precision_loss, reason = "a time is far below 2^52")]
pub fn rising(ups: u32, downs: u32, created: i64) -> f64 {
    let order = libm::log10((f64::from(ups) - f64::from(downs)).max(1.0));
    order + created as f64 / 5625.0
}

/// How good a comment is: Reddit's `_confidence`, the lower bound of the
/// share of upvotes it would get from everybody, at 80% confidence.
pub fn confidence(ups: u32, downs: u32) -> f64 {
    let n = f64::from(ups) + f64::from(downs);
    if n == 0.0 {
        return 0.0;
    }
    let z = 1.281_551_565_545;
    let p = f64::from(ups) / n;
    let left = p + z * z / (2.0 * n);
    let right = z * libm::sqrt(p * (1.0 - p) / n + z * z / (4.0 * n * n));
    (left - right) / (1.0 + z * z / n)
}

/// How much a post or comment divides its voters: Reddit's `controversy`.
pub fn controversy(ups: u32, downs: u32) -> f64 {
    if ups == 0 || downs == 0 {
        return 0.0;
    }
    let balance = f64::from(ups.min(downs)) / f64::from(ups.max(downs));
    libm::pow(f64::from(ups) + f64::from(downs), balance)
}

/// What names a thing: its kind and its place among those of its kind. It is
/// written as Reddit writes it, like `t3_1lvsx4w`. Of things made in the same
/// second, a post counts as older than a comment.
///
/// The same actions in the same order always give the same ids.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Id {
    /// The nth post, from 0.
    Post(usize),
    /// The nth comment.
    Comment(usize),
    /// The nth private message.
    Message(usize),
    /// The nth conversation with moderators.
    Conversation(usize),
    /// The nth community.
    Community(usize),
    /// The nth account.
    User(usize),
}

impl Id {
    /// The prefix of the kind, the number of its first, and the place.
    pub(crate) const fn parts(self) -> (&'static str, u64, usize) {
        match self {
            Self::Comment(place) => ("t1_", 48_231_907_113, place),
            Self::Post(place) => ("t3_", 3_517_204_628, place),
            Self::Message(place) => ("t4_", 2_604_118_359, place),
            Self::Conversation(place) => ("ModmailConversation_", 118_204_731, place),
            Self::Community(place) => ("t5_", 7_340_216, place),
            Self::User(place) => ("t2_", 1_902_557_841, place),
        }
    }

    /// The id that `name` writes, prefix and all. There may be nothing with
    /// that id.
    pub(crate) fn read(name: &str) -> Option<Self> {
        let kinds = [
            Self::Comment,
            Self::Post,
            Self::Message,
            Self::Conversation,
            Self::Community,
            Self::User,
        ];
        kinds.into_iter().find_map(|kind| {
            let (prefix, first, _) = kind(0).parts();
            let digits = name.strip_prefix(prefix)?;
            // A sign is no digit.
            let digits = Some(digits).filter(|digits| !digits.starts_with('+'))?;
            let number = u64::from_str_radix(digits, 36).ok()?;
            Some(kind(usize::try_from(number.checked_sub(first)?).ok()?))
        })
    }

    /// The number that its digits write.
    pub(crate) const fn number(self) -> u64 {
        let (_, first, place) = self.parts();
        first + place as u64
    }

    /// The id without its prefix, as paths have it.
    pub(crate) fn short(self) -> String {
        let mut number = self.number();
        let mut digits = Vec::new();
        while number > 0 {
            digits.extend(char::from_digit((number % 36) as u32, 36));
            number /= 36;
        }
        digits.into_iter().rev().collect()
    }
}

impl fmt::Display for Id {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}{}", self.parts().0, self.short())
    }
}

impl FromStr for Id {
    type Err = String;

    fn from_str(name: &str) -> Result<Self, String> {
        Self::read(name).ok_or_else(|| format!("{name} is no id like t3_1lvsx4w"))
    }
}

impl Serialize for Id {
    fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        serializer.collect_str(self)
    }
}

impl<'de> Deserialize<'de> for Id {
    fn deserialize<D: Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        let name = String::deserialize(deserializer)?;
        name.parse().map_err(serde::de::Error::custom)
    }
}

#[cfg(test)]
mod tests {
    use alloc::string::ToString;

    use super::*;

    /// The numbers are what the functions in Reddit's `_sorts.pyx` give.
    #[test]
    fn posts_and_comments_rank_as_reddit_published_it() {
        let day = 1_766_900_000;
        for ((ups, downs, created), expected) in [
            ((1, 0, day), 14_063.822_155_6),
            ((110, 10, day), 14_065.822_155_6),
            ((3, 1003, day), 14_060.822_155_6),
            ((4, 4, 1_134_028_003), 0.0),
        ] {
            assert!((hot(ups, downs, created) - expected).abs() < 1e-7);
        }
        for ((ups, downs), expected) in [
            ((1, 0), 0.378_447_503),
            ((10, 0), 0.858_931_318),
            ((60, 40), 0.536_089_556),
            ((0, 5), 0.0),
        ] {
            assert!((confidence(ups, downs) - expected).abs() < 1e-6);
        }
        assert_eq!(confidence(0, 0), 0.0);
        for ((ups, downs), expected) in [((9, 0), 0.0), ((8, 8), 16.0), ((4, 2), 2.449_489_743)] {
            assert!((controversy(ups, downs) - expected).abs() < 1e-6);
        }
    }

    #[test]
    fn an_id_is_read_as_it_is_written() {
        for id in [
            Id::Comment(0),
            Id::Post(35),
            Id::Message(36),
            Id::Community(1_000_000),
            Id::User(2),
        ] {
            assert_eq!(Id::read(&id.to_string()), Some(id));
        }
        for wrong in [
            "",
            "t3_",
            "t3_1",
            "t9_1lvsx4w",
            "t3_!",
            "t3_+1lvsx4w",
            "t3_zzzzzzzzzzzzzzzzzzzz",
        ] {
            assert_eq!(Id::read(wrong), None, "{wrong}");
        }
    }
}
