//! Reading the site never creates an account, starts its clock or marks mail
//! read. These are the same lists and threads that the pages and API show.

use alloc::borrow::Cow;
use alloc::collections::VecDeque;
use alloc::format;
use alloc::string::String;
use alloc::vec::Vec;

use crate::find::{Shown, newest};
use crate::{
    CommentSort, Content, GUEST, Id, Listing, Mistake, Place, Post, Reddit, Replies, Sort, Thing,
};

/// The part of an ordered list to read. The default is its first 25 items.
#[derive(Clone, Copy, Debug)]
pub struct Page {
    /// How many to show, clamped to 1 through 100.
    pub limit: usize,
    /// Resume after this item.
    pub after: Option<Id>,
    /// End just before this item, unless `after` was given.
    pub before: Option<Id>,
}

impl Default for Page {
    fn default() -> Self {
        Self {
            limit: 25,
            after: None,
            before: None,
        }
    }
}

impl Page {
    /// Keep one extra item to tell whether there is another page.
    pub(crate) fn list<'a>(
        self,
        things: impl IntoIterator<Item = Thing<'a>>,
    ) -> Result<Listing<'a>, Mistake> {
        let limit = self.limit.clamp(1, 100);
        let mut items = things.into_iter();
        let mut before = self.before;
        let mut found = |thing: &Thing<'_>| {
            if Some(thing.id()) == before {
                before = None;
            }
        };
        let mut previous = false;
        let mut shown = VecDeque::new();
        if let Some(after) = self.after {
            if !items
                .by_ref()
                .inspect(&mut found)
                .any(|item| item.id() == after)
            {
                return Err(missing("after", &after));
            }
            previous = true;
        }
        let more = if let (None, Some(id)) = (self.after, self.before) {
            for item in items {
                if item.id() == id {
                    before = None;
                    break;
                }
                if shown.len() == limit {
                    shown.pop_front();
                    previous = true;
                }
                shown.push_back(item);
            }
            true
        } else {
            shown.extend(items.by_ref().take(limit));
            if self.before.is_some() {
                shown.iter().for_each(&mut found);
                if let Some(id) = before {
                    if !items.any(|item| item.id() == id) {
                        return Err(missing("before", &id));
                    }
                    before = None;
                    true
                } else {
                    items.next().is_some()
                }
            } else {
                items.next().is_some()
            }
        };
        if let Some(id) = before {
            return Err(missing("before", &id));
        }
        Ok(Listing {
            after: shown.back().filter(|_| more).map(|item| item.id()),
            before: shown.front().filter(|_| previous).map(|item| item.id()),
            things: shown.into(),
        })
    }
}

pub(crate) fn missing(name: &str, id: &impl core::fmt::Display) -> Mistake {
    Mistake::bad(format!(
        "nothing in this list is named {id}, as {name} says"
    ))
}

/// Where to search for words.
#[derive(Clone, Copy, Debug)]
pub enum Search<'a> {
    /// Match the title, text, link or community name of a post.
    Posts {
        /// Limit the search to this community, or search all.
        community: Option<&'a str>,
        /// How to rank matches.
        sort: Sort,
    },
    /// Match the text of a comment, newest first.
    Comments {
        /// Limit the search to this community, or search all.
        community: Option<&'a str>,
    },
    /// Match community names, titles and descriptions, largest first.
    Communities,
    /// Match account names, in account order.
    People,
}

/// A post and the replies visible to this reader.
#[derive(Debug)]
pub struct Discussion<'a> {
    /// With any deletion or removal applied.
    pub post: Cow<'a, Post>,
    /// The comments, in the requested order.
    pub threads: Replies<'a>,
}

/// A borrowed view of the site for one viewer at one instant.
#[derive(Clone, Copy, Debug)]
pub struct Reader<'a> {
    pub(crate) site: &'a Reddit,
    pub(crate) viewer: &'a str,
    pub(crate) now: i64,
}

impl Reddit {
    /// Read as an existing account, or as a guest with `None`. This never
    /// records an arrival. Use [`Reddit::act`] for that and for marking
    /// items read.
    ///
    /// # Errors
    ///
    /// The named account must exist.
    pub fn read_as(&self, viewer: Option<&str>, now: i64) -> Result<Reader<'_>, Mistake> {
        let viewer = match viewer {
            None => GUEST,
            Some(name) => &self.user(name)?.name,
        };
        Ok(Reader {
            site: self,
            viewer,
            now,
        })
    }
}

impl<'a> Reader<'a> {
    /// When this viewer sees `item` as created, including before the first arrival.
    #[must_use]
    pub fn created(self, item: Thing<'_>) -> i64 {
        self.site.date_at(self.now, item.created())
    }

    /// A page in feed order. `since`, if given, is an inclusive Unix time.
    ///
    /// # Errors
    ///
    /// A cursor must belong to this list.
    pub fn feed(
        self,
        place: &Place<'_>,
        sort: Sort,
        since: Option<i64>,
        page: Page,
    ) -> Result<Listing<'a>, Mistake> {
        let posts = self.site.ranked(self.viewer, place, sort).map(Thing::Post);
        page.list(posts.filter(|&thing| since.is_none_or(|time| self.created(thing) >= time)))
    }

    /// A page of messages, replies and mentions, newest first.
    ///
    /// # Errors
    ///
    /// An inbox belongs to an account. A cursor must belong to that inbox.
    pub fn inbox(self, page: Page) -> Result<Listing<'a>, Mistake> {
        let user = self.site.itself(self.viewer)?;
        page.list(self.site.inbox(user))
    }

    /// All words must match. `since` sets the earliest Unix time for posts
    /// or comments.
    ///
    /// # Errors
    ///
    /// A named community must be visible and cursors must name matches.
    pub fn search(
        self,
        text: &str,
        scope: Search<'_>,
        since: Option<i64>,
        page: Page,
    ) -> Result<Listing<'a>, Mistake> {
        let words: Vec<_> = text.split_whitespace().map(str::to_lowercase).collect();
        // A word is found where a word begins, and in a name anywhere.
        let found = |name: &str, texts: &[&str]| {
            let name = name.to_lowercase();
            let text = texts.join("\n").to_lowercase();
            let begins = |word: &String| {
                let mut places = text.match_indices(word.as_str());
                places.any(|(at, _)| !text[..at].ends_with(char::is_alphanumeric))
            };
            !words.is_empty() && words.iter().all(|word| name.contains(word) || begins(word))
        };
        let inside = |community: Option<&str>| {
            community
                .map(|name| self.site.open_to(self.viewer, name))
                .transpose()
                .map(|community| community.map_or(Place::All, Place::Community))
        };
        let recent = |thing| since.is_none_or(|time| self.created(thing) >= time);
        match scope {
            Search::Communities => {
                let groups = self.site.largest(self.viewer).into_iter();
                let groups = groups.filter(|c| found(&c.name, &[&c.title, &c.public_description]));
                page.list(groups.map(Thing::Community))
            }
            Search::People => {
                let users = self.site.users.iter().filter(|user| found(&user.name, &[]));
                page.list(users.map(Thing::User))
            }
            Search::Comments { community } => {
                let place = inside(community)?;
                let comments = self.site.comments.iter().filter(|comment| {
                    recent(Thing::Comment(comment))
                        && self
                            .site
                            .post(comment.post)
                            .is_some_and(|post| place.has(&post.community))
                        && self.site.shown(self.viewer, comment.id) == Shown::Whole
                        && found("", &[&comment.text])
                });
                page.list(newest(comments.map(Thing::Comment).collect()))
            }
            Search::Posts { community, sort } => {
                let place = inside(community)?;
                let posts = self.site.ranked(self.viewer, &place, sort).filter(|post| {
                    let text = match &post.content {
                        Content::Text(text) | Content::Link(text) => text,
                        Content::Picture(_) => "",
                    };
                    recent(Thing::Post(post)) && found(&post.community, &[&post.title, text])
                });
                page.list(posts.map(Thing::Post))
            }
        }
    }

    /// A whole discussion, or a subtree beginning at `only`. The limit
    /// counts comments breadth first. A depth of zero uses the usual ten.
    ///
    /// # Errors
    ///
    /// The post must be visible and the selected comment must belong to it.
    pub fn thread(
        self,
        post: Id,
        only: Option<Id>,
        sort: CommentSort,
        depth: usize,
        limit: Option<usize>,
    ) -> Result<Discussion<'a>, Mistake> {
        self.site
            .discussion(self.viewer, post, only, sort, depth, limit)
    }
}
