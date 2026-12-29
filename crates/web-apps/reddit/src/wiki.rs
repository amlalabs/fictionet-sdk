//! The wiki of a community: pages that several write together, with all that
//! was ever in them.

use alloc::borrow::ToOwned;
use alloc::collections::{BTreeMap, BTreeSet};
use alloc::format;
use alloc::string::String;
use alloc::vec::Vec;

use serde::{Deserialize, Serialize};

use crate::act::no_longer;
use crate::model::name_in;
use crate::moderate::put;
use crate::{Community, Fault, Id, Mistake, Permit, Reddit};

/// How many characters a page may have.
const PAGE: usize = 524_288;

/// The page that a wiki opens with.
pub const INDEX: &str = "index";

/// The names that paths of a wiki have for something else than a page.
const TAKEN: [&str; 7] = [
    "create",
    "discussions",
    "edit",
    "pages",
    "revisions",
    "settings",
    "toc",
];

/// The pages that the members of a community write together.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Wiki {
    /// Who can write in it.
    pub mode: WikiMode,
    /// The pages, by name.
    pub pages: BTreeMap<String, WikiPage>,
    /// The accounts that can write in it besides the moderators.
    pub contributors: BTreeSet<String>,
    /// The accounts that cannot write in it.
    pub banned: BTreeSet<String>,
}

/// Who can write in a wiki.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum WikiMode {
    /// Nobody, and nobody can read it.
    Disabled,
    /// The moderators and the wiki's contributors.
    #[default]
    Moderators,
    /// Everybody who can write in the community.
    Anyone,
}

impl WikiMode {
    /// All of them, each with the name that Reddit has for it.
    pub(crate) const ALL: [(Self, &str); 3] = [
        (Self::Disabled, "disabled"),
        (Self::Moderators, "modonly"),
        (Self::Anyone, "anyone"),
    ];

    pub(crate) fn name(self) -> &'static str {
        name_in(&Self::ALL, self)
    }
}

/// One page.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct WikiPage {
    /// All that it ever was, the newest last. There is always one.
    pub revisions: Vec<Revision>,
    /// Who can write it.
    pub level: WikiLevel,
    /// The accounts that can write it too.
    pub editors: BTreeSet<String>,
    /// Whether it is left out of the list of the pages.
    pub unlisted: bool,
}

/// Who can write one page.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum WikiLevel {
    /// Whoever can write in the wiki.
    #[default]
    Wiki,
    /// Only the editors of the page, and moderators.
    Editors,
    /// Only moderators, and others cannot read it.
    Moderators,
}

impl WikiLevel {
    /// All of them. Reddit has the place here as their number.
    pub(crate) const ALL: [Self; 3] = [Self::Wiki, Self::Editors, Self::Moderators];
}

/// A page as somebody left it.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Revision {
    /// What names it.
    pub id: String,
    /// Who wrote it.
    pub author: String,
    /// When.
    pub created: i64,
    /// The whole text, in Markdown.
    pub text: String,
    /// What its author said of the change.
    pub reason: Option<String>,
}

/// What somebody changes in a wiki.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum WikiChange {
    /// It writes a page, which is made if there is none.
    Edit {
        /// The name of the page.
        page: String,
        /// The whole new text, in Markdown.
        text: String,
        /// What it says of the change.
        reason: Option<String>,
        /// The id of the revision that it changed. If that is not the last any
        /// more, the page stays as it is.
        previous: Option<String>,
    },
    /// As a moderator, it makes a page what it was before.
    Revert {
        /// The name of the page.
        page: String,
        /// The id of the revision.
        revision: String,
    },
    /// As a moderator, it says who can write a page, and who finds it.
    Protect {
        /// The name of the page.
        page: String,
        /// Who can write it from now on.
        level: WikiLevel,
        /// Whether it is in the list of the pages from now on.
        listed: bool,
    },
    /// As a moderator, it lets an account write a page, or takes that back.
    Editor {
        /// The name of the page.
        page: String,
        /// The name of the account.
        user: String,
        /// Whether it can write it from now on.
        allowed: bool,
    },
    /// As a moderator, it lets an account write in the wiki, or takes that back.
    Contributor {
        /// The name of the account.
        user: String,
        /// Whether it can write in it from now on.
        allowed: bool,
    },
    /// As a moderator, it bans an account from writing in the wiki, or takes
    /// that back.
    Ban {
        /// The name of the account.
        user: String,
        /// Whether it is banned from now on.
        banned: bool,
    },
}

impl WikiPage {
    /// What it is now.
    #[must_use]
    pub fn last(&self) -> Option<&Revision> {
        self.revisions.last()
    }

    /// The revision `id`.
    #[must_use]
    pub fn revision(&self, id: &str) -> Option<&Revision> {
        self.revisions.iter().find(|its| its.id == id)
    }
}

impl Wiki {
    /// Moves the pages from the start to the `time` of the first event.
    pub(crate) fn begin(&mut self, time: i64) {
        let pages = self.pages.values_mut();
        for revision in pages.flat_map(|page| &mut page.revisions) {
            revision.created = revision.created.saturating_add(time);
        }
    }
}

impl Community {
    /// Whether `user` may write the page `name` of the wiki, which there need
    /// not be yet.
    #[must_use]
    pub fn may_revise(&self, user: &str, name: &str) -> bool {
        if self.lets(user, Permit::Wiki) {
            return true;
        }
        let wiki = &self.wiki;
        if wiki.banned.contains(user) || self.banned.contains(user) {
            return false;
        }
        let page = wiki.pages.get(name);
        let edits = page.is_some_and(|page| page.editors.contains(user));
        match (page.map_or(WikiLevel::Wiki, |page| page.level), wiki.mode) {
            (WikiLevel::Moderators, _) | (_, WikiMode::Disabled) => false,
            (WikiLevel::Editors, _) => edits,
            (WikiLevel::Wiki, WikiMode::Moderators) => edits || wiki.contributors.contains(user),
            (WikiLevel::Wiki, WikiMode::Anyone) => true,
        }
    }

    /// The page `name` of the wiki.
    fn page(&mut self, name: &str) -> Result<&mut WikiPage, Mistake> {
        let page = self.wiki.pages.get_mut(name);
        page.ok_or_else(|| no_page(&self.name, name))
    }

    /// The id of the next revision. It has the form that ids have on Reddit.
    fn next_revision(&self) -> String {
        let pages = self.wiki.pages.values();
        let count = pages.map(|page| page.revisions.len() as u64).sum::<u64>();
        let spread = |number: u64| number.wrapping_mul(0x9e37_79b9_7f4a_7c15);
        let first = spread(count + 1) >> 32;
        let last = spread(self.id.number()) >> 16;
        format!("{first:08x}-{:04x}-11f0-9c1e-{last:012x}", count & 0xffff)
    }
}

/// That there is no page `page`.
fn no_page(community: &str, page: &str) -> Mistake {
    let message = format!("the wiki of r/{community} has no page {page}");
    Mistake::new(Fault::PageNotCreated, message)
}

/// The name of the page that `path` has: small letters, digits, `_`, `-`, and
/// slashes between parts.
pub fn page_name(path: &str) -> Result<String, Mistake> {
    let name = path.trim_matches('/').to_lowercase();
    let letters = |c: char| c.is_ascii_alphanumeric() || "_-/".contains(c);
    let first = name.split('/').next().unwrap_or_default();
    if name.is_empty() {
        return Ok(INDEX.to_owned());
    }
    if name.len() > 128 || !name.chars().all(letters) || TAKEN.contains(&first) {
        let message = "the name of a page has letters, digits, underscores, dashes and slashes";
        return Err(Mistake::new(Fault::InvalidPageName, message).of("page"));
    }
    Ok(name)
}

impl Reddit {
    /// The community `name`, for `reader`, who can read its wiki.
    pub(crate) fn wiki_of(&self, reader: &str, name: &str) -> Result<&Community, Mistake> {
        let community = self.open_to(reader, name)?;
        if community.wiki.mode == WikiMode::Disabled && !community.lets(reader, Permit::Wiki) {
            let message = format!("the wiki of r/{} is disabled", community.name);
            return Err(Mistake::new(Fault::WikiDisabled, message));
        }
        Ok(community)
    }

    /// Does `change` to the wiki of the community `name`.
    pub(crate) fn change_wiki(
        &mut self,
        user: &str,
        now: i64,
        name: &str,
        change: &WikiChange,
    ) -> Result<(), Mistake> {
        if let WikiChange::Edit {
            page,
            text,
            reason,
            previous,
        } = change
        {
            self.wiki_of(user, name)?;
            let page = page_name(page)?;
            let revision = (text.as_str(), reason.clone());
            return self.revise(user, now, (name, &page), revision, previous.as_deref());
        }
        let account = |user: &str| Ok::<_, Mistake>(self.user(user)?.name.clone());
        let other = match change {
            WikiChange::Editor { user, .. }
            | WikiChange::Contributor { user, .. }
            | WikiChange::Ban { user, .. } => account(user)?,
            _ => String::new(),
        };
        let place = self.community_place(name)?;
        let community = &mut self.communities[place];
        crate::moderate::may(community, user, Permit::Wiki)?;
        match change {
            WikiChange::Edit { .. } => {}
            WikiChange::Revert { page, revision } => {
                let page = page_name(page)?;
                let old = community.page(&page)?.revision(revision);
                let old = old.ok_or_else(|| {
                    Mistake::missing(format!("the page {page} has no revision {revision}"))
                })?;
                let text = old.text.clone();
                let reason = Some(format!("reverted back to {revision}"));
                return self.revise(user, now, (name, &page), (&text, reason), None);
            }
            WikiChange::Protect {
                page,
                level,
                listed,
            } => {
                let page = community.page(&page_name(page)?)?;
                page.level = *level;
                page.unlisted = !listed;
            }
            WikiChange::Editor { page, allowed, .. } => {
                let page = community.page(&page_name(page)?)?;
                put(&mut page.editors, other, *allowed);
            }
            WikiChange::Contributor { allowed, .. } => {
                put(&mut community.wiki.contributors, other, *allowed);
            }
            WikiChange::Ban { banned, .. } => {
                put(&mut community.wiki.banned, other, *banned);
            }
        }
        Ok(())
    }

    /// Makes `text` the page `page` of the community `name`, as `user`.
    fn revise(
        &mut self,
        user: &str,
        now: i64,
        (name, page): (&str, &str),
        (text, reason): (&str, Option<String>),
        previous: Option<&str>,
    ) -> Result<(), Mistake> {
        no_longer("content", text, PAGE)?;
        no_longer("reason", reason.as_deref().unwrap_or_default(), 256)?;
        let place = self.community_place(name)?;
        let community = &mut self.communities[place];
        if !community.may_revise(user, page) {
            let message = format!("you may not write the page {page} of r/{}", community.name);
            return Err(Mistake::new(Fault::MayNotRevise, message));
        }
        let id = community.next_revision();
        let last = community.wiki.pages.get(page).and_then(WikiPage::last);
        if let Some(previous) = previous
            && last.map(|last| last.id.as_str()) != Some(previous)
        {
            let message = format!("somebody else wrote the page {page} since you read it");
            return Err(Mistake::new(Fault::EditConflict, message));
        }
        if last.is_some_and(|last| last.text == text) {
            return Ok(());
        }
        let page = community.wiki.pages.entry(page.to_owned()).or_default();
        page.revisions.push(Revision {
            id,
            author: user.to_owned(),
            created: now,
            text: text.to_owned(),
            reason: reason.filter(|reason| !reason.is_empty()),
        });
        Ok(())
    }

    /// The posts that link to the page `page` of the wiki of `community`, the
    /// newest first, as `reader` can see them.
    pub(crate) fn talk_of(&self, reader: &str, community: &Community, page: &str) -> Vec<Id> {
        let path = format!("/r/{}/wiki/{page}", community.name).to_lowercase();
        let posts = self.posts.iter().rev().filter(|post| {
            let url = match &post.content {
                crate::Content::Link(url) => url.trim_end_matches('/').to_lowercase(),
                _ => return false,
            };
            url.ends_with(&path) && self.shown(reader, post.id) == crate::find::Shown::Whole
        });
        posts.map(|post| post.id).collect()
    }
}

/// The page `page` of the wiki of `community`, for `reader`.
pub fn wiki_page<'a>(
    reader: &str,
    community: &'a Community,
    page: &str,
) -> Result<&'a WikiPage, Mistake> {
    let found = community.wiki.pages.get(page);
    let found = found.ok_or_else(|| no_page(&community.name, page))?;
    if found.level == WikiLevel::Moderators && !community.lets(reader, Permit::Wiki) {
        return Err(Mistake::forbidden("only moderators can read this page"));
    }
    Ok(found)
}
