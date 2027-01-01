//! Public state. Only the holder of the site sees all of it.

use crate::git::{Git, Oid};
use alloc::{
    collections::{BTreeMap, BTreeSet},
    string::String,
    vec::Vec,
};
use serde::{Deserialize, Serialize};

/// Seconds since the Unix epoch and the account responsible.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Author {
    /// Login.
    pub login: String,
    /// Unix seconds.
    pub time: i64,
}

/// A user or an organization. Organizations have at least one member.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Account {
    /// Numeric account id.
    pub id: u64,
    /// Spelling chosen at sign-up.
    pub login: String,
    /// Public display name.
    pub name: String,
    /// Public biography.
    pub bio: String,
    /// Account creation time.
    pub created: i64,
    /// Organization members and their roles.
    pub members: BTreeMap<String, Role>,
    pub(crate) password: Option<String>,
}

/// Levels of repository access in increasing order.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
#[serde(rename_all = "lowercase")]
pub enum Role {
    /// Read code and participate in discussions.
    Read,
    /// Also manage issues.
    Triage,
    /// Also push and merge.
    Write,
    /// Also manage releases and branches.
    Maintain,
    /// Full control.
    Admin,
}

/// One repository, including closed discussions.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Repository {
    /// Numeric repository id.
    pub id: u64,
    /// Owner and name separated by a slash.
    pub full_name: String,
    /// Short description.
    pub description: String,
    /// Whether access requires membership.
    pub private: bool,
    /// When the repository was created.
    pub created: i64,
    /// Last change.
    pub updated: i64,
    /// Original repository for a fork.
    pub parent: Option<String>,
    /// Default branch name.
    pub default_branch: String,
    /// The Git database.
    pub git: Git,
    /// Branch names and the number of approvals required to merge.
    pub protected: BTreeMap<String, u8>,
    /// Collaborator logins and their roles.
    pub collaborators: BTreeMap<String, Role>,
    /// Accounts that starred the repository.
    pub stars: BTreeSet<String>,
    /// Accounts receiving notices for all issues.
    pub watchers: BTreeSet<String>,
    /// Issues and pull requests in number order.
    pub issues: Vec<Issue>,
    /// Labels by name.
    pub labels: BTreeMap<String, Label>,
    /// Milestones in number order.
    pub milestones: Vec<Milestone>,
    /// Releases in creation order.
    pub releases: Vec<Release>,
    /// Webhook destinations and selected event names.
    pub hooks: BTreeMap<String, BTreeSet<String>>,
}

impl Repository {
    /// The issue or pull request with this repository number.
    #[must_use]
    pub fn issue(&self, number: usize) -> Option<&Issue> {
        self.issues.get(number.checked_sub(1)?)
    }

    /// The owner login and the short repository name.
    #[must_use]
    pub fn names(&self) -> (&str, &str) {
        self.full_name.split_once('/').unwrap_or_default()
    }
}

/// A label shared across issues.
#[derive(Clone, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
#[serde(default, deny_unknown_fields)]
pub struct Label {
    /// Display name.
    pub name: String,
    /// Six hexadecimal digits.
    pub color: String,
    /// What the label means.
    pub description: String,
}

/// A milestone.
#[derive(Clone, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
#[serde(default, deny_unknown_fields)]
pub struct Milestone {
    /// Unique title.
    pub title: String,
    /// Description.
    pub description: String,
    /// Whether work is finished.
    pub closed: bool,
}

/// A published version.
#[derive(Clone, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
#[serde(default, deny_unknown_fields)]
pub struct Release {
    /// Git tag.
    pub tag_name: String,
    /// Branch or commit for a new tag.
    pub target_commitish: String,
    /// Display name.
    pub name: String,
    /// Release notes.
    pub body: String,
    /// Whether it precedes a stable release.
    pub prerelease: bool,
}

/// One issue or pull request. Both use the same number sequence.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Issue {
    /// Site-wide id.
    pub id: u64,
    /// Repository number, starting at one.
    pub number: usize,
    /// Opening account and time.
    pub author: Author,
    /// Subject.
    pub title: String,
    /// Description.
    pub body: String,
    /// Last activity.
    pub updated: i64,
    /// Who closed it and when.
    pub closed: Option<Author>,
    /// Label names.
    pub labels: BTreeSet<String>,
    /// Assigned accounts.
    pub assignees: BTreeSet<String>,
    /// Milestone number.
    pub milestone: Option<usize>,
    /// Present for pull requests.
    pub pull: Option<Pull>,
    /// Conversation and line comments.
    pub comments: Vec<Comment>,
    /// Reactions to the opening post.
    pub reactions: Vec<Reaction>,
}

/// The two branches under discussion.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Branches {
    /// Target branch.
    pub base: String,
    /// Source branch.
    pub head: String,
    /// Full name of a source fork. Omit for the same repository.
    #[serde(default)]
    pub fork: Option<String>,
}

/// A proposed merge.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Pull {
    /// Source and destination.
    pub branches: Branches,
    /// Repository that supplied the head, even after its deletion.
    pub source_id: u64,
    /// Current source tip, frozen on close.
    pub head: Oid,
    /// Target tip at the last update.
    pub base: Oid,
    /// Whether the author is still working on it.
    pub draft: bool,
    /// Submitted reviews.
    pub reviews: Vec<Review>,
    /// People asked for a review.
    pub requested: BTreeSet<String>,
    /// New tip if merged.
    pub merged: Option<Oid>,
}

/// A submitted review.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Review {
    /// Site-wide id.
    pub id: u64,
    /// Reviewer and submission time.
    pub author: Author,
    /// Reviewed commit.
    pub commit: Oid,
    /// Review summary.
    pub body: String,
    /// Decision.
    pub state: Decision,
}

/// The verdict of a pull request review.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "SCREAMING_SNAKE_CASE")]
pub enum Decision {
    /// Feedback without a decision.
    Comment,
    /// Approval.
    Approve,
    /// Block merging under review protection.
    RequestChanges,
}

/// The location of a review comment.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct Line {
    /// File path.
    pub path: String,
    /// Line number starting at one.
    pub line: usize,
    /// Whether the line is on the old side of the diff.
    #[serde(default)]
    pub left: bool,
}

/// A comment, optionally attached to a line.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Comment {
    /// Site-wide id.
    pub id: u64,
    /// Author and time.
    pub author: Author,
    /// Latest text.
    pub body: String,
    /// Last edit.
    pub updated: i64,
    /// Position in the diff and commit at the time of writing.
    pub line: Option<(Line, Oid)>,
    /// The review that submitted this comment, if any.
    pub review: Option<u64>,
    /// Deletion, if any.
    pub deleted: Option<Author>,
    /// Reactions to this comment.
    pub reactions: Vec<Reaction>,
}

/// An emoji on an issue or comment.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Reaction {
    /// Site-wide id.
    pub id: u64,
    /// Name of the emoji.
    pub content: String,
    /// Who reacted and when.
    pub author: Author,
}

/// A notification thread.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Notification {
    /// Thread id.
    pub id: u64,
    /// Recipient.
    pub user: String,
    /// Repository.
    pub repo: String,
    /// Stable identity even if the name gets reused.
    pub repository_id: u64,
    /// Issue or pull request number.
    pub number: usize,
    /// Why the user received this.
    pub reason: String,
    /// Latest activity.
    pub updated: i64,
    /// When marked read.
    pub read: Option<i64>,
}

/// Text files shared at a single address.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Gist {
    /// Address component.
    pub id: String,
    /// Owner and time.
    pub author: Author,
    /// Whether listed publicly.
    pub public: bool,
    /// Description.
    pub description: String,
    /// Latest files by name.
    pub files: BTreeMap<String, String>,
    /// Last edit.
    pub updated: i64,
    /// When removed.
    pub deleted: Option<i64>,
}
