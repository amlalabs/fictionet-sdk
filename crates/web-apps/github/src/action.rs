//! The inputs to the site.

use crate::{
    Branches, Decision, Label, Line, Milestone, Release, Role,
    git::{Merge, Oid, Push, Update},
};
use alloc::{
    collections::{BTreeMap, BTreeSet},
    string::String,
    vec::Vec,
};
use serde::{Deserialize, Serialize};

/// What was on the site before the run. The same rules apply at startup.
#[derive(Clone, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
#[serde(default, deny_unknown_fields)]
pub struct Start {
    /// In order, including accounts and any old activity.
    pub events: Vec<Event>,
}

/// One successful action.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Event {
    /// Login.
    pub user: String,
    /// Seconds since the Unix epoch.
    pub time: i64,
    /// What happened.
    pub action: Action,
}

/// Settings for a new repository.
#[derive(Clone, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
#[serde(default, deny_unknown_fields)]
pub struct NewRepository {
    /// Short name.
    pub name: String,
    /// Organization owner, when applicable.
    pub organization: Option<String>,
    /// Short description.
    pub description: String,
    /// Whether to restrict access.
    pub private: bool,
    /// Add an initial README.
    pub auto_init: bool,
}

/// An issue, optionally proposing a merge.
#[derive(Clone, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
#[serde(default, deny_unknown_fields)]
pub struct NewIssue {
    /// Subject.
    pub title: String,
    /// Opening text.
    pub body: String,
    /// Branches for a pull request.
    pub pull: Option<Branches>,
    /// Whether this is a draft pull request.
    pub draft: bool,
    /// Existing labels.
    pub labels: BTreeSet<String>,
    /// Assignees.
    pub assignees: BTreeSet<String>,
    /// Milestone number.
    pub milestone: Option<usize>,
}

/// Changes to an existing issue or pull request.
#[derive(Clone, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
#[serde(default, deny_unknown_fields)]
pub struct EditIssue {
    /// Replacement title.
    pub title: Option<String>,
    /// Replacement body.
    pub body: Option<String>,
    /// Close or reopen.
    pub closed: Option<bool>,
    /// Replacement labels.
    pub labels: Option<BTreeSet<String>>,
    /// Replacement assignees.
    pub assignees: Option<BTreeSet<String>>,
    /// Milestone number, or zero to clear.
    pub milestone: Option<usize>,
    /// Set draft status.
    pub draft: Option<bool>,
}

/// Classic personal token grants.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum Scope {
    /// All accessible repositories.
    Repo,
    /// Public repositories.
    PublicRepo,
    /// Gists.
    Gist,
    /// Notification threads.
    Notifications,
    /// Edit the profile.
    User,
    /// Delete administered repositories.
    DeleteRepo,
    /// Manage hooks.
    #[serde(rename = "admin:repo_hook")]
    Hooks,
}

/// What an account does.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case", deny_unknown_fields)]
pub enum Action {
    /// Create a new user. An absent password disables browser login.
    SignUp {
        /// Password for this simulation.
        password: Option<String>,
    },
    /// Issue a browser cookie after checking the password.
    Session {
        /// Fresh value supplied by the caller.
        secret: String,
    },
    /// Issue a personal access token.
    Token {
        /// Fresh value supplied by the caller.
        secret: String,
        /// Permitted operations.
        scopes: BTreeSet<Scope>,
        /// Unix expiry time.
        expires: Option<i64>,
    },
    /// Revoke a token or session.
    Revoke {
        /// Value to revoke.
        secret: String,
    },
    /// Set the public profile.
    Profile {
        /// Display name.
        name: String,
        /// Biography.
        bio: String,
    },
    /// Form an organization as its first administrator.
    Organization {
        /// Organization login.
        login: String,
    },
    /// Change membership. None removes it.
    Member {
        /// Organization.
        organization: String,
        /// Member.
        login: String,
        /// Access to its repositories.
        role: Option<Role>,
    },
    /// Create a repository.
    Create(NewRepository),
    /// Fork a visible repository into this account.
    Fork {
        /// Full repository name.
        source: String,
        /// New short name.
        name: String,
    },
    /// Change a repository.
    Repository {
        /// Owner and repository name.
        repo: String,
        /// Requested edit.
        change: Change,
    },
    /// Create or replace a gist.
    Gist {
        /// Existing id for edits.
        id: Option<String>,
        /// Whether discoverable.
        public: bool,
        /// Short description.
        description: String,
        /// File names and contents.
        files: BTreeMap<String, String>,
    },
    /// Remove a gist.
    DeleteGist {
        /// Gist id.
        id: String,
    },
    /// Mark one thread or all threads as read.
    Read {
        /// Thread id or all threads.
        thread: Option<u64>,
    },
}

/// Changes within one repository.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case", deny_unknown_fields)]
pub enum Change {
    /// Remove the repository.
    Delete,
    /// Star or unstar.
    Star(bool),
    /// Subscribe or unsubscribe.
    Watch(bool),
    /// Grant or remove access.
    Collaborator {
        /// User login.
        login: String,
        /// Access level or removal.
        role: Option<Role>,
    },
    /// Require a pull request and this many approvals. None lifts protection.
    Protect {
        /// Short branch name.
        branch: String,
        /// Required approvals.
        approvals: Option<u8>,
    },
    /// Set a webhook. Empty events removes it.
    Hook {
        /// Destination.
        url: String,
        /// Subscribed event names.
        events: BTreeSet<String>,
    },
    /// Store Git objects in dependency order without updating any refs.
    Objects(Vec<crate::git::Object>),
    /// Apply a smart HTTP push.
    Push(Push),
    /// Move, create or delete a branch or tag.
    Ref(Update),
    /// Commit a set of files.
    Commit {
        /// Short branch name.
        branch: String,
        /// File contents or deletion. JSON accepts text, byte arrays and null.
        #[serde(deserialize_with = "read_files")]
        files: BTreeMap<String, Option<Vec<u8>>>,
        /// Commit message.
        message: String,
    },
    /// Create a label.
    Label(Label),
    /// Add a milestone.
    Milestone(Milestone),
    /// Publish a release.
    Release(Release),
    /// File an issue or open a pull request.
    Open(NewIssue),
    /// Update an issue or pull request.
    Edit {
        /// Issue number.
        number: usize,
        /// New values.
        fields: EditIssue,
    },
    /// Write a comment.
    Comment {
        /// Issue number.
        number: usize,
        /// Comment body.
        body: String,
        /// Optional review location.
        line: Option<Line>,
    },
    /// Edit or delete a comment.
    EditComment {
        /// Comment id.
        id: u64,
        /// New body, or deletion.
        body: Option<String>,
    },
    /// React or remove a reaction.
    React {
        /// Issue number.
        number: usize,
        /// Comment id, if applicable.
        comment: Option<u64>,
        /// Emoji name.
        content: String,
        /// Add or remove.
        add: bool,
    },
    /// Request reviews.
    RequestReviews {
        /// Pull request number.
        number: usize,
        /// Reviewers.
        reviewers: BTreeSet<String>,
    },
    /// Submit a review.
    Review {
        /// Pull request number.
        number: usize,
        /// Review summary.
        body: String,
        /// Decision.
        event: Decision,
        /// Line comments submitted with this review.
        #[serde(default)]
        comments: Vec<ReviewComment>,
    },
    /// Merge an open pull request.
    Merge {
        /// Pull request number.
        number: usize,
        /// Merge strategy.
        method: Merge,
        /// Required head if specified.
        sha: Option<Oid>,
        /// Custom commit message.
        message: Option<String>,
    },
}

/// Feedback on one side of a changed file.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ReviewComment {
    /// Location in the current diff.
    pub line: Line,
    /// Comment text.
    pub body: String,
}

fn read_files<'de, D>(input: D) -> Result<BTreeMap<String, Option<Vec<u8>>>, D::Error>
where
    D: serde::Deserializer<'de>,
{
    #[derive(Deserialize)]
    #[serde(untagged)]
    enum Contents {
        Text(String),
        Binary(Vec<u8>),
    }
    let entries = BTreeMap::<String, Option<Contents>>::deserialize(input)?;
    Ok(entries
        .into_iter()
        .map(|(path, contents)| {
            let bytes = contents.map(|c| match c {
                Contents::Text(text) => text.into_bytes(),
                Contents::Binary(data) => data,
            });
            (path, bytes)
        })
        .collect())
}
