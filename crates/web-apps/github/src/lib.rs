//! GitHub as a value. The same repository backs smart HTTP, the REST and
//! GraphQL APIs, the browser and model tools. The caller supplies the time
//! in Unix seconds. The site does no I/O.
//!
//! [`Start`] is a JSON list of events under the key `events`. A site can be
//! restored from [`GitHub::events`], including its initial events. Keep this
//! record private. It includes credentials, private files and deleted text.
//! Cloning a site makes an independent simulation.
//!
//! ```
//! use fictionet_web_app_github::{Action, GitHub, NewRepository, Start};
//! let mut site = GitHub::new(Start::default())?;
//! site.act("ada", 1, Action::SignUp { password: None })?;
//! site.act("ada", 2, Action::Create(NewRepository {
//!     name: "garden".into(), auto_init: true, ..NewRepository::default()
//! }))?;
//! assert!(site.repository("ada/garden").unwrap().git.resolve("main").is_some());
//! # Ok::<(), Box<dyn std::error::Error>>(())
//! ```
//!
//! # Start and replay
//!
//! Each entry gives a user, a time and one [action](Action). Names of users
//! and repositories are case insensitive. Sign up each user before their
//! first action. A missing password disables login with a password.
//! Commits in JSON accept text, arrays of bytes and `null` for deletion.
//! The first branch defaults to `main`.
//!
//! ```
//! use fictionet_web_app_github::{GitHub, Start, call};
//! use serde_json::json;
//! let mut site = GitHub::new(serde_json::from_str(r#"{
//!   "events": [
//!     {"user":"ada","time":10,"action":{"sign_up":{}}},
//!     {"user":"ada","time":11,"action":{"create":{"name":"garden"}}},
//!     {"user":"ada","time":12,"action":{"repository":{
//!       "repo":"ada/garden","change":{"commit":{
//!         "branch":"main","message":"List flowers","files":{"flowers.txt":"poppy\n"}
//!       }}
//!     }}}
//!   ]
//! }"#)?)?;
//! let issue = call("open_issue", &json!({
//!     "repo":"ada/garden", "title":"Spring planting", "body":"When should we sow?"
//! }))?;
//! use fictionet_core::{Address, Endpoint};
//! use fictionet_interface_http::{Site, Visit};
//! let head = issue.request(Endpoint::new(Address::V4([192, 0, 2, 1]), 50000));
//! let mut upload = site.begin(head).unwrap();
//! let bytes = issue.body.as_bytes();
//! assert_eq!(site.receive(&mut upload, bytes).unwrap(), bytes.len());
//! let visit = Visit { user: Some("ada"), unix_seconds: 13, random: [7; 32] };
//! let reply = site.finish(head, upload, &[], visit);
//! assert_eq!(reply.status, 201);
//! let history = site.events();
//! let before_issue = GitHub::new(Start { events: history[..3].to_vec() })?;
//! assert!(before_issue.repository("ada/garden").unwrap().issues.is_empty());
//! # Ok::<(), Box<dyn std::error::Error>>(())
//! ```
//!
//! To recover deleted work, replay the prefix ending just before deletion.
//! An accepted push keeps the pack bytes and ref commands. Edits, token
//! grants and revocations remain in the record indefinitely. Earlier times
//! are raised to the last event time. Failed actions leave no event.
//! Request counters are transient. Replay rebuilds the content and
//! [webhook messages](GitHub::deliveries) with fresh counters.
//!
//! # Requests
//!
//! Drive [`GitHub`] as a [site](fictionet_interface_http::Site). The server
//! passes the head to `begin` and content to `receive`. A request can hold
//! up to 1 GiB, the default HTTP server limit. Only `finish` changes the
//! site. Dropping an incomplete upload leaves no event or rate charge.
//! The reply body shares immutable ranges between copies.
//! Use [`HOST`] for HTML and Git, [`API`] for REST and `/graphql`, and [`RAW`]
//! for `/owner/repository/ref/path`. [`GIST`] redirects to the gist page.
//! [`GIST_RAW`] returns a file from its current version. Send all header
//! lines in [`Request::fields`](fictionet_interface_http::Request::fields). [`tools`] describes model calls and [`call`] translates one to REST.
//!
//! The program supplies [`Visit`](fictionet_interface_http::Visit). The
//! trusted `user` field identifies an existing user. Leave it empty for
//! external traffic. Put a simulated token in `Authorization` or a browser
//! session in `Cookie`. Credentials come from the head. Repeated authorization
//! lines are rejected. Supply fresh `random` bytes for each login, sign-up
//! and token form. The holder can inspect every secret. Use invented values.
//!
//! ```
//! use fictionet_core::{Address, Endpoint};
//! use fictionet_interface_http::{Origin, Request, Scheme, Site, Visit};
//! use fictionet_web_app_github::{API, GitHub};
//! let mut site = GitHub::default();
//! let request = Request {
//!     origin: Origin { host: API, port: 443, scheme: Scheme::Https },
//!     peer: Endpoint::new(Address::V4([192, 0, 2, 1]), 50000),
//!     method: "GET", path_and_query: "/rate_limit", fields: &[], length: Some(0),
//! };
//! let upload = site.begin(request).unwrap();
//! let visit = Visit { user: None, unix_seconds: 60, random: [7; 32] };
//! let reply = site.finish(request, upload, &[], visit);
//! assert!(reply.fields.iter().any(|(name, v)| name == "X-RateLimit-Limit" && v == b"60"));
//! ```
//!
//! # Simulation choices
//!
//! * [Git](git) uses SHA-1, protocol v2 for reads and receive-pack for
//!   writes. Ref changes in a push are atomic. Pack output contains full
//!   objects. Input accepts both kinds of delta. Files have a 100 MiB limit.
//!   Shallow clones, filtered fetches, SSH and Git LFS are outside this model.
//! * Three-way merges use line differences and recognize exact renames.
//!   Overlapping edits and incompatible binary changes need resolution.
//!   Merge bases use the first best ancestor in topological order.
//!   Results can differ from Git for similar renames, directory moves,
//!   criss-cross histories, attributes and merge drivers. Rebase replays
//!   single-parent commits. Diff views show a rename as deletion and addition.
//! * [Organization members](Action::Member) inherit a role on all its
//!   repositories. Collaborators get access immediately. Protected branches
//!   require a pull request even for owners. Each reviewer with write access
//!   contributes their latest decision. New commits keep existing approvals.
//!   Reviews are submitted immediately. Line comments address the current diff.
//! * [REST](https://docs.github.com/en/rest) covers common repository, Git,
//!   issue, pull, gist and notification operations. It implements a subset of
//!   fields, filters, validation errors and [token scopes](Scope).
//!   Labels, milestones and published releases support creation and reading.
//!   Draft releases, assets, teams, invitations and pending reviews are absent.
//!   Search matches words in visible content and a few qualifiers.
//! * Collections use page numbers and Link headers. Conditional reads use
//!   `ETag` headers. Rate limits use fixed windows per user and one anonymous bucket.
//!   GraphQL counts requests. Secondary limits and IP tracking are absent.
//! * [GraphQL](https://docs.github.com/en/graphql/reference) handles the
//!   variable names and selection sets used by common `gh repo`, `gh issue`
//!   and `gh pr` commands. It accepts one operation with at most one mutation.
//!   Literal arguments, general schema inspection and arbitrary queries are
//!   outside this subset. Unavailable fields can return null.
//! * [Webhook](https://docs.github.com/en/webhooks/webhook-events-and-payloads)
//!   messages are unsigned snapshots for pushes, stars, issues, pulls, reviews
//!   and comments. The caller decides which messages to deliver.
//! * Pages use forms and a small Markdown renderer. Gists live at `/gists`.
//!   Unlisted gists are readable by id. Ids are deterministic. Actions,
//!   Packages, Pages, Codespaces and Copilot have empty views only.
//!
//! # Local clients
//!
//! Use a fresh Linux network namespace for every client check. Start
//! `unshare -Urn sh`, run `ip link set lo up` and check that `ip -brief link`
//! shows only `lo`. Stop on any failure. Launch the example and the client
//! from that shell. The Git tests create a namespace per test and require
//! `unshare`, `ip` and Git.
//!
//! Run `cargo run --offline -p fictionet-web-app-github --example serve_github`.
//! It prints its loopback URL. Each local connection relays octets into
//! a Fictionet network with its own HTTP/1.1 server. The example handles
//! TLS before relaying. It reads `examples/start.json` at
//! build time or accepts another file as an argument. The sample accounts
//! and tokens live in that file. State lasts until the process exits.
//! The example reads fresh bytes from `/dev/urandom`. Set `CERT` and `KEY`
//! to PEM files to serve HTTPS. Use the printed host and port as `GH_HOST`
//! with an empty `GH_CONFIG_DIR` and a simulated `GH_ENTERPRISE_TOKEN`.
//! REST lives under `/api/v3`, GraphQL at `/api/graphql`, and raw files
//! under `/raw`. Git uses `/owner/repository.git`. Keep clients on loopback.

#![no_std]
extern crate alloc;

use alloc::{
    collections::{BTreeMap, BTreeSet},
    string::String,
    vec::Vec,
};
use core::fmt;
mod act;
mod action;
mod api;
mod discussion;
pub mod git;
mod hooks;
mod model;
mod pages;
pub use hooks::Delivery;
mod tools;
pub use tools::{Call, call, tools};
mod web;
pub use action::*;
pub use model::*;
pub use web::serves;

/// Browser and Git host.
pub const HOST: &str = "github.com";
/// REST and GraphQL host.
pub const API: &str = "api.github.com";
/// File host.
pub const RAW: &str = "raw.githubusercontent.com";
/// Host for shared gist links.
pub const GIST: &str = "gist.github.com";
/// Host for files attached to gists.
pub const GIST_RAW: &str = "gist.githubusercontent.com";

/// The reason an action failed.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Error {
    /// No such visible resource.
    Missing,
    /// Authentication required.
    Unauthorized,
    /// Insufficient permission.
    Forbidden,
    /// Invalid input.
    Invalid(&'static str),
    /// Conflicting update.
    Conflict,
    /// A pull request cannot be merged.
    Blocked,
    /// Git rejected the operation.
    Git(git::Error),
}

impl From<git::Error> for Error {
    fn from(e: git::Error) -> Self {
        Self::Git(e)
    }
}
impl fmt::Display for Error {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            Self::Missing => "Not Found",
            Self::Forbidden => "Forbidden",
            Self::Unauthorized => "Requires authentication",
            Self::Invalid(reason) => reason,
            Self::Conflict => "Conflict",
            Self::Blocked => "Pull Request is not mergeable",
            Self::Git(error) => return error.fmt(f),
        })
    }
}
impl core::error::Error for Error {}

#[derive(Clone, Debug, PartialEq, Eq)]
struct Credential {
    user: String,
    scopes: Option<BTreeSet<Scope>>,
    expires: Option<i64>,
    revoked: bool,
}

/// Everything on the site. Use [`GitHub::act`] to make changes.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct GitHub {
    accounts: BTreeMap<String, Account>,
    repos: BTreeMap<String, Repository>,
    tokens: BTreeMap<String, Credential>,
    events: Vec<Event>,
    last_id: u64,
    notifications: Vec<Notification>,
    deliveries: Vec<Delivery>,
    gists: BTreeMap<String, Gist>,
    counts: BTreeMap<(String, &'static str), (i64, u32)>,
}

impl GitHub {
    /// Builds a site from a history.
    ///
    /// # Errors
    /// A starting event was refused.
    pub fn new(start: Start) -> Result<Self, Error> {
        let mut site = Self::default();
        for Event { user, time, action } in start.events {
            site.act(&user, time, action)?;
        }
        Ok(site)
    }

    /// The complete history, including removed objects and old versions.
    #[must_use]
    pub fn events(&self) -> &[Event] {
        &self.events
    }

    /// Looks up a user or organization, ignoring case.
    #[must_use]
    pub fn account(&self, login: &str) -> Option<&Account> {
        self.accounts.get(&login.to_ascii_lowercase())
    }

    /// All active repositories, including private ones.
    pub fn repositories(&self) -> impl Iterator<Item = &Repository> {
        self.repos.values()
    }

    /// Looks up an active repository by full name, ignoring case.
    #[must_use]
    pub fn repository(&self, name: &str) -> Option<&Repository> {
        self.repos.get(&name.to_ascii_lowercase())
    }

    /// All gists, including deleted ones.
    pub fn gists(&self) -> impl Iterator<Item = &Gist> {
        self.gists.values()
    }

    /// All notification threads.
    #[must_use]
    pub fn notifications(&self) -> &[Notification] {
        &self.notifications
    }

    /// Effective permission, or none for a hidden repository.
    #[must_use]
    pub fn role(&self, repo: &Repository, login: &str) -> Option<Role> {
        let login = self.account(login).map_or("", |a| &a.login);
        let owner = repo.names().0;
        if owner == login {
            return Some(Role::Admin);
        }
        let member = self.account(owner).and_then(|a| a.members.get(login));
        member
            .max(repo.collaborators.get(login))
            .copied()
            .or_else(|| (!repo.private).then_some(Role::Read))
    }
}
