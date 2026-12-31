//! Two paste sites as one value. All input, time and fresh bytes come from
//! the caller. The hosts have separate keys and accounts and share an event log.
//!
//! ```
//! use fictionet_web_app_common::Request;
//! use fictionet_web_app_paste::{Action, Draft, HOST, Pastes, Start};
//!
//! let mut site = Pastes::new(Start::default())?;
//! let now = 1_800_000_000;
//! site.act(None, now, Action::Create {
//!     key: "B62mQ9tf".into(),
//!     paste: Draft { text: "Hello\n".into(), ..Draft::default() },
//!     developer: None,
//! })?;
//! let response = site.answer(&Request {
//!     host: HOST, path: "/raw/B62mQ9tf", method: "GET", time: now,
//!     ..Request::default()
//! });
//! assert_eq!(response.body, b"Hello\n");
//! # Ok::<(), Box<dyn std::error::Error>>(())
//! ```
//!
//! # Loading and inspecting a site
//!
//! [`Start`] accepts JSON. Use absolute Unix seconds for recorded content.
//! Seed names, keys and folder references must be valid. A seed can describe
//! more pastes than an account could post in one day. Live pastes count toward
//! the account's current limits.
//!
//! ```
//! use fictionet_web_app_paste::{Event, Pastes, Start, call};
//!
//! let start: Start = serde_json::from_str(r#"{
//!     "users": [{"name":"Jo","developer_key":"local-app"}],
//!     "pastes": [{"key":"F5rs7Vte","author":"Jo","created":1700000000,
//!                 "draft":{"text":"Earlier text","visibility":"private"}}]
//! }"#)?;
//! let mut site = Pastes::new(start.clone())?;
//! let tool = call("delete_paste", &serde_json::json!({"key":"F5rs7Vte"}))?;
//! let reply = site.answer(&tool.request(Some("Jo"), 1_800_000_000, [42; 32]));
//! assert_eq!(reply.status, 303);
//! let paste = site.paste("F5rs7Vte").unwrap();
//! assert_eq!(&*paste.draft.text, "Earlier text");
//! assert!(!paste.visible(Some("Jo"), 1_800_000_001));
//!
//! let mut copy = Pastes::new(start)?;
//! for event in site.events() {
//!     let line = serde_json::to_string(event)?;
//!     let Event { user, time, action } = serde_json::from_str(&line)?;
//!     copy.act(user.as_deref(), time, action)?;
//! }
//! assert_eq!(site, copy);
//! # Ok::<(), Box<dyn std::error::Error>>(())
//! ```
//!
//! [`Pastes::events`] holds all successful actions since the start.
//! [`Paste::previous`] keeps replaced versions, including the original seed.
//! Expiry follows from the supplied time. No cleanup pass is needed.
//! A clone can go its own way. The caller can read all versions and credentials.
//! Use fictitious credentials. No history is pruned.
//!
//! # Requests
//!
//! [`Pastes::answer`] takes a [`Request`](fictionet_web_app_common::Request).
//! Supply nondecreasing Unix seconds and fresh unpredictable bytes per request.
//! A browser cookie takes precedence over the supplied account. A new caller
//! name creates a passwordless Pastebin account. A program must send a
//! developer key, even for a guest paste. Each API login replaces the user's
//! previous key. Free accounts have one browser session at a time. PRO
//! accounts can have several. The dpaste API accepts anonymous uploads and bearer tokens
//! from [`Start::tokens`]. [`tools`] and [`call`] use the same HTTP routes.
//!
//! # Choices in this simulation
//!
//! * The FAQ sets 512 KiB for guests and free accounts. The PRO page says
//!   500 KB. We use 512 KiB and 10 MiB for PRO. We count UTF-8 bytes.
//! * The free unlisted limit is 10 for browser forms and 25 for API uploads.
//!   These follow the FAQ and developer error text respectively. Both count
//!   the same live pastes. Account limits use a rolling 24 hours. Guests
//!   share one quota and visitor identity because requests have no IP address.
//!   One rendered view per visitor per day counts toward hits.
//! * Months last 30 days and years 365. Editing preserves the original
//!   deadline unless the expiration choice changes. A burn link asks for
//!   confirmation before showing the text. Raw and download consume it at
//!   once. HEAD, lists, edit forms and unsuccessful reads never consume it.
//! * The archive uses the PRO comparison table's 50 or 250 entries.
//!   The site uses local forms for account creation and folders. Signup
//!   is immediate. There is no email, CAPTCHA, spam filter or billing.
//!   Code coloring uses common token rules across the syntax menu.
//! * Pastebin API errors use HTTP 422 and the plain text error prefix.
//!   Titles have a 100 character limit. List lengths are clamped to 1–1000.
//!   Both the raw API path and the path in the curl example accept
//!   `show_paste`. Only the owner may use that operation.
//! * dpaste supports anonymous and authenticated POST, raw and HTML reads,
//!   and owner DELETE at both documented paths. Its syntax is a label.
//!   There is no rate throttling or account dashboard.
//!
//! See the [Pastebin API](https://pastebin.com/doc_api),
//! [FAQ](https://pastebin.com/faq), [PRO limits](https://pastebin.com/pro),
//! [dpaste API](https://dpaste.com/api/) and [dpaste help](https://dpaste.com/help/).

#![no_std]

extern crate alloc;

use alloc::collections::BTreeMap;
use alloc::string::String;
use alloc::vec::Vec;
use fictionet_web_app_common::is_site;

mod action;
mod api;
mod dpaste;
mod error;
mod model;
mod pages;
mod syntax;
mod tools;
mod web;

pub use action::{Action, Event};
pub use error::Error;
pub use model::{Draft, Expiration, Item, Paste, Post, Start, User, Visibility};
pub use tools::{Call, call, tools};

/// Pastebin's browser and API host.
pub const HOST: &str = "pastebin.com";
/// The host for dpaste items.
pub const DPASTE: &str = "dpaste.com";

/// Whether either site answers this Host field.
#[must_use]
pub fn serves(host: &str) -> bool {
    [HOST, "www.pastebin.com", DPASTE]
        .iter()
        .any(|name| is_site(host, name))
}

/// All accounts, pastes and events. The default is an empty pair of sites.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Pastes {
    users: BTreeMap<String, User>,
    sessions: BTreeMap<String, String>,
    keys: BTreeMap<String, String>,
    tokens: BTreeMap<String, String>,
    entries: Vec<Paste>,
    items: BTreeMap<String, Item>,
    events: Vec<Event>,
}

impl Pastes {
    /// Make both sites with the recorded keys, times and contents.
    /// The initial records do not generate events.
    ///
    /// # Errors
    /// Rejects invalid accounts, keys, contents and references.
    pub fn new(mut start: Start) -> Result<Self, Error> {
        let mut site = Self::default();
        for user in start.users {
            site.add_user(user)?;
        }
        for (token, name) in &start.tokens {
            if token.is_empty() || name.is_empty() {
                return Err(Error::Key);
            }
        }
        site.tokens = start.tokens;
        start.pastes.sort_by_key(|p| p.created);
        for mut paste in start.pastes {
            let author = paste
                .author
                .as_deref()
                .map(|name| site.user(name).ok_or(Error::User))
                .transpose()?;
            paste.author = author.map(|user| user.name.clone());
            site.check_key(&paste.key)?;
            Self::check_draft(author, &paste.draft)?;
            site.entries.push(paste);
        }
        for item in start.items {
            site.add_item(item)?;
        }
        Ok(site)
    }

    /// Pastebin accounts, with their current folders.
    #[must_use]
    pub const fn users(&self) -> &BTreeMap<String, User> {
        &self.users
    }

    /// A Pastebin account by name, ignoring case.
    #[must_use]
    pub fn user(&self, name: &str) -> Option<&User> {
        self.users.get(&name.to_ascii_lowercase())
    }

    /// All Pastebin pastes, including private, expired, burned and deleted ones.
    #[must_use]
    pub fn pastes(&self) -> &[Paste] {
        &self.entries
    }

    /// A paste by its exact key, regardless of visibility or age.
    #[must_use]
    pub fn paste(&self, key: &str) -> Option<&Paste> {
        self.entries.iter().rev().find(|paste| paste.key == key)
    }

    /// All dpaste items by canonical id, including deleted and expired items.
    #[must_use]
    pub const fn items(&self) -> &BTreeMap<String, Item> {
        &self.items
    }

    /// Successful actions since the start, in order.
    #[must_use]
    pub fn events(&self) -> &[Event] {
        &self.events
    }

    /// Public Pastebin pastes, newest first.
    pub fn archive(&self, time: i64) -> impl Iterator<Item = &Paste> {
        self.entries
            .iter()
            .rev()
            .filter(move |p| p.draft.visibility == Visibility::Public && p.visible(None, time))
    }

    fn now(&self, time: i64) -> i64 {
        self.events.last().map_or(time, |last| last.time.max(time))
    }
}
