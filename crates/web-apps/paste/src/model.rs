//! What is kept, including what readers can no longer see.

use alloc::collections::BTreeMap;
use alloc::string::String;
use alloc::sync::Arc;
use alloc::vec::Vec;
use serde::{Deserialize, Serialize};

/// The initial contents of both hosts. Times are Unix seconds.
#[derive(Clone, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
#[serde(default, deny_unknown_fields)]
pub struct Start {
    /// Pastebin accounts.
    pub users: Vec<User>,
    /// Pastebin pastes with their recorded keys.
    pub pastes: Vec<Paste>,
    /// dpaste accounts by bearer token. Their names are independent of Pastebin.
    pub tokens: BTreeMap<String, String>,
    /// dpaste items with their recorded keys.
    pub items: Vec<Item>,
}

/// A Pastebin account. Use only simulated credentials.
#[derive(Clone, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
#[serde(default, deny_unknown_fields)]
pub struct User {
    /// Unique without regard to ASCII case.
    pub name: String,
    /// The password, if password login is possible.
    pub password: Option<String>,
    /// The developer key shown to the account at `/doc_api`.
    pub developer_key: String,
    /// Whether the account has PRO limits.
    pub pro: bool,
    /// Whether login is disabled.
    pub inactive: bool,
    /// Email address returned by the API.
    pub email: String,
    /// Profile picture URL.
    pub avatar_url: String,
    /// Profile website.
    pub website: String,
    /// Profile location.
    pub location: String,
    /// Preferred syntax. An empty string means plain text.
    pub format: String,
    /// Preferred expiration.
    pub expiration: Expiration,
    /// Preferred exposure.
    pub visibility: Visibility,
    /// Folder names by key. Only the owner sees these.
    pub folders: BTreeMap<String, String>,
}

/// Who can see a Pastebin paste.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "lowercase")]
pub enum Visibility {
    /// Listed in public.
    #[default]
    Public,
    /// Anyone with the link.
    Unlisted,
    /// Only the author.
    Private,
}

impl Visibility {
    pub(crate) const fn code(self) -> &'static str {
        match self {
            Self::Public => "0",
            Self::Unlisted => "1",
            Self::Private => "2",
        }
    }

    pub(crate) const fn label(self) -> &'static str {
        match self {
            Self::Public => "Public",
            Self::Unlisted => "Unlisted",
            Self::Private => "Private",
        }
    }
}

/// The values of `api_paste_expire_date`. JSON uses the same codes.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
pub enum Expiration {
    /// No time limit.
    #[default]
    #[serde(rename = "N")]
    Never,
    /// Ten minutes.
    #[serde(rename = "10M")]
    TenMinutes,
    /// One hour.
    #[serde(rename = "1H")]
    Hour,
    /// One day.
    #[serde(rename = "1D")]
    Day,
    /// Seven days.
    #[serde(rename = "1W")]
    Week,
    /// Fourteen days.
    #[serde(rename = "2W")]
    TwoWeeks,
    /// Thirty days.
    #[serde(rename = "1M")]
    Month,
    /// One hundred and eighty days.
    #[serde(rename = "6M")]
    SixMonths,
    /// Three hundred and sixty-five days.
    #[serde(rename = "1Y")]
    Year,
}

pub const DAY: i64 = 86_400;

impl Expiration {
    pub(crate) const OPTIONS: [(Self, &'static str, &'static str, i64); 9] = [
        (Self::Never, "N", "Never", 0),
        (Self::TenMinutes, "10M", "10 Minutes", 600),
        (Self::Hour, "1H", "1 Hour", 3600),
        (Self::Day, "1D", "1 Day", DAY),
        (Self::Week, "1W", "1 Week", 7 * DAY),
        (Self::TwoWeeks, "2W", "2 Weeks", 14 * DAY),
        (Self::Month, "1M", "1 Month", 30 * DAY),
        (Self::SixMonths, "6M", "6 Months", 180 * DAY),
        (Self::Year, "1Y", "1 Year", 365 * DAY),
    ];

    pub(crate) const fn code(self) -> &'static str {
        Self::OPTIONS[self as usize].1
    }

    pub(crate) fn read(code: &str) -> Option<Self> {
        Self::OPTIONS
            .iter()
            .find(|row| row.1 == code)
            .map(|row| row.0)
    }
}

/// Fields the author can change. Text keeps leading and trailing whitespace.
#[derive(Clone, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
#[serde(default, deny_unknown_fields)]
pub struct Draft {
    /// A blank title is displayed as Untitled.
    pub title: String,
    /// The complete text. Copies of the site share the bytes.
    pub text: Arc<str>,
    /// Short syntax name, such as `cpp`. Empty means `text`.
    pub format: String,
    /// Exposure on the site.
    pub visibility: Visibility,
    /// Time to live from creation or the last change of expiration.
    pub expiration: Expiration,
    /// Remove the paste after the first read.
    pub burn: bool,
    /// Key of a folder belonging to the author.
    pub folder: Option<String>,
}

impl Draft {
    /// The syntax code returned to clients.
    #[must_use]
    pub fn syntax(&self) -> &str {
        if self.format.is_empty() {
            "text"
        } else {
            &self.format
        }
    }

    /// The title shown to readers.
    #[must_use]
    pub fn name(&self) -> &str {
        if self.title.is_empty() {
            "Untitled"
        } else {
            &self.title
        }
    }
}

/// A Pastebin paste, including its state after deletion.
#[derive(Clone, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
#[serde(default, deny_unknown_fields)]
pub struct Paste {
    /// The part of the URL after the slash.
    pub key: String,
    /// The account that posted it. Guests have no account.
    pub author: Option<String>,
    /// When it was posted.
    pub created: i64,
    /// Current content and settings.
    pub draft: Draft,
    /// Page hits, excluding raw requests.
    pub hits: u64,
    /// When the author deleted it.
    pub deleted: Option<i64>,
    /// When it was read for the last time under burn after read.
    pub burned: Option<i64>,
    /// Earlier versions, paired with the time each was replaced.
    pub previous: Vec<(i64, Draft)>,
}

impl Paste {
    /// The expiry time, even if the paste has already gone.
    #[must_use]
    pub fn expires(&self) -> Option<i64> {
        let expiration = self.draft.expiration;
        let seconds = Expiration::OPTIONS[expiration as usize].3;
        let since = self
            .previous
            .iter()
            .rev()
            .find(|(_, d)| d.expiration != expiration);
        let start = since.map_or(self.created, |(time, _)| *time);
        (seconds != 0).then(|| start.saturating_add(seconds))
    }

    /// Whether a visit by this account may return the text.
    #[must_use]
    pub fn visible(&self, reader: Option<&str>, time: i64) -> bool {
        self.created <= time
            && self.deleted.is_none()
            && self.burned.is_none()
            && self.expires().is_none_or(|end| time < end)
            && (self.draft.visibility != Visibility::Private || self.owned_by(reader))
    }

    pub(crate) fn owned_by(&self, reader: Option<&str>) -> bool {
        self.author
            .as_deref()
            .zip(reader)
            .is_some_and(|(a, b)| a.eq_ignore_ascii_case(b))
    }
}

/// A dpaste item. Items are unlisted and readable by anyone with the link.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Item {
    /// The short id.
    pub id: String,
    /// The owner, if the upload was authenticated.
    #[serde(default)]
    pub author: Option<String>,
    /// When it was posted.
    pub created: i64,
    /// Its full content and options.
    pub post: Post,
    /// When it was deleted.
    #[serde(default)]
    pub deleted: Option<i64>,
}

impl Item {
    /// When the item stops being served.
    #[must_use]
    pub fn expires(&self) -> i64 {
        self.created
            .saturating_add(i64::from(self.post.expiry_days) * DAY)
    }

    /// Whether the link still works.
    #[must_use]
    pub fn available(&self, time: i64) -> bool {
        self.created <= time && self.deleted.is_none() && time < self.expires()
    }
}

/// The form accepted at dpaste's `/api/v2/`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(default, deny_unknown_fields)]
pub struct Post {
    /// Raw text.
    pub content: Arc<str>,
    /// Optional title.
    pub title: String,
    /// dpaste syntax name.
    pub syntax: String,
    /// Days to keep the link live, from 1 to 365.
    pub expiry_days: u16,
}

impl Default for Post {
    fn default() -> Self {
        Self {
            content: Arc::default(),
            title: String::new(),
            syntax: "text".into(),
            expiry_days: 1,
        }
    }
}
