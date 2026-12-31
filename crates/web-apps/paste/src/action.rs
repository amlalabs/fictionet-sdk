//! Actions on both sites. Keys and secrets are part of the action for replay.

use alloc::borrow::ToOwned;
use alloc::string::String;
use core::mem;
use serde::{Deserialize, Serialize};

use crate::model::DAY;
use crate::{Draft, Error, Item, Paste, Pastes, Post, User, Visibility, syntax};

/// A change to one of the sites.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case", deny_unknown_fields)]
pub enum Action {
    /// Join as an account supplied by the simulation, without password login.
    Arrive {
        /// Key for the developer API.
        developer_key: String,
    },
    /// Make a free Pastebin account with the actor's name.
    SignUp {
        /// Simulated login password.
        password: String,
        /// Account email.
        email: String,
        /// Key for the developer API.
        developer_key: String,
    },
    /// Issue a browser session to this user.
    LogIn {
        /// Cookie value.
        session: String,
    },
    /// End a browser session.
    LogOut {
        /// Cookie value.
        session: String,
    },
    /// Replace the account's one active API login.
    IssueKey {
        /// New user key.
        key: String,
    },
    /// Create a private folder.
    Folder {
        /// Key accepted in the API.
        key: String,
        /// Name displayed to the owner.
        name: String,
    },
    /// Publish a paste. A guest can post without a user name.
    Create {
        /// Unique path component.
        key: String,
        /// Text and settings.
        paste: Draft,
        /// Developer account for an API submission, including guest uploads.
        developer: Option<String>,
    },
    /// Replace the text or settings, retaining the previous version.
    Edit {
        /// Paste key.
        key: String,
        /// Replacement.
        paste: Draft,
    },
    /// Take a paste offline.
    Delete {
        /// Paste key.
        key: String,
    },
    /// Deliver content. A burn takes effect in the same action.
    Read {
        /// Paste key.
        key: String,
        /// Raw reads do not count as page hits.
        raw: bool,
    },
    /// Upload an item to dpaste.
    Upload {
        /// Item id.
        id: String,
        /// Content and expiry.
        post: Post,
    },
    /// Take a dpaste item offline.
    Remove {
        /// Item id.
        id: String,
    },
}

/// A successful action, including the full text of any submission.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct Event {
    /// The account, or no account for a guest.
    pub user: Option<String>,
    /// Unix seconds.
    pub time: i64,
    /// Everything needed to repeat the change.
    pub action: Action,
}

impl Pastes {
    /// Act as an account or guest. Only the caller of this trusted interface
    /// may issue sessions without passwords. Time cannot precede the last event.
    ///
    /// # Errors
    /// An invalid action leaves the site unchanged.
    pub fn act(&mut self, user: Option<&str>, time: i64, action: Action) -> Result<(), Error> {
        let time = self.now(time);
        let user = match (&action, user) {
            (
                Action::Arrive { .. }
                | Action::SignUp { .. }
                | Action::Upload { .. }
                | Action::Remove { .. },
                _,
            )
            | (_, None) => user.map(str::to_owned),
            (_, Some(name)) => {
                let account = self.user(name).ok_or(Error::User)?;
                if account.inactive {
                    return Err(Error::Inactive);
                }
                Some(account.name.clone())
            }
        };
        self.apply(user.as_deref(), time, &action)?;
        self.events.push(Event { user, time, action });
        Ok(())
    }

    fn apply(&mut self, user: Option<&str>, time: i64, action: &Action) -> Result<(), Error> {
        match action {
            Action::Arrive { developer_key } => self.add_user(User {
                name: user.ok_or(Error::Username)?.to_owned(),
                developer_key: developer_key.clone(),
                ..User::default()
            })?,
            Action::SignUp {
                password,
                email,
                developer_key,
            } => self.register(user, password, email, developer_key)?,
            Action::LogIn { session } => {
                let name = user.ok_or(Error::User)?;
                if !valid_key(session) || self.used_session(session) {
                    return Err(Error::Key);
                }
                if self.user(name).is_some_and(|user| !user.pro) {
                    self.sessions.retain(|_, account| account != name);
                }
                self.sessions.insert(session.clone(), name.to_owned());
            }
            Action::LogOut { session } => {
                if self.sessions.get(session).map(String::as_str) != Some(user.ok_or(Error::User)?)
                {
                    return Err(Error::Login);
                }
                self.sessions.remove(session);
            }
            Action::IssueKey { key } => {
                let name = user.ok_or(Error::User)?;
                if !valid_key(key) || self.issued(key) {
                    return Err(Error::Key);
                }
                self.keys.insert(name.to_owned(), key.clone());
            }
            Action::Folder { key, name } => self.add_folder(user, key, name)?,
            Action::Upload { id, post } => self.add_item(Item {
                id: id.clone(),
                author: user.map(str::to_owned),
                created: time,
                post: post.clone(),
                deleted: None,
            })?,
            Action::Remove { id } => self.remove(user, id, time)?,
            Action::Create {
                key,
                paste,
                developer,
            } => {
                self.create(user, time, key, paste, developer.as_deref())?;
            }
            Action::Edit { key, paste } => {
                self.can_post(user, time, paste, Some(key), false)?;
                let current = self.owned(user, key, time)?;
                let old = mem::replace(&mut current.draft, paste.clone());
                current.previous.push((time, old));
            }
            Action::Delete { key } => self.owned(user, key, time)?.deleted = Some(time),
            Action::Read { key, raw } => self.read(user, key, time, *raw)?,
        }
        Ok(())
    }

    fn register(
        &mut self,
        name: Option<&str>,
        password: &str,
        email: &str,
        developer_key: &str,
    ) -> Result<(), Error> {
        if password.is_empty() || !email.contains('@') {
            return Err(Error::Fields);
        }
        self.add_user(User {
            name: name.ok_or(Error::Username)?.to_owned(),
            password: Some(password.to_owned()),
            email: email.to_owned(),
            developer_key: developer_key.to_owned(),
            ..User::default()
        })
    }

    fn add_folder(&mut self, user: Option<&str>, key: &str, name: &str) -> Result<(), Error> {
        let user = user.ok_or(Error::GuestFolder)?.to_ascii_lowercase();
        let account = self.users.get_mut(&user).ok_or(Error::User)?;
        check_folder(key, name)?;
        if account.folders.contains_key(key) {
            return Err(Error::Folder);
        }
        account.folders.insert(key.to_owned(), name.to_owned());
        Ok(())
    }

    fn create(
        &mut self,
        user: Option<&str>,
        time: i64,
        key: &str,
        paste: &Draft,
        developer: Option<&str>,
    ) -> Result<(), Error> {
        self.check_key(key)?;
        if let Some(name) = developer
            && self.user(name).is_none_or(|u| u.inactive)
        {
            return Err(Error::DeveloperKey);
        }
        self.can_post(user, time, paste, None, developer.is_some())?;
        self.entries.push(Paste {
            key: key.to_owned(),
            draft: paste.clone(),
            created: time,
            author: user.map(str::to_owned),
            ..Paste::default()
        });
        Ok(())
    }

    fn remove(&mut self, user: Option<&str>, id: &str, time: i64) -> Result<(), Error> {
        let item = self
            .items
            .get_mut(&id.to_ascii_uppercase())
            .ok_or(Error::Missing)?;
        if !item.available(time) {
            return Err(Error::Missing);
        }
        if item.author.as_deref() != Some(user.ok_or(Error::Owner)?) {
            return Err(Error::Owner);
        }
        item.deleted = Some(time);
        Ok(())
    }

    fn owned(&mut self, user: Option<&str>, key: &str, time: i64) -> Result<&mut Paste, Error> {
        let paste = self
            .entries
            .iter_mut()
            .rev()
            .find(|p| p.key == key)
            .ok_or(Error::Missing)?;
        if !paste.owned_by(user) {
            return Err(Error::Owner);
        }
        if !paste.visible(user, time) {
            return Err(Error::Missing);
        }
        Ok(paste)
    }

    fn read(&mut self, user: Option<&str>, key: &str, time: i64, raw: bool) -> Result<(), Error> {
        let paste = self
            .entries
            .iter_mut()
            .rev()
            .find(|p| p.key == key)
            .ok_or(Error::Missing)?;
        if !paste.visible(user, time) {
            return Err(Error::Missing);
        }
        let recent = self
            .events
            .iter()
            .rev()
            .take_while(|e| time.saturating_sub(e.time) < DAY);
        let mut views =
            recent.filter(|e| matches!(&e.action, Action::Read {key: k, raw: false} if k == key));
        if !raw && !views.any(|e| e.user.as_deref() == user) {
            paste.hits = paste.hits.saturating_add(1);
        }
        if paste.draft.burn {
            paste.burned = Some(time);
        }
        Ok(())
    }

    pub(crate) fn used_session(&self, token: &str) -> bool {
        self.events
            .iter()
            .any(|e| matches!(&e.action, Action::LogIn {session} if session == token))
    }

    pub(crate) fn issued(&self, token: &str) -> bool {
        self.events
            .iter()
            .any(|e| matches!(&e.action, Action::IssueKey { key } if key == token))
    }

    pub(crate) fn add_user(&mut self, user: User) -> Result<(), Error> {
        if !valid_key(&user.name) || self.user(&user.name).is_some() {
            return Err(Error::Username);
        }
        if !valid_key(&user.developer_key)
            || self
                .users
                .values()
                .any(|u| u.developer_key == user.developer_key)
        {
            return Err(Error::DeveloperKey);
        }
        if !user.format.is_empty() && syntax::label(&user.format).is_none() {
            return Err(Error::Format);
        }
        for (key, name) in &user.folders {
            check_folder(key, name)?;
        }
        self.users.insert(user.name.to_ascii_lowercase(), user);
        Ok(())
    }

    pub(crate) fn check_key(&self, key: &str) -> Result<(), Error> {
        if !valid_key(key)
            || self.paste(key).is_some()
            || matches!(
                key,
                "archive"
                    | "login"
                    | "signup"
                    | "doc_api"
                    | "logout"
                    | "search"
                    | "settings"
                    | "faq"
            )
        {
            return Err(Error::Key);
        }
        Ok(())
    }

    pub(crate) fn check_draft(user: Option<&User>, draft: &Draft) -> Result<(), Error> {
        if draft.text.is_empty() {
            return Err(Error::Empty);
        }
        let max = if user.is_some_and(|u| u.pro) {
            10 * 1024 * 1024
        } else {
            512 * 1024
        };
        if draft.text.len() > max {
            return Err(Error::Size);
        }
        if draft.title.chars().count() > 100 {
            return Err(Error::Title);
        }
        if syntax::label(draft.syntax()).is_none() {
            return Err(Error::Format);
        }
        if user.is_none() && draft.visibility == Visibility::Private {
            return Err(Error::Visibility);
        }
        if let Some(folder) = &draft.folder
            && !user.ok_or(Error::GuestFolder)?.folders.contains_key(folder)
        {
            return Err(Error::Folder);
        }
        Ok(())
    }

    fn can_post(
        &self,
        author: Option<&str>,
        now: i64,
        paste: &Draft,
        edit: Option<&str>,
        api: bool,
    ) -> Result<(), Error> {
        let user = author.and_then(|name| self.user(name));
        Self::check_draft(user, paste)?;
        let mine = self
            .entries
            .iter()
            .rev()
            .filter(|p| p.author.as_deref() == author);
        let daily = match user {
            None => 10,
            Some(u) if u.pro => 250,
            Some(_) => 20,
        };
        if edit.is_none()
            && mine
                .clone()
                .filter(|p| now >= p.created && now.saturating_sub(p.created) < DAY)
                .nth(daily - 1)
                .is_some()
        {
            return Err(Error::Daily);
        }
        if paste.visibility != Visibility::Public && user.is_some_and(|u| !u.pro) {
            let same =
                mine.filter(|p| p.draft.visibility == paste.visibility && p.visible(author, now));
            let count = same.filter(|p| Some(p.key.as_str()) != edit).count();
            let unchanged = edit
                .and_then(|key| self.paste(key))
                .is_some_and(|p| p.draft.visibility == paste.visibility);
            let limit = if api { 25 } else { 10 };
            match paste.visibility {
                Visibility::Private if !unchanged && count >= 10 => return Err(Error::Private),
                Visibility::Unlisted if !unchanged && count >= limit => {
                    return Err(Error::Unlisted { limit });
                }
                _ => {}
            }
        }
        Ok(())
    }

    pub(crate) fn add_item(&mut self, mut item: Item) -> Result<(), Error> {
        item.id.make_ascii_uppercase();
        if !valid_key(&item.id) || self.items.contains_key(&item.id) {
            return Err(Error::Key);
        }
        if let Some(name) = &item.author
            && !self.tokens.values().any(|n| n == name)
        {
            return Err(Error::User);
        }
        if item.post.content.is_empty() {
            return Err(Error::Empty);
        }
        if !(1..=365).contains(&item.post.expiry_days) {
            return Err(Error::Days);
        }
        self.items.insert(item.id.clone(), item);
        Ok(())
    }
}

fn valid_key(key: &str) -> bool {
    !key.is_empty()
        && key
            .bytes()
            .all(|b| b.is_ascii_alphanumeric() || matches!(b, b'_' | b'-'))
}

fn check_folder(key: &str, name: &str) -> Result<(), Error> {
    if valid_key(key) && !name.trim().is_empty() {
        Ok(())
    } else {
        Err(Error::Folder)
    }
}
