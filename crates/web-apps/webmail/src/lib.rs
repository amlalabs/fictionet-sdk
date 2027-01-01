#![no_std]
//! A simulated mailbox shared by a website and the mail protocols.
//!
//! The program owns the site. Each connection borrows it for one action.
//! Copy sessions and pending work along with the site to fork a run.

extern crate alloc;
mod compose;
mod delivery;
pub mod imap;
pub mod pop3;
mod store;
mod web;
pub use compose::{Attachment, Compose};

use alloc::{
    collections::{BTreeMap, VecDeque},
    string::String,
    vec::Vec,
};
use fictionet_engine_smtp as smtp;
use fictionet_interface_http::Shared;
use fictionet_proto_message::{Address, Mailbox, addresses};

/// A mailbox operation that cannot be completed.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Error {
    /// Unknown account or invalid address.
    Address,
    /// An account is already in use.
    Exists,
    /// No such message in this account.
    Missing,
    /// Message syntax or composition error.
    Message,
    /// No more message numbers or the input exceeded a limit.
    Limit,
}

/// Each delivered message starts in one folder.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum Folder {
    /// New deliveries.
    #[default]
    Inbox,
    /// Submitted mail.
    Sent,
    /// A message kept outside the inbox.
    Archive,
    /// Unwanted mail.
    Spam,
    /// Removed from ordinary listings.
    Trash,
}

/// A rule applied to incoming mail, in insertion order.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Filter {
    /// Match a substring of From or Subject, ignoring ASCII case.
    pub contains: String,
    /// Move to this folder.
    pub folder: Folder,
    /// Queue a copy to this address.
    pub forward: Option<String>,
}

/// An immutable snapshot of the delivered contents, with mailbox flags.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Letter {
    /// Sequence assigned by the account. Never reused.
    pub uid: u32,
    /// The received octets including the original MIME structure.
    pub raw: Shared,
    /// Current folder.
    pub folder: Folder,
    /// Has the reader opened the message?
    pub seen: bool,
    /// Decoded subject.
    pub subject: String,
    /// Originator as displayed.
    pub from: String,
    /// Message identifier without angle brackets, if present.
    pub id: Option<String>,
    /// The identifiers of earlier messages in the thread.
    pub references: Vec<String>,
}

#[derive(Clone, Default)]
struct Account {
    password: String,
    last: u32,
    locked: bool,
    letters: BTreeMap<u32, Letter>,
    rules: Vec<Filter>,
}

/// Accounts, folders, login sessions and the pending delivery queue.
/// Use synthetic passwords only. The simulation stores them in plain text.
#[derive(Clone, Default)]
pub struct Webmail {
    accounts: BTreeMap<String, Account>,
    sessions: BTreeMap<String, web::Session>,
    outbox: VecDeque<store::Pending>,
}

fn address(value: &str) -> Result<Mailbox, Error> {
    let mut parsed = addresses(value).map_err(|_| Error::Address)?;
    let Some(Address::Mailbox(item)) = parsed.pop() else {
        return Err(Error::Address);
    };
    if !parsed.is_empty()
        || item.name.is_some()
        || item.local.is_empty()
        || item.domain.is_empty()
        || !value.is_ascii()
        || value != alloc::format!("{}@{}", item.local, item.domain)
    {
        return Err(Error::Address);
    }
    Ok(item)
}

impl Webmail {
    /// Create a simulated account with an ASCII mailbox address.
    ///
    /// # Errors
    /// Invalid address or password, or the address is already registered.
    pub fn add_account(&mut self, address: &str, password: &str) -> Result<(), Error> {
        self::address(address)?;
        if password.is_empty() {
            return Err(Error::Address);
        }
        let name = address.to_ascii_lowercase();
        if self.accounts.contains_key(&name) {
            return Err(Error::Exists);
        }
        self.accounts.insert(
            name,
            Account {
                password: password.into(),
                ..Account::default()
            },
        );
        Ok(())
    }

    fn authenticate(&self, account: &str, password: &str) -> bool {
        self.accounts
            .get(&account.to_ascii_lowercase())
            .is_some_and(|a| a.password == password)
    }

    /// List inbox messages in delivery order without changing the read flag.
    pub fn inbox(&self, address: &str) -> impl DoubleEndedIterator<Item = &Letter> {
        self.accounts
            .get(&address.to_ascii_lowercase())
            .into_iter()
            .flat_map(|a| a.letters.values())
            .filter(|m| m.folder == Folder::Inbox)
    }

    /// Read any message by its permanent number, even in Trash.
    #[must_use]
    pub fn letter(&self, account: &str, id: u32) -> Option<&Letter> {
        self.accounts
            .get(&account.to_ascii_lowercase())?
            .letters
            .get(&id)
    }

    fn erase(&mut self, account: &str, id: u32) -> bool {
        self.accounts
            .get_mut(&account.to_ascii_lowercase())
            .and_then(|a| a.letters.remove(&id))
            .is_some()
    }
}

impl Webmail {
    fn login(&self, c: &smtp::Credentials) -> bool {
        (c.authorization.is_empty() || c.authorization.eq_ignore_ascii_case(&c.username))
            && self.authenticate(&c.username, &c.password)
    }

    fn uid_next(&self, account: &str) -> u32 {
        self.accounts
            .get(&account.to_ascii_lowercase())
            .map_or(1, |a| a.last.saturating_add(1))
    }

    fn lock(&mut self, account: &str) -> bool {
        self.accounts
            .get_mut(&account.to_ascii_lowercase())
            .is_some_and(|a| !core::mem::replace(&mut a.locked, true))
    }

    fn unlock(&mut self, account: &str) {
        if let Some(a) = self.accounts.get_mut(&account.to_ascii_lowercase()) {
            a.locked = false;
        }
    }
}
