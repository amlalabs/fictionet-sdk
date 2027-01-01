//! Preserve the original mail and keep a small index for web views.
use super::{Account, Error, Filter, Folder, Letter, Shared, Webmail, address, smtp};
use alloc::{format, string::String, vec, vec::Vec};
use fictionet_proto_message::{Limits, Message, decode_words, message_ids};

const MARK: &str = "X-Webmail-Forwarded-By";

/// Share the saved message until a transport takes ownership.
#[derive(Clone)]
pub struct Pending {
    pub from: String,
    pub to: String,
    pub raw: Shared,
    pub forward: bool,
}

impl Account {
    pub(super) fn store(&mut self, bytes: Shared, folder: Folder) -> Result<(u32, bool), Error> {
        let parsed =
            Message::parse(bytes.as_ref(), Limits::default()).map_err(|_| Error::Message)?;
        let forwarded = parsed.field(MARK).is_some();
        let field = |key| parsed.field(key).map(|v| v.unfolded()).unwrap_or_default();
        let mut references = message_ids(&field("References"));
        if references.is_empty() {
            references = message_ids(&field("In-Reply-To"));
        }
        let uid = self
            .last
            .checked_add(1)
            .filter(|n| *n < u32::MAX)
            .ok_or(Error::Limit)?;
        let entry = Letter {
            uid,
            folder,
            seen: folder == Folder::Sent,
            subject: decode_words(&field("Subject")),
            from: decode_words(&field("From")),
            id: message_ids(&field("Message-ID")).into_iter().next(),
            references,
            raw: bytes,
        };
        self.letters.insert(uid, entry);
        self.last = uid;
        Ok((uid, forwarded))
    }
}

impl Letter {
    fn root(&self) -> Option<&str> {
        self.references
            .first()
            .or(self.id.as_ref())
            .map(String::as_str)
    }

    fn matches(&self, needle: &str) -> bool {
        self.subject.to_ascii_lowercase().contains(needle)
            || self.from.to_ascii_lowercase().contains(needle)
    }
}

impl Webmail {
    /// File a message received for a local envelope recipient.
    /// The first matching filter decides the destination and optional forwarding.
    ///
    /// # Errors
    /// Unknown recipient, malformed mail or the end of the account's number space.
    pub fn deliver(&mut self, recipient: &str, bytes: Vec<u8>) -> Result<u32, Error> {
        self.deliver_shared(recipient, bytes.into())
    }

    pub(super) fn deliver_shared(&mut self, recipient: &str, bytes: Shared) -> Result<u32, Error> {
        let recipient = recipient.to_ascii_lowercase();
        let account = self.accounts.get_mut(&recipient).ok_or(Error::Address)?;
        let (uid, forwarded) = account.store(bytes, Folder::Inbox)?;
        let letter = account.letters.get_mut(&uid).ok_or(Error::Missing)?;
        if let Some(rule) = account.rules.iter().find(|f| letter.matches(&f.contains)) {
            letter.folder = rule.folder;
            // Two accounts can forward to each other. Stop after the first hop.
            if !forwarded && let Some(to) = &rule.forward {
                self.outbox.push_back(Pending {
                    from: recipient,
                    to: to.clone(),
                    raw: letter.raw.clone(),
                    forward: true,
                });
            }
        }
        Ok(uid)
    }

    /// Append a first-match rule. An empty pattern matches every delivery.
    ///
    /// # Errors
    /// Unknown account, invalid forwarding address or forwarding to self.
    pub fn add_filter(&mut self, account: &str, mut filter: Filter) -> Result<(), Error> {
        if let Some(to) = &filter.forward {
            address(to)?;
            if to.eq_ignore_ascii_case(account) {
                return Err(Error::Address);
            }
        }
        filter.contains.make_ascii_lowercase();
        self.accounts
            .get_mut(&account.to_ascii_lowercase())
            .ok_or(Error::Address)?
            .rules
            .push(filter);
        Ok(())
    }

    /// Move a message without changing its stable number.
    ///
    /// # Errors
    /// Missing account or message.
    pub fn file(&mut self, account: &str, uid: u32, folder: Folder) -> Result<(), Error> {
        let letter = self
            .accounts
            .get_mut(&account.to_ascii_lowercase())
            .and_then(|a| a.letters.get_mut(&uid))
            .ok_or(Error::Missing)?;
        letter.folder = folder;
        Ok(())
    }

    /// Search decoded originators and subjects, in reverse delivery order.
    pub fn search(
        &self,
        account: &str,
        folder: Option<Folder>,
        term: &str,
    ) -> impl Iterator<Item = &Letter> {
        let needle = term.to_ascii_lowercase();
        self.accounts
            .get(&account.to_ascii_lowercase())
            .into_iter()
            .flat_map(|a| a.letters.values().rev())
            .filter(move |m| folder.is_none_or(|f| m.folder == f) && m.matches(&needle))
    }

    /// Read the conversation with this message, including saved replies.
    pub fn thread(&self, account: &str, uid: u32) -> impl Iterator<Item = &Letter> {
        let first = self.letter(account, uid);
        self.accounts
            .get(&account.to_ascii_lowercase())
            .into_iter()
            .flat_map(|a| a.letters.values())
            .filter(move |m| {
                m.uid == uid
                    || first
                        .and_then(Letter::root)
                        .is_some_and(|root| m.root() == Some(root))
            })
    }
}

impl Pending {
    pub fn message(self) -> smtp::Message {
        let Self {
            from,
            to,
            raw,
            forward,
        } = self;
        let bytes = if forward {
            let mut out = format!("{MARK}: {from}\r\n").into_bytes();
            out.extend_from_slice(raw.as_ref());
            out
        } else {
            raw.as_ref().to_vec()
        };
        smtp::Message {
            mail: smtp::Mail {
                from,
                ..smtp::Mail::default()
            },
            recipients: vec![smtp::Recipient {
                to,
                ..smtp::Recipient::default()
            }],
            bytes,
        }
    }
}
