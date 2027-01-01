//! POP3 access to the inbox. Pair one [`Session`] with each server engine.
//!
//! The engine handles commands, dot stuffing and deletion marks. A successful
//! password check locks one account for POP3 and fixes its message numbers.
//! New deliveries are visible at the next login. TLS belongs to the caller.

use crate::Webmail;
use alloc::{
    string::{String, ToString},
    vec::Vec,
};
use fictionet_engine_pop3::{Command, Entry, Event};
use fictionet_interface_http::Shared;

/// A locked snapshot. Clone it together with the engine and the site.
#[derive(Clone, Default)]
pub struct Session {
    account: Option<String>,
    messages: Vec<(u32, Shared)>,
}

impl Session {
    /// Pass server events from `give_above`, including [`Event::Closed`].
    /// Submit the answer with `take_above`. Keep it for retry if the port
    /// is busy. Handle transport upgrades separately. This store supports
    /// USER/PASS and SASL PLAIN. SCRAM lookup is refused.
    pub fn answer(&mut self, site: &mut Webmail, event: Event) -> Option<Command> {
        match event {
            Event::Verify(c)
                if self.account.is_none() && site.login(&c) && site.lock(&c.username) =>
            {
                self.messages = site
                    .inbox(&c.username)
                    .map(|letter| (letter.uid, letter.raw.clone()))
                    .collect();
                self.account = Some(c.username.to_ascii_lowercase());
                let entries = self
                    .messages
                    .iter()
                    .map(|(uid, raw)| Entry {
                        uid: uid.to_string(),
                        octets: raw.as_ref().len() as u64,
                    })
                    .collect();
                Some(Command::Open(entries))
            }
            Event::Verify(_) | Event::Lookup(..) | Event::Authenticated => Some(Command::Reject),
            Event::Retrieve(number, _) => Some(match self.message(number) {
                Some((_, raw)) => Command::Message(raw.as_ref().to_vec()),
                None => Command::Reject,
            }),
            Event::Update(numbers) => {
                let success = self.commit(site, &numbers);
                self.release(site);
                Some(Command::Updated(success))
            }
            Event::Closed => {
                self.release(site);
                None
            }
            Event::StartTls | Event::Reply(..) => None,
        }
    }

    /// Release the lock without applying marks if a connection is abandoned
    /// or the engine refuses the snapshot because of its configured limits.
    pub fn release(&mut self, site: &mut Webmail) {
        if let Some(account) = self.account.take() {
            site.unlock(&account);
            self.messages.clear();
        }
    }

    fn message(&self, number: u32) -> Option<&(u32, Shared)> {
        self.messages.get(number.checked_sub(1)? as usize)
    }

    fn commit(&self, site: &mut Webmail, numbers: &[u32]) -> bool {
        let Some(account) = &self.account else {
            return false;
        };
        // Validate the complete deletion set before changing the mailbox.
        if numbers.windows(2).any(|pair| pair[0] >= pair[1])
            || !numbers.iter().all(|&n| {
                self.message(n)
                    .is_some_and(|(uid, _)| site.letter(account, *uid).is_some())
            })
        {
            return false;
        }
        numbers.iter().all(|&n| {
            self.message(n)
                .is_some_and(|(uid, _)| site.erase(account, *uid))
        })
    }
}
