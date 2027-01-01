//! Local delivery for SMTP servers and outgoing envelopes for SMTP clients.
use crate::{Error, Webmail};
use alloc::collections::BTreeSet;
use fictionet_engine_smtp::{Command, Decision, Event, Message, Reply};

fn reject(code: u16, text: &str) -> Decision {
    Decision::Reject(Reply {
        code,
        text: text.into(),
    })
}

fn decision(result: Result<(), Error>) -> Decision {
    match result {
        Ok(()) => Decision::Accept,
        Err(Error::Address) => reject(550, "5.1.1 No such local mailbox"),
        Err(Error::Limit) => reject(552, "5.2.2 Mailbox full"),
        Err(Error::Message) => reject(554, "5.6.0 Invalid message"),
        Err(Error::Missing | Error::Exists) => reject(451, "4.3.0 Local delivery failed"),
    }
}

impl Webmail {
    /// Remove the oldest outgoing message, including mail queued by forwarding.
    ///
    /// The caller takes responsibility for transport. Retain the envelope and
    /// bytes until the SMTP client reports the outcome for each recipient.
    /// Retry temporary failures in the caller's queue. A lost final reply
    /// can leave delivery uncertain.
    pub fn give_mail(&mut self) -> Option<Message> {
        self.outbox.pop_front().map(crate::store::Pending::message)
    }

    /// Answer one SMTP server question. Send the returned command to that
    /// connection, keeping it for retry if the engine is busy.
    ///
    /// Only registered envelope recipients are accepted. Each distinct mailbox
    /// receives one copy, regardless of the To and Cc headers. Forwarding rules
    /// can queue a new message. Password checks use the local accounts.
    /// SCRAM lookup is declined. The caller handles TLS and connection notices.
    pub fn smtp(&mut self, event: Event) -> Option<Command> {
        Some(match event {
            Event::Sender(_) => Command::Decide(Decision::Accept),
            Event::Recipient(recipient) => {
                let local = self
                    .accounts
                    .contains_key(&recipient.to.to_ascii_lowercase());
                Command::Decide(decision(local.then_some(()).ok_or(Error::Address)))
            }
            Event::Message(message) => Command::Decide(decision(self.deliver_all(message))),
            Event::Verify(credentials) => Command::Verified(self.login(&credentials)),
            Event::Lookup { .. } => Command::Account(None),
            _ => return None,
        })
    }

    fn deliver_all(&mut self, mut message: Message) -> Result<(), Error> {
        let mut seen = BTreeSet::new();
        message.recipients.retain_mut(|recipient| {
            recipient.to.make_ascii_lowercase();
            seen.insert(recipient.to.clone())
        });
        let Some((last, others)) = message.recipients.split_last() else {
            return Err(Error::Address);
        };
        // Check every mailbox before writing any. With numbers available,
        // parsing the same bytes succeeds for all recipients or fails on the
        // first one before it can change a mailbox or queue a forward.
        for recipient in &message.recipients {
            if !self.accounts.contains_key(&recipient.to) {
                return Err(Error::Address);
            }
            if self.uid_next(&recipient.to) == u32::MAX {
                return Err(Error::Limit);
            }
        }
        let raw = fictionet_interface_http::Shared::from(message.bytes);
        for recipient in others {
            self.deliver_shared(&recipient.to, raw.clone())?;
        }
        self.deliver_shared(&last.to, raw)?;
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::{Command, Decision, Event, Message, Webmail};
    use crate::{Filter, Folder};
    use fictionet_engine_smtp::{Mail, Recipient};

    #[test]
    fn an_exhausted_mailbox_stops_delivery_to_every_recipient() {
        let mut site = Webmail::default();
        let users = ["first@site.test", "last@site.test"];
        for name in users {
            site.add_account(name, "book").unwrap();
        }
        site.add_filter(
            users[0],
            Filter {
                contains: "notes".into(),
                folder: Folder::Inbox,
                forward: Some("elsewhere@remote.test".into()),
            },
        )
        .unwrap();
        site.accounts.get_mut(users[1]).unwrap().last = u32::MAX - 1;
        let message = Message {
            mail: Mail::default(),
            recipients: users
                .into_iter()
                .map(|to| Recipient {
                    to: to.into(),
                    ..Recipient::default()
                })
                .collect(),
            bytes: b"Subject: Notes\r\n\r\nPage\r\n".to_vec(),
        };
        assert!(
            matches!(site.smtp(Event::Message(message)), Some(Command::Decide(Decision::Reject(r))) if r.code == 552)
        );
        assert_eq!(site.uid_next(users[0]), 1);
        assert!(site.inbox(users[0]).next().is_none());
        assert!(site.give_mail().is_none());
    }
}
