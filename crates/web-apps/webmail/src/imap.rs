//! Read-only IMAP access to INBOX. Pair one [`Session`] with each server.
//!
//! LOGIN and SASL PLAIN use the account's full address. The caller handles
//! TLS. SELECT and EXAMINE freeze the inbox until the next selection.
//! FETCH and UID FETCH support UID, FLAGS, RFC822.SIZE and whole messages
//! via BODY[], BODY.PEEK[] or RFC822. Other store requests receive NO.

use crate::Webmail;
use alloc::{
    string::{String, ToString},
    vec,
    vec::Vec,
};
use fictionet_engine_imap::{
    Command, Enabled, Event,
    proto::{
        Attribute, Code, Command as Request, Data, Fetch, SectionKind, SequenceSet, Status, Text,
        Value,
    },
};
use fictionet_interface_http::Shared;

/// Per-connection account and selection. Clone both with the server and site.
#[derive(Clone, Default)]
pub struct Session {
    account: Option<String>,
    selected: Vec<Message>,
}

#[derive(Clone)]
struct Message {
    uid: u32,
    raw: Shared,
    seen: bool,
}

fn completed(code: Option<Code>) -> Text {
    Text {
        status: Status::Ok,
        code,
        message: "Completed".into(),
    }
}

fn refused() -> Command {
    Command::Finish(Text {
        status: Status::No,
        code: None,
        message: "Request refused".into(),
    })
}

impl Session {
    /// Supply the server's `enabled()` and an event from `give_above()`.
    /// Send the commands in order with `take_above()`, draining writes
    /// between commands. Each FETCH literal is materialized on demand.
    pub fn answer<'a>(
        &'a mut self,
        site: &Webmail,
        enabled: Enabled,
        event: Event,
    ) -> impl Iterator<Item = Command> + Clone + use<'a> {
        let mut replies = Vec::new();
        let mut fetch = None;
        match event {
            Event::Verify(c) if site.login(&c) => {
                self.account = Some(c.username.to_ascii_lowercase());
                replies.push(Command::Finish(completed(None)));
            }
            Event::Request(request) if self.account.is_some() => match request.command {
                Request::Select(s) => {
                    self.selected.clear();
                    if s.mailbox.eq_ignore_ascii_case("INBOX") {
                        replies = self.select(site, enabled);
                    } else {
                        replies.push(refused());
                    }
                }
                Request::Fetch(query) => {
                    fetch = Fields::new(query);
                    replies.push(if fetch.is_some() {
                        Command::Finish(completed(None))
                    } else {
                        refused()
                    });
                }
                Request::Unselect | Request::Close => {
                    self.selected.clear();
                    replies.push(Command::Finish(completed(None)));
                }
                Request::Check | Request::Noop => replies.push(Command::Finish(completed(None))),
                _ => replies.push(refused()),
            },
            Event::Request(_) | Event::Verify(_) | Event::Lookup(..) | Event::Authenticated => {
                replies.push(refused());
            }
            Event::Closed => *self = Self::default(),
            Event::Idle | Event::StartTls | Event::Reply(_) | Event::Challenge(_) => (),
        }
        let selected = &self.selected;
        fetch
            .into_iter()
            .flat_map(move |fields| fields.rows(selected))
            .chain(replies)
    }

    fn select(&mut self, site: &Webmail, enabled: Enabled) -> Vec<Command> {
        let Some(account) = self.account.as_deref() else {
            return vec![refused()];
        };
        self.selected = site
            .inbox(account)
            .map(|m| Message {
                uid: m.uid,
                raw: m.raw.clone(),
                seen: m.seen,
            })
            .collect();
        let notice = |code| Command::Notice(completed(Some(code)));
        let mut answer = vec![
            Command::Data(Data::Flags(vec!["\\Seen".into()])),
            Command::Data(Data::Exists(self.selected.len() as u32)),
        ];
        if enabled.rev2 {
            answer.push(Command::Data(Data::List(
                false,
                Vec::new(),
                None,
                "INBOX".into(),
                Vec::new(),
            )));
        } else {
            answer.push(Command::Data(Data::Recent(0)));
            if let Some(n) = self.selected.iter().position(|m| !m.seen) {
                answer.push(notice(Code::Unseen(n as u32 + 1)));
            }
        }
        answer.extend([
            notice(Code::PermanentFlags(Vec::new())),
            notice(Code::UidValidity(1)),
            notice(Code::UidNext(site.uid_next(account))),
            notice(Code::NoModSeq),
        ]);
        answer.push(Command::Finish(completed(Some(Code::ReadOnly))));
        answer
    }
}

#[derive(Clone)]
struct Fields {
    by_uid: bool,
    ranges: Vec<(Option<u32>, Option<u32>)>,
    names: Vec<&'static str>,
}

impl Fields {
    fn new(query: Fetch) -> Option<Self> {
        let SequenceSet::Ranges(ranges) = query.set else {
            return None;
        };
        if query.changed_since.is_some() || query.vanished {
            return None;
        }
        let mut names = Vec::new();
        if query.uid {
            names.push("UID");
        }
        for item in query.items {
            let name = match item {
                Attribute::Uid => "UID",
                Attribute::Flags => "FLAGS",
                Attribute::Size => "RFC822.SIZE",
                Attribute::Rfc822(name) if name == "RFC822" => "RFC822",
                Attribute::Section(s)
                    if s.path.is_empty() && s.kind == SectionKind::Body && s.partial.is_none() =>
                {
                    "BODY[]"
                }
                _ => return None,
            };
            if !names.contains(&name) {
                names.push(name);
            }
        }
        Some(Self {
            by_uid: query.uid,
            ranges,
            names,
        })
    }

    fn rows(self, messages: &[Message]) -> impl Iterator<Item = Command> + Clone {
        let last = if self.by_uid {
            messages.last().map_or(0, |m| m.uid)
        } else {
            messages.len() as u32
        };
        messages.iter().enumerate().filter_map(move |(i, message)| {
            let seq = i as u32 + 1;
            let id = if self.by_uid { message.uid } else { seq };
            let matches = self.ranges.iter().any(|&(a, b)| {
                let (a, b) = (a.unwrap_or(last), b.unwrap_or(last));
                (a.min(b)..=a.max(b)).contains(&id)
            });
            if !matches {
                return None;
            }
            let values = self
                .names
                .iter()
                .map(|&name| {
                    let value = match name {
                        "UID" => Value::Atom(message.uid.to_string()),
                        "RFC822.SIZE" => Value::Atom(message.raw.as_ref().len().to_string()),
                        "FLAGS" if message.seen => Value::List(vec![Value::Atom("\\Seen".into())]),
                        "FLAGS" => Value::List(Vec::new()),
                        _ => Value::Literal(message.raw.as_ref().to_vec()),
                    };
                    (name.into(), value)
                })
                .collect();
            Some(Command::Data(Data::Fetch(seq, values)))
        })
    }
}
