use crate::{
    Enabled, Error, Event, Imap, Request, Response, Role, State, Status, Text, Wait, proto,
};
use crate::{Mailbox, Operation, Pending, mailbox::uses};
use alloc::{string::String, vec::Vec};
use proto::{Attribute, Command as C, Mode, Progress};

impl Enabled {
    pub(super) fn enable(&mut self, k: &str) -> bool {
        match k.to_ascii_uppercase().as_str() {
            "IMAP4REV2" => {
                self.rev2 = true;
                self.utf8 = true;
            }
            "UTF8=ACCEPT" => self.utf8 = true,
            "CONDSTORE" => self.condstore = true,
            "QRESYNC" => {
                self.qresync = true;
                self.condstore = true;
            }
            _ => return false,
        }
        true
    }
}

impl Imap {
    pub(super) const fn credentials(&self) -> bool {
        self.config.secure || self.config.allow_cleartext
    }

    pub(super) fn receive(&mut self, c: u8) -> Result<(), Error> {
        let mode = match (self.role, self.wait) {
            (Role::Client, _) => Mode::Response,
            (_, Wait::Idle | Wait::Sasl) => Mode::Line,
            _ if self.enabled.rev2 && self.config.literals == proto::Literals::Sync => {
                Mode::Request(proto::Literals::Minus)
            }
            _ => Mode::Request(self.config.literals),
        };
        match self.decoder.push(mode, c) {
            Ok(Progress::More) => (),
            Ok(Progress::Continue(_)) => self.write(&Response::Continue(String::from("Ready")))?,
            Ok(Progress::Complete(frame)) => {
                self.last = self.now;
                if self.role == Role::Client {
                    self.reply(frame.response()?)?;
                } else {
                    self.request(&frame)?;
                }
            }
            Err(proto::Error::TooBig | proto::Error::Limit) if self.role == Role::Server => {
                self.output = b"* BYE [TOOBIG] Frame too large\r\n".to_vec();
                self.close();
            }
            Err(e) => return Err(e.into()),
        }
        Ok(())
    }

    pub(super) fn fail(&mut self) {
        if self.role == Role::Server {
            self.output = b"* BYE Invalid framing\r\n".to_vec();
        }
        self.close();
    }

    pub(super) fn upgrade(&mut self) {
        self.discard();
        self.caps.clear();
        self.enabled = Enabled::default();
        self.wait = Wait::Ready;
        self.state = State::Tls;
        self.event = Some(Event::StartTls);
    }

    pub(super) fn write(&mut self, r: &Response) -> Result<(), Error> {
        let bytes = r.encode()?;
        if bytes.len() > self.config.limits.frame {
            return Err(proto::Error::Limit.into());
        }
        self.output = bytes;
        Ok(())
    }

    pub(super) fn allowed(&self, c: &C) -> bool {
        let selected = matches!(self.state, State::Selected(_));
        let authed = selected || self.state == State::Authenticated;
        let login = self.state == State::Unauthenticated;
        match c {
            C::Capability | C::Noop | C::Logout | C::Id(_) => login || authed,
            C::StartTls => login && !self.config.secure && self.config.start_tls,
            C::Login(u, p) => login && self.credentials() && u.is_ascii() && p.is_ascii(),
            C::Authenticate(..) => login && self.credentials(),
            C::Enable(_) => self.state == State::Authenticated && !self.selected_once,
            C::Select(s) => authed && (s.qresync.is_none() || self.enabled.qresync),
            C::Store(s) => selected && (!self.mailbox.no_mod_seq || s.unchanged_since.is_none()),
            C::Fetch(f) => {
                selected
                    && (!f.vanished || self.enabled.qresync)
                    && (!self.mailbox.no_mod_seq
                        || (f.changed_since.is_none() && !f.items.contains(&Attribute::ModSeq)))
            }
            C::Search(s) => {
                selected
                    && (!self.mailbox.no_mod_seq || !uses(&s.keys, true))
                    && (!self.enabled.utf8 || self.enabled.rev2 || s.charset.is_none())
            }
            C::Check | C::Close | C::Unselect | C::Expunge(_) | C::Copy(..) | C::Move(..) => {
                selected
            }
            C::Append(p) => authed && (!p.utf8 || self.enabled.utf8),
            _ => authed,
        }
    }

    pub(super) fn begin(&mut self, request: &Request) {
        match &request.command {
            C::Select(s) => {
                self.selected_once = true;
                self.changes = crate::Changes::None;
                self.state = State::Authenticated;
                self.mailbox = Mailbox::default();
                self.enabled.condstore |= s.condstore || s.qresync.is_some();
            }
            C::Fetch(f) => {
                self.enabled.condstore |=
                    f.changed_since.is_some() || f.items.contains(&Attribute::ModSeq);
            }
            C::Store(s) => self.enabled.condstore |= s.unchanged_since.is_some(),
            C::Search(s) => self.enabled.condstore |= uses(&s.keys, true),
            C::Status(_, fields) => {
                for name in fields {
                    if name.eq_ignore_ascii_case("HIGHESTMODSEQ") {
                        self.enabled.condstore = true;
                    }
                }
            }
            _ => (),
        }
        self.pending = Some(Pending {
            tag: request.tag.clone(),
            op: Operation::new(&request.command),
            fetched: false,
            removed: false,
            search: crate::mailbox::Results::new(&request.command),
        });
    }

    pub(super) fn complete(&mut self, info: &Text) -> Result<(), Error> {
        let request = self.pending.take().ok_or(Error::State)?;
        self.wait = Wait::Ready;
        self.auth = None;
        self.pieces.clear();
        if info.status != Status::Ok {
            if matches!(request.op, Operation::Select { .. }) {
                self.mailbox = Mailbox::default();
            }
            return Ok(());
        }
        match request.op {
            Operation::Authenticate => self.state = State::Authenticated,
            Operation::Tls => self.upgrade(),
            Operation::Logout => self.close(),
            Operation::Select { examine, .. } => {
                let read = info.code == Some(proto::Code::ReadOnly);
                self.state = State::Selected(examine || read);
            }
            Operation::Close | Operation::Unselect => {
                self.state = State::Authenticated;
                self.mailbox = Mailbox::default();
            }
            _ => (),
        }
        Ok(())
    }

    pub(super) fn capabilities_from(&mut self, names: Vec<String>) {
        self.caps = names;
        if self.has("IMAP4rev2") && !self.has("IMAP4rev1") {
            self.enabled.enable("IMAP4rev2");
        }
    }

    pub(super) fn has(&self, s: &str) -> bool {
        for name in &self.caps {
            if name.eq_ignore_ascii_case(s) {
                return true;
            }
        }
        false
    }
}
