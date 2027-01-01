use crate::{Changes, Operation};
use crate::{
    Command, Error, Event, Imap, Literals, Request, Response, State, Status, Wait, proto, sasl,
};
use alloc::{format, string::String};
use base64ct::{Base64, Encoding};
use proto::Command as C;

impl Imap {
    pub(super) fn submit(&mut self, cmd: &Command) -> Result<(), Error> {
        match cmd {
            Command::Send(request) if self.pending.is_none() => self.send(request),
            Command::Done if self.wait == Wait::Idle => {
                self.output = b"DONE\r\n".to_vec();
                self.wait = Wait::Done;
                Ok(())
            }
            Command::Respond(data) if self.wait == Wait::Challenge => {
                let line = match data {
                    Some(b) if b.len() <= self.config.sasl.bytes => Base64::encode_string(b),
                    Some(_) => return Err(Error::Sasl),
                    None => String::from("*"),
                };
                if line.len() + 2 > self.config.limits.line {
                    return Err(proto::Error::Limit.into());
                }
                self.output = format!("{line}\r\n").into_bytes();
                self.wait = Wait::Ready;
                Ok(())
            }
            _ => Err(Error::State),
        }
    }

    fn send(&mut self, request: &Request) -> Result<(), Error> {
        if !self.allowed(&request.command) || !self.offered(&request.command) {
            return Err(Error::State);
        }
        let mut deferred = None;
        let mut short = None;
        if let C::Authenticate(name, Some(data)) = &request.command {
            if data.len() > self.config.sasl.bytes {
                return Err(Error::Sasl);
            }
            if !self.enabled.rev2 && !self.has("SASL-IR") {
                let line = format!("{}\r\n", Base64::encode_string(data)).into_bytes();
                if line.len() > self.config.limits.line {
                    return Err(proto::Error::Limit.into());
                }
                deferred = Some(line);
                short = Some(Request {
                    tag: request.tag.clone(),
                    command: C::Authenticate(name.clone(), None),
                });
            }
        }
        if let C::Append(p) = &request.command {
            let msg = crate::message::Message::parse(&p.message, self.config.message)
                .map_err(|_| proto::Error::Encoding)?;
            if !self.enabled.rev2 && !p.utf8 && !msg.headers.is_ascii() {
                return Err(Error::State);
            }
        }
        let policy = if self.has("LITERAL+") {
            Literals::Plus
        } else if self.has("LITERAL-") || self.enabled.rev2 {
            Literals::Minus
        } else {
            Literals::Sync
        };
        let request = short.as_ref().unwrap_or(request);
        let pieces = request.encode(policy)?;
        let mut decoder = proto::Decoder::new(self.config.limits);
        for piece in &pieces {
            for &c in piece {
                if let proto::Progress::Complete(f) =
                    decoder.push(proto::Mode::Request(policy), c)?
                {
                    f.request(self.enabled.utf8)?;
                }
            }
        }
        self.pieces = pieces.into();
        self.output = self.pieces.pop_front().ok_or(Error::State)?;
        if let Some(line) = deferred {
            self.pieces.push_back(line);
        }
        self.begin(request);
        self.last = self.now;
        Ok(())
    }

    fn offered(&self, c: &C) -> bool {
        match c {
            C::Login(..) => !self.has("LOGINDISABLED"),
            C::Authenticate(name, _) => {
                sasl::Mechanism::parse(name).is_some() && self.has(&format!("AUTH={name}"))
            }
            C::StartTls => self.has("STARTTLS"),
            C::Idle => self.enabled.rev2 || self.has("IDLE"),
            C::Enable(_) => self.has("ENABLE") || self.has("IMAP4rev2"),
            C::Namespace => self.enabled.rev2 || self.has("NAMESPACE"),
            C::Move(..) => self.enabled.rev2 || self.has("MOVE"),
            C::Expunge(Some(_)) => self.enabled.rev2 || self.has("UIDPLUS"),
            C::Id(_) => self.has("ID"),
            C::Unselect => self.enabled.rev2 || self.has("UNSELECT"),
            C::Create(_, uses) if !uses.is_empty() => self.has("CREATE-SPECIAL-USE"),
            C::List(list) => {
                for name in &list.select {
                    if name.eq_ignore_ascii_case("SPECIAL-USE") && !self.has("SPECIAL-USE") {
                        return false;
                    }
                }
                for item in &list.returns {
                    if let proto::Value::Atom(name) = item {
                        if name.eq_ignore_ascii_case("SPECIAL-USE") && !self.has("SPECIAL-USE") {
                            return false;
                        }
                        if name.eq_ignore_ascii_case("STATUS")
                            && !self.enabled.rev2
                            && !self.has("LIST-STATUS")
                        {
                            return false;
                        }
                    }
                }
                true
            }
            C::Select(s) if s.condstore => self.has("CONDSTORE"),
            C::Fetch(f)
                if f.changed_since.is_some() || f.items.contains(&proto::Attribute::ModSeq) =>
            {
                self.has("CONDSTORE")
            }
            C::Store(s) if s.unchanged_since.is_some() => self.has("CONDSTORE"),
            C::Search(s) => {
                if crate::mailbox::uses(&s.keys, true) && !self.has("CONDSTORE") {
                    return false;
                }
                if let Some(options) = &s.returns
                    && !self.enabled.rev2
                {
                    for option in options {
                        if option.eq_ignore_ascii_case("SAVE") && !self.has("SEARCHRES") {
                            return false;
                        }
                    }
                    return self.has("ESEARCH");
                }
                true
            }
            _ => true,
        }
    }

    pub(super) fn reply(&mut self, r: Response) -> Result<(), Error> {
        if self.state == State::Greeting {
            let Response::Status(info) = &r else {
                return Err(Error::State);
            };
            self.state = match info.status {
                Status::Ok => State::Unauthenticated,
                Status::PreAuth if self.credentials() => State::Authenticated,
                Status::Bye => State::Closed,
                _ => return Err(Error::State),
            };
        }
        match &r {
            Response::Continue(s) => return self.continuation(s),
            Response::Data(data) => {
                if let proto::Data::Fetch(_, pairs) = data {
                    self.changes.observe(pairs);
                }
                self.observe(data);
            }
            Response::Status(info) => {
                self.code(info);
                if info.status == Status::Bye
                    && !matches!(self.pending.as_ref().map(|r| r.op), Some(Operation::Logout))
                {
                    self.close();
                }
            }
            Response::Done(tag, info) => {
                let request = self.pending.as_ref().ok_or(Error::State)?;
                if *tag != request.tag || (!self.pieces.is_empty() && info.status == Status::Ok) {
                    return Err(Error::State);
                }
                self.complete(info)?;
                if self.state != State::Tls {
                    self.code(info);
                }
                if let Changes::Observed(seq) = core::mem::take(&mut self.changes)
                    && matches!(self.state, State::Selected(_))
                    && !self.mailbox.no_mod_seq
                {
                    self.mailbox.highest_mod_seq = self.mailbox.highest_mod_seq.max(Some(seq));
                }
            }
        }
        self.event = Some(Event::Reply(r));
        Ok(())
    }

    fn continuation(&mut self, text: &str) -> Result<(), Error> {
        let op = self.pending.as_ref().ok_or(Error::State)?.op;
        if let Some(next) = self.pieces.pop_front() {
            self.output = if op == Operation::Authenticate && !text.is_empty() {
                b"*\r\n".to_vec()
            } else {
                next
            };
            return Ok(());
        }
        match op {
            Operation::Idle if self.wait == Wait::Ready => {
                self.wait = Wait::Idle;
                self.event = Some(Event::Idle);
            }
            Operation::Authenticate => match Base64::decode_vec(text) {
                Ok(bytes) if bytes.len() <= self.config.sasl.bytes => {
                    self.wait = Wait::Challenge;
                    self.event = Some(Event::Challenge(bytes));
                }
                _ => self.output = b"*\r\n".to_vec(),
            },
            _ => return Err(Error::State),
        }
        Ok(())
    }
}
