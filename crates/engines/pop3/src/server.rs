use crate::{Command, Entry, Error, Event, Pop3, Request, Role, State, Status, Wait, proto, sasl};
use alloc::{format, string::String, vec, vec::Vec};
use base64ct::{Base64, Encoding};

impl Pop3 {
    pub(super) fn receive(&mut self, c: u8) -> Result<(), Error> {
        let l = self.config.limits;
        let max = if self.role == Role::Client {
            if self.status.is_some() {
                if matches!(self.pending, Some(Request::Retr(_) | Request::Top(..))) {
                    l.line.saturating_add(1)
                } else {
                    l.status.saturating_add(1)
                }
            } else if matches!(self.pending, Some(Request::Auth(..))) {
                l.sasl.max(l.status)
            } else {
                l.status
            }
        } else if self.wait == Wait::Sasl {
            l.sasl
        } else {
            l.command
        };
        if self.line.len() >= max || (self.line.last() == Some(&13)) != (c == 10) {
            return Err(proto::Error::LineEnding.into());
        }
        self.line.push(c);
        if c != 10 {
            return Ok(());
        }
        self.last = self.now;
        let line = core::mem::take(&mut self.line);
        if self.role == Role::Client {
            return self.reply(&line);
        }
        if self.wait == Wait::Sasl {
            return self.sasl_line(&line[..line.len() - 2]);
        }
        if let Ok(cmd) = Request::parse(&line, l) {
            self.request(cmd)
        } else {
            self.user = None;
            self.err("Invalid command")
        }
    }

    pub(super) fn fail(&mut self) {
        if self.role == Role::Server {
            self.output = b"-ERR Invalid framing\r\n".to_vec();
        }
        self.close();
    }

    fn ok(&mut self, msg: &str) -> Result<(), Error> {
        self.output = Status::Ok(String::from(msg)).encode(self.config.limits)?;
        Ok(())
    }

    fn err(&mut self, msg: &str) -> Result<(), Error> {
        self.output = Status::Err(String::from(msg)).encode(self.config.limits)?;
        Ok(())
    }

    fn request(&mut self, cmd: Request) -> Result<(), Error> {
        let user = self.user.take();
        match cmd {
            Request::Capa => self.capa(),
            Request::Quit if self.state == State::Authorization => {
                self.ok("Goodbye")?;
                self.close();
                Ok(())
            }
            Request::Stls
                if self.state == State::Authorization && self.config.stls && !self.secure() =>
            {
                self.ok("Begin TLS")?;
                self.upgrade();
                Ok(())
            }
            _ if self.state == State::Transaction => self.transaction(&cmd),
            Request::User(name) if self.credentials() => {
                self.user = Some(name);
                self.ok("Send password")
            }
            Request::Pass(password) if self.credentials() && user.is_some() => {
                self.wait = Wait::Verify;
                self.event = Some(Event::Verify(sasl::Credentials {
                    username: user.ok_or(Error::State)?,
                    password,
                    authorization: String::new(),
                }));
                Ok(())
            }
            Request::Auth(name, data) if self.credentials() => {
                if let Some(m) = sasl::Mechanism::parse(&name)
                    && let Ok((server, action)) =
                        sasl::Server::start(m, data.as_deref(), self.config.sasl)
                {
                    self.auth = Some(server);
                    self.action(action)
                } else {
                    self.err("Authentication failed")
                }
            }
            _ => self.err("Not permitted"),
        }
    }

    pub(super) fn upgrade(&mut self) {
        self.discard();
        self.caps.clear();
        self.state = State::Tls;
        self.event = Some(Event::StartTls);
    }

    fn capa(&mut self) -> Result<(), Error> {
        self.ok("Capability list follows")?;
        self.output.extend_from_slice(b"TOP\r\nUIDL\r\n");
        if self.config.stls && !self.secure() {
            self.output.extend_from_slice(b"STLS\r\n");
        }
        if self.credentials() {
            self.output
                .extend_from_slice(b"USER\r\nSASL PLAIN LOGIN SCRAM-SHA-256\r\n");
        }
        self.output.extend_from_slice(b".\r\n");
        Ok(())
    }

    fn transaction(&mut self, cmd: &Request) -> Result<(), Error> {
        match *cmd {
            Request::Noop => self.ok("OK"),
            Request::Quit => {
                let mut marks = Vec::new();
                for (i, &deleted) in self.deleted.iter().enumerate() {
                    if deleted {
                        marks.push(i as u32 + 1);
                    }
                }
                self.wait = Wait::Update;
                self.state = State::Update;
                self.event = Some(Event::Update(marks));
                Ok(())
            }
            Request::Rset => {
                self.deleted.fill(false);
                self.ok("Reset")
            }
            Request::Stat => {
                let mut count = 0usize;
                let mut total = 0u64;
                for (i, entry) in self.entries.iter().enumerate() {
                    if !self.deleted[i] {
                        count += 1;
                        total += entry.octets;
                    }
                }
                self.ok(&format!("{count} {total}"))
            }
            Request::List(number) => self.list(number, false),
            Request::Uidl(number) => self.list(number, true),
            Request::Dele(n) if self.visible(n) => {
                self.deleted[n as usize - 1] = true;
                self.ok("Marked for deletion")
            }
            Request::Retr(n) if self.visible(n) => {
                self.retrieve(n, None);
                Ok(())
            }
            Request::Top(n, k) if self.visible(n) => {
                self.retrieve(n, Some(k));
                Ok(())
            }
            _ => self.err("Invalid command or message"),
        }
    }

    fn visible(&self, n: u32) -> bool {
        n > 0 && n as usize <= self.entries.len() && !self.deleted[n as usize - 1]
    }

    fn row(&self, n: u32, uid: bool) -> String {
        let entry = &self.entries[n as usize - 1];
        if uid {
            format!("{n} {}", entry.uid)
        } else {
            format!("{n} {}", entry.octets)
        }
    }

    fn list(&mut self, number: Option<u32>, uid: bool) -> Result<(), Error> {
        if let Some(n) = number {
            if !self.visible(n) {
                return self.err("No such message");
            }
            return self.ok(&self.row(n, uid));
        }
        let mut data = Vec::new();
        for n in 1..=self.entries.len() as u32 {
            if self.visible(n) {
                let row = self.row(n, uid);
                if row.len() + 2 > self.config.limits.status
                    || row.len() + 2 > self.config.limits.message.saturating_sub(data.len())
                {
                    return self.err("Listing too large");
                }
                data.extend_from_slice(row.as_bytes());
                data.extend_from_slice(b"\r\n");
            }
        }
        self.ok("Listing follows")?;
        self.output.append(&mut data);
        self.output.extend_from_slice(b".\r\n");
        Ok(())
    }

    fn retrieve(&mut self, n: u32, top: Option<u32>) {
        self.wait = Wait::Retrieve(n, top);
        self.event = Some(Event::Retrieve(n, top));
    }

    fn open(&mut self, entries: &mut Vec<Entry>) -> Result<(), Error> {
        if entries.len() > self.config.messages || entries.len() > u32::MAX as usize {
            return Err(Error::Snapshot);
        }
        let mut total = 0u64;
        for e in entries.iter() {
            if !proto::unique_id(&e.uid) {
                return Err(Error::Snapshot);
            }
            total = total.checked_add(e.octets).ok_or(Error::Snapshot)?;
        }
        self.ok("Maildrop locked")?;
        self.auth = None;
        self.deleted = vec![false; entries.len()];
        self.entries = core::mem::take(entries);
        self.state = State::Transaction;
        self.wait = Wait::Ready;
        Ok(())
    }

    pub(super) fn answer(&mut self, cmd: &mut Command) -> Result<(), Error> {
        match (self.wait, cmd) {
            (Wait::Lookup, Command::Verifier(v, nonce)) => {
                let server = self.auth.as_mut().ok_or(Error::State)?;
                match server.challenge(v.clone(), nonce) {
                    Ok(data) => self.action(sasl::Action::Challenge(data)),
                    Err(_) => self.reject(),
                }
            }
            (Wait::Verify, Command::Open(entries)) => self.open(entries),
            (Wait::Retrieve(n, top), Command::Message(data)) => {
                if data.len() as u64 != self.entries[n as usize - 1].octets {
                    return Err(Error::Snapshot);
                }
                let mut block = proto::message(data, top, self.config.limits)?;
                self.ok("Message follows")?;
                self.output.append(&mut block);
                self.wait = Wait::Ready;
                Ok(())
            }
            (Wait::Verify | Wait::Lookup | Wait::Retrieve(..), Command::Reject) => self.reject(),
            (Wait::Update, Command::Updated(ok)) => {
                if *ok {
                    self.ok("Goodbye")?;
                } else {
                    self.err("Update failed")?;
                }
                self.close();
                Ok(())
            }
            _ => Err(Error::State),
        }
    }

    fn reject(&mut self) -> Result<(), Error> {
        self.auth = None;
        self.wait = Wait::Ready;
        self.err("Request failed")
    }

    fn sasl_line(&mut self, line: &[u8]) -> Result<(), Error> {
        let server = self.auth.as_mut().ok_or(Error::State)?;
        if let Ok(s) = core::str::from_utf8(line)
            && let Ok(data) = Base64::decode_vec(s)
            && let Ok(action) = server.receive(&data)
        {
            return self.action(action);
        }
        self.reject()
    }

    fn action(&mut self, action: sasl::Action) -> Result<(), Error> {
        match action {
            sasl::Action::Challenge(data) => {
                self.wait = Wait::Sasl;
                self.output = Status::Challenge(data).encode(self.config.limits)?;
            }
            sasl::Action::Lookup {
                username,
                authorization,
            } => {
                self.wait = Wait::Lookup;
                self.event = Some(Event::Lookup(username, authorization));
            }
            sasl::Action::Verify(c) => {
                self.wait = Wait::Verify;
                self.event = Some(Event::Verify(c));
            }
            sasl::Action::Authenticated => {
                self.wait = Wait::Verify;
                self.event = Some(Event::Authenticated);
            }
        }
        Ok(())
    }
}
