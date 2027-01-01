use crate::Operation;
use crate::{
    Command, Error, Event, Imap, Literals, Request, Response, State, Status, Text, Wait, message,
    proto, sasl,
};
use alloc::{
    format,
    string::{String, ToString},
};
use base64ct::{Base64, Encoding};
use proto::Command as C;

fn text(status: Status, msg: &str) -> Text {
    Text {
        status,
        code: None,
        message: String::from(msg),
    }
}

impl Imap {
    fn advertised(&self) -> String {
        let mut caps = String::from(
            "IMAP4rev1 IMAP4rev2 ENABLE IDLE NAMESPACE ID UIDPLUS MOVE SPECIAL-USE CREATE-SPECIAL-USE CONDSTORE QRESYNC UTF8=ACCEPT SASL-IR UNSELECT ESEARCH SEARCHRES LIST-EXTENDED LIST-STATUS",
        );
        match self.config.literals {
            Literals::Plus => caps.push_str(" LITERAL+"),
            Literals::Minus => caps.push_str(" LITERAL-"),
            Literals::Sync => (),
        }
        if self.state == State::Unauthenticated {
            if !self.config.secure && self.config.start_tls {
                caps.push_str(" STARTTLS");
            }
            if self.credentials() {
                caps.push_str(" AUTH=PLAIN AUTH=LOGIN AUTH=SCRAM-SHA-256");
            } else {
                caps.push_str(" LOGINDISABLED");
            }
        }
        caps
    }

    pub(super) fn greet(&mut self) -> Result<(), Error> {
        let mut hello = text(Status::Ok, "IMAP ready");
        hello.code = Some(format!("CAPABILITY {}", self.advertised()).parse()?);
        self.write(&Response::Status(hello))
    }

    pub(super) fn request(&mut self, frame: &proto::Frame) -> Result<(), Error> {
        if self.wait == Wait::Sasl {
            return self.sasl_line(frame.bytes());
        }
        if self.wait == Wait::Idle {
            if frame.bytes().eq_ignore_ascii_case(b"DONE\r\n") {
                return self.finish(text(Status::Ok, "IDLE completed"));
            }
            return self.finish(text(Status::Bad, "Expected DONE"));
        }
        let Ok(req) = frame.request(self.enabled.utf8) else {
            return self.invalid(frame.bytes());
        };
        if let C::Append(p) = &req.command
            && p.utf8
            && !self.enabled.utf8
            && matches!(self.state, State::Authenticated | State::Selected(_))
        {
            return self.write(&Response::Done(
                req.tag,
                text(Status::No, "Enable UTF8 first"),
            ));
        }
        if !self.allowed(&req.command) {
            return self.write(&Response::Done(req.tag, text(Status::Bad, "Not permitted")));
        }
        if let C::Append(p) = &req.command {
            let Ok(msg) = message::Message::parse(&p.message, self.config.message) else {
                return self.write(&Response::Done(
                    req.tag,
                    text(Status::No, "Message exceeds limits"),
                ));
            };
            if !msg.headers.is_ascii() && !p.utf8 && !self.enabled.rev2 {
                return self.write(&Response::Done(req.tag, text(Status::No, "UTF8 required")));
            }
        }
        if matches!(self.state, State::Selected(true))
            && matches!(req.command, C::Store(_) | C::Expunge(_) | C::Move(..))
        {
            return self.write(&Response::Done(
                req.tag,
                text(Status::No, "Read-only mailbox"),
            ));
        }
        let closed =
            matches!(self.state, State::Selected(_)) && matches!(req.command, C::Select(_));
        self.begin(&req);
        if closed {
            self.output = b"* OK [CLOSED] Previous mailbox closed\r\n".to_vec();
        }
        self.dispatch(req)
    }

    fn dispatch(&mut self, req: Request) -> Result<(), Error> {
        match req.command {
            C::Capability => self.auto(&format!("* CAPABILITY {}\r\n", self.advertised())),
            C::Logout => self.auto("* BYE Logging out\r\n"),
            C::Id(_) => self.auto("* ID NIL\r\n"),
            C::Noop if !matches!(self.state, State::Selected(_)) => self.auto(""),
            C::StartTls => self.finish(text(Status::Ok, "Begin TLS")),
            C::Login(username, password) => {
                self.wait = Wait::Verify;
                self.event = Some(Event::Verify(sasl::Credentials {
                    username,
                    password,
                    authorization: String::new(),
                }));
                Ok(())
            }
            C::Authenticate(name, data) => self.authenticate(&name, data.as_deref()),
            C::Enable(names) => {
                let mut result = String::from("* ENABLED");
                for name in names {
                    let old = self.enabled;
                    if self.enabled.enable(&name) && old != self.enabled {
                        result.push(' ');
                        result.push_str(&name.to_ascii_uppercase());
                    }
                }
                result.push_str("\r\n");
                self.auto(&result)
            }
            C::Idle => {
                self.wait = Wait::Idle;
                self.event = Some(Event::Idle);
                self.write(&Response::Continue(String::from("idling")))
            }
            _ => {
                self.wait = Wait::Store;
                self.event = Some(Event::Request(req));
                Ok(())
            }
        }
    }

    fn invalid(&mut self, line: &[u8]) -> Result<(), Error> {
        let info = text(Status::Bad, "Invalid command");
        if let Some(t) = line.split(|&b| b == 32).next()
            && let Ok(tag) = core::str::from_utf8(t)
            && self
                .write(&Response::Done(tag.to_string(), info.clone()))
                .is_ok()
        {
            return Ok(());
        }
        self.write(&Response::Status(info))
    }

    fn auto(&mut self, prelude: &str) -> Result<(), Error> {
        let mut out = prelude.as_bytes().to_vec();
        self.finish(text(Status::Ok, "Completed"))?;
        out.append(&mut self.output);
        if out.len() > self.config.limits.frame {
            return Err(proto::Error::Limit.into());
        }
        self.output = out;
        Ok(())
    }

    fn finish(&mut self, mut info: Text) -> Result<(), Error> {
        let req = self.pending.as_ref().ok_or(Error::State)?;
        let highest = matches!(info.code, Some(proto::Code::HighestModSeq(_)));
        if info.status == Status::Ok
            && matches!(self.state, State::Selected(_))
            && self.enabled.condstore
            && !self.mailbox.no_mod_seq
            && self.mailbox.highest_mod_seq.is_none()
            && !highest
        {
            return Err(Error::State);
        }
        if (info.status == Status::Ok && req.search.is_some())
            || (req.op == Operation::Close && highest)
            || (info.status == Status::Ok
                && req.removed
                && self.enabled.qresync
                && !self.mailbox.no_mod_seq
                && matches!(req.op, Operation::Expunge(_) | Operation::Move(_))
                && !highest)
        {
            return Err(Error::State);
        }
        if info.status == Status::Ok
            && let Operation::Select { examine, .. } = req.op
        {
            if !self.mailbox.ready(self.enabled) {
                return Err(Error::State);
            }
            if examine {
                info.code = Some(proto::Code::ReadOnly);
            } else if info.code.is_none() {
                info.code = Some(proto::Code::ReadWrite);
            } else if !matches!(
                info.code,
                Some(proto::Code::ReadOnly | proto::Code::ReadWrite)
            ) {
                return Err(Error::State);
            }
        }
        self.write(&Response::Done(req.tag.clone(), info.clone()))?;
        if highest {
            self.code(&info);
        }
        self.complete(&info)
    }

    pub(super) fn answer(&mut self, cmd: &Command) -> Result<(), Error> {
        match cmd {
            Command::Finish(info)
                if matches!(self.wait, Wait::Store | Wait::Verify)
                    || (self.wait == Wait::Lookup && info.status != Status::Ok) =>
            {
                self.finish(info.clone())
            }
            Command::Verifier(record, nonce) if self.wait == Wait::Lookup => {
                let srv = self.auth.as_mut().ok_or(Error::State)?;
                match srv.challenge(record.clone(), nonce) {
                    Ok(challenge) => self.action(sasl::Action::Challenge(challenge)),
                    Err(_) => self.finish(text(Status::No, "Authentication failed")),
                }
            }
            Command::Notice(info) if matches!(self.wait, Wait::Store | Wait::Idle) => {
                self.write(&Response::Status(info.clone()))?;
                self.code(info);
                if info.status == Status::Bye {
                    self.close();
                }
                Ok(())
            }
            Command::Data(proto::Data::Search(ids, seq)) if self.wait == Wait::Store => {
                self.search(ids, *seq)
            }
            Command::Data(d) if matches!(self.wait, Wait::Store | Wait::Idle) => {
                self.check_data(d)?;
                self.write(&Response::Data(d.clone()))?;
                self.observe(d);
                Ok(())
            }
            _ => Err(Error::State),
        }
    }

    fn authenticate(&mut self, name: &str, data: Option<&[u8]>) -> Result<(), Error> {
        if let Some(m) = sasl::Mechanism::parse(name)
            && let Ok((server, action)) = sasl::Server::start(m, data, self.config.sasl)
        {
            self.auth = Some(server);
            return self.action(action);
        }
        self.finish(text(Status::No, "Authentication failed"))
    }

    fn sasl_line(&mut self, line: &[u8]) -> Result<(), Error> {
        let line = line.strip_suffix(b"\r\n").ok_or(Error::State)?;
        if line == b"*" {
            return self.finish(text(Status::Bad, "Cancelled"));
        }
        let server = self.auth.as_mut().ok_or(Error::State)?;
        if let Ok(s) = core::str::from_utf8(line)
            && let Ok(data) = Base64::decode_vec(s)
        {
            if let Ok(action) = server.receive(&data) {
                return self.action(action);
            }
            return self.finish(text(Status::No, "Authentication failed"));
        }
        self.finish(text(Status::Bad, "Invalid base64"))
    }

    fn action(&mut self, action: sasl::Action) -> Result<(), Error> {
        match action {
            sasl::Action::Challenge(data) => {
                self.wait = Wait::Sasl;
                self.write(&Response::Continue(Base64::encode_string(&data)))?;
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
