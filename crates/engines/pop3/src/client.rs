use crate::{Command, Error, Event, Pop3, Request, State, Status, Wait, proto, sasl};
use alloc::{format, string::String, vec::Vec};
use base64ct::{Base64, Encoding};

impl Pop3 {
    pub(super) fn submit(&mut self, cmd: &Command) -> Result<(), Error> {
        match cmd {
            Command::Send(request) if self.pending.is_none() && self.allowed(request) => {
                self.send(request)?;
                self.last = self.now;
            }
            Command::Respond(data) if self.wait == Wait::Respond => {
                let text = match data {
                    None => String::from("*"),
                    Some(bytes) if bytes.len() <= self.config.sasl.bytes => {
                        Base64::encode_string(bytes)
                    }
                    Some(_) => return Err(Error::Sasl),
                };
                if text.len() + 2 > self.config.limits.sasl {
                    return Err(proto::Error::Limit.into());
                }
                self.output = format!("{text}\r\n").into_bytes();
                self.wait = Wait::Ready;
            }
            _ => return Err(Error::State),
        }
        Ok(())
    }

    fn send(&mut self, request: &Request) -> Result<(), Error> {
        let limits = self.config.limits;
        let encoded = request.encode(limits);
        if let Request::Auth(name, Some(data)) = request {
            if data.len() > self.config.sasl.bytes {
                return Err(Error::Sasl);
            }
            if encoded == Err(proto::Error::Limit) {
                // A long initial response goes after the empty challenge.
                let short = Request::Auth(name.clone(), None);
                let line = short.encode(limits)?;
                let response = format!("{}\r\n", Base64::encode_string(data)).into_bytes();
                if response.len() > limits.sasl {
                    return Err(proto::Error::Limit.into());
                }
                self.initial = Some(response);
                self.output = line;
                self.pending = Some(short);
                return Ok(());
            }
        }
        self.output = encoded?;
        self.pending = Some(match request {
            Request::Pass(_) => Request::Pass(String::new()),
            Request::Auth(name, _) => Request::Auth(name.clone(), None),
            other => other.clone(),
        });
        Ok(())
    }

    fn offered(&self, name: &str) -> bool {
        for cap in &self.caps {
            let mut words = cap.split_ascii_whitespace();
            if words.next().is_some_and(|k| k.eq_ignore_ascii_case("SASL")) {
                for m in words {
                    if m.eq_ignore_ascii_case(name) {
                        return true;
                    }
                }
            }
        }
        false
    }

    fn allowed(&self, r: &Request) -> bool {
        let auth = self.state == State::Authorization;
        let transaction = self.state == State::Transaction;
        match r {
            Request::Capa | Request::Quit => auth || transaction,
            Request::Stls => auth && self.config.stls && !self.secure(),
            Request::User(_) => auth && self.credentials(),
            Request::Pass(_) => auth && self.credentials() && self.user.is_some(),
            Request::Auth(m, initial) => {
                auth && self.credentials()
                    && sasl::Mechanism::parse(m).is_some()
                    && (initial.is_none() || self.offered(m))
            }
            _ => transaction,
        }
    }

    pub(super) fn reply(&mut self, line: &[u8]) -> Result<(), Error> {
        if self.status.is_some() {
            let mail = matches!(self.pending, Some(Request::Retr(_) | Request::Top(..)));
            if let Some(data) = self.block.push(line, mail, self.config.limits)? {
                let status = self.status.take().ok_or(Error::State)?;
                self.complete(status, Some(data))?;
            }
            return Ok(());
        }
        let auth = matches!(self.pending, Some(Request::Auth(..)));
        let status = match Status::parse(line, self.config.limits) {
            Ok(status) => status,
            Err(proto::Error::Base64) if auth => {
                self.output = b"*\r\n".to_vec();
                return Ok(());
            }
            Err(e) => return Err(e.into()),
        };
        if self.state == State::Greeting {
            if matches!(status, Status::Ok(_)) {
                self.state = State::Authorization;
            } else {
                self.close();
            }
            self.event = Some(Event::Reply(status, None));
            return Ok(());
        }
        if let Status::Challenge(data) = &status {
            if !auth {
                return Err(Error::State);
            }
            if data.len() > self.config.sasl.bytes {
                self.output = b"*\r\n".to_vec();
                return Ok(());
            }
            if let Some(initial) = self.initial.take() {
                self.output = if data.is_empty() {
                    initial
                } else {
                    b"*\r\n".to_vec()
                };
                return Ok(());
            }
            self.wait = Wait::Respond;
            self.event = Some(Event::Reply(status, None));
            return Ok(());
        }
        if matches!(status, Status::Ok(_)) && self.pending.as_ref().is_some_and(Request::multiline)
        {
            self.status = Some(status);
            return Ok(());
        }
        self.complete(status, None)
    }

    fn complete(&mut self, status: Status, data: Option<Vec<u8>>) -> Result<(), Error> {
        let request = self.pending.take().ok_or(Error::State)?;
        self.user = None;
        if self.initial.take().is_some() && matches!(status, Status::Ok(_)) {
            return Err(Error::State);
        }
        if matches!(request, Request::Quit) {
            self.close();
        } else if matches!(status, Status::Ok(_)) {
            match request {
                Request::Stls => self.upgrade(),
                Request::User(name) => self.user = Some(name),
                Request::Pass(_) | Request::Auth(..) => self.state = State::Transaction,
                Request::Capa => {
                    let b = data.as_deref().ok_or(Error::State)?;
                    let lines = core::str::from_utf8(b).map_err(|_| Error::State)?;
                    self.caps.clear();
                    for line in lines.lines() {
                        if line.is_empty() {
                            return Err(Error::State);
                        }
                        self.caps.push(String::from(line));
                    }
                }
                _ => (),
            }
        }
        self.event = Some(Event::Reply(status, data));
        Ok(())
    }
}
