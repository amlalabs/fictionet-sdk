use super::*;
use fictionet_codec::{Fed, Parse};
use fictionet_core::take;
use fictionet_protocols::http1::Event as Parsed;

fn method(bytes: &[u8]) -> Method {
    if bytes == b"HEAD" {
        Method::Head
    } else if bytes == b"CONNECT" {
        Method::Connect
    } else {
        Method::Other
    }
}

impl<B: AsRef<[u8]> + Clone, const HEAD: usize> Http1<B, HEAD> {
    pub(super) fn discard(&mut self, count: usize) -> Result<(), Error> {
        match &mut self.held {
            Some(piece) if count <= piece.len() => {
                piece.skip(count);
                Ok(())
            }
            None if count == 0 => Ok(()),
            _ => Err(Error::Sequence),
        }
    }

    fn parsed(&mut self, event: Parsed, before: usize, used: usize) -> Result<(), Error> {
        let heard = match event {
            Parsed::Request { method: span, .. } => {
                Heard::Method(method(span.of(&self.head).ok_or(Error::Sequence)?))
            }
            Parsed::Status { status, .. } => Heard::Status(status),
            Parsed::Head { framing, close } => Heard::Head { framing, close },
            Parsed::Body(span) => {
                let prefix = span.start.checked_sub(before).ok_or(Error::Sequence)?;
                let total = prefix.checked_add(span.len()).ok_or(Error::Sequence)?;
                if total != used {
                    return Err(Error::Sequence);
                }
                self.discard(prefix)?;
                Heard::Body(take(&mut self.held, span.len()).ok_or(Error::Sequence)?)
            }
            Parsed::End => Heard::End,
            Parsed::Field { .. } | Parsed::Trailer { .. } => return Ok(()),
        };
        self.heard(heard)
    }

    pub(super) fn receive(&mut self, now: Time) -> Result<bool, Error> {
        let before = self.position;
        let used;
        let progress;
        let head = self.read == Phase::Head;
        {
            let bytes = match &self.held {
                Some(piece) => piece.as_ref(),
                None => &[],
            };
            let mut source = Piece::new(bytes);
            progress = self.reader.step(now, &mut source).is_some();
            used = source.start();
            if head {
                let end = self.head_len.checked_add(used).ok_or(Error::HeadTooLong)?;
                let target = self
                    .head
                    .get_mut(self.head_len..end)
                    .ok_or(Error::HeadTooLong)?;
                target.copy_from_slice(bytes.get(..used).ok_or(Error::Sequence)?);
                self.head_len = end;
            }
        }
        if head {
            self.discard(used)?;
        }
        let mut emitted = false;
        self.position = self.position.checked_add(used).ok_or(Error::Sequence)?;
        match self.reader.next() {
            Some(Ok(Fed::More(event) | Fed::Last(event))) => {
                emitted = true;
                if !head && !matches!(event, Parsed::Body(_)) {
                    self.discard(used)?;
                }
                self.parsed(event, before, used)?;
            }
            Some(Err(error)) => return Err(Error::Protocol(error)),
            None if self.read != Phase::Head => self.discard(used)?,
            None => {}
        }
        Ok(progress || used != 0 || emitted)
    }

    pub(super) fn send_head(&mut self, now: Time, bytes: Piece<B>) -> Result<(), Error> {
        if self.write != Phase::Head {
            return Err(Error::Sequence);
        }
        if bytes.len() > HEAD {
            return Err(Error::HeadTooLong);
        }
        let mut parser = match self.role {
            Role::Server => Message::response(self.method),
            Role::Client => Message::request(),
        };
        let mut source = Piece::new(bytes.as_ref());
        let mut running = true;
        let mut found = false;
        let mut request_method = self.method;
        let mut status = 0;
        let mut close = false;
        let mut error = None;
        while running {
            let progress = parser.step(now, &mut source).is_some();
            match parser.next() {
                Some(Ok(Fed::More(event) | Fed::Last(event))) => match event {
                    Parsed::Request { method: span, .. } => match span.of(bytes.as_ref()) {
                        Some(bytes) => request_method = method(bytes),
                        None => {
                            error = Some(Error::Sequence);
                            running = false;
                        }
                    },
                    Parsed::Status { status: value, .. } => status = value,
                    Parsed::Head { close: value, .. } => {
                        found = true;
                        close = value;
                        running = false;
                    }
                    _ => {}
                },
                Some(Err(value)) => {
                    error = Some(Error::Protocol(value));
                    running = false;
                }
                None if !progress => running = false,
                None => {}
            }
        }
        if let Some(error) = error {
            return Err(error);
        }
        if !found || !source.is_empty() {
            return Err(Error::Sequence);
        }
        if status == 101 {
            return Err(Error::Upgrade);
        }
        if matches!(self.role, Role::Client) {
            self.method = request_method;
            self.reset_read();
        }
        self.closing |= close;
        self.write_status = status;
        self.writer = parser;
        self.write = transition(self.write, Signal::Head).ok_or(Error::Sequence)?;
        self.wire = Some(bytes);
        self.drain_write(now)?;
        Ok(())
    }

    pub(super) fn drain_write(&mut self, now: Time) -> Result<(), Error> {
        self.writer.step(now, &mut Piece::new(&[][..]));
        match self.writer.next() {
            Some(Ok(Fed::Last(Parsed::End))) => self.finish_write(),
            Some(Err(error)) => Err(Error::Protocol(error)),
            _ => Ok(()),
        }
    }

    pub(super) fn send_body(&mut self, now: Time, bytes: Piece<B>) -> Result<(), Error> {
        if self.write == Phase::Tunnel {
            self.wire = Some(bytes);
            return Ok(());
        }
        if self.write != Phase::Body {
            return Err(Error::Sequence);
        }
        let mut source = Piece::new(bytes.as_ref());
        let mut running = true;
        let mut ended = false;
        let mut error = None;
        while running {
            let progress = self.writer.step(now, &mut source).is_some();
            match self.writer.next() {
                Some(Ok(Fed::Last(Parsed::End))) => {
                    ended = true;
                    running = false;
                }
                Some(Err(value)) => {
                    error = Some(Error::Protocol(value));
                    running = false;
                }
                _ if !progress => running = false,
                _ => {}
            }
        }
        if let Some(error) = error {
            return Err(error);
        }
        if !source.is_empty() {
            return Err(Error::Sequence);
        }
        self.wire = Some(bytes);
        if ended {
            self.finish_write()?;
        }
        Ok(())
    }

    pub(super) fn pump(&mut self, now: Time) -> bool {
        let mut running = self.event.is_none() && self.read != Phase::Closed;
        let mut did = false;
        while running {
            if self.read == Phase::Done {
                running = false;
            } else if self.read == Phase::Tunnel {
                match self.held.take() {
                    Some(bytes) if !bytes.is_empty() => {
                        self.event = Some(Event::Tunnel(bytes));
                        did = true;
                    }
                    _ => {}
                }
                running = false;
            } else {
                match self.receive(now) {
                    Ok(true) => did = true,
                    Ok(false) => running = false,
                    Err(error) => {
                        self.fail(error);
                        did = true;
                    }
                }
            }
            if self.event.is_some() {
                running = false;
            } else if !running && self.held.as_ref().is_some_and(|piece| piece.is_empty()) {
                self.held = None;
            }
        }
        did
    }
}

impl<B: AsRef<[u8]> + Clone, const HEAD: usize> Takes<Input<B>> for Http1<B, HEAD> {
    fn room(&self) -> bool {
        self.event.is_none()
            && self.held.is_none()
            && !self.eof
            && !matches!(self.read, Phase::Done | Phase::Closed)
    }
    fn take(&mut self, now: Time, input: Input<B>) {
        match input {
            Input::Bytes(bytes) => self.held = Some(bytes),
            Input::End => {
                self.eof = true;
                self.closing = true;
                if self.read == Phase::Tunnel
                    || (matches!(self.role, Role::Server)
                        && self.read == Phase::Head
                        && self.head_len == 0)
                {
                    self.read = Phase::Closed;
                    self.write = Phase::Closed;
                    self.close_ready = true;
                    self.event = Some(Event::Closed);
                } else if self.read == Phase::Head && self.head_len == 0 {
                    self.fail(Error::Protocol(fictionet_protocols::http1::Error::Cut));
                } else {
                    match self.reader.end() {
                        Ok(()) => {}
                        Err(error) => self.fail(Error::Protocol(error)),
                    }
                }
            }
        }
        self.pump(now);
    }
}

impl<B: AsRef<[u8]> + Clone, const HEAD: usize> Takes<Command<B>> for Http1<B, HEAD> {
    fn room(&self) -> bool {
        self.wire.is_none() && self.event.is_none() && self.write != Phase::Closed
    }
    fn take(&mut self, now: Time, command: Command<B>) {
        let result = match command {
            Command::Head(bytes) => self.send_head(now, bytes),
            Command::Body(bytes) => self.send_body(now, bytes),
            Command::End if self.write == Phase::Body => {
                self.closing = true;
                match self.writer.end() {
                    Ok(()) => self.drain_write(now),
                    Err(error) => Err(Error::Protocol(error)),
                }
            }
            Command::End => {
                self.read = Phase::Closed;
                self.write = Phase::Closed;
                self.held = None;
                self.close_ready = true;
                Ok(())
            }
        };
        if let Err(error) = result {
            self.fail(error);
        }
    }
}
