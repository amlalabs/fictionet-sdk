//! One HTTP connection, with one outstanding exchange and pull backpressure.
//!
//! Heads are bounded by `HEAD` and copied into fixed storage so a handler can
//! inspect fields split across transport buffers. Bodies remain in `Piece`s.
//! Outgoing heads are complete wire heads; body commands contain wire body
//! bytes, including chunk delimiters when using chunked framing. Validation
//! precedes transmission. CONNECT hands subsequent bytes through unchanged.
//! Trailer fields are checked and discarded. Protocol upgrades other than
//! CONNECT are refused.

use fictionet_codec::{Fed, Parse};
use crate::shape::{drive, Takes, Timed};
use fictionet_core::{FromIter, Piece, SM, Source, Time, take};
use fictionet_protocols::http1::{Event as Parsed, Framing, Message, Method};

/// Transport input. End means a clean end of the byte stream.
pub enum Input<B> {
    Bytes(Piece<B>),
    End,
}

/// Handler output. A head contains no body bytes. End closes a close-delimited
/// body, or the connection once its framed message is complete.
pub enum Command<B> {
    Head(Piece<B>),
    Body(Piece<B>),
    End,
}

/// Facts and payload delivered to the handler. Head bytes include the start
/// line and final empty line. Body bytes exclude transfer framing.
pub enum Event<B, const HEAD: usize> {
    Head {
        bytes: [u8; HEAD],
        len: usize,
        framing: Framing,
    },
    Body(Piece<B>),
    End,
    Tunnel(Piece<B>),
    Closed,
    Error(Error),
}

/// Output to the transport. Close follows any already accepted bytes.
pub enum Wire<B> {
    Bytes(Piece<B>),
    Close,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Error {
    Protocol(fictionet_protocols::http1::Error),
    HeadTooLong,
    Sequence,
    Upgrade,
}

#[derive(Clone, Copy)]
enum Role {
    Server,
    Client,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Phase {
    Head,
    Body,
    Done,
    Tunnel,
    Closed,
}

#[derive(Clone, Copy)]
enum Signal {
    Head,
    End,
    Connect,
    Close,
}

// RFC 9112 sections 6 and 9: a head selects framing; its complete body ends
// the message. Only a completed CONNECT response switches protocols.
fn transition(phase: Phase, signal: Signal) -> Option<Phase> {
    match (phase, signal) {
        (_, Signal::Close) => Some(Phase::Closed),
        (Phase::Head, Signal::Head) => Some(Phase::Body),
        (Phase::Body, Signal::End) => Some(Phase::Done),
        (Phase::Done, Signal::Connect) => Some(Phase::Tunnel),
        _ => None,
    }
}

/// A server or client connection. The byte owner is supplied by the world.
/// The engine uses no allocator. `B` is cloned only when splitting a held buffer.
pub struct Http1<B, const HEAD: usize> {
    role: Role,
    method: Method,
    read: Phase,
    write: Phase,
    reader: Message<HEAD>,
    writer: Message<HEAD>,
    held: Option<Piece<B>>,
    event: Option<Event<B, HEAD>>,
    wire: Option<Piece<B>>,
    head: [u8; HEAD],
    head_len: usize,
    position: usize,
    read_status: u16,
    write_status: u16,
    closing: bool,
    close_ready: bool,
    eof: bool,
}

fn method(bytes: &[u8]) -> Method {
    if bytes == b"HEAD" {
        Method::Head
    } else if bytes == b"CONNECT" {
        Method::Connect
    } else {
        Method::Other
    }
}

fn informational(status: u16) -> bool {
    (100..200).contains(&status)
}

fn connected(method: Method, status: u16) -> bool {
    method == Method::Connect && (200..300).contains(&status)
}

impl<B, const HEAD: usize> Http1<B, HEAD> {
    pub const fn server() -> Self {
        Self::new(Role::Server)
    }

    pub const fn client() -> Self {
        Self::new(Role::Client)
    }

    const fn new(role: Role) -> Self {
        Self {
            role,
            method: Method::Other,
            read: match role {
                Role::Server => Phase::Head,
                Role::Client => Phase::Done,
            },
            write: match role {
                Role::Server => Phase::Done,
                Role::Client => Phase::Head,
            },
            reader: match role {
                Role::Server => Message::request(),
                Role::Client => Message::response(Method::Other),
            },
            writer: match role {
                Role::Server => Message::response(Method::Other),
                Role::Client => Message::request(),
            },
            held: None,
            event: None,
            wire: None,
            head: [0; HEAD],
            head_len: 0,
            position: 0,
            read_status: 0,
            write_status: 0,
            closing: false,
            close_ready: false,
            eof: false,
        }
    }

    fn fail(&mut self, error: Error) {
        if let Some(phase) = transition(self.read, Signal::Close) {
            self.read = phase;
            self.write = phase;
        }
        self.held = None;
        self.wire = None;
        self.event = Some(Event::Error(error));
        self.close_ready = true;
    }

    fn reset_read(&mut self) {
        self.reader = match self.role {
            Role::Server => Message::request(),
            Role::Client => Message::response(self.method),
        };
        self.head_len = 0;
        self.position = 0;
        self.read_status = 0;
        self.read = Phase::Head;
    }

    fn reuse(&mut self) {
        if self.read == Phase::Done && self.write == Phase::Done {
            if self.closing {
                self.close_ready = true;
                self.read = Phase::Closed;
                self.write = Phase::Closed;
            } else {
                match self.role {
                    Role::Server => self.reset_read(),
                    Role::Client => {
                        self.writer = Message::request();
                        self.write = Phase::Head;
                    }
                }
            }
        }
    }

    fn finish_read(&mut self) -> Result<(), Error>
    where
        B: AsRef<[u8]>,
    {
        self.read = transition(self.read, Signal::End).ok_or(Error::Sequence)?;
        match self.role {
            Role::Client if connected(self.method, self.read_status) => {
                if self.write != Phase::Done {
                    return Err(Error::Sequence);
                }
                self.read = transition(self.read, Signal::Connect).ok_or(Error::Sequence)?;
                self.write = Phase::Tunnel;
            }
            Role::Client if informational(self.read_status) => self.reset_read(),
            Role::Client if self.held.as_ref().is_some_and(|piece| !piece.is_empty()) => {
                return Err(Error::Sequence);
            }
            _ => self.reuse(),
        }
        self.event = Some(Event::End);
        Ok(())
    }

    fn finish_write(&mut self) -> Result<(), Error> {
        self.write = transition(self.write, Signal::End).ok_or(Error::Sequence)?;
        match self.role {
            Role::Server if connected(self.method, self.write_status) => {
                if self.read != Phase::Done {
                    return Err(Error::Sequence);
                }
                self.write = transition(self.write, Signal::Connect).ok_or(Error::Sequence)?;
                self.read = Phase::Tunnel;
            }
            Role::Server if informational(self.write_status) => {
                self.writer = Message::response(self.method);
                self.write = Phase::Head;
            }
            _ => self.reuse(),
        }
        Ok(())
    }
}

impl<B: AsRef<[u8]> + Clone, const HEAD: usize> Http1<B, HEAD> {
    fn discard(&mut self, count: usize) -> Result<(), Error> {
        match &mut self.held {
            Some(piece) if count <= piece.len() => {
                let mut remaining = count;
                while remaining != 0 {
                    piece.next();
                    remaining = remaining.saturating_sub(1);
                }
                Ok(())
            }
            None if count == 0 => Ok(()),
            _ => Err(Error::Sequence),
        }
    }

    fn parsed(&mut self, event: Parsed, before: usize, used: usize) -> Result<(), Error> {
        match event {
            Parsed::Request { method: span, .. } => {
                self.method = method(span.of(&self.head).ok_or(Error::Sequence)?);
            }
            Parsed::Status { status, .. } => {
                if status == 101 {
                    return Err(Error::Upgrade);
                }
                self.read_status = status;
            }
            Parsed::Head { framing, close } => {
                self.read = transition(self.read, Signal::Head).ok_or(Error::Sequence)?;
                self.closing |= close;
                if matches!(self.role, Role::Server) {
                    self.writer = Message::response(self.method);
                    self.write = Phase::Head;
                }
                self.event = Some(Event::Head {
                    bytes: self.head,
                    len: self.head_len,
                    framing,
                });
            }
            Parsed::Body(span) => {
                let prefix = span.start.checked_sub(before).ok_or(Error::Sequence)?;
                let total = prefix.checked_add(span.len()).ok_or(Error::Sequence)?;
                if total != used {
                    return Err(Error::Sequence);
                }
                self.discard(prefix)?;
                let bytes = take(&mut self.held, span.len()).ok_or(Error::Sequence)?;
                self.event = Some(Event::Body(bytes));
            }
            Parsed::End => self.finish_read()?,
            Parsed::Field { .. } | Parsed::Trailer { .. } => {}
        }
        Ok(())
    }

    fn receive(&mut self, now: Time) -> Result<bool, Error> {
        let before = self.position;
        let used;
        let progress;
        if self.read == Phase::Head {
            let byte = match &mut self.held {
                Some(piece) => piece.next(),
                None => None,
            };
            if let Some(byte) = byte {
                let slot = self.head.get_mut(self.head_len).ok_or(Error::HeadTooLong)?;
                *slot = byte;
                self.head_len = self.head_len.checked_add(1).ok_or(Error::HeadTooLong)?;
            }
            used = usize::from(byte.is_some());
            progress = self
                .reader
                .step(now, &mut FromIter(byte.into_iter()))
                .is_some();
        } else {
            let bytes = match &self.held {
                Some(piece) => piece.as_ref(),
                None => &[],
            };
            let mut source = FromIter(bytes.iter().copied());
            progress = self.reader.step(now, &mut source).is_some();
            used = bytes.len().saturating_sub(source.0.len());
        }
        self.position = self.position.checked_add(used).ok_or(Error::Sequence)?;
        match self.reader.next() {
            Some(Ok(Fed::More(event) | Fed::Last(event))) => {
                if self.read != Phase::Head && !matches!(event, Parsed::Body(_)) {
                    self.discard(used)?;
                }
                self.parsed(event, before, used)?;
            }
            Some(Err(error)) => return Err(Error::Protocol(error)),
            None if self.read != Phase::Head => self.discard(used)?,
            None => {}
        }
        Ok(progress || used != 0)
    }

    fn send_head(&mut self, now: Time, bytes: Piece<B>) -> Result<(), Error> {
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
        let mut source = FromIter(bytes.as_ref().iter().copied());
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
        if !found || source.0.len() != 0 {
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

    fn drain_write(&mut self, now: Time) -> Result<(), Error> {
        self.writer.step(now, &mut FromIter(core::iter::empty()));
        match self.writer.next() {
            Some(Ok(Fed::Last(Parsed::End))) => self.finish_write(),
            Some(Err(error)) => Err(Error::Protocol(error)),
            _ => Ok(()),
        }
    }

    fn send_body(&mut self, now: Time, bytes: Piece<B>) -> Result<(), Error> {
        if self.write == Phase::Tunnel {
            self.wire = Some(bytes);
            return Ok(());
        }
        if self.write != Phase::Body {
            return Err(Error::Sequence);
        }
        let mut source = FromIter(bytes.as_ref().iter().copied());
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
        if source.0.len() != 0 {
            return Err(Error::Sequence);
        }
        self.wire = Some(bytes);
        if ended {
            self.finish_write()?;
        }
        Ok(())
    }
}

impl<B: AsRef<[u8]> + Clone, const HEAD: usize> Http1<B, HEAD> {
    fn pump(&mut self, now: Time) -> bool {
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
            } else if !running && self.held.as_ref().is_some_and(Piece::is_empty) {
                self.held = None;
            }
        }
        did

    }
}
impl<B: AsRef<[u8]> + Clone, const HEAD: usize> Timed for Http1<B, HEAD> {
    fn tick(&mut self, now: Time) -> bool { self.pump(now) }
    fn wake(&self) -> Option<Time> { None }
}
impl<B: AsRef<[u8]> + Clone, const HEAD: usize> Takes<Input<B>> for Http1<B, HEAD> {
    fn room(&self) -> bool {
        self.event.is_none() && self.held.is_none() && !self.eof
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
                                    Ok(()) => {},
                                    Err(error) => self.fail(Error::Protocol(error)),
                                }
                            }
            }
        }
        self.pump(now);
    }
}
impl<B: AsRef<[u8]> + Clone, const HEAD: usize> Takes<Command<B>> for Http1<B, HEAD> {
    fn room(&self) -> bool { self.wire.is_none() && self.event.is_none() && self.write != Phase::Closed }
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
impl<B: AsRef<[u8]> + Clone, const HEAD: usize> SM<Input<B>> for Http1<B, HEAD> {
    fn step<I: Source<Input<B>>>(&mut self, now: Time, inputs: &mut I) -> Option<Time> { drive(self, now, inputs) }
}
impl<B: AsRef<[u8]> + Clone, const HEAD: usize> SM<Command<B>> for Http1<B, HEAD> {
    fn step<I: Source<Command<B>>>(&mut self, now: Time, inputs: &mut I) -> Option<Time> { drive(self, now, inputs) }
}

impl<B, const HEAD: usize> Source<Event<B, HEAD>> for Http1<B, HEAD> {
    fn next(&mut self) -> Option<Event<B, HEAD>> {
        self.event.take()
    }
}

impl<B, const HEAD: usize> Source<Wire<B>> for Http1<B, HEAD> {
    fn next(&mut self) -> Option<Wire<B>> {
        if let Some(bytes) = self.wire.take() {
            Some(Wire::Bytes(bytes))
        } else if self.close_ready {
            self.close_ready = false;
            Some(Wire::Close)
        } else {
            None
        }
    }
}

#[cfg(test)]
mod tests;
