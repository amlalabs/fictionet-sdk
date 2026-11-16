//! One HTTP connection, with one outstanding exchange and pull backpressure.
//!
//! Heads are bounded by `HEAD` and copied into fixed storage so a handler can
//! inspect fields split across transport buffers. Bodies remain in `Piece`s.
//! Outgoing heads are complete wire heads; body commands contain wire body
//! bytes, including chunk delimiters when using chunked framing. Validation
//! precedes transmission. CONNECT hands subsequent bytes through unchanged.
//! Trailer fields are checked and discarded. Protocol upgrades other than
//! CONNECT are refused.

use crate::shape::{Takes, Timed, drive};
#[cfg(test)]
use fictionet_codec::Fed;
#[cfg(test)]
use fictionet_protocols::http1::Event as Parsed;
#[cfg(test)]
use fictionet_core::FromIter;
use fictionet_core::{Piece, SM, Source, Time};
use fictionet_protocols::http1::{Framing, Message, Method};

mod front;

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




enum Heard<B> {
    Method(Method),
    Status(u16),
    Head { framing: Framing, close: bool },
    Body(Piece<B>),
    End,
}

impl<B: AsRef<[u8]> + Clone, const HEAD: usize> Http1<B, HEAD> {
    fn heard(&mut self, heard: Heard<B>) -> Result<(), Error> {
        match heard {
            Heard::Method(method) => self.method = method,
            Heard::Status(status) => {
                if status == 101 {
                    return Err(Error::Upgrade);
                }
                self.read_status = status;
            }
            Heard::Head { framing, close } => {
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
            Heard::Body(bytes) => self.event = Some(Event::Body(bytes)),
            Heard::End => self.finish_read()?,
        }
        Ok(())
    }
}

impl<B: AsRef<[u8]> + Clone, const HEAD: usize> Timed for Http1<B, HEAD> {
    fn tick(&mut self, now: Time) -> bool {
        self.pump(now)
    }
    fn wake(&self) -> Option<Time> {
        None
    }
}


impl<B: AsRef<[u8]> + Clone, const HEAD: usize> SM<Input<B>> for Http1<B, HEAD> {
    fn step<I: Source<Input<B>>>(&mut self, now: Time, inputs: &mut I) -> Option<Time> {
        drive(self, now, inputs)
    }
}
impl<B: AsRef<[u8]> + Clone, const HEAD: usize> SM<Command<B>> for Http1<B, HEAD> {
    fn step<I: Source<Command<B>>>(&mut self, now: Time, inputs: &mut I) -> Option<Time> {
        drive(self, now, inputs)
    }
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
