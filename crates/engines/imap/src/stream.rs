use crate::{Command, Error, Event, Imap, Read, Role, State, Time, Wait, Write};
use alloc::{boxed::Box, vec::Vec};
use fictionet_core::byte_stream::octets::Octets;

impl Imap {
    const fn reading(&self) -> bool {
        self.output.is_empty()
            && self.event.is_none()
            && !matches!(self.state, State::Closed | State::Tls)
            && matches!(
                self.wait,
                Wait::Ready | Wait::Sasl | Wait::Idle | Wait::Done
            )
    }

    /// A stream event can be accepted. Retain later events in order.
    #[must_use]
    pub const fn room_below(&self) -> bool {
        self.at == self.input.len() && self.reading()
    }

    /// Accept one ordered stream event. Oversized segments close the session.
    ///
    /// # Errors
    /// Returns the original input if the port is busy.
    pub fn take_below(&mut self, now: Time, event: Read<Vec<u8>>) -> Result<(), Read<Vec<u8>>> {
        if !self.room_below() {
            return Err(event);
        }
        self.now = self.now.max(now.as_micros());
        match event {
            Read::Data { span } if span.len() <= self.config.segment => {
                self.input = span.bytes().to_vec();
                self.at = 0;
            }
            Read::WriteFinished => (),
            _ => self.close(),
        }
        self.step(now);
        Ok(())
    }

    /// Output capacity is available. The command must still be legal.
    #[must_use]
    pub const fn room_above(&self) -> bool {
        self.output.is_empty() && self.event.is_none() && !matches!(self.state, State::Closed)
    }

    /// Submit one application command.
    ///
    /// # Errors
    /// Every refusal returns the reason and the original command. On
    /// [`Error::Busy`] the session and its clock stay unchanged. Drain the
    /// pending output and submit the returned command again.
    pub fn take_above(&mut self, now: Time, cmd: Command) -> Result<(), (Error, Box<Command>)> {
        self.apply(now, &cmd)
            .map_err(|error| (error, Box::new(cmd)))
    }

    fn apply(&mut self, now: Time, cmd: &Command) -> Result<(), Error> {
        if !self.room_above() {
            return Err(Error::Busy);
        }
        self.now = self.now.max(now.as_micros());
        match cmd {
            Command::Close => self.close(),
            Command::Tls(ok) if self.state == State::Tls => {
                if *ok {
                    self.config.secure = true;
                    self.caps.clear();
                    self.state = State::Unauthenticated;
                    self.last = self.now;
                } else {
                    self.close();
                }
            }
            _ if self.state == State::Tls => return Err(Error::State),
            _ if self.role == Role::Client => self.submit(cmd)?,
            _ => self.answer(cmd)?,
        }
        Ok(())
    }

    /// Take the next application event.
    pub fn give_above(&mut self) -> Option<Event> {
        if let Some(event) = self.event.take() {
            if self.state == State::Tls && !matches!(event, Event::StartTls) {
                self.event = Some(Event::StartTls);
            }
            return Some(event);
        }
        if self.state == State::Closed && !self.closed_sent {
            self.closed_sent = true;
            return Some(Event::Closed);
        }
        None
    }

    /// Take one bounded write or the ordered final close.
    pub fn give_below(&mut self) -> Option<Write<Vec<u8>>> {
        if !self.output.is_empty() {
            let stop = self
                .sent
                .saturating_add(self.config.segment)
                .min(self.output.len());
            let bytes = if self.sent == 0 && stop == self.output.len() {
                core::mem::take(&mut self.output)
            } else {
                let bytes = self.output[self.sent..stop].to_vec();
                self.sent = stop;
                if stop == self.output.len() {
                    self.output.clear();
                    self.sent = 0;
                }
                bytes
            };
            return Some(Write::Write {
                span: Octets::new(bytes),
            });
        }
        if self.state == State::Closed && !self.close_sent {
            self.close_sent = true;
            return Some(Write::Close);
        }
        None
    }

    /// Consume buffered input to the next output or apply an idle deadline.
    pub fn step(&mut self, now: Time) -> bool {
        self.now = self.now.max(now.as_micros());
        if !self.reading() {
            return false;
        }
        let mut changed = false;
        while self.at < self.input.len() && self.reading() {
            let c = self.input[self.at];
            self.at += 1;
            changed = true;
            if self.receive(c).is_err() {
                self.fail();
                break;
            }
        }
        if self.at == self.input.len() {
            self.at = 0;
            self.input.clear();
        }
        if self.reading() && self.deadline().is_some_and(|n| n <= self.now) {
            if self.role == Role::Server {
                self.output = b"* BYE inactivity timeout\r\n".to_vec();
            }
            self.close();
            changed = true;
        }
        changed
    }

    fn deadline(&self) -> Option<u64> {
        self.last.checked_add(self.config.timeout?)
    }

    /// Zero for work ready now, an absolute microsecond deadline, or none
    /// while blocked on a port or on the application.
    #[must_use]
    pub fn wake(&self) -> Option<Time> {
        if !self.reading() {
            return None;
        }
        if self.at < self.input.len() {
            return Some(Time::ZERO);
        }
        self.deadline().map(Time::from_micros)
    }

    pub(super) fn close(&mut self) {
        self.state = State::Closed;
        self.pending = None;
        self.auth = None;
        self.discard();
    }

    pub(super) fn discard(&mut self) {
        self.at = 0;
        self.input.clear();
        self.pieces.clear();
        self.decoder = crate::Decoder::new(self.config.limits);
    }
}
