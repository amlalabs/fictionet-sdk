use crate::{
    Authentication, Command, Config, End, Event, Phase, Read, Refusal, Role, Service, Smtp, Time,
    Transport, Write, client, server,
};
use alloc::{boxed::Box, format, vec::Vec};
use fictionet_core::byte_stream::octets::Octets;
use fictionet_proto_smtp::domain;

impl Smtp {
    /// Start one connection. A server queues its greeting immediately.
    ///
    /// # Errors
    /// Invalid local domain, zero segment or timeout, or submission without AUTH.
    pub fn new(now: Time, role: Role, config: Config) -> Result<Self, Refusal> {
        if !domain(&config.name, false)
            || config.limits.segment == 0
            || config.timeout == 0
            || config.service == Service::Submission
                && config.authentication == Authentication::Disabled
        {
            return Err(Refusal::Invalid);
        }
        let (phase, output) = match role {
            Role::Server => (
                Phase::Idle,
                format!("220 {} ESMTP ready\r\n", config.name).into_bytes(),
            ),
            Role::Client => (Phase::Greeting, Vec::new()),
        };
        Ok(Self {
            role,
            phase,
            deadline: now.as_micros().saturating_add(config.timeout),
            now: now.as_micros(),
            config,
            input: Vec::new(),
            pos: 0,
            line: crate::Line::default(),
            output,
            sent: 0,
            event: None,
            end: None,
            close: false,
            hello: None,
            extended: false,
            authenticated: false,
            server_auth: None,
            client_auth: None,
            server: server::Session::default(),
            client: client::Session::default(),
        })
    }

    /// Peer greeting argument at the server. Cleared across STARTTLS.
    #[must_use]
    pub fn peer_name(&self) -> Option<&str> {
        self.hello.as_deref()
    }

    /// Whether another stream input can be taken.
    #[must_use]
    pub const fn room_below(&self) -> bool {
        self.pos == self.input.len() && !matches!(self.phase, Phase::Closed | Phase::Tls)
    }

    /// Whether there is room for an application command. Role and phase still apply.
    #[must_use]
    pub const fn room_above(&self) -> bool {
        if self.event.is_some() || !self.output.is_empty() {
            return false;
        }
        match self.role {
            Role::Server => matches!(
                self.phase,
                Phase::Sender
                    | Phase::Recipient
                    | Phase::Final
                    | Phase::Verify
                    | Phase::Lookup
                    | Phase::Tls
            ),
            Role::Client => {
                matches!(self.phase, Phase::Idle | Phase::Tls)
                    && self.pos == self.input.len()
                    && self.client.partial.is_none()
                    && self.line.bytes.is_empty()
                    && !self.line.cr
                    && !self.line.overflow
            }
        }
    }

    /// Offer one stream event, copying only the visible bytes.
    ///
    /// # Errors
    /// Returns the original item on backpressure or an oversized segment.
    pub fn take_below(&mut self, now: Time, event: Read<Vec<u8>>) -> Result<(), Read<Vec<u8>>> {
        if !self.room_below() {
            return Err(event);
        }
        if let Read::Data { span } = &event
            && span.len() > self.config.limits.segment
        {
            return Err(event);
        }
        self.advance(now);
        if self.phase == Phase::Closed {
            return Err(event);
        }
        match event {
            Read::Data { span } => {
                self.input.clear();
                self.pos = 0;
                self.input.extend_from_slice(span.bytes());
                self.drive();
            }
            Read::WriteFinished => {}
            _ => self.finish(End::Transport),
        }
        Ok(())
    }

    /// Return one bounded write or the final close.
    pub fn give_below(&mut self) -> Option<Write<Vec<u8>>> {
        if !self.output.is_empty() {
            let end = self
                .sent
                .saturating_add(self.config.limits.segment)
                .min(self.output.len());
            let span = Octets::new(self.output[self.sent..end].to_vec());
            self.sent = end;
            if end == self.output.len() {
                self.output = Vec::new();
                self.sent = 0;
            }
            return Some(Write::Write { span });
        }
        if self.close {
            self.close = false;
            return Some(Write::Close);
        }
        None
    }

    /// Pull the next application event. An upgrade is exposed only after
    /// all preceding plaintext writes have been pulled.
    pub fn give_above(&mut self) -> Option<Event> {
        if self.phase == Phase::Tls && !self.output.is_empty() {
            return None;
        }
        if self.event.is_some() {
            return self.event.take();
        }
        self.end.take().map(Event::Closed)
    }

    /// Supply a local command, preserving it on refusal.
    ///
    /// # Errors
    /// A busy port returns the command without advancing time. On an open
    /// port, a timeout closes the session and returns [`Refusal::Sequence`].
    pub fn take_above(
        &mut self,
        now: Time,
        command: Command,
    ) -> Result<(), (Refusal, Box<Command>)> {
        if !self.room_above() {
            return Err((Refusal::Busy, Box::new(command)));
        }
        self.advance(now);
        if self.phase == Phase::Closed {
            return Err((Refusal::Sequence, Box::new(command)));
        }
        let result = if self.phase == Phase::Tls {
            if matches!(command, Command::TlsEstablished) {
                self.config.transport = Transport::Encrypted;
                self.hello = None;
                self.extended = false;
                self.authenticated = false;
                self.client = client::Session::default();
                self.server = server::Session::default();
                self.phase = Phase::Idle;
                if self.role == Role::Client {
                    self.greet();
                }
                Ok(())
            } else {
                Err(Refusal::Sequence)
            }
        } else if self.role == Role::Server {
            self.answer(&command)
        } else {
            self.submit(&command)
        };
        if let Err(reason) = result {
            return Err((reason, Box::new(command)));
        }
        self.restart();
        Ok(())
    }

    /// Run enabled work or expire a deadline. Returns whether progress was made.
    pub fn step(&mut self, now: Time) -> bool {
        let was = self.phase;
        self.advance(now);
        self.drive() || was != self.phase
    }

    /// Zero means runnable. Otherwise the next absolute deadline in microseconds.
    #[must_use]
    pub fn wake(&self) -> Option<Time> {
        if self.phase == Phase::Closed {
            return None;
        }
        if self.enabled() {
            return Some(Time::ZERO);
        }
        Some(Time::from_micros(self.deadline))
    }

    fn enabled(&self) -> bool {
        if !self.output.is_empty()
            || self.event.is_some()
            || matches!(self.phase, Phase::Closed | Phase::Tls)
        {
            return false;
        }
        if self.role == Role::Server && self.room_above() {
            return false;
        }
        self.pos < self.input.len()
    }

    const fn restart(&mut self) {
        self.deadline = self.now.saturating_add(self.config.timeout);
    }

    fn advance(&mut self, now: Time) {
        self.now = self.now.max(now.as_micros());
        if self.phase != Phase::Closed && self.now >= self.deadline {
            self.finish(End::Timeout);
        }
    }

    pub(super) fn finish(&mut self, why: End) {
        if self.phase == Phase::Closed {
            return;
        }
        self.phase = Phase::Closed;
        self.close = true;
        self.end = Some(why);
        self.input.clear();
        self.pos = 0;
        self.client_auth = None;
        self.server_auth = None;
        self.server = server::Session::default();
        if why != End::Quit {
            self.output.clear();
            self.sent = 0;
            if self.role == Role::Server || matches!(self.event, Some(Event::StartTls)) {
                self.event = None;
            }
        }
        if self.role == Role::Client {
            self.interrupt();
        }
    }

    pub(super) fn upgrade(&mut self) {
        self.phase = Phase::Tls;
        self.input.clear();
        self.pos = 0;
        self.line.bytes.clear();
        self.event = Some(Event::StartTls);
    }

    pub(super) fn auth_allowed(&self) -> bool {
        match self.config.authentication {
            Authentication::Disabled => false,
            Authentication::Encrypted => self.config.transport == Transport::Encrypted,
            Authentication::AllowPlaintext => true,
        }
    }

    fn drive(&mut self) -> bool {
        let mut progress = false;
        while self.enabled() {
            progress = true;
            if self.role == Role::Server && self.phase == Phase::Chunk {
                self.consume_chunk();
                continue;
            }
            let b = self.input[self.pos];
            self.pos += 1;
            if self.line.cr != (b == b'\n') {
                self.finish(End::Protocol);
                break;
            }
            self.line.cr = b == b'\r';
            if b == b'\n' {
                let line = core::mem::take(&mut self.line.bytes);
                if self.line.overflow {
                    self.line.overflow = false;
                    self.overlong(&line);
                } else {
                    self.process_line(&line);
                }
            } else if !self.line.cr {
                if self.line.bytes.len() >= self.line_limit().saturating_sub(2) {
                    self.line.overflow = true;
                } else {
                    self.line.bytes.push(b);
                }
            }
        }
        progress
    }

    fn overlong(&mut self, prefix: &[u8]) {
        if self.role == Role::Client
            || self.phase == Phase::Content
            || prefix.len() < 4
            || prefix[..4].eq_ignore_ascii_case(b"BDAT")
        {
            self.finish(End::Protocol);
        } else if self.phase == Phase::Auth {
            self.server_auth = None;
            self.phase = Phase::Idle;
            self.reply(500, "5.5.6 Authentication line too long");
        } else {
            self.reply(500, "5.5.2 Command too long");
        }
    }

    fn line_limit(&self) -> usize {
        let limits = self.config.limits;
        if self.phase == Phase::Auth {
            return limits
                .sasl
                .bytes
                .div_ceil(3)
                .saturating_mul(4)
                .saturating_add(6)
                .max(512);
        }
        if self.role == Role::Client {
            return 512;
        }
        if self.phase == Phase::Content {
            return limits.line.min(998) + 3;
        }
        limits.command
    }

    fn process_line(&mut self, line: &[u8]) {
        if self.role == Role::Server {
            self.restart();
            if self.phase == Phase::Content {
                self.data_line(line);
                return;
            }
            if self.phase == Phase::Auth {
                self.auth_response(line);
                return;
            }
            if let Ok(s) = core::str::from_utf8(line) {
                self.command(s);
            } else if line
                .get(..4)
                .is_some_and(|s| s.eq_ignore_ascii_case(b"BDAT"))
            {
                self.finish(End::Protocol);
            } else {
                self.reply(501, "5.5.2 Invalid encoding");
            }
        } else if let Ok(s) = core::str::from_utf8(line) {
            if self.response(s) {
                self.restart();
            }
        } else {
            self.finish(End::Protocol);
        }
    }
}
