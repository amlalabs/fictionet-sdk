use crate::{
    Command, End, Event, Mechanism, Message, Outcome, Phase, Refusal, Reply, Service, Smtp, Stage,
    Transfer, Transport, data,
};
use alloc::{
    format,
    string::{String, ToString},
    vec::Vec,
};
use core::mem;

#[derive(Clone, Default)]
pub struct Session {
    features: Vec<String>,
    pub mechanisms: Vec<Mechanism>,
    size: Option<u64>,
    pub partial: Option<Reply>,
    length: usize,
    transaction: Option<Transaction>,
}

#[derive(Clone)]
struct Transaction {
    commands: Vec<Vec<u8>>,
    bytes: Vec<u8>,
    transfer: Transfer,
    results: Vec<Outcome>,
    index: usize,
    offset: usize,
    pipelined: bool,
    chunk_failed: bool,
}

impl Session {
    fn has(&self, name: &str) -> bool {
        self.features.iter().any(|s| s == name)
    }

    fn extensions(&mut self, text: &str) {
        for line in text.split('\n').skip(1) {
            let mut words = line.split_ascii_whitespace();
            let Some(name) = words.next() else { continue };
            let name = name.to_ascii_uppercase();
            match name.as_str() {
                "AUTH" => {
                    for word in words {
                        if let Some(m) = Mechanism::parse(word)
                            && !self.mechanisms.contains(&m)
                        {
                            self.mechanisms.push(m);
                        }
                    }
                }
                "SIZE" => {
                    if let Some(limit) = words.next()
                        && let Ok(n) = limit.parse::<u64>()
                        && n > 0
                    {
                        self.size = Some(n);
                    }
                }
                _ => {}
            }
            self.features.push(name);
        }
    }
}

impl Transaction {
    fn apply(&mut self, stage: Stage, r: &Reply, one: bool) {
        for result in &mut self.results {
            if result.reply.is_none() {
                result.stage = stage;
                result.reply = Some(r.clone());
                if one {
                    break;
                }
            }
        }
    }

    fn pending(&self) -> bool {
        for r in &self.results {
            if r.reply.is_none() {
                return true;
            }
        }
        false
    }

    fn chunk(&mut self, size: usize) -> (Vec<u8>, Phase) {
        let end = self.offset.saturating_add(size).min(self.bytes.len());
        let last = end == self.bytes.len();
        let suffix = if last { " LAST" } else { "" };
        let mut out = format!("BDAT {}{suffix}\r\n", end - self.offset).into_bytes();
        out.extend_from_slice(&self.bytes[self.offset..end]);
        self.offset = end;
        (out, if last { Phase::Final } else { Phase::Chunk })
    }
}

impl Smtp {
    pub(super) fn greet(&mut self) {
        let verb = if self.config.service == Service::Lmtp {
            "LHLO"
        } else {
            "EHLO"
        };
        self.phase = Phase::Hello;
        self.output = format!("{verb} {}\r\n", self.config.name).into_bytes();
    }

    pub(super) fn submit(&mut self, command: &Command) -> Result<(), Refusal> {
        match command {
            Command::StartTls => {
                if self.config.transport != Transport::StartTls
                    || self.authenticated
                    || !self.client.has("STARTTLS")
                {
                    return Err(Refusal::Policy);
                }
                self.phase = Phase::Upgrade;
                self.output = b"STARTTLS\r\n".to_vec();
            }
            Command::Authenticate(m, c, nonce) => self.authenticate(*m, c, nonce)?,
            Command::Send(message, transfer) => self.send(message, *transfer)?,
            Command::Verify(name) => {
                let flag = if name.is_ascii() {
                    ""
                } else if self.client.has("SMTPUTF8") {
                    " SMTPUTF8"
                } else {
                    return Err(Refusal::Policy);
                };
                if name.is_empty()
                    || name.len() > 505 - flag.len()
                    || name.chars().any(char::is_control)
                {
                    return Err(Refusal::Invalid);
                }
                self.phase = Phase::Simple;
                self.output = format!("VRFY {name}{flag}\r\n").into_bytes();
            }
            Command::Noop | Command::Reset => {
                self.phase = Phase::Simple;
                self.output = if matches!(command, Command::Noop) {
                    b"NOOP\r\n".to_vec()
                } else {
                    b"RSET\r\n".to_vec()
                };
            }
            Command::Quit => {
                self.phase = Phase::Quit;
                self.output = b"QUIT\r\n".to_vec();
            }
            _ => return Err(Refusal::Sequence),
        }
        Ok(())
    }

    fn send(&mut self, msg: &Message, transfer: Transfer) -> Result<(), Refusal> {
        let limits = self.config.limits;
        let mail = &msg.mail;
        if msg.recipients.is_empty()
            || msg.recipients.len() > limits.recipients
            || transfer == Transfer::Chunks(0)
            || !data::valid(&msg.bytes, mail, &self.config)
        {
            return Err(Refusal::Invalid);
        }
        if self.config.service == Service::Submission && !self.authenticated
            || mail.size.is_some() && !self.client.has("SIZE")
            || self
                .client
                .size
                .is_some_and(|n| msg.bytes.len() as u64 > n || mail.size.is_some_and(|v| v > n))
            || mail.utf8 && !self.client.has("SMTPUTF8")
            || (mail.utf8 || mail.body.is_some()) && !self.client.has("8BITMIME")
            || mail.auth.is_some() && !self.client.has("AUTH")
            || (mail.envid.is_some() || mail.ret.is_some()) && !self.client.has("DSN")
            || transfer != Transfer::Data && !self.client.has("CHUNKING")
        {
            return Err(Refusal::Policy);
        }
        let mut output = mail.write().map_err(|_| Refusal::Invalid)?;
        if output.len() > limits.command {
            return Err(Refusal::Invalid);
        }
        let pipelined = self.client.has("PIPELINING");
        let mut commands = Vec::new();
        let mut results = Vec::new();
        for r in &msg.recipients {
            if !r.to.is_ascii() && !mail.utf8
                || (!r.notify.is_empty() || r.original.is_some()) && !self.client.has("DSN")
            {
                return Err(Refusal::Policy);
            }
            let line = r.write().map_err(|_| Refusal::Invalid)?;
            if line.len() > limits.command {
                return Err(Refusal::Invalid);
            }
            if pipelined {
                output.extend_from_slice(&line);
            } else {
                commands.push(line);
            }
            results.push(Outcome {
                recipient: r.clone(),
                stage: Stage::Interrupted,
                reply: None,
            });
        }
        self.client.transaction = Some(Transaction {
            commands,
            bytes: msg.bytes.clone(),
            transfer,
            results,
            index: 0,
            offset: 0,
            pipelined,
            chunk_failed: false,
        });
        self.phase = Phase::Sender;
        self.output = output;
        Ok(())
    }

    pub(super) fn response(&mut self, s: &str) -> bool {
        if self.phase == Phase::Auth
            && let Some(data) = s.strip_prefix("334 ")
        {
            if self.client.partial.is_some() {
                self.finish(End::Protocol);
                return false;
            }
            self.client_challenge(Reply {
                code: 334,
                text: data.to_string(),
            });
            return true;
        }
        self.client.length = self.client.length.saturating_add(s.len() + 2);
        if self.client.length > self.config.limits.reply {
            self.finish(End::Protocol);
            return false;
        }
        let Ok((mut reply, more)) = Reply::line(s) else {
            self.finish(End::Protocol);
            return false;
        };
        if let Some(mut partial) = self.client.partial.take() {
            if partial.code != reply.code {
                self.finish(End::Protocol);
                return false;
            }
            partial.text.push('\n');
            partial.text.push_str(&reply.text);
            reply = partial;
        }
        if more {
            self.client.partial = Some(reply);
            return false;
        }
        self.client.length = 0;
        self.complete_reply(reply);
        true
    }

    fn complete_reply(&mut self, r: Reply) {
        if r.code == 421 {
            if self.client.transaction.is_none() {
                self.event = Some(Event::Reply(r));
            }
            self.finish(End::Quit);
            return;
        }
        match self.phase {
            Phase::Greeting if r.code == 220 => self.greet(),
            Phase::Hello | Phase::Helo if r.code == 250 => {
                self.extended = self.phase == Phase::Hello;
                if self.extended {
                    self.client.extensions(&r.text);
                }
                self.phase = Phase::Idle;
                self.event = Some(Event::Ready(r));
            }
            Phase::Hello
                if matches!(r.code, 500 | 502 | 504) && self.config.service == Service::Smtp =>
            {
                self.phase = Phase::Helo;
                self.output = format!("HELO {}\r\n", self.config.name).into_bytes();
            }
            Phase::Greeting | Phase::Hello | Phase::Helo | Phase::Quit => {
                self.event = Some(Event::Reply(r));
                self.finish(End::Quit);
            }
            Phase::Upgrade if r.code == 220 => self.upgrade(),
            Phase::Simple | Phase::Upgrade => {
                self.phase = Phase::Idle;
                self.event = Some(Event::Reply(r));
            }
            Phase::Auth => self.client_challenge(r),
            Phase::Sender | Phase::Recipient | Phase::Data | Phase::Chunk | Phase::Final => {
                self.transaction_reply(&r);
            }
            Phase::Reset => {
                self.phase = Phase::Idle;
                if r.code != 250 {
                    self.finish(End::Protocol);
                }
            }
            _ => self.finish(End::Protocol),
        }
    }

    fn transaction_reply(&mut self, r: &Reply) {
        if self.phase == Phase::Data && r.code == 354 {
            if let Some(tx) = &self.client.transaction {
                self.output = data::transparent(&tx.bytes);
                self.phase = Phase::Final;
            }
            return;
        }
        if (300..400).contains(&r.code) || self.phase == Phase::Data && r.code < 400 {
            self.finish(End::Protocol);
            return;
        }
        if matches!(self.phase, Phase::Sender | Phase::Recipient) {
            self.path_reply(r);
            return;
        }
        let Some(tx) = &mut self.client.transaction else {
            return;
        };
        if self.phase == Phase::Chunk && r.code < 300 {
            if let Transfer::Chunks(size) = tx.transfer {
                (self.output, self.phase) = tx.chunk(size);
            }
            return;
        }
        let individual = self.phase == Phase::Final && self.config.service == Service::Lmtp;
        tx.chunk_failed |= tx.transfer != Transfer::Data && r.code >= 400;
        tx.apply(Stage::Message, r, individual);
        if tx.pending() {
            return;
        }
        if self.phase != Phase::Final || tx.chunk_failed {
            self.reset_client();
        } else {
            self.results();
        }
    }

    fn path_reply(&mut self, r: &Reply) {
        let Some(tx) = &mut self.client.transaction else {
            return;
        };
        if self.phase == Phase::Sender {
            if r.code >= 400 {
                tx.apply(Stage::Mail, r, false);
                if !tx.pipelined {
                    self.results();
                    return;
                }
            }
            self.phase = Phase::Recipient;
        } else {
            let result = &mut tx.results[tx.index];
            if r.code >= 400 && result.reply.is_none() {
                result.stage = Stage::Recipient;
                result.reply = Some(r.clone());
            }
            tx.index += 1;
        }
        if tx.index < tx.results.len() {
            if !tx.pipelined {
                self.output = mem::take(&mut tx.commands[tx.index]);
            }
            return;
        }
        if !tx.pending() {
            self.reset_client();
            return;
        }
        match tx.transfer {
            Transfer::Data => {
                self.output = b"DATA\r\n".to_vec();
                self.phase = Phase::Data;
            }
            Transfer::Chunks(size) => (self.output, self.phase) = tx.chunk(size),
        }
    }

    fn reset_client(&mut self) {
        self.interrupt();
        self.output = b"RSET\r\n".to_vec();
        self.phase = Phase::Reset;
    }

    fn results(&mut self) {
        self.phase = Phase::Idle;
        self.interrupt();
    }

    pub(super) fn interrupt(&mut self) {
        if let Some(tx) = self.client.transaction.take() {
            self.event = Some(Event::Results(tx.results));
        }
    }
}
