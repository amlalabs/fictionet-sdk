use crate::{
    Command, Decision, End, Event, Mail, Phase, Recipient, Refusal, Service, Smtp, Transport,
};
use alloc::{
    format,
    string::{String, ToString},
    vec::Vec,
};
use fictionet_proto_smtp::{Error, domain};

#[derive(Clone, Default)]
pub struct Session {
    pub mail: Option<Mail>,
    pub recipients: Vec<Recipient>,
    pending: Option<Recipient>,
    pub bytes: Vec<u8>,
    pub remaining: u64,
    pub last: bool,
    pub chunked: bool,
    pub reject: Option<u16>,
    pub deliveries: usize,
}

fn decision(d: &Decision) -> Result<String, Refusal> {
    match d {
        Decision::Accept => Ok(String::from("250 2.0.0 OK\r\n")),
        Decision::Reject(r) => {
            if !(400..600).contains(&r.code)
                || r.code == 421
                || r.status().is_none()
                || !r.text.is_ascii()
                || r.text.contains('\n')
            {
                return Err(Refusal::Invalid);
            }
            let line = r.write().map_err(|_| Refusal::Invalid)?;
            String::from_utf8(line).map_err(|_| Refusal::Invalid)
        }
    }
}

pub fn qualified_domain(host: &str) -> bool {
    (host.starts_with('[') || host.contains('.')) && domain(host, true)
}

fn qualified(address: &str) -> bool {
    address.is_empty()
        || address
            .rsplit_once('@')
            .is_some_and(|(_, host)| qualified_domain(host))
}

impl Smtp {
    pub(super) fn reply(&mut self, code: u16, text: &str) {
        self.output
            .extend_from_slice(format!("{code} {text}\r\n").as_bytes());
    }

    pub(super) fn command(&mut self, line: &str) {
        let (verb, arg) = line.split_once(' ').unwrap_or((line, ""));
        let verb = verb.to_ascii_uppercase();
        if line.len() > 510 && !matches!(verb.as_str(), "MAIL" | "RCPT") {
            self.reply(500, "5.5.2 Command too long");
            if verb == "BDAT" {
                self.finish(End::Protocol);
            }
            return;
        }
        if verb == "BDAT" {
            self.bdat(arg);
            return;
        }
        if line.as_bytes().contains(&0) {
            self.reply(501, "5.5.2 Invalid command");
            return;
        }
        if self.phase == Phase::FailedChunk && !matches!(verb.as_str(), "QUIT" | "RSET") {
            self.reply(503, "5.5.1 RSET required");
            return;
        }
        match verb.as_str() {
            "EHLO" | "HELO" | "LHLO" => self.hello(&verb, arg),
            "MAIL" | "RCPT" | "DATA" | "STARTTLS" | "AUTH" if self.hello.is_none() => {
                self.reply(503, "5.5.1 Greet first");
            }
            "MAIL" => self.mail(line),
            "RCPT" => self.recipient(line),
            "DATA" if line.len() == 4 => self.data(),
            "AUTH" => self.auth(arg),
            "STARTTLS" if line.len() == 8 => self.start_tls(),
            "RSET" if line.len() == 4 => {
                self.reset();
                self.reply(250, "2.0.0 OK");
            }
            "NOOP" => self.reply(250, "2.0.0 OK"),
            "VRFY" if !arg.is_empty() => self.reply(252, "2.5.2 Cannot verify user"),
            "EXPN" => self.reply(502, "5.5.1 Expansion disabled"),
            "HELP" => self.reply(214, "2.0.0 MAIL RCPT DATA RSET NOOP QUIT"),
            "QUIT" if line.len() == 4 => {
                self.reply(221, "2.0.0 Bye");
                self.finish(End::Quit);
            }
            "DATA" | "STARTTLS" | "RSET" | "QUIT" | "VRFY" => {
                self.reply(501, "5.5.2 Invalid arguments");
            }
            _ => self.reply(500, "5.5.1 Command unrecognized"),
        }
    }

    fn reset(&mut self) {
        self.server = Session::default();
        self.phase = Phase::Idle;
    }

    fn hello(&mut self, verb: &str, arg: &str) {
        if (verb == "LHLO") != (self.config.service == Service::Lmtp) {
            self.reply(500, "5.5.1 Incorrect greeting");
            return;
        }
        if !domain(arg, false) {
            self.reply(501, "5.5.2 Invalid domain");
            return;
        }
        self.reset();
        self.extended = verb != "HELO";
        self.hello = Some(arg.to_string());
        let name = &self.config.name;
        if !self.extended {
            self.output = format!("250 {name}\r\n").into_bytes();
            return;
        }
        let mut answer = format!(
            "250-{name}\r\n250-PIPELINING\r\n250-SIZE {}\r\n250-8BITMIME\r\n250-SMTPUTF8\r\n250-DSN\r\n250-CHUNKING\r\n",
            self.config.limits.message
        );
        if self.config.transport == Transport::StartTls && !self.authenticated {
            answer.push_str("250-STARTTLS\r\n");
        }
        if self.auth_allowed() && !self.authenticated {
            answer.push_str("250-AUTH SCRAM-SHA-256 PLAIN LOGIN\r\n");
        }
        answer.push_str("250 ENHANCEDSTATUSCODES\r\n");
        self.output = answer.into_bytes();
    }

    fn start_tls(&mut self) {
        if !self.extended
            || self.authenticated
            || self.server.mail.is_some()
            || self.config.transport != Transport::StartTls
        {
            self.reply(503, "5.5.1 TLS unavailable");
            return;
        }
        self.reply(220, "2.0.0 Ready to start TLS");
        self.upgrade();
    }

    fn syntax(&mut self, error: Error) {
        if error == Error::Unsupported {
            self.reply(555, "5.5.4 Unsupported parameter");
        } else {
            self.reply(501, "5.5.2 Invalid command parameters");
        }
    }

    fn mail(&mut self, line: &str) {
        if self.server.mail.is_some() {
            self.reply(503, "5.5.1 Transaction in progress");
            return;
        }
        if self.config.service == Service::Submission && !self.authenticated {
            self.reply(530, "5.7.0 Authentication required");
            return;
        }
        let mut mail = match Mail::parse(line) {
            Ok(mail) => mail,
            Err(e) => {
                self.syntax(e);
                return;
            }
        };
        if !self.extended
            && (mail.size.is_some()
                || mail.body.is_some()
                || mail.utf8
                || mail.ret.is_some()
                || mail.envid.is_some())
            || mail.auth.is_some() && (!self.extended || !self.auth_allowed())
        {
            self.syntax(Error::Unsupported);
            return;
        }
        if self.config.service == Service::Submission && !qualified(&mail.from) {
            self.reply(554, "5.1.7 Unqualified domain");
            return;
        }
        if mail
            .size
            .is_some_and(|v| v > self.config.limits.message as u64)
        {
            self.reply(552, "5.3.4 Message too large");
            return;
        }
        if !self.authenticated && mail.auth.is_some() {
            mail.auth = Some("<>".into());
        }
        self.phase = Phase::Sender;
        self.server.mail = Some(mail.clone());
        self.event = Some(Event::Sender(mail));
    }

    fn recipient(&mut self, line: &str) {
        let Some(mail) = &self.server.mail else {
            self.reply(503, "5.5.1 Need MAIL");
            return;
        };
        if self.server.chunked {
            self.reply(503, "5.5.1 Content in progress");
            return;
        }
        let r = match Recipient::parse(line) {
            Ok(r) => r,
            Err(e) => {
                self.syntax(e);
                return;
            }
        };
        if !self.extended && (!r.notify.is_empty() || r.original.is_some()) {
            self.syntax(Error::Unsupported);
            return;
        }
        if !mail.utf8 && !r.to.is_ascii() {
            self.reply(553, "5.6.7 SMTPUTF8 required");
            return;
        }
        if self.config.service == Service::Submission
            && !r.to.eq_ignore_ascii_case("postmaster")
            && !qualified(&r.to)
        {
            self.reply(554, "5.1.3 Unqualified domain");
            return;
        }
        if self.server.recipients.len() >= self.config.limits.recipients {
            self.reply(452, "4.5.3 Too many recipients");
            return;
        }
        self.phase = Phase::Recipient;
        self.server.pending = Some(r.clone());
        self.event = Some(Event::Recipient(r));
    }

    pub(super) fn finish_delivery(&mut self, failed: bool) {
        self.phase = if self.server.chunked && failed {
            Phase::FailedChunk
        } else {
            Phase::Idle
        };
        self.server = Session::default();
    }

    pub(super) fn answer(&mut self, command: &Command) -> Result<(), Refusal> {
        match (self.phase, command) {
            (Phase::Verify, Command::Verified(ok)) => self.auth_result(*ok),
            (Phase::Lookup, Command::Account(account)) => self.account(account.as_ref()),
            (Phase::Sender, Command::Decide(d)) => {
                self.output = decision(d)?.into_bytes();
                if matches!(d, Decision::Reject(_)) {
                    self.server.mail = None;
                }
                self.phase = Phase::Idle;
            }
            (Phase::Recipient, Command::Decide(d)) => {
                let line = decision(d)?;
                let r = self.server.pending.take().ok_or(Refusal::Sequence)?;
                if matches!(d, Decision::Accept) {
                    self.server.recipients.push(r);
                }
                self.output = line.into_bytes();
                self.phase = Phase::Idle;
            }
            (Phase::Final, Command::Decide(d)) => {
                let line = decision(d)?;
                for _ in 0..self.server.deliveries {
                    self.output.extend_from_slice(line.as_bytes());
                }
                self.finish_delivery(matches!(d, Decision::Reject(_)));
            }
            (Phase::Final, Command::Deliver(ds)) if self.config.service == Service::Lmtp => {
                if ds.len() != self.server.deliveries {
                    return Err(Refusal::Invalid);
                }
                let mut output = Vec::new();
                let mut failed = false;
                for d in ds {
                    failed |= matches!(d, Decision::Reject(_));
                    output.extend_from_slice(decision(d)?.as_bytes());
                }
                self.output = output;
                self.finish_delivery(failed);
            }
            _ => return Err(Refusal::Sequence),
        }
        Ok(())
    }
}
