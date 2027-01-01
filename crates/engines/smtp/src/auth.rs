use crate::{
    Credentials, End, Event, Mechanism, Phase, Refusal, Reply, Smtp, Verifier,
    sasl::{self, Action},
};
use alloc::{format, string::String, vec::Vec};
use base64ct::{Base64, Encoding};

impl Smtp {
    pub(super) fn auth(&mut self, arg: &str) {
        if self.authenticated || self.server.mail.is_some() || !self.extended {
            self.reply(503, "5.5.1 AUTH not allowed now");
            return;
        }
        if !self.auth_allowed() {
            self.reply(538, "5.7.11 Encryption required");
            return;
        }
        let (name, initial) = if let Some((name, s)) = arg.split_once(' ') {
            if s == "=" {
                (name, Some(Vec::new()))
            } else if !s.is_empty()
                && let Ok(data) = Base64::decode_vec(s)
            {
                (name, Some(data))
            } else {
                self.reply(501, "5.5.2 Invalid base64");
                return;
            }
        } else {
            (arg, None)
        };
        let Some(m) = Mechanism::parse(name) else {
            self.reply(504, "5.5.4 Unknown mechanism");
            return;
        };
        match sasl::Server::start(m, initial.as_deref(), self.config.limits.sasl) {
            Ok((server, action)) => {
                self.server_auth = Some(server);
                self.action(action);
            }
            Err(_) => self.auth_result(false),
        }
    }

    pub(super) fn auth_response(&mut self, line: &[u8]) {
        if line == b"*" {
            self.server_auth = None;
            self.phase = Phase::Idle;
            self.reply(501, "5.7.0 Authentication canceled");
            return;
        }
        let Some(server) = &mut self.server_auth else {
            self.finish(End::Protocol);
            return;
        };
        if let Ok(text) = core::str::from_utf8(line)
            && let Ok(data) = Base64::decode_vec(text)
        {
            match server.receive(&data) {
                Ok(action) => self.action(action),
                Err(_) => self.auth_result(false),
            }
        } else {
            self.server_auth = None;
            self.phase = Phase::Idle;
            self.reply(501, "5.5.2 Invalid base64");
        }
    }

    fn action(&mut self, action: Action) {
        match action {
            Action::Challenge(bytes) => {
                self.phase = Phase::Auth;
                self.reply(334, &Base64::encode_string(&bytes));
            }
            Action::Verify(credentials) => {
                self.phase = Phase::Verify;
                self.event = Some(Event::Verify(credentials));
            }
            Action::Lookup {
                username,
                authorization,
            } => {
                self.phase = Phase::Lookup;
                self.event = Some(Event::Lookup {
                    username,
                    authorization,
                });
            }
            Action::Authenticated => self.auth_result(true),
        }
    }

    pub(super) fn account(&mut self, account: Option<&(Verifier, String)>) {
        if let Some((verifier, nonce)) = account
            && let Some(server) = &mut self.server_auth
            && let Ok(bytes) = server.challenge(verifier.clone(), nonce)
        {
            self.action(Action::Challenge(bytes));
        } else {
            self.auth_result(false);
        }
    }

    pub(super) fn auth_result(&mut self, success: bool) {
        self.phase = Phase::Idle;
        self.server_auth = None;
        if success {
            self.authenticated = true;
            self.reply(235, "2.7.0 Authentication successful");
            self.event = Some(Event::Authenticated);
        } else {
            self.reply(535, "5.7.8 Authentication failed");
        }
    }

    pub(super) fn authenticate(
        &mut self,
        m: Mechanism,
        c: &Credentials,
        nonce: &str,
    ) -> Result<(), Refusal> {
        if !self.auth_allowed() || self.authenticated || !self.client.mechanisms.contains(&m) {
            return Err(Refusal::Policy);
        }
        self.client_auth = Some(sasl::Client::new(
            m,
            c.clone(),
            String::from(nonce),
            self.config.limits.sasl,
        ));
        self.output = format!("AUTH {}\r\n", m.name()).into_bytes();
        self.phase = Phase::Auth;
        Ok(())
    }

    pub(super) fn client_challenge(&mut self, reply: Reply) {
        let Some(client) = &mut self.client_auth else {
            self.finish(End::Protocol);
            return;
        };
        if reply.code == 334 {
            if let Ok(bytes) = Base64::decode_vec(&reply.text)
                && let Ok(out) = client.respond(&bytes)
            {
                self.output = format!("{}\r\n", Base64::encode_string(&out)).into_bytes();
            } else {
                self.output = b"*\r\n".to_vec();
                self.phase = Phase::Simple;
                self.client_auth = None;
            }
            return;
        }
        if reply.code == 235 && client.complete() {
            self.authenticated = true;
            self.event = Some(Event::Authenticated);
        } else if reply.code >= 400 {
            self.event = Some(Event::Reply(reply));
        } else {
            self.finish(End::Protocol);
            return;
        }
        self.client_auth = None;
        self.phase = Phase::Idle;
    }
}
