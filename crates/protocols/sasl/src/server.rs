use crate::{Credentials, Error, Limits, Mechanism, Verifier, bounded, checked, scram};
use alloc::{
    format,
    string::{String, ToString},
    vec::Vec,
};
use base64ct::{Base64, Encoding};
use sha2::{Digest, Sha256};

/// What the caller must do next.
#[derive(Clone)]
pub enum Action {
    /// Send the decoded bytes as a challenge and solicit a response.
    Challenge(Vec<u8>),
    /// Check the password and authorization identity before reporting success.
    Verify(Credentials),
    /// Check authorization and supply a record and nonce with [`Server::challenge`].
    Lookup {
        /// Authentication identity.
        username: String,
        /// Requested authorization identity, empty for the default.
        authorization: String,
    },
    /// The SCRAM proof and the final empty acknowledgement were received.
    Authenticated,
}

/// Server of one exchange. The caller owns the account database.
#[derive(Clone)]
pub struct Server {
    limits: Limits,
    state: State,
}
#[derive(Clone)]
enum State {
    Initial(Mechanism),
    Login(String),
    Lookup {
        first: String,
        header: String,
        nonce: String,
    },
    Proof {
        header: String,
        nonce: String,
        transcript: String,
        record: Verifier,
    },
    Ack,
    End,
}

impl Server {
    /// Start a mechanism with an optional decoded initial response.
    ///
    /// # Errors
    /// Invalid or oversized initial response.
    pub fn start(
        m: Mechanism,
        initial: Option<&[u8]>,
        limits: Limits,
    ) -> Result<(Self, Action), Error> {
        let mut server = Self {
            limits,
            state: State::Initial(m),
        };
        let action = if let Some(data) = initial {
            server.receive(data)?
        } else if m == Mechanism::Login {
            Action::Challenge(bounded(b"Username:".to_vec(), limits)?)
        } else {
            Action::Challenge(Vec::new())
        };
        Ok((server, action))
    }

    /// Process a decoded client response. Protocol cancellation discards this server.
    ///
    /// # Errors
    /// Unexpected, malformed or oversized response, or failed proof.
    pub fn receive(&mut self, data: &[u8]) -> Result<Action, Error> {
        let state = core::mem::replace(&mut self.state, State::End);
        let s = checked(data, self.limits)?;
        match state {
            State::Initial(Mechanism::Plain) => {
                let mut fields = s.splitn(3, '\0');
                let c = Credentials {
                    authorization: fields.next().ok_or(Error::Syntax)?.to_string(),
                    username: fields.next().ok_or(Error::Syntax)?.to_string(),
                    password: fields.next().ok_or(Error::Syntax)?.to_string(),
                };
                c.validate()?;
                Ok(Action::Verify(c))
            }
            State::Initial(Mechanism::Login) => {
                if s.is_empty() || s.contains('\0') {
                    return Err(Error::Syntax);
                }
                self.state = State::Login(s.to_string());
                Ok(Action::Challenge(bounded(
                    b"Password:".to_vec(),
                    self.limits,
                )?))
            }
            State::Login(username) => {
                let c = Credentials {
                    username,
                    authorization: String::new(),
                    password: s.to_string(),
                };
                c.validate()?;
                Ok(Action::Verify(c))
            }
            State::Initial(Mechanism::ScramSha256) => self.lookup(s),
            State::Proof {
                header,
                nonce,
                transcript,
                record,
            } => {
                let proof = verify(s, &header, &nonce, &transcript, &record)?;
                self.state = State::Ack;
                Ok(Action::Challenge(bounded(proof, self.limits)?))
            }
            State::Ack if data.is_empty() => Ok(Action::Authenticated),
            _ => Err(Error::Sequence),
        }
    }

    fn lookup(&mut self, s: &str) -> Result<Action, Error> {
        let (flag, rest) = s.split_once(',').ok_or(Error::Syntax)?;
        if !matches!(flag, "n" | "y") {
            return Err(Error::Syntax);
        }
        let (auth, first) = rest.split_once(',').ok_or(Error::Syntax)?;
        let authorization = if auth.is_empty() {
            String::new()
        } else {
            scram::unescape(auth.strip_prefix("a=").ok_or(Error::Syntax)?)?
        };
        let [n, r] = scram::attributes(first, b"nr")?;
        let username = scram::unescape(n)?;
        scram::nonce(r)?;
        self.state = State::Lookup {
            first: first.to_string(),
            header: format!("{flag},{auth},"),
            nonce: r.to_string(),
        };
        Ok(Action::Lookup {
            username,
            authorization,
        })
    }

    /// Supply the authorized SCRAM account and fresh printable server nonce.
    ///
    /// # Errors
    /// Unexpected phase, invalid nonce, salt or work factor.
    pub fn challenge(&mut self, record: Verifier, suffix: &str) -> Result<Vec<u8>, Error> {
        let State::Lookup {
            first,
            header,
            mut nonce,
        } = core::mem::replace(&mut self.state, State::End)
        else {
            return Err(Error::Sequence);
        };
        scram::nonce(suffix)?;
        if record.salt.is_empty()
            || record.iterations < 4096
            || record.iterations > self.limits.iterations
            || suffix.len() > self.limits.bytes
            || record.salt.len() > self.limits.bytes
        {
            return Err(Error::Limit);
        }
        nonce.push_str(suffix);
        let s = format!(
            "r={nonce},s={},i={}",
            Base64::encode_string(&record.salt),
            record.iterations
        );
        let transcript = format!("{first},{s}");
        let data = bounded(s.into_bytes(), self.limits)?;
        self.state = State::Proof {
            header,
            nonce,
            transcript,
            record,
        };
        Ok(data)
    }
}

fn verify(
    s: &str,
    header: &str,
    nonce: &str,
    transcript: &str,
    record: &Verifier,
) -> Result<Vec<u8>, Error> {
    let (last, proof) = s.rsplit_once(",p=").ok_or(Error::Syntax)?;
    let [binding, r] = scram::attributes(last, b"cr")?;
    if r != nonce || scram::decode(binding)? != header.as_bytes() {
        return Err(Error::InvalidProof);
    }
    let proof = scram::decode(proof)?
        .try_into()
        .map_err(|_| Error::Syntax)?;
    let full = format!("{transcript},{last}");
    let key = scram::xor(proof, scram::mac(&record.stored_key, full.as_bytes()));
    scram::check(&Sha256::digest(key), &record.stored_key)?;
    let server = scram::mac(&record.server_key, full.as_bytes());
    Ok(format!("v={}", Base64::encode_string(&server)).into_bytes())
}
