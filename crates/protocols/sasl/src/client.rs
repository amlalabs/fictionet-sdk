use crate::{Credentials, Error, Limits, Mechanism, bounded, checked, scram};
use alloc::{format, string::String, vec::Vec};
use base64ct::{Base64, Encoding};
use zeroize::Zeroizing;

/// Client of one authentication exchange.
#[derive(Clone)]
pub struct Client {
    state: State,
    limits: Limits,
}

#[derive(Clone)]
enum State {
    Start(Mechanism, Credentials, String),
    Password(Credentials),
    Challenge {
        credentials: Credentials,
        header: String,
        first: String,
        nonce: String,
    },
    Proof(Zeroizing<[u8; 32]>),
    Done,
    Failed,
}

impl Client {
    /// The nonce is used only by SCRAM. Generate it afresh for every exchange.
    #[must_use]
    pub const fn new(
        mechanism: Mechanism,
        credentials: Credentials,
        nonce: String,
        limits: Limits,
    ) -> Self {
        Self {
            state: State::Start(mechanism, credentials, nonce),
            limits,
        }
    }

    /// Respond to a decoded challenge. Pass an empty slice for an initial response.
    /// SCRAM returns an empty acknowledgement after verifying the server.
    ///
    /// # Errors
    /// Malformed challenge, unexpected phase, invalid credentials or bad server proof.
    pub fn respond(&mut self, challenge: &[u8]) -> Result<Vec<u8>, Error> {
        let state = core::mem::replace(&mut self.state, State::Failed);
        let s = checked(challenge, self.limits)?;
        let (next, data) = match state {
            State::Start(m, c, n) => {
                c.validate()?;
                if !s.is_empty() && m != Mechanism::Login {
                    return Err(Error::Sequence);
                }
                Self::start(m, c, n)?
            }
            State::Password(c) => (State::Done, c.password.as_bytes().to_vec()),
            State::Challenge {
                credentials,
                header,
                first,
                nonce,
            } => self.prove(s, &credentials, &header, &first, &nonce)?,
            State::Proof(expected) => {
                let [v] = scram::attributes(s, b"v")?;
                scram::check(&scram::decode(v)?, &*expected)?;
                (State::Done, Vec::new())
            }
            _ => return Err(Error::Sequence),
        };
        let result = bounded(data, self.limits)?;
        self.state = next;
        Ok(result)
    }

    /// Only accept protocol success after the mechanism is complete.
    #[must_use]
    pub const fn complete(&self) -> bool {
        matches!(self.state, State::Done)
    }

    fn start(m: Mechanism, c: Credentials, nonce: String) -> Result<(State, Vec<u8>), Error> {
        match m {
            Mechanism::Plain => Ok((
                State::Done,
                format!("{}\0{}\0{}", c.authorization, c.username, c.password).into_bytes(),
            )),
            Mechanism::Login => {
                if !c.authorization.is_empty() {
                    return Err(Error::Syntax);
                }
                let user = c.username.as_bytes().to_vec();
                Ok((State::Password(c), user))
            }
            Mechanism::ScramSha256 => {
                scram::nonce(&nonce)?;
                let header = if c.authorization.is_empty() {
                    String::from("n,,")
                } else {
                    format!("n,a={},", scram::escape(&c.authorization)?)
                };
                let first = format!("n={},r={nonce}", scram::escape(&c.username)?);
                let data = format!("{header}{first}").into_bytes();
                Ok((
                    State::Challenge {
                        credentials: c,
                        header,
                        first,
                        nonce,
                    },
                    data,
                ))
            }
        }
    }

    fn prove(
        &self,
        s: &str,
        c: &Credentials,
        header: &str,
        first: &str,
        nonce: &str,
    ) -> Result<(State, Vec<u8>), Error> {
        let [r, salt, i] = scram::attributes(s, b"rsi")?;
        scram::nonce(r)?;
        if !r.starts_with(nonce) || r.len() <= nonce.len() {
            return Err(Error::InvalidProof);
        }
        let rounds = scram::rounds(i, self.limits)?;
        let (record, client) = scram::keys(&c.password, &scram::decode(salt)?, rounds)?;
        let last = format!("c={},r={r}", Base64::encode_string(header.as_bytes()));
        let transcript = format!("{first},{s},{last}");
        let signature = scram::mac(&record.stored_key, transcript.as_bytes());
        let proof = scram::xor(*client, signature);
        let server = scram::mac(&record.server_key, transcript.as_bytes());
        Ok((
            State::Proof(Zeroizing::new(server)),
            format!("{last},p={}", Base64::encode_string(&proof)).into_bytes(),
        ))
    }
}
