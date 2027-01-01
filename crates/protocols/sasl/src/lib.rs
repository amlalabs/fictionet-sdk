#![no_std]
//! One SASL exchange on decoded octets. The enclosing protocol must
//! protect the transport or explicitly permit credentials before starting.
//! The application supplies fresh independent printable nonces and verifies
//! authorization. Neither client nor server reads a clock or entropy source.
//! Discard the exchange on cancellation, failure or a transport change.

extern crate alloc;
mod client;
mod scram;
mod server;
pub use client::Client;
pub use scram::Verifier;
pub use server::{Action, Server};

use alloc::{string::String, vec::Vec};
use zeroize::Zeroize;

/// Mail authentication mechanism.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Mechanism {
    /// UTF-8 credentials separated by NUL.
    Plain,
    /// Legacy username and password challenges.
    Login,
    /// Mutual proof using SHA-256 without channel binding.
    ScramSha256,
}

impl Mechanism {
    /// Name used in capability lists.
    #[must_use]
    pub const fn name(self) -> &'static str {
        match self {
            Self::Plain => "PLAIN",
            Self::Login => "LOGIN",
            Self::ScramSha256 => "SCRAM-SHA-256",
        }
    }

    /// Recognize an advertised mechanism ignoring ASCII case.
    #[must_use]
    pub const fn parse(name: &str) -> Option<Self> {
        if name.eq_ignore_ascii_case("PLAIN") {
            Some(Self::Plain)
        } else if name.eq_ignore_ascii_case("LOGIN") {
            Some(Self::Login)
        } else if name.eq_ignore_ascii_case("SCRAM-SHA-256") {
            Some(Self::ScramSha256)
        } else {
            None
        }
    }
}

/// Bounds applied before retaining messages or deriving a key.
#[derive(Clone, Copy, Debug)]
pub struct Limits {
    /// Decoded bytes per message, 8192 by default.
    pub bytes: usize,
    /// Maximum SCRAM iteration count, one million by default.
    pub iterations: u32,
}
impl Default for Limits {
    fn default() -> Self {
        Self {
            bytes: 8192,
            iterations: 1_000_000,
        }
    }
}

/// A presented password. Intentionally has no Debug implementation.
#[derive(Clone)]
pub struct Credentials {
    /// Empty to request the authenticated user's identity.
    pub authorization: String,
    /// Authentication identity.
    pub username: String,
    /// Password before any account-specific preparation.
    pub password: String,
}
impl Drop for Credentials {
    fn drop(&mut self) {
        self.password.zeroize();
    }
}

/// Failed exchange. Report a generic authentication failure to a peer.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Error {
    /// Malformed, unsupported or unprepared data.
    Syntax,
    /// Unexpected input in this phase.
    Sequence,
    /// Too large or outside the permitted work factor.
    Limit,
    /// Authentication failed.
    InvalidProof,
}
impl core::fmt::Display for Error {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        write!(f, "{self:?}")
    }
}
impl core::error::Error for Error {}

fn checked(b: &[u8], limits: Limits) -> Result<&str, Error> {
    if b.len() > limits.bytes {
        return Err(Error::Limit);
    }
    core::str::from_utf8(b).map_err(|_| Error::Syntax)
}

fn bounded(data: Vec<u8>, limits: Limits) -> Result<Vec<u8>, Error> {
    if data.len() > limits.bytes {
        return Err(Error::Limit);
    }
    Ok(data)
}

impl Credentials {
    fn validate(&self) -> Result<(), Error> {
        if self.username.is_empty()
            || self.password.is_empty()
            || self.username.contains('\0')
            || self.password.contains('\0')
            || self.authorization.contains('\0')
        {
            return Err(Error::Syntax);
        }
        Ok(())
    }
}
