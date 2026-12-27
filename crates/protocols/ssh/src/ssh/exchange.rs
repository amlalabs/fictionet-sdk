//! Curve25519 messages from RFC 8731, using the framing in RFC 5656.

use super::{Content, Error, byte, field, fits, put_byte, put_field, whole};
use fictionet_codec::error::Flaw;
use fictionet_codec::parse::Span;

/// A public key of 32 octets (RFC 8731 section 3) at `at`.
fn public_key(source: &[u8], at: usize) -> Result<(Span, usize), Error> {
    let (public, at) = field(source, at, Content::Binary)?;
    if public.len() != 32 {
        return Err(Error::Length);
    }
    Ok((public, at))
}

fn put_public_key(input: &[u8], public: Span, out: &mut [u8], at: usize) -> Result<usize, Error> {
    if public.len() != 32 {
        return Err(Error::Length);
    }
    put_field(input, public, out, at, Content::Binary)
}

/// Client's Curve25519 key exchange message.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Init {
    /// Client's 32-byte public key.
    pub public: Span,
}

impl Init {
    /// Reads the body at `at`, after the message number.
    ///
    /// # Errors
    ///
    /// The errors of the string, and `Length` for a key of other than 32
    /// octets.
    pub fn parse(source: &[u8], at: usize) -> Result<(Self, usize), Error> {
        let (public, at) = public_key(source, at)?;
        Ok((Self { public }, at))
    }

    /// Writes the body at `at`, its span read from `input`; the offset
    /// after it.
    ///
    /// # Errors
    ///
    /// The errors of [`Self::parse`], `Shape(Span)`, and `Room`.
    pub fn write(self, input: &[u8], out: &mut [u8], at: usize) -> Result<usize, Error> {
        put_public_key(input, self.public, out, at)
    }
}

/// Server's Curve25519 key exchange reply.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Reply {
    /// Encoded server host key.
    pub host_key: Span,
    /// Server's 32-byte public key.
    pub public: Span,
    /// Signature over the exchange hash.
    pub signature: Span,
}

impl Reply {
    /// Reads the body at `at`, after the message number.
    ///
    /// # Errors
    ///
    /// The errors of each field, and `Length` when the message is longer
    /// than a payload.
    pub fn parse(source: &[u8], at: usize) -> Result<(Self, usize), Error> {
        let (host_key, at) = field(source, at, Content::Binary)?;
        let (public, at) = public_key(source, at)?;
        let (signature, at) = field(source, at, Content::Binary)?;
        let value = Self {
            host_key,
            public,
            signature,
        };
        value.fits()?;
        Ok((value, at))
    }

    const fn fits(self) -> Result<(), Error> {
        fits(
            self.host_key
                .len()
                .saturating_add(self.signature.len())
                .saturating_add(45),
        )
    }

    /// Writes the body at `at`, its spans read from `input`; the offset
    /// after it.
    ///
    /// # Errors
    ///
    /// The errors of [`Self::parse`], `Shape(Span)`, and `Room`.
    pub fn write(self, input: &[u8], out: &mut [u8], at: usize) -> Result<usize, Error> {
        self.fits()?;
        let at = put_field(input, self.host_key, out, at, Content::Binary)?;
        let at = put_public_key(input, self.public, out, at)?;
        put_field(input, self.signature, out, at, Content::Binary)
    }
}

/// Curve25519 key exchange messages.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Message {
    /// Carries the client's public key.
    Init(Init),
    /// Carries the server's public key, host key, and signature.
    Reply(Reply),
}

impl Message {
    /// Reads the message that makes up a payload; the message and the
    /// offset after it, the end of the payload.
    ///
    /// # Errors
    ///
    /// `Shape(Cut)` for an empty payload, `Shape(Tag)` for a number with no
    /// message here, the errors of the message's body, and `Shape(Spare)`
    /// when octets follow a message whose format lists every field.
    pub fn parse(source: &[u8]) -> Result<(Self, usize), Error> {
        let (message, at) = Self::read(source)?;
        let at = whole(source, at)?;
        Ok((message, at))
    }

    /// Reads the message at the start of `source`; the message and the
    /// offset after it.
    fn read(source: &[u8]) -> Result<(Self, usize), Error> {
        let (number, at) = byte(source, 0)?;
        match number {
            30 => {
                let (body, at) = Init::parse(source, at)?;
                Ok((Self::Init(body), at))
            }
            31 => {
                let (body, at) = Reply::parse(source, at)?;
                Ok((Self::Reply(body), at))
            }
            _ => Err(Error::Shape(Flaw::Tag)),
        }
    }

    /// Writes the message, its number first, at `at`, its spans read from
    /// `input`; the offset after it.
    ///
    /// # Errors
    ///
    /// The errors of the body's `write`, and `Room`.
    pub fn write(self, input: &[u8], out: &mut [u8], at: usize) -> Result<usize, Error> {
        match self {
            Self::Init(body) => {
                let at = put_byte(out, at, 30)?;
                body.write(input, out, at)
            }
            Self::Reply(body) => {
                let at = put_byte(out, at, 31)?;
                body.write(input, out, at)
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ssh::tests::{field, reads_back, string, written};
    use std::vec::Vec;

    #[test]
    fn messages_read_back_and_keys_are_32_octets() {
        let key = [7u8; 32];
        let mut init = Vec::new();
        let public = field(&mut init, 5, &key);
        let mut reply = Vec::new();
        let host_key = field(&mut reply, 5, b"host key");
        let reply_public = field(&mut reply, 4, &key);
        let signature = field(&mut reply, 4, b"signature");
        for (message, source) in [
            (Message::Init(Init { public }), init),
            (
                Message::Reply(Reply {
                    host_key,
                    public: reply_public,
                    signature,
                }),
                reply,
            ),
        ] {
            let wire = written(|out, at| message.write(&source, out, at));
            reads_back(Message::parse, &wire, &message, true);
        }
        let short = Message::Init(Init {
            public: Span { start: 0, end: 31 },
        });
        assert_eq!(short.write(&key, &mut [0; 64], 0), Err(Error::Length));
        let mut wire = vec![30];
        wire.extend_from_slice(&string(&key[..31]));
        assert_eq!(Message::parse(&wire), Err(Error::Length));
    }
}
