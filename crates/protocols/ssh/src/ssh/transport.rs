//! Finite-field Diffie–Hellman messages from RFC 4253 section 8.
//!
//! Shares are minimal positive mpints greater than one. Checking them
//! against the negotiated group's prime, verifying the signature, and
//! computing the exchange hash belong to the key exchange engine.
//! Host keys and signatures remain spans of the input.

use crate::ssh::{
    Content, Error, byte, check_positive, field, fits, part, put_byte, put_field, put_string, whole,
};
use fictionet_codec::error::Flaw;
use fictionet_codec::parse::Span;

/// Message number of the client's key exchange share.
pub const KEX_INIT: u8 = 30;
/// Message number of the server's key exchange reply.
pub const KEX_REPLY: u8 = 31;

/// Checks a Diffie–Hellman share: a minimal positive mpint greater than
/// one.
///
/// # Errors
///
/// `Mpint` for anything else.
pub const fn check_share(data: &[u8]) -> Result<(), Error> {
    if let Err(error) = check_positive(data) {
        return Err(error);
    }
    if (data.len() == 1) & (data[0] <= 1) {
        return Err(Error::Mpint);
    }
    Ok(())
}

/// A share field at `at`, and the offset after it.
fn share(source: &[u8], at: usize) -> Result<(Span, usize), Error> {
    let (span, at) = field(source, at, Content::Mpint)?;
    check_share(part(source, span)?)?;
    Ok((span, at))
}

fn put_share(input: &[u8], span: Span, out: &mut [u8], at: usize) -> Result<usize, Error> {
    let data = part(input, span)?;
    check_share(data)?;
    put_string(out, at, data, Content::Mpint)
}

/// Client's finite-field Diffie–Hellman key exchange message.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct DhInit {
    /// Client's public share.
    pub e: Span,
}

impl DhInit {
    /// Reads the body at `at`, after the message number.
    ///
    /// # Errors
    ///
    /// The errors of the share, and `Length` when the message is longer
    /// than a payload.
    pub fn parse(source: &[u8], at: usize) -> Result<(Self, usize), Error> {
        let (e, at) = share(source, at)?;
        let value = Self { e };
        value.fits()?;
        Ok((value, at))
    }

    const fn fits(self) -> Result<(), Error> {
        fits(self.e.len().saturating_add(5))
    }

    /// Writes the body at `at`, its span read from `input`; the offset
    /// after it.
    ///
    /// # Errors
    ///
    /// The errors of [`Self::parse`], `Shape(Span)`, and `Room`.
    pub fn write(self, input: &[u8], out: &mut [u8], at: usize) -> Result<usize, Error> {
        self.fits()?;
        put_share(input, self.e, out, at)
    }
}

/// Server's finite-field Diffie–Hellman key exchange reply.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct DhReply {
    /// Encoded server host key.
    pub host_key: Span,
    /// Server's public share.
    pub f: Span,
    /// Signature over the exchange hash.
    pub signature: Span,
}

impl DhReply {
    /// Reads the body at `at`, after the message number.
    ///
    /// # Errors
    ///
    /// The errors of each field, and `Length` when the message is longer
    /// than a payload.
    pub fn parse(source: &[u8], at: usize) -> Result<(Self, usize), Error> {
        let (host_key, at) = field(source, at, Content::Binary)?;
        let (f, at) = share(source, at)?;
        let (signature, at) = field(source, at, Content::Binary)?;
        let value = Self {
            host_key,
            f,
            signature,
        };
        value.fits()?;
        Ok((value, at))
    }

    const fn fits(self) -> Result<(), Error> {
        fits(
            self.host_key
                .len()
                .saturating_add(self.f.len())
                .saturating_add(self.signature.len())
                .saturating_add(13),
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
        let at = put_share(input, self.f, out, at)?;
        put_field(input, self.signature, out, at, Content::Binary)
    }
}

/// Finite-field Diffie–Hellman transport messages.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Message {
    /// Carries the client's public share.
    Init(DhInit),
    /// Carries the server's public share, host key, and signature.
    Reply(DhReply),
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
            KEX_INIT => {
                let (body, at) = DhInit::parse(source, at)?;
                Ok((Self::Init(body), at))
            }
            KEX_REPLY => {
                let (body, at) = DhReply::parse(source, at)?;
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
                let at = put_byte(out, at, KEX_INIT)?;
                body.write(input, out, at)
            }
            Self::Reply(body) => {
                let at = put_byte(out, at, KEX_REPLY)?;
                body.write(input, out, at)
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ssh::MAX_PAYLOAD;
    use crate::ssh::tests::{field as place, reads_back, string, written};
    use ssh_packet::binrw::{BinRead, BinWrite};
    use ssh_packet::trans;
    use std::io::Cursor;
    use std::vec::Vec;

    const SHARES: [&[u8]; 5] = [b"\x02", b"\x7f", b"\0\x80", b"\x01\0", b"\0\xff\xff"];

    fn messages() -> Vec<(Message, Vec<u8>)> {
        let mut all = Vec::new();
        for value in SHARES {
            let mut source = Vec::new();
            let e = place(&mut source, 5, value);
            all.push((Message::Init(DhInit { e }), source));
            for (key, signature) in [
                (&b""[..], &b""[..]),
                (&b"public key"[..], &b"signature"[..]),
                (&b"\0\xff"[..], &b"\xff\0"[..]),
            ] {
                let mut source = Vec::new();
                let host_key = place(&mut source, 5, key);
                let f = place(&mut source, 4, value);
                let signature = place(&mut source, 4, signature);
                all.push((
                    Message::Reply(DhReply {
                        host_key,
                        f,
                        signature,
                    }),
                    source,
                ));
            }
        }
        all
    }

    #[test]
    fn messages_agree_with_an_independent_implementation() -> Result<(), Error> {
        macro_rules! agreement {
            ($ty:ty, $wire:expr, $message:expr) => {{
                let mut input = Cursor::new(&$wire);
                let other = <$ty>::read_be(&mut input).map_err(|_| Flaw::Tag)?;
                assert_eq!(
                    usize::try_from(input.position()).expect("test offset fits usize"),
                    $wire.len()
                );
                let mut output = Cursor::new(Vec::new());
                other.write_be(&mut output).map_err(|_| Flaw::Tag)?;
                let output = output.into_inner();
                assert_eq!(Message::parse(&output)?, ($message, output.len()));
            }};
        }
        for (message, source) in messages() {
            let wire = written(|out, at| message.write(&source, out, at));
            match message {
                Message::Init(_) => agreement!(trans::KexdhInit<'_>, wire, message),
                Message::Reply(_) => agreement!(trans::KexdhReply<'_>, wire, message),
            }
        }
        Ok(())
    }

    #[test]
    fn dh_messages_read_back_and_refuse_every_cut() {
        for (message, source) in messages() {
            let wire = written(|out, at| message.write(&source, out, at));
            reads_back(Message::parse, &wire, &message, true);
        }
    }

    #[test]
    fn shares_are_minimal_positive_and_greater_than_one() {
        for value in [
            &b""[..],
            b"\0",
            b"\x01",
            b"\xff",
            b"\x80",
            b"\0\x02",
            b"\xff\xff",
        ] {
            assert!(share(&string(value), 0).is_err());
            let e = Span {
                start: 0,
                end: value.len(),
            };
            assert!(DhInit { e }.write(value, &mut [0; 16], 0).is_err());
        }
        for value in SHARES {
            assert!(share(&string(value), 0).is_ok());
        }
    }

    #[test]
    fn reply_size_limit_counts_all_strings() {
        for extra in [0usize, 1] {
            let key = vec![0; MAX_PAYLOAD.saturating_sub(14).saturating_add(extra)];
            let mut wire = vec![KEX_REPLY];
            wire.extend_from_slice(&string(&key));
            wire.extend_from_slice(&string(&[2]));
            wire.extend_from_slice(&string(&[]));
            assert_eq!(Message::parse(&wire).is_ok(), extra == 0);
        }
    }
}
