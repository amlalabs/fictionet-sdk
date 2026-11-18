//! Finite-field Diffie–Hellman messages from RFC 4253 section 8.
//!
//! Shares are minimal positive mpints greater than one. Checking them
//! against the negotiated group's prime, verifying the signature, and
//! computing the exchange hash belong to the key exchange engine.
//! Host keys and signatures remain borrowed string contents.

use crate::ssh::{Error, MAX_PAYLOAD, Mpint, Octets};
use fictionet_codec::layout::Layout;
use fictionet_codec::parse::Bytewise;
use fictionet_codec::parse::Span;
use fictionet_codec::view::{Name, Place, View};
use fictionet_codec::{Fed, Flaw, Parse, layout};
use fictionet_core::{SM, Source, Time};

/// Message number of the client's key exchange share.
pub const KEX_INIT: u8 = 30;
/// Message number of the server's key exchange reply.
pub const KEX_REPLY: u8 = 31;

/// Layout for a minimally encoded positive Diffie–Hellman share greater than one.
pub struct Share;
/// Incremental reader for one Diffie–Hellman share.
pub struct ReadShare {
    mpint: <Mpint as Layout<'static>>::Parser,
    used: usize,
    first: Option<u8>,
    done: bool,
    out: Option<Result<Fed<Span>, Error>>,
}

fn share(first: Option<u8>, length: usize) -> bool {
    matches!(first, Some(0..=0x7f)) && (length > 1 || first.is_some_and(|byte| byte > 1))
}

impl Bytewise for ReadShare {
    fn full(&self) -> bool {
        self.done || self.out.is_some()
    }

    fn byte(&mut self, byte: u8) {
        if self.full() {
            return;
        }
        if self.used == 4 {
            self.first = Some(byte);
        }
        self.used = self.used.saturating_add(1);
        self.mpint.byte(byte);
        if let Some(found) = self.mpint.next() {
            self.done = true;
            self.out = Some(found.and_then(|found| {
                let value = found.found();
                if share(self.first, value.len()) {
                    Ok(Fed::Last(value))
                } else {
                    Err(Error::Mpint)
                }
            }));
        }
    }
}
impl SM<u8> for ReadShare {
    fn step<I: Source<u8>>(&mut self, now: Time, inputs: &mut I) -> Option<Time> {
        fictionet_codec::parse::pull(self, now, inputs)
    }
}
impl Source<Result<Fed<Span>, Error>> for ReadShare {
    fn next(&mut self) -> Option<Result<Fed<Span>, Error>> {
        self.out.take()
    }
}
impl Parse for ReadShare {
    type Out = Span;
    type Error = Error;
    fn end(&mut self) -> Result<(), Error> {
        self.mpint.end()
    }
    fn reset(&mut self) {
        *self = Share::parser();
    }

    fn show<V: View>(&self, found: &Span, place: Place<'_>, view: &mut V) {
        self.mpint.show(found, place, view);
    }
}

impl<'a> Layout<'a> for Share {
    type Value = Span;
    type Error = Error;
    type Parser = ReadShare;
    type Emitter = <Mpint as Layout<'a>>::Emitter;
    const EMPTY: Span = Span::EMPTY;

    fn parser() -> ReadShare {
        ReadShare {
            mpint: Mpint::parser(),
            used: 0,
            first: None,
            done: false,
            out: None,
        }
    }
    fn emitter(value: &Span, bytes: &'a [u8]) -> Result<Self::Emitter, Error> {
        let data = value.of(bytes).ok_or(Flaw::Span)?;
        if !share(data.first().copied(), data.len()) {
            return Err(Error::Mpint);
        }
        Mpint::emitter(value, bytes)
    }
    fn size(value: &Span) -> usize {
        Mpint::size(value)
    }
    fn shifted(value: Span, by: usize) -> Result<Span, Flaw> {
        Mpint::shifted(value, by)
    }
    fn show<V: View>(value: &Span, name: Name, at: usize, bytes: &[u8], view: &mut V) {
        Mpint::show(value, name, at, bytes, view);
    }
}

layout! {
    /// Client's finite-field Diffie–Hellman key exchange message.
    pub struct DhInit else Error {
        /// Client's public share.
        e: Share where { e.len().saturating_add(5) <= MAX_PAYLOAD, else Error::Length },
    }
}
layout! {
    /// Server's finite-field Diffie–Hellman key exchange reply.
    pub struct DhReply else Error {
        /// Encoded server host key.
        host_key: Octets,
        /// Server's public share.
        f: Share,
        /// Signature over the exchange hash.
        signature: Octets where {
        host_key.len().saturating_add(f.len()).saturating_add(signature.len())
            .saturating_add(13) <= MAX_PAYLOAD,
        else Error::Length
    },
    }
}
layout! {
    /// Finite-field Diffie–Hellman transport messages.
    pub enum Message: u8 else Error {
        /// Carries the client's public share.
        Init(DhInit) = 30,
        /// Carries the server's public share, host key, and signature.
        Reply(DhReply) = 31,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::drive;
    use crate::ssh::tests::{property, read, string};
    use ssh_packet::binrw::{BinRead, BinWrite};
    use ssh_packet::trans;
    use std::io::Cursor;
    use std::vec::Vec;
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
                assert_eq!(read(Message::parser(), &output.into_inner())?, $message);
            }};
        }
        for (message, source) in messages() {
            let wire = drive::emit_in(Message::emitter(&message, &source)?, 7);
            match message {
                Message::Init(_) => agreement!(trans::KexdhInit<'_>, wire, message),
                Message::Reply(_) => agreement!(trans::KexdhReply<'_>, wire, message),
            }
        }
        Ok(())
    }

    fn field(source: &mut Vec<u8>, value: &[u8]) -> Span {
        source.extend_from_slice(&[0; 4]);
        let start = source.len();
        source.extend_from_slice(value);
        Span {
            start,
            end: source.len(),
        }
    }

    fn messages() -> Vec<(Message, Vec<u8>)> {
        let mut all = Vec::new();
        for value in [
            &b"\x02"[..],
            &b"\x7f"[..],
            &b"\0\x80"[..],
            &b"\x01\0"[..],
            &b"\0\xff\xff"[..],
        ] {
            let mut source = vec![0];
            let e = field(&mut source, value);
            all.push((Message::Init(DhInit { e }), source));
            for (key, signature) in [
                (&b""[..], &b""[..]),
                (&b"public key"[..], &b"signature"[..]),
                (&b"\0\xff"[..], &b"\xff\0"[..]),
            ] {
                let mut source = vec![0];
                let host_key = field(&mut source, key);
                let f = field(&mut source, value);
                let signature = field(&mut source, signature);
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
    fn dh_messages_preserve_positions_and_values_across_boundaries() -> Result<(), Error> {
        for (message, source) in messages() {
            property::<Message>(&message, &source)?;
        }
        Ok(())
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
            assert!(read(Share::parser(), &string(value)).is_err());
            assert!(
                Share::emitter(
                    &Span {
                        start: 0,
                        end: value.len()
                    },
                    value
                )
                .is_err()
            );
        }
        for value in [&b"\x02"[..], b"\x7f", b"\0\x80", b"\x01\0", b"\0\xff\xff"] {
            assert!(read(Share::parser(), &string(value)).is_ok());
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
            assert_eq!(read(Message::parser(), &wire).is_ok(), extra == 0);
        }
    }
}
