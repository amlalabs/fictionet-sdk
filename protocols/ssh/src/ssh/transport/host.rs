//! RSA public keys and signatures in the SSH wire format.
//!
//! Integers retain their canonical sign byte. Key strength, arithmetic,
//! hashing, signing and signature verification belong to the engine.

use crate::ssh::{Error, MAX_PAYLOAD, Mpint, Octets};
use fictionet_codec::layout::Layout;
use fictionet_codec::parse::Bytewise;
use fictionet_codec::parse::Span;
use fictionet_codec::view::{Name, Place, View};
use fictionet_codec::{Fed, Flaw, Parse, layout};
use fictionet_core::{SM, Source, Time};

/// Layout for a minimally encoded positive SSH integer.
pub struct Positive;
/// Incremental reader for a positive SSH integer.
pub struct ReadPositive {
    mpint: <Mpint as Layout<'static>>::Parser,
    used: usize,
    first: Option<u8>,
    done: bool,
    out: Option<Result<Fed<Span>, Error>>,
}

impl Bytewise for ReadPositive {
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
                if matches!(self.first, Some(0..=0x7f)) {
                    Ok(Fed::Last(value))
                } else {
                    Err(Error::Mpint)
                }
            }));
        }
    }
}
impl SM<u8> for ReadPositive {
    fn step<I: Source<u8>>(&mut self, now: Time, inputs: &mut I) -> Option<Time> {
        fictionet_codec::parse::pull(self, now, inputs)
    }
}
impl Source<Result<Fed<Span>, Error>> for ReadPositive {
    fn next(&mut self) -> Option<Result<Fed<Span>, Error>> {
        self.out.take()
    }
}
impl Parse for ReadPositive {
    type Out = Span;
    type Error = Error;
    fn end(&mut self) -> Result<(), Error> {
        self.mpint.end()
    }
    fn reset(&mut self) {
        *self = Positive::parser();
    }

    fn show<V: View>(&self, found: &Span, place: Place<'_>, view: &mut V) {
        self.mpint.show(found, place, view);
    }
}

impl<'a> Layout<'a> for Positive {
    type Value = Span;
    type Error = Error;
    type Parser = ReadPositive;
    type Emitter = <Mpint as Layout<'a>>::Emitter;
    const EMPTY: Span = Span::EMPTY;
    fn parser() -> ReadPositive {
        ReadPositive {
            mpint: Mpint::parser(),
            used: 0,
            first: None,
            done: false,
            out: None,
        }
    }
    fn emitter(value: &Span, bytes: &'a [u8]) -> Result<Self::Emitter, Error> {
        let data = value.of(bytes).ok_or(Flaw::Span)?;
        let first = data.first().copied();
        if !matches!(first, Some(0..=0x7f)) {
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
    /// Server RSA public key in the SSH format.
    pub struct RsaKey else Error {
    name_length: u32 be covers {
        /// Wire name of the RSA algorithm.
        algorithm: [u8; 7] where { algorithm == *b"ssh-rsa", else Error::Name },
    },
    /// Public exponent.
    e: Positive,
    /// Public modulus.
    n: Positive where { e.len().saturating_add(n.len()).saturating_add(19) <= MAX_PAYLOAD, else Error::Length },
} }
layout! {
    /// RSA signature in the SSH format.
    pub struct RsaSignature else Error {
    name_length: u32 be covers {
        /// Wire name of the RSA algorithm.
        algorithm: [u8; 7] where { algorithm == *b"ssh-rsa", else Error::Name },
    },
    /// Raw RSA signature bytes.
    signature: Octets where { signature.len().saturating_add(15) <= MAX_PAYLOAD, else Error::Length },
} }

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ssh::tests::{property, read, string};

    use ssh_packet::arch;
    use ssh_packet::binrw::{BinRead, BinWrite};
    use std::io::Cursor;
    use std::vec::Vec;

    #[test]
    fn rsa_key_fields_preserve_positions_across_boundaries() -> Result<(), Error> {
        for (e, n) in [
            (&b"\x03"[..], &b"\x0f"[..]),
            (&b"\x01\0\x01"[..], &b"\0\x80\x03"[..]),
        ] {
            let mut wire = string(b"ssh-rsa");
            let e_start = wire.len().saturating_add(4);
            wire.extend_from_slice(&string(e));
            let n_start = wire.len().saturating_add(4);
            wire.extend_from_slice(&string(n));
            let key = RsaKey {
                algorithm: *b"ssh-rsa",
                e: Span {
                    start: e_start,
                    end: e_start.saturating_add(e.len()),
                },
                n: Span {
                    start: n_start,
                    end: n_start.saturating_add(n.len()),
                },
            };
            let encoded = property::<RsaKey>(&key, &wire)?;
            let mut input = Cursor::new(&encoded);
            let name = arch::Ascii::read_be(&mut input).map_err(|_| Flaw::Tag)?;
            let e = arch::MpInt::read_be(&mut input).map_err(|_| Flaw::Tag)?;
            let n = arch::MpInt::read_be(&mut input).map_err(|_| Flaw::Tag)?;
            assert_eq!(
                usize::try_from(input.position()).expect("test offset fits usize"),
                encoded.len()
            );
            let mut output = Cursor::new(Vec::new());
            name.write_be(&mut output).map_err(|_| Flaw::Tag)?;
            e.write_be(&mut output).map_err(|_| Flaw::Tag)?;
            n.write_be(&mut output).map_err(|_| Flaw::Tag)?;
            assert_eq!(
                read(RsaKey::parser(), &output.into_inner())?,
                key,
                "independent key fields preserve application values and positions"
            );
        }
        Ok(())
    }

    #[test]
    fn rsa_signature_fields_preserve_positions_across_boundaries() -> Result<(), Error> {
        for raw in [&b""[..], b"\0\xff\x80", b"signature"] {
            let mut source = vec![0; 15];
            source.extend_from_slice(raw);
            let signature = RsaSignature {
                algorithm: *b"ssh-rsa",
                signature: Span {
                    start: 15,
                    end: source.len(),
                },
            };
            let encoded = property::<RsaSignature>(&signature, &source)?;
            let mut input = Cursor::new(&encoded);
            let name = arch::Ascii::read_be(&mut input).map_err(|_| Flaw::Tag)?;
            let raw = arch::Bytes::read_be(&mut input).map_err(|_| Flaw::Tag)?;
            assert_eq!(
                usize::try_from(input.position()).expect("test offset fits usize"),
                encoded.len()
            );
            let mut output = Cursor::new(Vec::new());
            name.write_be(&mut output).map_err(|_| Flaw::Tag)?;
            raw.write_be(&mut output).map_err(|_| Flaw::Tag)?;
            assert_eq!(
                read(RsaSignature::parser(), &output.into_inner())?,
                signature,
                "independent signature fields preserve application values and positions"
            );
        }
        Ok(())
    }
    #[test]
    fn key_integers_are_canonical_and_positive() {
        for value in [&b""[..], b"\0", b"\xff", b"\x80", b"\0\x7f", b"\xff\x80"] {
            assert!(read(Positive::parser(), &string(value)).is_err());
            assert!(
                Positive::emitter(
                    &Span {
                        start: 0,
                        end: value.len()
                    },
                    value
                )
                .is_err()
            );
        }
    }
    #[test]
    fn algorithm_and_payload_limits_are_checked() {
        for name in [&b"ssh-rsa"[..], b"ssh-dss", b"rsa", b"ssh-rsa-extra"] {
            let mut wire = string(name);
            wire.extend_from_slice(&string(b"signature"));
            assert_eq!(
                read(RsaSignature::parser(), &wire).is_ok(),
                name == b"ssh-rsa"
            );
        }
        for extra in [0usize, 1] {
            let mut wire = string(b"ssh-rsa");
            wire.extend_from_slice(&string(&vec![
                0;
                MAX_PAYLOAD
                    .saturating_sub(15)
                    .saturating_add(extra)
            ]));
            assert_eq!(read(RsaSignature::parser(), &wire).is_ok(), extra == 0);
        }
    }
}
