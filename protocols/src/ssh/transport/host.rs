//! RSA public-key and RSA signature blobs, RFC 4253 section 6.6, using
//! that specification's SSH architecture string and mpint encodings.
//! Integers retain their canonical sign byte. Key strength, arithmetic,
//! hashing, signing and signature verification belong to the engine.

use crate::ssh::{Error, MAX_PAYLOAD, Mpint, Octets};
use fictionet_codec::layout::Layout;
use fictionet_codec::parse::Span;
use fictionet_codec::view::{Name, Place, Show, View};
use fictionet_codec::{Fed, Flaw, Parse, layout};

pub struct Positive;
pub struct ReadPositive {
    mpint: <Mpint as Layout>::Parser,
    used: usize,
    first: Option<u8>,
}

impl Parse for ReadPositive {
    type Out<'a> = Span;
    type Error = Error;
    fn feed(&mut self, input: &[u8]) -> Result<(usize, Fed<Span>), Error> {
        let (used, found) = self.mpint.feed(input)?;
        if self.first.is_none() {
            let at = 4usize.saturating_sub(self.used);
            if at < used {
                self.first = input.get(at).copied();
            }
        }
        self.used = self.used.checked_add(used).ok_or(Error::Length)?;
        if found.is_last() && !matches!(self.first, Some(0..=0x7f)) {
            return Err(Error::Mpint);
        }
        Ok((used, found))
    }
    fn end(&mut self) -> Result<Option<Span>, Error> {
        self.mpint.end()
    }
    fn reset(&mut self) {
        *self = Positive::parser();
    }
}

impl Show for ReadPositive {
    fn show<V: View>(&self, found: &Span, place: Place<'_>, view: &mut V) {
        self.mpint.show(found, place, view);
    }
}

impl Layout for Positive {
    type Value = Span;
    type Error = Error;
    type Parser = ReadPositive;
    type Emitter<'a> = <Mpint as Layout>::Emitter<'a>;
    const EMPTY: Span = Span::EMPTY;
    fn parser() -> ReadPositive {
        ReadPositive {
            mpint: Mpint::parser(),
            used: 0,
            first: None,
        }
    }
    fn emitter<'a>(value: &Span, bytes: &'a [u8]) -> Result<Self::Emitter<'a>, Error> {
        let data = value.of(bytes).ok_or(Flaw::Span)?;
        if !matches!(data.first(), Some(0..=0x7f)) {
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

layout! { pub struct RsaKey else Error {
    name_length: u32 be covers {
        algorithm: [u8; 7] where { algorithm == *b"ssh-rsa", else Error::Name },
    },
    e: Positive,
    n: Positive where { e.len().saturating_add(n.len()).saturating_add(19) <= MAX_PAYLOAD, else Error::Length },
} }
layout! { pub struct RsaSignature else Error {
    name_length: u32 be covers {
        algorithm: [u8; 7] where { algorithm == *b"ssh-rsa", else Error::Name },
    },
    signature: Octets where { signature.len().saturating_add(15) <= MAX_PAYLOAD, else Error::Length },
} }

#[cfg(test)]
mod tests {
    use super::*;
    use crate::drive::{self, Kept, Token, Tree};
    use ssh_packet::arch;
    use ssh_packet::binrw::{BinRead, BinWrite};
    use std::io::Cursor;
    use std::vec::Vec;

    fn parse<L: Layout>(wire: &[u8]) -> Result<L::Value, L::Error> {
        let (used, found) = L::parser().feed(wire).map_err(Into::into)?;
        assert_eq!(used, wire.len());
        match found {
            Fed::Last(value) => Ok(value),
            _ => Err(Flaw::Cut.into()),
        }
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
    fn property<L>(value: &L::Value, source: &[u8]) -> Result<Vec<u8>, L::Error>
    where
        L: Layout,
        L::Value: core::fmt::Debug + PartialEq,
        L::Error: core::fmt::Debug,
        <L::Parser as Parse>::Error: core::fmt::Debug + PartialEq,
    {
        let wire = drive::emit_in(L::emitter(value, source)?, 4096);
        assert_eq!(parse::<L>(&wire)?, *value);
        for size in [1, 2, 7, 4096] {
            assert_eq!(drive::emit_in(L::emitter(value, source)?, size), wire);
        }
        drive::same_however_cut(L::parser, &wire, |_, _, value, last, notes| {
            assert!(last);
            notes.push(Token::Mark(format!("{value:?}")));
        })
        .map_err(Into::into)?;
        let mut tree = Tree::default();
        L::show(value, Name::Is("blob"), 0, source, &mut tree);
        tree.closed();
        tree.covers(Span {
            start: 0,
            end: wire.len(),
        });
        for pair in tree.leaves.windows(2) {
            if matches!(
                pair[0].path.last(),
                Some(Name::Is("length" | "name_length"))
            ) {
                let (Kept::Number(length), Kept::Bytes(data)) = (&pair[0].value, &pair[1].value)
                else {
                    panic!("string fields");
                };
                assert_eq!(*length, data.len() as u128);
            }
        }
        Ok(wire)
    }

    #[test]
    fn rsa_keys_roundtrip_and_agree_with_independent_ssh_fields() -> Result<(), Error> {
        for (exponent, modulus) in [
            (&b"\x03"[..], &b"\x0f"[..]),
            (&b"\x01\0\x01"[..], &b"\0\x80\x03"[..]),
            (&b"\0\x81"[..], &b"\x7f\xff\xff"[..]),
        ] {
            let mut source = vec![0; 11];
            let e = field(&mut source, exponent);
            let n = field(&mut source, modulus);
            let key = RsaKey {
                algorithm: *b"ssh-rsa",
                e,
                n,
            };
            let wire = property::<RsaKey>(&key, &source)?;
            let mut input = Cursor::new(&wire);
            let name = arch::Ascii::read_be(&mut input).expect("algorithm");
            let independent_e = arch::MpInt::read_be(&mut input).expect("exponent");
            let independent_n = arch::MpInt::read_be(&mut input).expect("modulus");
            assert_eq!(name.as_bytes(), key.algorithm);
            assert_eq!(independent_e.as_ref(), exponent);
            assert_eq!(independent_n.as_ref(), modulus);
            assert_eq!(input.position() as usize, wire.len());
            let mut output = Cursor::new(Vec::new());
            name.write_be(&mut output).expect("algorithm");
            independent_e.write_be(&mut output).expect("exponent");
            independent_n.write_be(&mut output).expect("modulus");
            assert_eq!(parse::<RsaKey>(&output.into_inner())?, key);
        }
        Ok(())
    }

    #[test]
    fn rsa_signatures_roundtrip_and_agree_with_independent_ssh_fields() -> Result<(), Error> {
        for raw in [&b""[..], &b"\0\xff\x80"[..], &b"signature"[..]] {
            let mut source = vec![0; 11];
            let signature = field(&mut source, raw);
            let value = RsaSignature {
                algorithm: *b"ssh-rsa",
                signature,
            };
            let wire = property::<RsaSignature>(&value, &source)?;
            let mut input = Cursor::new(&wire);
            let name = arch::Ascii::read_be(&mut input).expect("algorithm");
            let signature = arch::Bytes::read_be(&mut input).expect("signature");
            assert_eq!(name.as_bytes(), value.algorithm);
            assert_eq!(signature.as_ref(), raw);
            assert_eq!(input.position() as usize, wire.len());
            let mut output = Cursor::new(Vec::new());
            name.write_be(&mut output).expect("algorithm");
            signature.write_be(&mut output).expect("signature");
            assert_eq!(parse::<RsaSignature>(&output.into_inner())?, value);
        }
        Ok(())
    }

    #[test]
    fn key_integers_are_minimal_and_positive() {
        for data in [
            &b""[..],
            &b"\0"[..],
            &b"\xff"[..],
            &b"\x80"[..],
            &b"\0\x7f"[..],
            &b"\xff\x80"[..],
        ] {
            let mut source = Vec::new();
            let value = field(&mut source, data);
            assert!(Positive::emitter(&value, &source).is_err());
            let mut wire = (data.len() as u32).to_be_bytes().to_vec();
            wire.extend_from_slice(data);
            for cut in 0..=wire.len() {
                let mut reader = Positive::parser();
                assert!(
                    reader
                        .feed(&wire[..cut])
                        .and_then(|_| reader.feed(&wire[cut..]))
                        .is_err()
                );
            }
        }
    }

    #[test]
    fn rsa_algorithm_names_and_their_lengths_are_checked() -> Result<(), Error> {
        let source = vec![0; 16];
        let good = RsaSignature {
            algorithm: *b"ssh-rsa",
            signature: Span { start: 15, end: 16 },
        };
        let wire = drive::emit_in(RsaSignature::emitter(&good, &source)?, 7);
        for length in [0u32, 6, 8, u32::MAX] {
            let mut wrong = wire.clone();
            wrong[..4].copy_from_slice(&length.to_be_bytes());
            assert!(parse::<RsaSignature>(&wrong).is_err());
        }
        let mut wrong = good;
        wrong.algorithm[0] = b'x';
        assert!(matches!(
            RsaSignature::emitter(&wrong, &source),
            Err(Error::Name)
        ));
        let mut wrong = wire.clone();
        wrong[4] = b'x';
        assert_eq!(parse::<RsaSignature>(&wrong), Err(Error::Name));
        for cut in 1..wire.len() {
            let mut reader = RsaSignature::parser();
            assert!(!reader.feed(&wire[..cut])?.1.is_last());
            assert!(reader.end().is_err());
        }
        Ok(())
    }
}
