//! RSA public keys and signatures in the SSH wire format (RFC 4253
//! section 6.6).
//!
//! Integers retain their canonical sign byte. Key strength, arithmetic,
//! hashing, signing and signature verification belong to the engine.

use crate::ssh::{Content, Error, check_positive, field, fits, part, put_field, put_string, same};
use fictionet_codec::parse::Span;

/// The algorithm name both formats start with.
const SSH_RSA: &[u8] = b"ssh-rsa";

/// The `"ssh-rsa"` string at `at`, and the offset after it.
fn algorithm(source: &[u8], at: usize) -> Result<usize, Error> {
    let (name, at) = field(source, at, Content::Binary)?;
    if !same(part(source, name)?, SSH_RSA) {
        return Err(Error::Name);
    }
    Ok(at)
}

/// A positive mpint field at `at`, and the offset after it.
fn positive(source: &[u8], at: usize) -> Result<(Span, usize), Error> {
    let (span, at) = field(source, at, Content::Mpint)?;
    check_positive(part(source, span)?)?;
    Ok((span, at))
}

fn put_positive(input: &[u8], span: Span, out: &mut [u8], at: usize) -> Result<usize, Error> {
    let data = part(input, span)?;
    check_positive(data)?;
    put_string(out, at, data, Content::Mpint)
}

/// Server RSA public key in the SSH format: `"ssh-rsa"`, `e`, `n`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct RsaKey {
    /// Public exponent.
    pub e: Span,
    /// Public modulus.
    pub n: Span,
}

impl RsaKey {
    /// Reads the key at `at`.
    ///
    /// # Errors
    ///
    /// `Name` for another algorithm, `Mpint` for an integer that is not
    /// minimal and positive, the errors of each string, and `Length` when
    /// the key is longer than a payload.
    pub fn parse(source: &[u8], at: usize) -> Result<(Self, usize), Error> {
        let at = algorithm(source, at)?;
        let (e, at) = positive(source, at)?;
        let (n, at) = positive(source, at)?;
        let value = Self { e, n };
        value.fits()?;
        Ok((value, at))
    }

    const fn fits(self) -> Result<(), Error> {
        fits(self.e.len().saturating_add(self.n.len()).saturating_add(19))
    }

    /// Writes the key at `at`, its spans read from `input`; the offset
    /// after it.
    ///
    /// # Errors
    ///
    /// The errors of [`Self::parse`], `Shape(Span)`, and `Room`.
    pub fn write(self, input: &[u8], out: &mut [u8], at: usize) -> Result<usize, Error> {
        self.fits()?;
        let at = put_string(out, at, SSH_RSA, Content::Binary)?;
        let at = put_positive(input, self.e, out, at)?;
        put_positive(input, self.n, out, at)
    }
}

/// RSA signature in the SSH format: `"ssh-rsa"` and the signature blob.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct RsaSignature {
    /// Raw RSA signature bytes.
    pub signature: Span,
}

impl RsaSignature {
    /// Reads the signature at `at`.
    ///
    /// # Errors
    ///
    /// `Name` for another algorithm, the errors of each string, and
    /// `Length` when the signature is longer than a payload.
    pub fn parse(source: &[u8], at: usize) -> Result<(Self, usize), Error> {
        let at = algorithm(source, at)?;
        let (signature, at) = field(source, at, Content::Binary)?;
        let value = Self { signature };
        value.fits()?;
        Ok((value, at))
    }

    const fn fits(self) -> Result<(), Error> {
        fits(self.signature.len().saturating_add(15))
    }

    /// Writes the signature at `at`, its span read from `input`; the offset
    /// after it.
    ///
    /// # Errors
    ///
    /// The errors of [`Self::parse`], `Shape(Span)`, and `Room`.
    pub fn write(self, input: &[u8], out: &mut [u8], at: usize) -> Result<usize, Error> {
        self.fits()?;
        let at = put_string(out, at, SSH_RSA, Content::Binary)?;
        put_field(input, self.signature, out, at, Content::Binary)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ssh::MAX_PAYLOAD;
    use crate::ssh::tests::{reads_back, string, written};
    use fictionet_codec::Flaw;
    use ssh_packet::arch;
    use ssh_packet::binrw::{BinRead, BinWrite};
    use std::io::Cursor;
    use std::vec::Vec;

    fn key(source: &[u8]) -> Result<(RsaKey, usize), Error> {
        RsaKey::parse(source, 0)
    }

    fn signature(source: &[u8]) -> Result<(RsaSignature, usize), Error> {
        RsaSignature::parse(source, 0)
    }

    #[test]
    fn rsa_keys_read_back_and_agree_with_an_independent_implementation() -> Result<(), Error> {
        for (e, n) in [
            (&b"\x03"[..], &b"\x0f"[..]),
            (&b"\x01\0\x01"[..], &b"\0\x80\x03"[..]),
        ] {
            let mut wire = string(b"ssh-rsa");
            let e_start = wire.len() + 4;
            wire.extend_from_slice(&string(e));
            let n_start = wire.len() + 4;
            wire.extend_from_slice(&string(n));
            let value = RsaKey {
                e: Span {
                    start: e_start,
                    end: e_start + e.len(),
                },
                n: Span {
                    start: n_start,
                    end: n_start + n.len(),
                },
            };
            let encoded = written(|out, at| value.write(&wire, out, at));
            assert_eq!(encoded, wire);
            reads_back(key, &encoded, &value, true);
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
            let output = output.into_inner();
            assert_eq!(key(&output)?, (value, output.len()));
        }
        Ok(())
    }

    #[test]
    fn rsa_signatures_read_back_and_agree_with_an_independent_implementation() -> Result<(), Error>
    {
        for raw in [&b""[..], b"\0\xff\x80", b"signature"] {
            let mut source = vec![0; 15];
            source.extend_from_slice(raw);
            let value = RsaSignature {
                signature: Span {
                    start: 15,
                    end: source.len(),
                },
            };
            let encoded = written(|out, at| value.write(&source, out, at));
            reads_back(signature, &encoded, &value, true);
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
            let output = output.into_inner();
            assert_eq!(signature(&output)?, (value, output.len()));
        }
        Ok(())
    }

    #[test]
    fn key_integers_are_canonical_and_positive() {
        for value in [&b""[..], b"\0", b"\xff", b"\x80", b"\0\x7f", b"\xff\x80"] {
            assert!(positive(&string(value), 0).is_err());
            let span = Span {
                start: 0,
                end: value.len(),
            };
            let three = Span { start: 0, end: 0 };
            let bad = RsaKey { e: span, n: three };
            assert!(bad.write(value, &mut [0; 64], 0).is_err());
        }
    }

    #[test]
    fn algorithm_and_payload_limits_are_checked() {
        for name in [&b"ssh-rsa"[..], b"ssh-dss", b"rsa", b"ssh-rsa-extra"] {
            let mut wire = string(name);
            wire.extend_from_slice(&string(b"signature"));
            assert_eq!(signature(&wire).is_ok(), name == b"ssh-rsa");
        }
        for extra in [0usize, 1] {
            let mut wire = string(b"ssh-rsa");
            wire.extend_from_slice(&string(&vec![
                0;
                MAX_PAYLOAD
                    .saturating_sub(15)
                    .saturating_add(extra)
            ]));
            assert_eq!(signature(&wire).is_ok(), extra == 0);
        }
    }
}
