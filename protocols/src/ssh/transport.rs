//! SSH_MSG_KEXDH_INIT and SSH_MSG_KEXDH_REPLY, RFC 4253 section 8.
//! Shares are minimal positive mpints greater than one. Checking them
//! against the negotiated group's prime, verifying the signature, and
//! computing the exchange hash belong to the key exchange engine.
//! Host keys and signatures remain borrowed string contents.

use crate::ssh::{Error, MAX_PAYLOAD, Mpint, Octets};
use fictionet_codec::layout::Layout;
use fictionet_codec::parse::Span;
use fictionet_codec::view::{Name, Place, Show, View};
use fictionet_codec::{Fed, Flaw, Parse, layout};

pub const KEX_INIT: u8 = 30;
pub const KEX_REPLY: u8 = 31;

pub struct Share;
pub struct ReadShare {
    mpint: <Mpint as Layout>::Parser,
    used: usize,
    first: Option<u8>,
}

fn share(first: Option<u8>, length: usize) -> bool {
    matches!(first, Some(0..=0x7f)) && (length > 1 || first.is_some_and(|byte| byte > 1))
}

impl Parse for ReadShare {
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
        if let Fed::Last(value) = found
            && !share(self.first, value.len())
        {
            return Err(Error::Mpint);
        }
        Ok((used, found))
    }

    fn end(&mut self) -> Result<Option<Span>, Error> {
        self.mpint.end()
    }
    fn reset(&mut self) {
        *self = Share::parser();
    }
}

impl Show for ReadShare {
    fn show<V: View>(&self, found: &Span, place: Place<'_>, view: &mut V) {
        self.mpint.show(found, place, view);
    }
}

impl Layout for Share {
    type Value = Span;
    type Error = Error;
    type Parser = ReadShare;
    type Emitter<'a> = <Mpint as Layout>::Emitter<'a>;
    const EMPTY: Span = Span::EMPTY;

    fn parser() -> ReadShare {
        ReadShare {
            mpint: Mpint::parser(),
            used: 0,
            first: None,
        }
    }
    fn emitter<'a>(value: &Span, bytes: &'a [u8]) -> Result<Self::Emitter<'a>, Error> {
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

layout! { pub struct DhInit else Error {
    e: Share where { e.len().saturating_add(5) <= MAX_PAYLOAD, else Error::Length },
} }
layout! { pub struct DhReply else Error {
    host_key: Octets, f: Share,
    signature: Octets where {
        host_key.len().saturating_add(f.len()).saturating_add(signature.len())
            .saturating_add(13) <= MAX_PAYLOAD,
        else Error::Length
    },
} }
layout! { pub enum Message: u8 else Error {
    Init(DhInit) = 30, Reply(DhReply) = 31,
} }

#[cfg(test)]
mod tests {
    use super::*;
    use crate::drive::{self, Kept, Token, Tree};
    use ssh_packet::binrw::{BinRead, BinWrite};
    use ssh_packet::trans;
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
    fn messages_roundtrip_regardless_of_input_or_output_boundaries() -> Result<(), Error> {
        for (message, source) in messages() {
            let wire = drive::emit_in(Message::emitter(&message, &source)?, 4096);
            assert_eq!(parse::<Message>(&wire)?, message);
            for size in [1, 2, 7, 4096] {
                assert_eq!(
                    drive::emit_in(Message::emitter(&message, &source)?, size),
                    wire
                );
            }
            drive::same_however_cut(Message::parser, &wire, |_, _, value, last, notes| {
                assert!(last);
                notes.push(Token::Mark(format!("{value:?}")));
            })?;
            let mut tree = Tree::default();
            fictionet_codec::view::read(&mut Message::parser(), &wire, 0, &mut tree)?;
            tree.closed();
            tree.covers(Span {
                start: 0,
                end: wire.len(),
            });
            for pair in tree.leaves.windows(2) {
                if pair[0].path.last() == Some(&Name::Is("length")) {
                    let (Kept::Number(length), Kept::Bytes(bytes)) =
                        (&pair[0].value, &pair[1].value)
                    else {
                        panic!("string fields");
                    };
                    assert_eq!(*length, bytes.len() as u128);
                }
            }
        }
        Ok(())
    }

    #[test]
    fn messages_agree_with_an_independent_implementation() -> Result<(), Error> {
        macro_rules! agreement {
            ($ty:ty, $wire:expr, $message:expr) => {{
                let mut input = Cursor::new(&$wire);
                let other = <$ty>::read_be(&mut input).expect("independent reader");
                assert_eq!(input.position() as usize, $wire.len());
                let mut output = Cursor::new(Vec::new());
                other.write_be(&mut output).expect("independent emitter");
                assert_eq!(parse::<Message>(&output.into_inner())?, $message);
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

    #[test]
    fn shares_are_minimal_positive_integers_greater_than_one() {
        for value in [
            &b""[..],
            &b"\0"[..],
            &b"\x01"[..],
            &b"\xff"[..],
            &b"\x80"[..],
            &b"\0\x02"[..],
            &b"\xff\xff"[..],
        ] {
            let mut source = Vec::new();
            let share = field(&mut source, value);
            assert!(Share::emitter(&share, &source).is_err());
            let mut wire = (value.len() as u32).to_be_bytes().to_vec();
            wire.extend_from_slice(value);
            for cut in 0..=wire.len() {
                let mut reader = Share::parser();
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
    fn cut_messages_are_errors_and_reset_starts_a_new_message() -> Result<(), Error> {
        for (message, source) in messages() {
            let wire = drive::emit_in(Message::emitter(&message, &source)?, 7);
            for cut in 1..wire.len() {
                let mut reader = Message::parser();
                assert!(!reader.feed(&wire[..cut])?.1.is_last());
                assert!(reader.end().is_err());
            }
            let mut reader = Message::parser();
            assert_eq!(reader.feed(&wire)?.1, Fed::Last(message));
            assert_eq!(reader.feed(&wire)?, (0, Fed::Nothing));
            assert_eq!(reader.end()?, None);
            reader.reset();
            assert_eq!(reader.feed(&wire)?.1, Fed::Last(message));
        }
        Ok(())
    }

    #[test]
    fn payload_limit_covers_the_sum_of_all_strings() -> Result<(), Error> {
        for extra in [0, 1] {
            let mut source = vec![0];
            let host_key = field(&mut source, &vec![0; MAX_PAYLOAD - 14 + extra]);
            let f = field(&mut source, &[2]);
            let signature = field(&mut source, &[]);
            let message = Message::Reply(DhReply {
                host_key,
                f,
                signature,
            });
            assert_eq!(Message::emitter(&message, &source).is_ok(), extra == 0);
            let mut wire = vec![KEX_REPLY];
            wire.extend_from_slice(&(host_key.len() as u32).to_be_bytes());
            wire.resize(5 + host_key.len(), 0);
            wire.extend_from_slice(&1u32.to_be_bytes());
            wire.push(2);
            wire.extend_from_slice(&0u32.to_be_bytes());
            assert_eq!(parse::<Message>(&wire).is_ok(), extra == 0);
        }
        Ok(())
    }
}
