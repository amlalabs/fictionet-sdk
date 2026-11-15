//! Messages: a DNS datagram and a DNS stream message with its two octet
//! length, under RFC 1035 sections 4.2.1 and 4.2.2 and RFC 7766 section 8.
//! Payloads are spans of caller held bytes. Datagram input ends at its
//! transport boundary; stream input may be cut anywhere.

use fictionet_codec::layout;

layout! {
    /// One datagram, whose transport supplies the message boundary.
    pub struct Datagram {
        message: bytes,
    }
}

layout! {
    /// One stream message. The network order length counts only the
    /// message octets, excluding the length itself.
    pub struct StreamMessage {
        message: bytes(u16 be),
    }
}

#[cfg(test)]
mod tests {
    use core::fmt::Debug;
    use std::vec::Vec;

    use fictionet_codec::parse::Span;
    use fictionet_codec::{Fed, Flaw, Layout, Parse};
    use hickory_proto::op::{Message, MessageType, OpCode};
    use hickory_proto::serialize::binary::BinDecoder;

    use super::*;
    use crate::drive::{Token, emit_in, run, same_however_cut};

    fn written<L: Layout<Error = Flaw>>(value: &L::Value, backing: &[u8]) -> Result<Vec<u8>, Flaw> {
        let whole = emit_in(L::emitter(value, backing)?, 4096);
        for room in [1, 2, 7] {
            assert_eq!(emit_in(L::emitter(value, backing)?, room), whole);
        }
        Ok(whole)
    }

    fn read<L>(bytes: &[u8]) -> Result<L::Value, Flaw>
    where
        L: Layout<Error = Flaw>,
        L::Parser: Parse<Error = Flaw>,
    {
        let mut parser = L::parser();
        let (used, fed) = parser.feed(bytes)?;
        assert_eq!(used, bytes.len());
        match fed {
            Fed::Last(value) => Ok(value),
            _ => parser.end()?.ok_or(Flaw::Cut),
        }
    }

    fn cuts<L>(bytes: &[u8]) -> Result<Vec<Token>, Flaw>
    where
        L: Layout<Error = Flaw>,
        L::Value: Debug,
        L::Parser: Parse<Error = Flaw>,
    {
        same_however_cut(L::parser, bytes, |_, _, value, last, tokens| {
            assert!(last);
            tokens.push(Token::Mark(format!("{value:?}")));
        })
    }

    #[test]
    fn stream_messages_roundtrip_in_any_room_and_at_every_cut() -> Result<(), Flaw> {
        for length in [0, 1, 2, 7, 255, 256, 257, 4096, usize::from(u16::MAX)] {
            let mut backing = vec![0; 2];
            backing.extend((0..length).map(|place| place as u8));
            let message = StreamMessage {
                message: Span {
                    start: 2,
                    end: backing.len(),
                },
            };
            let wire = written::<StreamMessage>(&message, &backing)?;
            assert_eq!(read::<StreamMessage>(&wire)?, message);
            assert_eq!(message.message.of(&wire), message.message.of(&backing));
            assert_eq!(StreamMessage::size(&message), wire.len());
            assert!(!cuts::<StreamMessage>(&wire)?.is_empty());
        }
        Ok(())
    }

    #[test]
    fn datagrams_roundtrip_and_end_only_at_the_transport_boundary() -> Result<(), Flaw> {
        for payload in [&b""[..], &b"a"[..], &b"name.example"[..]] {
            let datagram = Datagram {
                message: Span {
                    start: 0,
                    end: payload.len(),
                },
            };
            let wire = written::<Datagram>(&datagram, payload)?;
            assert_eq!(read::<Datagram>(&wire)?, datagram);
            assert_eq!(datagram.message.of(&wire), Some(payload));
            assert_eq!(Datagram::size(&datagram), payload.len());
            assert!(!cuts::<Datagram>(&wire)?.is_empty());
            let mut parser = Datagram::parser();
            assert!(!parser.feed(&wire)?.1.is_last());
            assert_eq!(parser.end()?, Some(datagram));
            assert!(parser.end()?.is_none());
        }
        Ok(())
    }

    #[test]
    fn stream_length_is_the_payload_length_in_network_order() -> Result<(), Flaw> {
        for length in [0, 1, 255, 256, 511, usize::from(u16::MAX)] {
            let backing = vec![0; length];
            let message = StreamMessage {
                message: Span {
                    start: 0,
                    end: backing.len(),
                },
            };
            let wire = written::<StreamMessage>(&message, &backing)?;
            let mut decoder = BinDecoder::new(&wire);
            let count = decoder.read_u16().map_err(|_| Flaw::Cut)?.unverified();
            assert_eq!(usize::from(count), backing.len());
            let payload = decoder
                .read_slice(usize::from(count))
                .map_err(|_| Flaw::Cut)?
                .unverified();
            assert_eq!(payload, backing);
            assert!(decoder.is_empty());
        }
        Ok(())
    }

    #[test]
    fn stream_length_cannot_overflow_and_spans_must_name_backing_bytes() {
        let backing = vec![0; usize::from(u16::MAX) + 1];
        for span in [
            Span {
                start: 0,
                end: backing.len(),
            },
            Span {
                start: 1,
                end: usize::MAX,
            },
            Span {
                start: usize::MAX,
                end: 0,
            },
        ] {
            assert!(StreamMessage::emitter(&StreamMessage { message: span }, &backing).is_err());
        }
        for span in [
            Span {
                start: 0,
                end: usize::MAX,
            },
            Span {
                start: usize::MAX,
                end: 0,
            },
        ] {
            assert!(Datagram::emitter(&Datagram { message: span }, &backing).is_err());
        }
    }

    #[test]
    fn a_stream_frame_needs_its_whole_prefix_and_payload() -> Result<(), Flaw> {
        let backing = [0; 17];
        let message = StreamMessage {
            message: Span {
                start: 0,
                end: backing.len(),
            },
        };
        let wire = written::<StreamMessage>(&message, &backing)?;
        for cut in 1..wire.len() {
            let mut parser = StreamMessage::parser();
            let prefix = wire.get(..cut).ok_or(Flaw::Span)?;
            assert!(!parser.feed(prefix)?.1.is_last());
            assert!(parser.end().is_err());
        }
        assert!(StreamMessage::parser().end()?.is_none());
        Ok(())
    }

    #[test]
    fn a_stream_frame_leaves_the_next_frame_unread() -> Result<(), Flaw> {
        let mut stream = Vec::new();
        let mut boundaries = Vec::new();
        for length in [0, 3, 300, 1] {
            let backing = vec![0; length];
            stream.extend(written::<StreamMessage>(
                &StreamMessage {
                    message: Span {
                        start: 0,
                        end: length,
                    },
                },
                &backing,
            )?);
            boundaries.push(stream.len());
        }
        let tokens = cuts::<StreamMessage>(&stream)?;
        assert_eq!(tokens.len(), boundaries.len());
        let mut start = 0;
        for boundary in boundaries {
            let mut parser = StreamMessage::parser();
            let rest = stream.get(start..).ok_or(Flaw::Span)?;
            let (used, fed) = parser.feed(rest)?;
            assert!(fed.is_last());
            start += used;
            assert_eq!(start, boundary);
        }
        Ok(())
    }

    #[test]
    fn framed_dns_messages_agree_with_hickory() -> Result<(), Flaw> {
        for id in [0, 73, u16::MAX] {
            let message = Message::new(id, MessageType::Query, OpCode::Query);
            let payload = message.to_vec().map_err(|_| Flaw::Size)?;
            let frame = StreamMessage {
                message: Span {
                    start: 0,
                    end: payload.len(),
                },
            };
            let stream = written::<StreamMessage>(&frame, &payload)?;
            let parsed = read::<StreamMessage>(&stream)?;
            let data = parsed.message.of(&stream).ok_or(Flaw::Span)?;
            assert_eq!(Message::from_vec(data).map_err(|_| Flaw::Tag)?, message);
            let datagram = read::<Datagram>(&payload)?;
            assert_eq!(datagram.message.of(&payload), Some(data));
            let tokens = run(
                &mut StreamMessage::parser(),
                &[&stream],
                |_, _, _, last, out| {
                    assert!(last);
                    out.push(Token::Data(data.to_vec()));
                },
            )?;
            assert_eq!(tokens, vec![Token::Data(payload)]);
        }
        Ok(())
    }
}
