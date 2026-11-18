//! DNS datagram boundaries and stream lengths, under RFC 1035 and RFC 7766.
//! The transport ends a datagram; stream lengths exclude their two octets.

use fictionet_codec::layout;

layout! {
    /// A DNS datagram, ending when its transport ends the input.
    pub struct Datagram {
        /// Span of the entire DNS datagram.
        message: bytes,
    }
}

layout! {
    /// A DNS stream message, including its network order length.
    pub struct StreamMessage {
        /// Span of the message after the two-octet length.
        message: bytes(u16 be),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::drive::{emit_in, same_however_cut};
    use fictionet_codec::parse::Span;
    use fictionet_codec::{Fed, Flaw, Layout, Parse};
    use fictionet_core::{Piece, SM, Source, Time};

    #[test]
    fn stream_lengths_roundtrip_independently_of_input_and_output_cuts() -> Result<(), Flaw> {
        for length in [0, 1, 7, 255, 256, 4096, usize::from(u16::MAX)] {
            let backing = vec![13; length];
            let value = StreamMessage {
                message: Span {
                    start: 0,
                    end: length,
                },
            };
            let wire = emit_in(StreamMessage::emitter(&value, &backing)?, 4096);
            for room in [1, 2, 7] {
                assert_eq!(
                    emit_in(StreamMessage::emitter(&value, &backing)?, room),
                    wire
                );
            }
            let mut piece = Piece::new(wire.as_slice());
            let mut parser = StreamMessage::parser();
            parser.step(Time(0), &mut piece);
            let parsed = parser.next().ok_or(Flaw::Cut)??.found();
            assert_eq!(parsed.message.of(&wire), Some(backing.as_slice()));
            assert!(piece.is_empty());
            assert_eq!(StreamMessage::size(&parsed), wire.len());
            if length <= 256 {
                same_however_cut(StreamMessage::parser, &wire)?;
            }
            for cut in [1, wire.len().saturating_sub(1)] {
                if cut < wire.len() {
                    let mut parser = StreamMessage::parser();
                    parser.step(Time(0), &mut Piece::new(wire.get(..cut).ok_or(Flaw::Span)?));
                    assert!(parser.next().is_none());
                    assert!(parser.end().is_err());
                }
            }
        }
        Ok(())
    }

    #[test]
    fn datagrams_publish_only_at_the_transport_boundary() -> Result<(), Flaw> {
        for input in [&b""[..], &b"query"[..]] {
            let mut parser = Datagram::parser();
            let mut piece = Piece::new(input);
            parser.step(Time(0), &mut piece);
            assert!(parser.next().is_none());
            parser.end()?;
            let Some(Ok(Fed::Last(value))) = parser.next() else {
                return Err(Flaw::Cut);
            };
            assert_eq!(value.message.of(input), Some(input));
            parser.end()?;
            assert!(parser.next().is_none());
        }
        Ok(())
    }

    #[test]
    fn a_finished_frame_leaves_the_following_frame_unread() -> Result<(), Flaw> {
        let mut wire = std::vec::Vec::new();
        let mut boundaries = std::vec::Vec::new();
        for length in [0, 3, 17] {
            let backing = vec![9; length];
            wire.extend(emit_in(
                StreamMessage::emitter(
                    &StreamMessage {
                        message: Span {
                            start: 0,
                            end: length,
                        },
                    },
                    &backing,
                )?,
                7,
            ));
            boundaries.push(wire.len());
        }
        let mut piece = Piece::new(wire.as_slice());
        let mut parser = StreamMessage::parser();
        for boundary in boundaries {
            parser.step(Time(0), &mut piece);
            assert!(parser.next().ok_or(Flaw::Cut)??.is_last());
            assert_eq!(piece.start(), boundary);
            assert!(parser.step(Time(0), &mut piece).is_none());
            assert!(parser.next().is_none());
            parser.reset();
        }
        same_however_cut(StreamMessage::parser, &wire)?;
        Ok(())
    }

    #[test]
    fn lengths_and_spans_must_be_representable() {
        let backing = vec![0; usize::from(u16::MAX).saturating_add(1)];
        for message in [
            Span {
                start: 0,
                end: backing.len(),
            },
            Span {
                start: 1,
                end: usize::MAX,
            },
            Span { start: 2, end: 1 },
        ] {
            assert!(StreamMessage::emitter(&StreamMessage { message }, &backing).is_err());
        }
        assert!(
            Datagram::emitter(
                &Datagram {
                    message: Span { start: 2, end: 1 }
                },
                &backing
            )
            .is_err()
        );
    }
}
