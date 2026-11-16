//! UDP headers after RFC 768. The checksum over the pseudo-header and the
//! data belongs to the caller.
use fictionet_codec::{Flaw, layout};

/// The header takes 8 octets (RFC 768 Format).
pub const HEADER_LEN: usize = 8;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Error {
    /// Length is below 8: "the minimum value of the length is eight"
    /// (RFC 768 Fields).
    Length,
    Shape(Flaw),
}

impl From<Flaw> for Error {
    fn from(value: Flaw) -> Self {
        Self::Shape(value)
    }
}

layout! {
    /// The four 16-bit fields of the header, in network order (RFC 768
    /// Format). Length counts the header and the data.
    pub struct Header else Error {
        source: u16 be,
        destination: u16 be,
        length: u16 be where { length >= 8, else Error::Length },
        checksum: u16 be,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::drive::{emit_in, same_however_cut};
    use fictionet_codec::{Layout, Parse};
    use fictionet_core::{Piece, SM, Time};

    #[test]
    fn fields_round_trip_at_every_cut_leaving_the_data() -> Result<(), Error> {
        for length in [8, 9, 4096, u16::MAX] {
            for checksum in [0, 17, u16::MAX] {
                let header = Header {
                    source: 53,
                    destination: u16::MAX,
                    length,
                    checksum,
                };
                let bytes = emit_in(Header::emitter(&header, &[])?, 1);
                let theirs =
                    etherparse::UdpHeaderSlice::from_slice(&bytes).map_err(|_| Error::Length)?;
                assert!(theirs.length() == length);
                assert!(theirs.source_port() == header.source && theirs.checksum() == checksum);
                assert!(
                    same_however_cut(Header::parser, &bytes)?
                        .into_iter()
                        .all(|fed| fed.found() == header)
                );
                for cut in 1..bytes.len() {
                    let mut parser = Header::parser();
                    parser.step(Time(0), &mut Piece::new(&bytes[..cut]));
                    assert!(parser.end().is_err());
                }
                let mut joined = bytes;
                joined.extend([42; 9]);
                let mut piece = Piece::new(joined);
                let mut parser = Header::parser();
                parser.step(Time(0), &mut piece);
                let left = piece.len();
                parser.step(Time(1), &mut piece);
                assert!(left == 9 && piece.len() == left);
            }
        }
        Ok(())
    }

    #[test]
    fn a_length_below_eight_is_refused_both_ways() {
        for length in 0u16..8 {
            let [hi, lo] = length.to_be_bytes();
            assert_eq!(
                same_however_cut(Header::parser, &[0, 0, 0, 0, hi, lo, 0, 0]),
                Err(Error::Length)
            );
            let header = Header {
                source: 0,
                destination: 0,
                length,
                checksum: 0,
            };
            assert!(matches!(Header::emitter(&header, &[]), Err(Error::Length)));
        }
        let mut parser = Header::parser();
        parser.step(Time(0), &mut Piece::new([0u8; 8]));
        assert!(matches!(
            fictionet_core::Source::next(&mut parser),
            Some(Err(Error::Length))
        ));
    }
}
