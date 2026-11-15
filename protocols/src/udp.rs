//! Message: the eight-octet UDP header, after RFC 768.
//! The length is derived from the payload length. The parser stops before
//! the payload. The checksum is carried unchanged, including IPv4's zero
//! value for an omitted checksum and all ones for a calculated zero.
//! The caller sums the header, payload and IP pseudo-header, and applies
//! the IPv6 checksum requirements from RFC 8200 section 8.1.

use fictionet_codec::view::{Name, Place, Value as ViewValue, View};

use fictionet_codec::emit::PutArray;
use fictionet_codec::{Fed, Parse};

pub const HEADER_LEN: usize = 8;
pub const MAX_PAYLOAD: u16 = u16::MAX - 8;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Error {
    Cut,
    Length,
}

impl core::fmt::Display for Error {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        write!(f, "UDP header: {self:?}")
    }
}

impl core::error::Error for Error {}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Header {
    pub source: u16,
    pub destination: u16,
    pub payload_length: u16,
    pub checksum: u16,
}

impl Header {
    pub const fn parser() -> ReadHeader {
        ReadHeader {
            bytes: [0; HEADER_LEN],
            have: 0,
            done: false,
        }
    }

    pub fn emitter(&self) -> Result<PutArray<HEADER_LEN>, Error> {
        let length = self.payload_length.checked_add(8).ok_or(Error::Length)?;
        let [s0, s1] = self.source.to_be_bytes();
        let [d0, d1] = self.destination.to_be_bytes();
        let [l0, l1] = length.to_be_bytes();
        let [c0, c1] = self.checksum.to_be_bytes();
        Ok(PutArray::new([s0, s1, d0, d1, l0, l1, c0, c1]))
    }
}

pub struct ReadHeader {
    bytes: [u8; HEADER_LEN],
    have: usize,
    done: bool,
}

impl Parse for ReadHeader {
    type Out<'a> = Header;
    type Error = Error;

    fn feed(&mut self, input: &[u8]) -> Result<(usize, Fed<Header>), Error> {
        if self.done {
            return Ok((0, Fed::Nothing));
        }
        let mut used = 0usize;
        for &byte in input {
            *self.bytes.get_mut(self.have).ok_or(Error::Length)? = byte;
            self.have = self.have.checked_add(1).ok_or(Error::Length)?;
            used = used.checked_add(1).ok_or(Error::Length)?;
            if self.have != HEADER_LEN {
                continue;
            }
            let b = &self.bytes;
            let length = u16::from_be_bytes([b[4], b[5]]);
            let header = Header {
                source: u16::from_be_bytes([b[0], b[1]]),
                destination: u16::from_be_bytes([b[2], b[3]]),
                payload_length: length.checked_sub(8).ok_or(Error::Length)?,
                checksum: u16::from_be_bytes([b[6], b[7]]),
            };
            self.done = true;
            return Ok((used, Fed::Last(header)));
        }
        Ok((used, Fed::Nothing))
    }

    fn end(&mut self) -> Result<Option<Header>, Error> {
        if self.done || self.have == 0 {
            Ok(None)
        } else {
            Err(Error::Cut)
        }
    }

    fn reset(&mut self) {
        *self = Header::parser();
    }

    fn show<V: View>(&self, found: &Self::Out<'_>, place: Place<'_>, view: &mut V) {
        view.open(Name::Is("udp"), place.at);
        view.field(
            Name::Is("source"),
            place.at,
            ViewValue::Number(u128::from(found.source)),
        );
        view.field(
            Name::Is("destination"),
            place.at,
            ViewValue::Number(u128::from(found.destination)),
        );
        view.field(
            Name::Is("payload_length"),
            place.at,
            ViewValue::Number(u128::from(found.payload_length)),
        );
        view.field(
            Name::Is("checksum"),
            place.at,
            ViewValue::Number(u128::from(found.checksum)),
        );
        view.close();
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::drive::{Token, emit_in, same_however_cut};
    use crate::ip::checksum::{Checksum, checksum};
    use std::vec::Vec;

    fn headers() -> impl Iterator<Item = Header> {
        [(0, 0), (53, 49152), (u16::MAX, u16::MAX)]
            .into_iter()
            .flat_map(|(source, destination)| {
                [0, 1, 2, 7, 4096, MAX_PAYLOAD]
                    .into_iter()
                    .flat_map(move |payload_length| {
                        [0, 0xa1b2, u16::MAX].map(|checksum| Header {
                            source,
                            destination,
                            payload_length,
                            checksum,
                        })
                    })
            })
    }

    fn written(header: Header) -> Vec<u8> {
        let bytes = emit_in(header.emitter().expect("header"), 4096);
        for room in [1, 2, 7] {
            assert_eq!(emit_in(header.emitter().expect("header"), room), bytes);
        }
        bytes
    }

    #[test]
    fn udp_headers_round_trip_at_every_cut_in_every_room_and_agree_with_etherparse() {
        for header in headers() {
            let bytes = written(header);
            assert_eq!(
                Header::parser().feed(&bytes),
                Ok((bytes.len(), Fed::Last(header)))
            );
            same_however_cut(Header::parser, &bytes, |_, _, out, _, tokens| {
                tokens.push(Token::Mark(format!("{out:?}")));
            })
            .expect("all cuts");
            let (other, rest) =
                etherparse::UdpHeader::from_slice(&bytes).expect("independent header");
            assert!(rest.is_empty());
            assert_eq!(other.source_port, header.source);
            assert_eq!(other.destination_port, header.destination);
            assert_eq!(other.checksum, header.checksum);
            let payload = vec![0xa5; usize::from(header.payload_length)];
            assert_eq!(usize::from(other.length), bytes.len() + payload.len());
            assert_eq!(
                Header::parser()
                    .feed(&other.to_bytes())
                    .expect("independent encoding")
                    .1,
                Fed::Last(header)
            );
            let mut datagram = bytes.clone();
            datagram.extend(payload);
            assert_eq!(
                Header::parser().feed(&datagram),
                Ok((bytes.len(), Fed::Last(header)))
            );
        }
    }

    #[test]
    fn udp_lengths_include_the_header_are_at_least_eight_and_fit_sixteen_bits() {
        let mut bytes = written(Header {
            source: 0,
            destination: 0,
            payload_length: 0,
            checksum: 0,
        });
        for length in 0..8u16 {
            bytes[4..6].copy_from_slice(&length.to_be_bytes());
            assert_eq!(Header::parser().feed(&bytes).err(), Some(Error::Length));
        }
        for length in 8..=u16::MAX {
            bytes[4..6].copy_from_slice(&length.to_be_bytes());
            let (_, Fed::Last(header)) = Header::parser().feed(&bytes).expect("length") else {
                panic!("a complete header");
            };
            assert_eq!(
                usize::from(header.payload_length) + HEADER_LEN,
                usize::from(length)
            );
        }
        for payload_length in MAX_PAYLOAD + 1..=u16::MAX {
            assert!(
                Header {
                    source: 0,
                    destination: 0,
                    payload_length,
                    checksum: 0
                }
                .emitter()
                .is_err()
            );
        }
        for cut in 1..HEADER_LEN {
            let mut parser = Header::parser();
            parser.feed(&bytes[..cut]).expect("prefix");
            assert_eq!(parser.end(), Err(Error::Cut));
        }
    }

    #[test]
    fn udp_checksum_fields_agree_with_etherparse_and_cover_pseudo_header_header_and_payload() {
        for length in [0, 1, 2, 7, 4096] {
            let payload: Vec<u8> = (0..length).map(|n| (n * 37) as u8).collect();
            let base = Header {
                source: 53,
                destination: 49152,
                payload_length: length as u16,
                checksum: 0,
            };
            for ipv6 in [false, true] {
                let mut pseudo = Vec::new();
                let length = base.payload_length + 8;
                let (source, destination) = ([1; 16], [2; 16]);
                if ipv6 {
                    pseudo.extend(source);
                    pseudo.extend(destination);
                    pseudo.extend(u32::from(length).to_be_bytes());
                    pseudo.extend([0, 0, 0, 17]);
                } else {
                    pseudo.extend(&source[..4]);
                    pseudo.extend(&destination[..4]);
                    pseudo.extend([0, 17]);
                    pseudo.extend(length.to_be_bytes());
                }
                let mut sum = Checksum::new();
                sum.add(&pseudo);
                sum.add(&written(base));
                sum.add(&payload);
                let calculated = sum.finish();
                let header = Header {
                    checksum: if calculated == 0 {
                        u16::MAX
                    } else {
                        calculated
                    },
                    ..base
                };
                let bytes = written(header);
                let (other, _) =
                    etherparse::UdpHeader::from_slice(&bytes).expect("independent header");
                let independent = if ipv6 {
                    other.calc_checksum_ipv6_raw(source, destination, &payload)
                } else {
                    other.calc_checksum_ipv4_raw([1; 4], [2; 4], &payload)
                }
                .expect("independent checksum");
                assert_eq!(header.checksum, independent);
                assert_eq!(
                    Header::parser().feed(&bytes).expect("header").1,
                    Fed::Last(header)
                );
                pseudo.extend(bytes);
                pseudo.extend(&payload);
                assert_eq!(checksum(&pseudo), 0);
                for at in 0..pseudo.len() {
                    let mut bad = pseudo.clone();
                    bad[at] ^= 1;
                    assert_ne!(checksum(&bad), 0);
                }
            }
        }
    }

    #[test]
    fn udp_preserves_omitted_checksums_and_the_all_ones_encoding_of_a_calculated_zero() {
        let base = Header {
            source: 0,
            destination: 0,
            payload_length: 2,
            checksum: 0,
        };
        let mut pseudo = vec![0; 8];
        pseudo.extend([0, 17]);
        pseudo.extend((base.payload_length + 8).to_be_bytes());
        let mut sum = Checksum::new();
        sum.add(&pseudo);
        sum.add(&written(base));
        let payload = sum.finish().to_be_bytes();
        let header = Header {
            checksum: u16::MAX,
            ..base
        };
        let bytes = written(header);
        let (other, _) = etherparse::UdpHeader::from_slice(&bytes).expect("independent header");
        assert_eq!(
            other
                .calc_checksum_ipv4_raw([0; 4], [0; 4], &payload)
                .expect("checksum"),
            header.checksum
        );
        pseudo.extend(bytes);
        pseudo.extend(payload);
        assert_eq!(checksum(&pseudo), 0);
        assert_eq!(
            Header::parser().feed(&written(header)).expect("all ones").1,
            Fed::Last(header)
        );
        assert_eq!(
            Header::parser()
                .feed(&written(base))
                .expect("omitted checksum")
                .1,
            Fed::Last(base)
        );
    }
}
