//! Messages: Ethernet MAC headers and 802.1Q tagged MAC headers, after
//! IEEE 802.3 clause 3 and IEEE 802.1Q clause 9.
//!
//! Headers end before client data, padding and the frame check sequence.
//! A length/type value up to 1500 counts client data octets; a value from
//! 1536 on is an EtherType. Values between those ranges are undefined.

use fictionet_codec::layout;

layout! {
    /// The destination, source and length/type of a basic MAC frame.
    /// A type of 0x8100 introduces an 802.1Q tag instead of client data.
    pub struct Header {
        destination: [u8; 6],
        source: [u8; 6] where { source[0] & 1 == 0, else Flaw::Tag },
        length_type: u16 be where { length_type <= 1500 || length_type >= 1536, else Flaw::Tag },
    }
}

layout! {
    /// Tag control information. VLAN zero carries priority alone; VLAN
    /// 4095 is reserved and may not be transmitted in a tag.
    pub struct TagControl: u16 be {
        priority: 3,
        drop_eligible: 1,
        vlan: 12 where (0..=4094, else Flaw::Tag),
    }
}

layout! {
    /// A MAC header with one Ethernet encoded 802.1Q tag. The inner
    /// length/type describes the client data following this header.
    pub struct TaggedHeader {
        destination: [u8; 6],
        source: [u8; 6] where { source[0] & 1 == 0, else Flaw::Tag },
        tag_protocol: u16 be where (0x8100, else Flaw::Tag),
        control: TagControl,
        length_type: u16 be where { length_type <= 1500 || length_type >= 1536, else Flaw::Tag },
    }
}

#[cfg(test)]
mod tests {
    use core::fmt::Debug;
    use std::vec::Vec;

    use fictionet_codec::layout::Layout;
    use fictionet_codec::{Fed, Parse};

    use super::*;
    use crate::drive::{Token, emit_in, same_however_cut};

    fn written<L: Layout>(value: &L::Value) -> Vec<u8>
    where
        L::Error: Debug,
    {
        let whole = emit_in(L::emitter(value, &[]).expect("a valid header"), 4096);
        for room in [1, 2, 7] {
            assert_eq!(
                emit_in(L::emitter(value, &[]).expect("a valid header"), room),
                whole
            );
        }
        assert_eq!(whole.len(), L::size(value));
        whole
    }

    fn round_trip<L: Layout>(value: L::Value) -> Vec<u8>
    where
        L::Value: Debug + PartialEq,
        L::Error: Debug,
        <L::Parser as Parse>::Error: Debug + PartialEq,
    {
        let bytes = written::<L>(&value);
        let (used, found) = L::parser().feed(&bytes).expect("a header");
        assert_eq!(used, bytes.len());
        assert_eq!(found, Fed::Last(value));
        same_however_cut(L::parser, &bytes, |_, _, out, _, tokens| {
            tokens.push(Token::Mark(format!("{out:?}")));
        })
        .expect("a header however cut");
        bytes
    }

    #[test]
    fn ethernet_headers_round_trip_and_agree_with_etherparse() {
        for length_type in [0, 1, 1500, 1536, 0x0800, 0x0806, 0x86dd, u16::MAX] {
            for (destination, source) in [
                ([0; 6], [0; 6]),
                ([0xff; 6], [2, 1, 2, 3, 4, 5]),
                ([1, 0, 94, 0, 0, 1], [0xfe; 6]),
            ] {
                let header = Header {
                    destination,
                    source,
                    length_type,
                };
                let bytes = round_trip::<Header>(header);
                let (other, rest) =
                    etherparse::Ethernet2Header::from_slice(&bytes).expect("an independent header");
                assert!(rest.is_empty());
                assert_eq!(other.destination, header.destination);
                assert_eq!(other.source, header.source);
                assert_eq!(other.ether_type.0, header.length_type);
                let independent = other.to_bytes();
                assert_eq!(
                    Header::parser()
                        .feed(&independent)
                        .expect("an independent encoding")
                        .1,
                    Fed::Last(header)
                );
            }
        }
    }

    #[test]
    fn ethernet_tagged_headers_round_trip_and_agree_with_etherparse() {
        for priority in 0..=7 {
            for drop_eligible in 0..=1 {
                for vlan in [0, 1, 2048, 4094] {
                    let control = TagControl {
                        priority,
                        drop_eligible,
                        vlan,
                    };
                    round_trip::<TagControl>(control);
                    for length_type in [0, 1500, 0x0800, 0x86dd] {
                        let header = TaggedHeader {
                            destination: [0xff; 6],
                            source: [2, 3, 4, 5, 6, 7],
                            tag_protocol: 0x8100,
                            control,
                            length_type,
                        };
                        let bytes = round_trip::<TaggedHeader>(header);
                        let (outer, rest) = etherparse::Ethernet2Header::from_slice(&bytes)
                            .expect("an outer header");
                        let (tag, rest) = etherparse::SingleVlanHeader::from_slice(rest)
                            .expect("an independent tag");
                        assert!(rest.is_empty());
                        assert_eq!(outer.destination, header.destination);
                        assert_eq!(outer.source, header.source);
                        assert_eq!(outer.ether_type.0, header.tag_protocol);
                        assert_eq!(tag.pcp.value(), control.priority as u8);
                        assert_eq!(tag.drop_eligible_indicator, control.drop_eligible != 0);
                        assert_eq!(tag.vlan_id.value(), control.vlan);
                        assert_eq!(tag.ether_type.0, header.length_type);
                        let mut independent = outer.to_bytes().to_vec();
                        independent.extend(tag.to_bytes());
                        assert_eq!(
                            TaggedHeader::parser()
                                .feed(&independent)
                                .expect("an independent encoding")
                                .1,
                            Fed::Last(header)
                        );
                    }
                }
            }
        }
    }

    #[test]
    fn ethernet_undefined_length_types_are_refused_in_both_headers() {
        for length_type in 1501u16..1536 {
            let header = Header {
                destination: [0; 6],
                source: [0; 6],
                length_type,
            };
            assert!(Header::emitter(&header, &[]).is_err());
            let mut bytes = [0; 14];
            bytes[12..].copy_from_slice(&length_type.to_be_bytes());
            assert!(Header::parser().feed(&bytes).is_err());
            let tagged = TaggedHeader {
                destination: header.destination,
                source: header.source,
                tag_protocol: 0x8100,
                control: TagControl {
                    priority: 0,
                    drop_eligible: 0,
                    vlan: 1,
                },
                length_type,
            };
            assert!(TaggedHeader::emitter(&tagged, &[]).is_err());
            let mut bytes = [0; 18];
            bytes[12..14].copy_from_slice(&tagged.tag_protocol.to_be_bytes());
            bytes[16..].copy_from_slice(&length_type.to_be_bytes());
            assert!(TaggedHeader::parser().feed(&bytes).is_err());
        }
    }

    #[test]
    fn ethernet_source_is_an_individual_address() {
        for first in (1..=255).step_by(2) {
            let mut source = [0; 6];
            source[0] = first;
            let header = Header {
                destination: [0xff; 6],
                source,
                length_type: 0x0800,
            };
            assert!(Header::emitter(&header, &[]).is_err());
            let mut bytes = [0; 14];
            bytes[6..12].copy_from_slice(&source);
            assert!(Header::parser().feed(&bytes).is_err());
            let tagged = TaggedHeader {
                destination: header.destination,
                source,
                tag_protocol: 0x8100,
                control: TagControl {
                    priority: 0,
                    drop_eligible: 0,
                    vlan: 1,
                },
                length_type: header.length_type,
            };
            assert!(TaggedHeader::emitter(&tagged, &[]).is_err());
            let mut bytes = [0; 18];
            bytes[6..12].copy_from_slice(&source);
            assert!(TaggedHeader::parser().feed(&bytes).is_err());
        }
    }

    #[test]
    fn ethernet_tag_protocol_is_8021q() {
        let mut header = TaggedHeader {
            destination: [0; 6],
            source: [0; 6],
            tag_protocol: 0x8100,
            control: TagControl {
                priority: 0,
                drop_eligible: 0,
                vlan: 0,
            },
            length_type: 0x0800,
        };
        let mut bytes = written::<TaggedHeader>(&header);
        for tag_protocol in [0, 0x0800, 0x8101, 0x88a8, u16::MAX] {
            header.tag_protocol = tag_protocol;
            assert!(TaggedHeader::emitter(&header, &[]).is_err());
            bytes[12..14].copy_from_slice(&tag_protocol.to_be_bytes());
            assert!(TaggedHeader::parser().feed(&bytes).is_err());
        }
    }

    #[test]
    fn ethernet_tag_fields_fit_and_reserved_vlan_is_refused() {
        for control in [
            TagControl {
                priority: 8,
                drop_eligible: 0,
                vlan: 0,
            },
            TagControl {
                priority: 0,
                drop_eligible: 2,
                vlan: 0,
            },
            TagControl {
                priority: 0,
                drop_eligible: 0,
                vlan: 4095,
            },
            TagControl {
                priority: 0,
                drop_eligible: 0,
                vlan: u16::MAX,
            },
        ] {
            assert!(TagControl::emitter(&control, &[]).is_err());
        }
        for upper in 0u16..16 {
            let bits = (upper << 12) | 4095;
            assert!(TagControl::parser().feed(&bits.to_be_bytes()).is_err());
        }
    }

    #[test]
    fn ethernet_truncated_headers_fail_at_end() {
        let header = Header {
            destination: [0; 6],
            source: [0; 6],
            length_type: 0x86dd,
        };
        let bytes = written::<Header>(&header);
        for cut in 1..bytes.len() {
            let mut parser = Header::parser();
            assert!(parser.feed(&bytes[..cut]).is_ok());
            assert!(parser.end().is_err());
        }
        let tagged = TaggedHeader {
            destination: header.destination,
            source: header.source,
            tag_protocol: 0x8100,
            control: TagControl {
                priority: 7,
                drop_eligible: 1,
                vlan: 4094,
            },
            length_type: header.length_type,
        };
        let bytes = written::<TaggedHeader>(&tagged);
        for cut in 1..bytes.len() {
            let mut parser = TaggedHeader::parser();
            assert!(parser.feed(&bytes[..cut]).is_ok());
            assert!(parser.end().is_err());
        }
    }
}
