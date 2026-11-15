//! Messages: Ethernet/IPv4 ARP requests and replies, after RFC 826.
//! The parser ends at the target address, leaving Ethernet padding unread.
//! A zero sender IP (a probe) and equal sender and target IPs (an
//! announcement) use the same packet layout, as specified in RFC 5227.

use fictionet_codec::layout;

/// The hardware type of Ethernet (RFC 826; IANA ARP parameters).
pub const HARDWARE_ETHERNET: u16 = 1;
/// The protocol type of IPv4: its EtherType (RFC 826).
pub const PROTOCOL_IPV4: u16 = 0x0800;
/// The length of an ARP packet for IPv4 over Ethernet: 8 bytes of fixed
/// fields, then two 6-byte MACs and two 4-byte IPv4 addresses.
pub const LEN: usize = 28;

layout! {
    /// One request (operation 1) or reply (operation 2). The hardware and
    /// protocol lengths describe both the sender's and target's addresses.
    pub struct Packet {
        hardware: u16 be where (HARDWARE_ETHERNET, else Flaw::Tag),
        protocol: u16 be where (PROTOCOL_IPV4, else Flaw::Tag),
        hardware_len: u8 where (6, else Flaw::Size),
        protocol_len: u8 where (4, else Flaw::Size),
        operation: u16 be where (1 | 2, else Flaw::Tag),
        sender_mac: [u8; 6],
        sender_ip: [u8; 4],
        target_mac: [u8; 6],
        target_ip: [u8; 4],
    }
}

#[cfg(test)]
mod tests {
    use fictionet_codec::layout::Layout;
    use fictionet_codec::{Fed, Parse};
    use std::vec::Vec;

    use super::*;
    use crate::drive::{Token, emit_in, same_however_cut};

    fn packets() -> impl Iterator<Item = Packet> {
        [1, 2].into_iter().flat_map(|operation| {
            [
                ([192, 0, 2, 1], [192, 0, 2, 2], [0; 6]),
                ([0; 4], [192, 0, 2, 1], [0xff; 6]),
                ([192, 0, 2, 1], [192, 0, 2, 1], [2, 6, 7, 8, 9, 10]),
            ]
            .map(|(sender_ip, target_ip, target_mac)| Packet {
                hardware: HARDWARE_ETHERNET,
                protocol: PROTOCOL_IPV4,
                hardware_len: 6,
                protocol_len: 4,
                operation,
                sender_mac: [2, 1, 2, 3, 4, 5],
                sender_ip,
                target_mac,
                target_ip,
            })
        })
    }

    fn written(packet: &Packet) -> Vec<u8> {
        let whole = emit_in(Packet::emitter(packet, &[]).expect("a valid packet"), 4096);
        for room in [1, 2, 7] {
            assert_eq!(
                emit_in(Packet::emitter(packet, &[]).expect("a valid packet"), room),
                whole
            );
        }
        assert_eq!(whole.len(), Packet::size(packet));
        whole
    }

    #[test]
    fn arp_requests_and_replies_round_trip_in_any_room_and_at_every_cut() {
        for packet in packets() {
            let bytes = written(&packet);
            let (used, found) = Packet::parser().feed(&bytes).expect("an ARP packet");
            assert_eq!(used, bytes.len());
            assert_eq!(found, Fed::Last(packet));
            same_however_cut(Packet::parser, &bytes, |_, _, out, _, tokens| {
                tokens.push(Token::Mark(format!("{out:?}")));
            })
            .expect("an ARP packet however cut");
        }
    }

    #[test]
    fn arp_agrees_with_etherparse_in_both_directions() {
        for packet in packets() {
            let bytes = written(&packet);
            let other = etherparse::ArpPacket::from_slice(&bytes)
                .expect("an independent ARP packet")
                .try_eth_ipv4()
                .expect("Ethernet and IPv4");
            assert_eq!(other.operation.0, packet.operation);
            assert_eq!(other.sender_mac, packet.sender_mac);
            assert_eq!(other.sender_ipv4, packet.sender_ip);
            assert_eq!(other.target_mac, packet.target_mac);
            assert_eq!(other.target_ipv4, packet.target_ip);
            assert_eq!(
                Packet::parser()
                    .feed(&other.to_bytes())
                    .expect("an independent encoding")
                    .1,
                Fed::Last(packet)
            );
        }
    }

    #[test]
    fn arp_address_lengths_describe_both_pairs_of_addresses() {
        for packet in packets() {
            let bytes = written(&packet);
            let (_, Fed::Last(found)) = Packet::parser().feed(&bytes).expect("a packet") else {
                panic!("a complete packet");
            };
            assert_eq!(usize::from(found.hardware_len), found.sender_mac.len());
            assert_eq!(usize::from(found.hardware_len), found.target_mac.len());
            assert_eq!(usize::from(found.protocol_len), found.sender_ip.len());
            assert_eq!(usize::from(found.protocol_len), found.target_ip.len());
            assert_eq!(bytes.len(), LEN);
            for length in 0..=u8::MAX {
                if usize::from(length) != packet.sender_mac.len() {
                    let invalid = Packet {
                        hardware_len: length,
                        ..packet
                    };
                    assert!(Packet::emitter(&invalid, &[]).is_err());
                    let mut bytes = bytes.clone();
                    bytes[4] = length;
                    assert!(Packet::parser().feed(&bytes).is_err());
                }
                if usize::from(length) != packet.sender_ip.len() {
                    let invalid = Packet {
                        protocol_len: length,
                        ..packet
                    };
                    assert!(Packet::emitter(&invalid, &[]).is_err());
                    let mut bytes = bytes.clone();
                    bytes[5] = length;
                    assert!(Packet::parser().feed(&bytes).is_err());
                }
            }
        }
    }

    #[test]
    fn arp_hardware_type_is_ethernet() {
        for packet in packets() {
            for hardware in [0, 2, 255, u16::MAX] {
                let invalid = Packet { hardware, ..packet };
                assert!(Packet::emitter(&invalid, &[]).is_err());
                let mut bytes = written(&packet);
                bytes[..2].copy_from_slice(&hardware.to_be_bytes());
                assert!(Packet::parser().feed(&bytes).is_err());
            }
        }
    }

    #[test]
    fn arp_protocol_type_is_ipv4() {
        for packet in packets() {
            for protocol in [0, 1, 0x0806, 0x86dd, u16::MAX] {
                let invalid = Packet { protocol, ..packet };
                assert!(Packet::emitter(&invalid, &[]).is_err());
                let mut bytes = written(&packet);
                bytes[2..4].copy_from_slice(&protocol.to_be_bytes());
                assert!(Packet::parser().feed(&bytes).is_err());
            }
        }
    }

    #[test]
    fn arp_operation_is_request_or_reply() {
        for packet in packets() {
            for operation in [0, 3, 0x0100, 0x0200, u16::MAX] {
                let invalid = Packet {
                    operation,
                    ..packet
                };
                assert!(Packet::emitter(&invalid, &[]).is_err());
                let mut bytes = written(&packet);
                bytes[6..8].copy_from_slice(&operation.to_be_bytes());
                assert!(Packet::parser().feed(&bytes).is_err());
            }
        }
    }

    #[test]
    fn arp_target_hardware_is_unconstrained_when_unknown() {
        for packet in packets().filter(|packet| packet.operation == 1) {
            for target_mac in [[0; 6], [0xff; 6], [2, 1, 2, 3, 4, 5]] {
                let request = Packet {
                    target_mac,
                    ..packet
                };
                let bytes = written(&request);
                assert_eq!(
                    Packet::parser().feed(&bytes).expect("a request").1,
                    Fed::Last(request)
                );
            }
        }
    }

    #[test]
    fn arp_padding_is_left_unread_and_truncated_addresses_fail() {
        for packet in packets() {
            let mut bytes = written(&packet);
            let packet_len = bytes.len();
            bytes.extend([0xa5; 18]);
            let (used, found) = Packet::parser().feed(&bytes).expect("a padded packet");
            assert_eq!(used, packet_len);
            assert_eq!(found, Fed::Last(packet));
            for cut in 1..packet_len {
                let mut parser = Packet::parser();
                assert!(parser.feed(&bytes[..cut]).is_ok());
                assert!(parser.end().is_err());
            }
        }
    }
}
