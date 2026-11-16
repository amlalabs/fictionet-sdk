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
    use super::*;
    use crate::drive::{emit_in, same_however_cut};
    use fictionet_codec::Parse;
    use fictionet_codec::error::Flaw;
    use fictionet_codec::layout::Layout;
    use fictionet_core::{Piece, SM, Source, Time};

    #[test]
    fn requests_replies_probes_and_announcements_preserve_their_fields() -> Result<(), Flaw> {
        for operation in [1, 2] {
            for sender_ip in [[0; 4], [192, 0, 2, 1]] {
                let packet = Packet {
                    hardware: HARDWARE_ETHERNET,
                    protocol: PROTOCOL_IPV4,
                    hardware_len: 6,
                    protocol_len: 4,
                    operation,
                    sender_mac: [2; 6],
                    sender_ip,
                    target_mac: [255; 6],
                    target_ip: [192, 0, 2, 1],
                };
                let bytes = emit_in(Packet::emitter(&packet, &[])?, 1);
                assert!(bytes.len() == LEN);
                assert!(
                    same_however_cut(Packet::parser, &bytes)?
                        .into_iter()
                        .all(|fed| fed.found() == packet)
                );
                let theirs =
                    etherparse::ArpPacketSlice::from_slice(&bytes).map_err(|_| Flaw::Size)?;
                assert!(theirs.operation().0 == operation);
                for cut in 1..bytes.len() {
                    let mut parser = Packet::parser();
                    parser.step(
                        Time(0),
                        &mut Piece::new(bytes.get(..cut).ok_or(Flaw::Size)?),
                    );
                    assert!(parser.end().is_err());
                }
                let mut padded = bytes;
                padded.extend([0; 16]);
                let mut parser = Packet::parser();
                let mut piece = Piece::new(padded);
                parser.step(Time(0), &mut piece);
                assert!(parser.next().is_some());
                assert!(piece.start() == LEN && piece.len() == 16);
            }
        }
        Ok(())
    }

    #[test]
    fn hardware_protocol_lengths_and_operation_are_checked_on_input() -> Result<(), Flaw> {
        let packet = Packet {
            hardware: HARDWARE_ETHERNET,
            protocol: PROTOCOL_IPV4,
            hardware_len: 6,
            protocol_len: 4,
            operation: 1,
            sender_mac: [2; 6],
            sender_ip: [0; 4],
            target_mac: [0; 6],
            target_ip: [0; 4],
        };
        let bytes = emit_in(Packet::emitter(&packet, &[])?, 7);
        for at in [0, 2, 4, 5, 6] {
            let mut invalid = bytes.clone();
            *invalid.get_mut(at).ok_or(Flaw::Size)? ^= 1;
            assert!(same_however_cut(Packet::parser, &invalid).is_err());
        }
        Ok(())
    }
}
