//! IPv6 receive properties for extension headers, options and Jumbo Payloads.

use super::*;

fn v6_step(e: &mut Engine, message: Message<Buf>) {
    assert!(e.step(message));
    assert_eq!(recount(e), e.storage());
}

fn v6_source(rng: &mut Rng) -> [u8; 16] {
    let mut source = HOST6;
    source[8..].copy_from_slice(&rng.next().to_be_bytes());
    source[15] |= 2;
    source
}

fn v6_options(rng: &mut Rng, next: u8) -> Vec<u8> {
    let length = 8 * (1 + rng.below(4) as usize);
    let mut header = std::vec![next, (length / 8 - 1) as u8];
    while header.len() < length {
        let remaining = length - header.len();
        if remaining == 1 || rng.below(3) == 0 {
            header.push(0);
        } else {
            let n = rng.below((remaining - 1) as u64) as usize;
            let kind = if rng.below(2) == 0 {
                1
            } else {
                6 + rng.below(58) as u8
            };
            header.extend_from_slice(&[kind, n as u8]);
            header.extend_from_slice(&rng.bytes(n));
        }
    }
    header
}

fn v6_chain(rng: &mut Rng, upper: u8) -> (u8, Vec<u8>) {
    let count = rng.below(7) as usize;
    let mut next = upper;
    let mut headers = Vec::new();
    for _ in 0..count {
        let kind = if rng.below(2) == 0 { 60 } else { 43 };
        let header = if kind == 43 {
            let length = 8 * (1 + rng.below(3) as usize);
            let mut h = rng.bytes(length);
            h[0] = next;
            h[1] = (h.len() / 8 - 1) as u8;
            h[3] = 0;
            h
        } else {
            v6_options(rng, next)
        };
        headers.splice(0..0, header);
        next = kind;
    }
    if rng.below(2) == 0 {
        headers.splice(0..0, v6_options(rng, next));
        next = 0;
    }
    (next, headers)
}

fn v6_delivered(e: &mut Engine, packet: &[u8], position: usize) {
    match e.take_received() {
        Some(Output::Deliver(d, handle)) => {
            assert_eq!(d.header.bytes(), &packet[..position]);
            assert_eq!(d.payload.bytes(), &packet[position..]);
            assert_eq!(d.invoking.bytes(), packet);
            assert_eq!(d.protocol, 17);
            assert_eq!(
                d.source,
                Address::V6(u128::from_be_bytes(packet[8..24].try_into().unwrap()))
            );
            assert_eq!(
                d.destination,
                Address::V6(u128::from_be_bytes(packet[24..40].try_into().unwrap()))
            );
            v6_step(e, Message::ReleaseDelivery(handle));
        }
        _ => panic!("no UDP delivery"),
    }
    assert!(e.take_received().is_none());
    assert_eq!(recount(e), e.storage());
}

fn v6_problem(e: &mut Engine, packet: &[u8], code: u8, pointer: usize) {
    assert!(e.take_received().is_none());
    assert_eq!(
        e.icmp.len(),
        1,
        "no Parameter Problem code {code} at {pointer}"
    );
    assert!(e.emit_icmp());
    assert_eq!(recount(e), e.storage());
    let bytes = frame_bytes(&e.take_transmitted().expect("no ICMP error frame"));
    let ip = Ipv6Header::from_slice(&bytes).unwrap().0;
    let icmp = Icmpv6Slice::from_slice(&bytes[40..]).unwrap();
    assert!(icmp.is_checksum_valid(ip.source, ip.destination));
    assert_eq!(icmp.type_u8(), 4);
    assert_eq!(icmp.code_u8(), code);
    assert_eq!(
        u32::from_be_bytes(bytes[44..48].try_into().unwrap()) as usize,
        pointer
    );
    assert_eq!(icmp.payload(), &packet[..packet.len().min(1232)]);
    assert!(bytes.len() <= 1280);
    assert_eq!(ip.source, HOST6);
    assert_eq!(&ip.destination, &packet[8..24]);
    assert!(e.take_transmitted().is_none());
    assert!(!e.emit_icmp());
    assert_eq!(recount(e), e.storage());
}

#[test]
fn extension_chains_preserve_every_header_and_the_upper_layer_octets() {
    let mut rng = Rng(0x6e65_7874_6864_7273);
    for _ in 0..300 {
        let mut e = engine();
        let source = v6_source(&mut rng);
        let (next, mut body) = v6_chain(&mut rng, 17);
        let position = 40 + body.len();
        let data = rng.sized(0, 1400);
        let mut datagram = Vec::new();
        PacketBuilder::ipv6(source, HOST6, 64)
            .udp(1000, 2000)
            .write(&mut datagram, &data)
            .unwrap();
        body.extend_from_slice(&datagram[40..]);
        let packet = ipv6_packet(source, IpNumber(next), &body);
        v6_step(&mut e, Message::Packet6(buf(packet.clone()), false));
        v6_delivered(&mut e, &packet, position);
        assert_eq!(e.storage(), 0);
    }
}

#[test]
fn option_action_bits_control_delivery_discard_and_multicast_errors() {
    let mut rng = Rng(0x6f70_7469_6f6e_6269);
    for _ in 0..100 {
        for action in 0..4 {
            for multicast in [false, true] {
                for known in [false, true] {
                    let kind = (action << 6) | (6 + rng.below(58) as u8);
                    let mut cfg = config();
                    if known {
                        cfg.known_option6 = cfg.known_option6.with(kind);
                    }
                    let mut e = Engine::new(cfg, 0).unwrap();
                    let source = v6_source(&mut rng);
                    let leading = rng.below(16) as usize;
                    let option_length = rng.below(16) as usize;
                    let mut body = std::vec![17, 0];
                    body.resize(2 + leading, 0);
                    let pointer = 40 + body.len();
                    body.extend_from_slice(&[kind, option_length as u8]);
                    body.extend_from_slice(&rng.bytes(option_length));
                    body.resize(body.len().next_multiple_of(8), 0);
                    body[1] = (body.len() / 8 - 1) as u8;
                    let position = 40 + body.len();
                    body.extend_from_slice(&rng.sized(8, 64));
                    let next = if rng.below(2) == 0 { 0 } else { 60 };
                    let mut packet = ipv6_packet(source, IpNumber(next), &body);
                    if multicast {
                        packet[24..40].copy_from_slice(
                            &0xff02_0000_0000_0000_0000_0000_0000_0001u128.to_be_bytes(),
                        );
                    }
                    v6_step(&mut e, Message::Packet6(buf(packet.clone()), multicast));
                    if known || action == 0 {
                        v6_delivered(&mut e, &packet, position);
                    } else if action == 2 || (action == 3 && !multicast) {
                        v6_problem(&mut e, &packet, 2, pointer);
                    } else {
                        assert!(e.take_received().is_none());
                        assert_eq!(e.icmp.len(), 0);
                        assert!(!e.emit_icmp());
                        assert!(e.take_transmitted().is_none());
                        assert_eq!(recount(&mut e), e.storage());
                        assert_eq!(e.storage(), 0);
                    }
                }
            }
        }
    }
}

#[test]
fn unknown_routing_types_are_ignored_exactly_when_segments_left_is_zero() {
    let mut rng = Rng(0x726f_7574_696e_6736);
    for _ in 0..200 {
        let source = v6_source(&mut rng);
        let (next, mut before) = v6_chain(&mut rng, 43);
        let position = 40 + before.len();
        let length = 8 * (1 + rng.below(8) as usize);
        let mut routing = rng.bytes(length);
        routing[0] = 17;
        routing[1] = (length / 8 - 1) as u8;
        routing[2] = rng.next() as u8;
        routing[3] = 0;
        before.extend_from_slice(&routing);
        let upper = 40 + before.len();
        before.extend_from_slice(&rng.sized(8, 512));
        let mut packet = ipv6_packet(source, IpNumber(next), &before);
        let mut e = engine();
        v6_step(&mut e, Message::Packet6(buf(packet.clone()), false));
        v6_delivered(&mut e, &packet, upper);
        packet[position + 3] = 1 + rng.below(255) as u8;
        v6_step(&mut e, Message::Packet6(buf(packet.clone()), false));
        v6_problem(&mut e, &packet, 0, position + 2);
    }
}

#[test]
fn misplaced_hop_by_hop_and_unknown_next_headers_point_to_the_naming_octet() {
    let mut rng = Rng(0x6e65_7874_706f_696e);
    for _ in 0..200 {
        for misplaced in [false, true] {
            let source = v6_source(&mut rng);
            let unknown = 200 + rng.below(54) as u8;
            let upper = if misplaced { 0 } else { unknown };
            let (mut next, mut body) = v6_chain(&mut rng, upper);
            if misplaced && body.is_empty() {
                next = 60;
                body = v6_options(&mut rng, 0);
            }
            let pointer = if body.is_empty() {
                6
            } else {
                let mut at = 0;
                while at + 8 * (body[at + 1] as usize + 1) < body.len() {
                    at += 8 * (body[at + 1] as usize + 1);
                }
                40 + at
            };
            if misplaced {
                body.extend_from_slice(&v6_options(&mut rng, 17));
            }
            body.extend_from_slice(&rng.sized(8, 128));
            let packet = ipv6_packet(source, IpNumber(next), &body);
            let mut e = engine();
            v6_step(&mut e, Message::Packet6(buf(packet.clone()), false));
            v6_problem(&mut e, &packet, 1, pointer);
        }
    }
}

#[test]
fn jumbo_payloads_deliver_the_declared_length_and_reject_invalid_combinations() {
    let mut rng = Rng(0x6a75_6d62_6f70_6179);
    for case in 0..80 {
        let source = v6_source(&mut rng);
        let length = 65536 + rng.below(100_000) as usize;
        let mut body = std::vec![17, 0, 194, 4];
        body.extend_from_slice(&(length as u32).to_be_bytes());
        body.extend_from_slice(&rng.bytes(length - 8));
        let mut packet = ipv6_packet(source, IpNumber(0), &body);
        packet[4..6].fill(0);
        let mut e = engine();
        v6_step(&mut e, Message::Packet6(buf(packet.clone()), false));
        v6_delivered(&mut e, &packet, 48);
        assert_eq!(e.storage(), 0);

        for scenario in 0..5 {
            let mut bad = packet.clone();
            let (code, pointer) = match scenario {
                0 => {
                    let declared = 8 + rng.below(1024) as u16;
                    bad.truncate(40 + declared as usize);
                    bad[4..6].copy_from_slice(&declared.to_be_bytes());
                    (0, 42)
                }
                1 => {
                    // Lengths below the Hop-by-Hop header are in
                    // `a_jumbo_length_shorter_than_its_header_is_a_parameter_problem`.
                    let small = match case {
                        0 => 8,
                        1 => 9,
                        2 => 65535,
                        _ => 8 + rng.below(65528) as u32,
                    };
                    bad[44..48].copy_from_slice(&small.to_be_bytes());
                    bad.truncate((40 + small as usize).max(48));
                    (0, 44)
                }
                2 => {
                    bad.truncate(56);
                    bad[4..6].copy_from_slice(&16u16.to_be_bytes());
                    bad[6] = 60;
                    (2, 42)
                }
                3 => {
                    bad[42..48].fill(0);
                    (0, 4)
                }
                _ => {
                    bad[40] = 44;
                    bad[48..56].fill(0);
                    bad[48] = 17;
                    (0, 48)
                }
            };
            let mut e = engine();
            v6_step(&mut e, Message::Packet6(buf(bad.clone()), false));
            let quote_length = if scenario == 1 {
                40 + u32::from_be_bytes(bad[44..48].try_into().unwrap()) as usize
            } else {
                bad.len()
            };
            v6_problem(&mut e, &bad[..quote_length], code, pointer);
        }
    }
}

/// RFC 2675 3: a Jumbo Payload Length of at most 65,535 is a Parameter
/// Problem code 0 at the length field, here with a length shorter than the
/// Hop-by-Hop header that carries it. The engine spec's `walk` checks the
/// header against the declared bound first and calls the packet truncated
/// (silent discard), and the engine follows the spec. Posted to the
/// supervisor as a spec finding (fork D, 2026-11-19).
#[test]
#[ignore = "spec: IpSpec.walk truncates before the Jumbo option check; RFC 2675 3 wants code 0 at the length"]
fn a_jumbo_length_shorter_than_its_header_is_a_parameter_problem() {
    let mut rng = Rng(0x6a75_6d62_0000_0007);
    for small in 0u32..8 {
        let source = v6_source(&mut rng);
        let mut body = std::vec![17, 0, 194, 4];
        body.extend_from_slice(&small.to_be_bytes());
        let mut packet = ipv6_packet(source, IpNumber(0), &body);
        packet[4..6].fill(0);
        let mut e = engine();
        v6_step(&mut e, Message::Packet6(buf(packet.clone()), false));
        v6_problem(&mut e, &packet[..40 + small as usize], 0, 44);
    }
}
