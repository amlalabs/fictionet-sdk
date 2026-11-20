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

/// `Transition.portUnreachable6`: the transport has no listener for an IPv6
/// delivery, plain or Jumbo (the Jumbo Payload Length is the length after
/// the IPv6 header, RFC 2675 2). The delivery is forgotten, its handle
/// names nothing, and Destination Unreachable code 4 (RFC 4443 3.1) quoting
/// as much of the packet as fits the minimum MTU goes to its source.
#[test]
fn port_unreachable6_takes_plain_and_jumbo_deliveries() {
    let mut rng = Rng(0x706f_7274_756e_7236);
    for case in 0..40 {
        let source = v6_source(&mut rng);
        let packet = if case % 2 == 0 {
            let data = rng.sized(0, 1400);
            let mut datagram = Vec::new();
            PacketBuilder::ipv6(source, HOST6, 64)
                .udp(1000, 2000)
                .write(&mut datagram, &data)
                .unwrap();
            datagram
        } else {
            let length = 65536 + rng.below(100_000) as usize;
            let mut body = std::vec![17, 0, 194, 4];
            body.extend_from_slice(&(length as u32).to_be_bytes());
            body.extend_from_slice(&rng.bytes(length - 8));
            let mut packet = ipv6_packet(source, IpNumber(0), &body);
            packet[4..6].fill(0);
            packet
        };
        let mut e = engine();
        v6_step(&mut e, Message::Packet6(buf(packet.clone()), false));
        let held = handles(&mut e);
        assert_eq!(held.len(), 1);
        v6_step(&mut e, Message::PortUnreachable6(held[0], false));
        assert_eq!(e.delivered_at(held[0]), END);
        assert!(!e.step(Message::PortUnreachable6(held[0], false)));
        assert!(e.take_received().is_none());
        assert!(e.emit_icmp());
        assert_eq!(recount(&mut e), e.storage());
        let bytes = frame_bytes(&e.take_transmitted().expect("no Port Unreachable frame"));
        let ip = Ipv6Header::from_slice(&bytes).unwrap().0;
        let icmp = Icmpv6Slice::from_slice(&bytes[40..]).unwrap();
        assert!(icmp.is_checksum_valid(ip.source, ip.destination));
        assert_eq!(icmp.type_u8(), 1);
        assert_eq!(icmp.code_u8(), 4);
        assert_eq!(icmp.payload(), &packet[..packet.len().min(1232)]);
        assert!(bytes.len() <= 1280);
        assert_eq!(ip.source, HOST6);
        assert_eq!(&ip.destination, &packet[8..24]);
        assert!(!e.emit_icmp());
        assert_eq!(e.storage(), 0);
    }
}

/// RFC 2675 3: a Jumbo Payload Length of at most 65,535 is a Parameter
/// Problem code 0 at the length field, here with a length shorter than the
/// Hop-by-Hop header that carries it. The invalid length declares no bound,
/// so the header is read from all that arrived and the error quotes the
/// whole packet, the offending field included.
/// RFC 8200 3, RFC 2675 2: a Jumbo Payload Length past what arrived, up to
/// 0xFFFFFFFF, leaves the packet shorter than it says: it is discarded,
/// with no report and nothing kept (`WellFormed6`).
#[test]
fn a_jumbo_length_past_the_packet_is_discarded() {
    let mut rng = Rng(0x6a75_6d62_0000_0008);
    for case in 0..20u32 {
        let source = v6_source(&mut rng);
        let length = if case == 0 {
            u32::MAX
        } else {
            u32::MAX - rng.below(1 << 20) as u32
        };
        let mut body = std::vec![17, 0, 194, 4];
        body.extend_from_slice(&length.to_be_bytes());
        body.extend_from_slice(&rng.sized(8, 200));
        let mut packet = ipv6_packet(source, IpNumber(0), &body);
        packet[4..6].fill(0);
        let mut e = engine();
        v6_step(&mut e, Message::Packet6(buf(packet), false));
        assert!(e.take_received().is_none());
        assert_eq!(e.icmp.len(), 0);
        assert!(!e.emit_icmp());
        assert_eq!(e.storage(), 0);
    }
}

#[test]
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
        v6_problem(&mut e, &packet, 0, 44);
    }
}

struct V6Fragments {
    source: [u8; 16],
    id: u32,
    protocol: u8,
    next: u8,
    headers: Vec<u8>,
}

impl V6Fragments {
    fn plain(source: [u8; 16], id: u32, protocol: u8) -> Self {
        Self {
            source,
            id,
            protocol,
            next: 44,
            headers: Vec::new(),
        }
    }

    fn prefixed(rng: &mut Rng, source: [u8; 16], id: u32, protocol: u8) -> Self {
        let (next, headers) = v6_chain(rng, 44);
        Self {
            next,
            headers,
            ..Self::plain(source, id, protocol)
        }
    }

    fn fragment(&self, start: usize, more: bool, data: &[u8]) -> Vec<u8> {
        assert_eq!(start % 8, 0);
        assert!(start / 8 < 8192);
        let mut body = if start == 0 {
            self.headers.clone()
        } else {
            Vec::new()
        };
        body.extend_from_slice(&[self.protocol, 0]);
        body.extend_from_slice(&((start as u16) | u16::from(more)).to_be_bytes());
        body.extend_from_slice(&self.id.to_be_bytes());
        body.extend_from_slice(data);
        ipv6_packet(
            self.source,
            IpNumber(if start == 0 { self.next } else { 44 }),
            &body,
        )
    }

    fn whole(&self, protocol: u8, data: &[u8]) -> Vec<u8> {
        let mut headers = self.headers.clone();
        let next = if headers.is_empty() {
            protocol
        } else {
            let mut at = 0;
            loop {
                let end = at + 8 * (headers[at + 1] as usize + 1);
                if end == headers.len() {
                    headers[at] = protocol;
                    break;
                }
                at = end;
            }
            self.next
        };
        headers.extend_from_slice(data);
        ipv6_packet(self.source, IpNumber(next), &headers)
    }

    fn split(&self, rng: &mut Rng, data: &[u8]) -> Vec<Vec<u8>> {
        assert!(data.len() > 8);
        let mut parts = Vec::new();
        let mut start = 0;
        while start < data.len() {
            let size = 8 * (1 + rng.below(32) as usize);
            let end = if start == 0 {
                size.min((data.len() - 1) / 8 * 8)
            } else {
                (start + size).min(data.len())
            };
            parts.push(self.fragment(start, end < data.len(), &data[start..end]));
            start = end;
        }
        assert!(parts.len() >= 2);
        parts
    }
}

fn v6_shuffle<T>(rng: &mut Rng, items: &mut [T]) {
    for end in (1..items.len()).rev() {
        items.swap(end, rng.below((end + 1) as u64) as usize);
    }
}

fn v6_upper(rng: &mut Rng, source: [u8; 16], kind: u8) -> Vec<u8> {
    let data = rng.sized(32, 1000);
    let mut packet = Vec::new();
    let builder = PacketBuilder::ipv6(source, HOST6, 64);
    match kind {
        17 => builder
            .udp(rng.next() as u16, rng.next() as u16)
            .write(&mut packet, &data),
        128 => builder
            .icmpv6_echo_request(rng.next() as u16, rng.next() as u16)
            .write(&mut packet, &data),
        129 => builder
            .icmpv6_echo_reply(rng.next() as u16, rng.next() as u16)
            .write(&mut packet, &data),
        _ => panic!("unsupported upper-layer packet"),
    }
    .unwrap();
    packet[40..].to_vec()
}

fn v6_echo_reply(e: &mut Engine, source: [u8; 16], request: &[u8]) {
    assert!(e.take_received().is_none());
    assert!(e.emit_icmp());
    assert_eq!(recount(e), e.storage());
    let frame = e.take_transmitted().expect("no Echo Reply");
    assert_eq!(recount(e), e.storage());
    let bytes = frame_bytes(&frame);
    let ip = Ipv6Header::from_slice(&bytes).unwrap().0;
    let reply = Icmpv6Slice::from_slice(&bytes[40..]).unwrap();
    assert_eq!(ip.source, HOST6);
    assert_eq!(ip.destination, source);
    assert!(reply.is_checksum_valid(ip.source, ip.destination));
    assert_eq!(reply.type_u8(), 129);
    assert_eq!(reply.code_u8(), 0);
    assert_eq!(&bytes[44..48], &request[4..8]);
    assert_eq!(reply.payload(), &request[8..]);
    assert!(e.take_transmitted().is_none());
    assert!(!e.emit_icmp());
    assert_eq!(recount(e), e.storage());
}

fn v6_reassembled(e: &mut Engine, packet: &[u8], position: usize, kind: u8) {
    match kind {
        17 => v6_delivered(e, packet, position),
        128 => v6_echo_reply(e, packet[8..24].try_into().unwrap(), &packet[position..]),
        129 => {
            match e.take_received() {
                Some(Output::IcmpUser(c)) => {
                    assert_eq!(c.header.bytes(), &packet[..position]);
                    assert_eq!(c.bytes.bytes(), &packet[position..]);
                    assert!(c.fragment_header);
                    assert_eq!(
                        c.source,
                        Address::V6(u128::from_be_bytes(packet[8..24].try_into().unwrap()))
                    );
                    assert_eq!(c.destination, Address::V6(u128::from_be_bytes(HOST6)));
                }
                _ => panic!("no reassembled Echo Reply for the user"),
            }
            assert!(e.take_received().is_none());
            assert_eq!(recount(e), e.storage());
        }
        _ => panic!("unsupported reassembled packet"),
    }
}

#[test]
fn interleaved_fragments_rebuild_the_first_headers_and_every_upper_layer_octet() {
    let mut rng = Rng(0x6672_6167_6d65_6e74);
    for round in 0..240 {
        let mut e = engine();
        let before = e.storage();
        let source = v6_source(&mut rng);
        let mut expected = Vec::new();
        let mut kinds = Vec::new();
        let mut positions = Vec::new();
        let mut arrivals = Vec::new();
        for which in 0..2 {
            let kind = [17, 128, 129][(round + which) % 3];
            let protocol = if kind == 17 { 17 } else { 58 };
            let data = v6_upper(&mut rng, source, kind);
            let fragments = V6Fragments::prefixed(&mut rng, source, which as u32, protocol);
            positions.push(40 + fragments.headers.len());
            expected.push(fragments.whole(protocol, &data));
            kinds.push(kind);
            arrivals.extend(
                fragments
                    .split(&mut rng, &data)
                    .into_iter()
                    .map(|p| (which, p)),
            );
        }
        v6_shuffle(&mut rng, &mut arrivals);
        let mut completed = [false; 2];
        for (which, packet) in arrivals {
            v6_step(&mut e, Message::Packet6(buf(packet), false));
            if !e.received.is_empty() || !e.icmp.is_empty() {
                assert!(!completed[which]);
                v6_reassembled(&mut e, &expected[which], positions[which], kinds[which]);
                completed[which] = true;
            }
        }
        assert_eq!(completed, [true; 2]);
        assert!(e.slots.is_empty());
        assert!(e.fragments.is_empty());
        assert_eq!(e.storage(), before);
    }
}

#[test]
fn reassembly_preserves_equal_ecn_and_ce_and_rejects_ce_with_not_ect() {
    let mut rng = Rng(0x6563_6e66_7261_6773);
    for _ in 0..160 {
        let source = v6_source(&mut rng);
        let data = v6_upper(&mut rng, source, 17);
        for scenario in 0..8 {
            let mut e = engine();
            let id = rng.next() as u32;
            let fragments = V6Fragments::prefixed(&mut rng, source, id, 17);
            let codes = match scenario {
                0..=3 => std::vec![scenario; 3],
                4..=6 => {
                    let mut codes = std::vec![1 + rng.below(2) as u8; 3];
                    codes[(scenario - 4) as usize] = 3;
                    codes
                }
                _ => std::vec![0, 3],
            };
            let mut parts = Vec::new();
            for (i, code) in codes.iter().enumerate() {
                let start = 8 * i;
                let last = i + 1 == codes.len();
                let end = if last { data.len() } else { start + 8 };
                let mut p = fragments.fragment(start, !last, &data[start..end]);
                p[1] = (p[1] & 0xcf) | (code << 4);
                parts.push(p);
            }
            v6_shuffle(&mut rng, &mut parts);
            for p in parts {
                v6_step(&mut e, Message::Packet6(buf(p), false));
            }
            if scenario == 7 {
                assert!(e.take_received().is_none());
                assert_eq!(e.icmp.len(), 0);
            } else {
                let mut expected = fragments.whole(17, &data);
                let combined = if scenario < 4 { scenario } else { 3 };
                expected[1] = (expected[1] & 0xcf) | (combined << 4);
                v6_delivered(&mut e, &expected, 40 + fragments.headers.len());
            }
            assert!(e.slots.is_empty());
            assert!(e.fragments.is_empty());
            assert_eq!(e.storage(), 0);
        }
    }
}

#[derive(Debug, PartialEq, Eq)]
struct V6ZeroState {
    header: Vec<u8>,
    invoking: Vec<u8>,
    field: u32,
    next: u8,
    reportable: bool,
    group: bool,
}

#[derive(Debug, PartialEq, Eq)]
struct V6SlotState {
    key: Key,
    first: u64,
    chain: Chain,
    held: u64,
    last: Option<u32>,
    abandoned: bool,
    zero: Option<V6ZeroState>,
}

#[derive(Debug, PartialEq, Eq)]
struct V6FragmentState {
    start: u32,
    more: bool,
    ecn: u8,
    arrival: u32,
    data: Vec<u8>,
}

#[derive(Debug, PartialEq, Eq)]
struct V6State {
    storage: u64,
    chain: Chain,
    slots: Vec<Option<V6SlotState>>,
    slot_links: Vec<(usize, usize)>,
    fragments: Vec<Option<V6FragmentState>>,
    fragment_links: Vec<(usize, usize)>,
    delivered: Chain,
    serial: u64,
    received: usize,
    icmp: usize,
    transmitted: usize,
    credit: u64,
}

fn v6_state(e: &Engine) -> V6State {
    V6State {
        storage: e.storage(),
        chain: e.slot_chain,
        slots: (0..8)
            .map(|i| {
                e.slots.get(i).map(|r| V6SlotState {
                    key: r.key,
                    first: r.first,
                    chain: r.fragments,
                    held: r.held,
                    last: r.last,
                    abandoned: r.abandoned,
                    zero: r.zero.as_ref().map(|z| V6ZeroState {
                        header: z.header.bytes().to_vec(),
                        invoking: z.invoking.bytes().to_vec(),
                        field: z.next_header_field,
                        next: z.next_header,
                        reportable: z.reportable,
                        group: z.link_group,
                    }),
                })
            })
            .collect(),
        slot_links: (0..8).map(|i| (e.slots.prev(i), e.slots.next(i))).collect(),
        fragments: (0..128)
            .map(|i| {
                e.fragments.get(i).map(|f| V6FragmentState {
                    start: f.start,
                    more: f.more,
                    ecn: f.ecn,
                    arrival: f.arrival,
                    data: f.data.bytes().to_vec(),
                })
            })
            .collect(),
        fragment_links: (0..128)
            .map(|i| (e.fragments.prev(i), e.fragments.next(i)))
            .collect(),
        delivered: e.delivered_chain,
        serial: e.next_serial,
        received: e.received.len(),
        icmp: e.icmp.len(),
        transmitted: e.transmitted.len(),
        credit: e.error_credit,
    }
}

#[test]
fn atomic_fragments_deliver_immediately_without_disturbing_the_same_identification() {
    let mut rng = Rng(0x6174_6f6d_6963_7636);
    for _ in 0..200 {
        let mut e = engine();
        let source = v6_source(&mut rng);
        let id = rng.next() as u32;
        let held = V6Fragments::prefixed(&mut rng, source, id, 17);
        let data = v6_upper(&mut rng, source, 17);
        let split = 8 * (1 + rng.below(((data.len() - 1) / 8) as u64) as usize);
        v6_step(
            &mut e,
            Message::Packet6(buf(held.fragment(0, true, &data[..split])), false),
        );
        assert_eq!(e.slots.len(), 1);
        let before = v6_state(&e);
        for delivered in 1..=3 {
            let atomic = V6Fragments::prefixed(&mut rng, source, id, 17);
            let atomic_data = v6_upper(&mut rng, source, 17);
            let packet = atomic.fragment(0, false, &atomic_data);
            v6_step(&mut e, Message::Packet6(buf(packet.clone()), false));
            v6_delivered(&mut e, &packet, 48 + atomic.headers.len());
            // Delivery serials advance, but the held reassembly and its links do not.
            let mut after = v6_state(&e);
            assert_eq!(after.serial, before.serial + delivered);
            after.serial = before.serial;
            assert_eq!(after, before);
        }
        v6_step(
            &mut e,
            Message::Packet6(buf(held.fragment(split, false, &data[split..])), false),
        );
        v6_delivered(&mut e, &held.whole(17, &data), 40 + held.headers.len());
        assert!(e.slots.is_empty());
        assert!(e.fragments.is_empty());
        assert_eq!(e.storage(), 0);
    }
}

#[test]
fn overlaps_abandon_until_timeout_while_exact_duplicates_allow_completion() {
    let mut rng = Rng(0x6f76_6572_6c61_7073);
    for _ in 0..200 {
        let source = v6_source(&mut rng);
        let data = v6_upper(&mut rng, source, 17);
        let id = rng.next() as u32;
        let fragments = V6Fragments::prefixed(&mut rng, source, id, 17);
        let split = 16 + 8 * rng.below(3) as usize;
        for overlap in [false, true] {
            let mut e = engine();
            let first = fragments.fragment(0, true, &data[..split]);
            v6_step(&mut e, Message::Packet6(buf(first.clone()), false));
            let before = v6_state(&e);
            let collision = if overlap {
                fragments.fragment(split - 8, true, &data[split - 8..split + 8])
            } else {
                first.clone()
            };
            v6_step(&mut e, Message::Packet6(buf(collision), false));
            if overlap {
                assert_eq!(e.slots.len(), 1);
                let row = e.slot_chain.head;
                assert!(e.slots.get(row).unwrap().abandoned);
                assert!(e.fragments.is_empty());
                let abandoned = v6_state(&e);
                for packet in [
                    first.clone(),
                    fragments.fragment(split, false, &data[split..]),
                ] {
                    v6_step(&mut e, Message::Packet6(buf(packet), false));
                    assert_eq!(v6_state(&e), abandoned);
                }
                v6_step(&mut e, Message::Tick(59_999));
                assert_eq!(e.slots.len(), 1);
                assert!(e.slots.get(row).unwrap().abandoned);
                v6_step(&mut e, Message::Packet6(buf(first.clone()), false));
                assert_eq!(v6_state(&e), abandoned);
                v6_step(&mut e, Message::Tick(60_000));
                assert!(e.slots.is_empty());
                assert_eq!(e.storage(), 0);
                assert!(!e.emit_icmp());
                assert_eq!(recount(&mut e), e.storage());
                assert!(e.take_transmitted().is_none());
                v6_step(&mut e, Message::Packet6(buf(first), false));
            } else {
                assert_eq!(v6_state(&e), before);
            }
            assert_eq!(e.icmp.len(), 0);
            assert!(e.take_received().is_none());
            v6_step(
                &mut e,
                Message::Packet6(buf(fragments.fragment(split, false, &data[split..])), false),
            );
            v6_delivered(
                &mut e,
                &fragments.whole(17, &data),
                40 + fragments.headers.len(),
            );
            assert!(e.slots.is_empty());
            assert!(e.fragments.is_empty());
            assert_eq!(e.storage(), 0);
        }
    }
}

#[test]
fn malformed_fragments_report_alignment_size_and_missing_upper_headers() {
    let mut rng = Rng(0x6672_6167_6572_726f);
    for _ in 0..160 {
        let source = v6_source(&mut rng);
        for scenario in 0..3 {
            let mut e = engine();
            let id = rng.next() as u32;
            let fragments = V6Fragments::prefixed(&mut rng, source, id, 17);
            let (packet, code, pointer) = match scenario {
                0 => {
                    let length = 8 * rng.below(64) as usize + 1 + rng.below(7) as usize;
                    (fragments.fragment(0, true, &rng.bytes(length)), 0, 4)
                }
                1 => {
                    let start = 65528 - 8 * rng.below(16) as usize;
                    let length = 65536 - start + rng.below(64) as usize;
                    // Put extension headers on a nonzero fragment too, so the
                    // pointer must be relative to this fragment's own header.
                    let mut body = fragments.headers.clone();
                    let bare = fragments.fragment(start, false, &rng.bytes(length));
                    body.extend_from_slice(&bare[40..]);
                    (
                        ipv6_packet(source, IpNumber(fragments.next), &body),
                        0,
                        42 + fragments.headers.len(),
                    )
                }
                _ => {
                    // Eight fragmentable octets contain a Destination Options
                    // header followed by none of the UDP header it names.
                    let mut short = std::vec![17, 0];
                    short.resize(8, 0);
                    let headless = V6Fragments {
                        protocol: 60,
                        ..fragments
                    };
                    (headless.fragment(0, true, &short), 3, 0)
                }
            };
            v6_step(&mut e, Message::Packet6(buf(packet.clone()), false));
            v6_problem(&mut e, &packet, code, pointer);
            assert!(e.slots.is_empty());
            assert!(e.fragments.is_empty());
            assert_eq!(e.storage(), 0);
        }
    }
}

#[test]
fn neighbor_discovery_goes_to_its_service_only_without_a_fragment_header() {
    let mut rng = Rng(0x6e65_6967_6862_6f72);
    for _ in 0..100 {
        let source = v6_source(&mut rng);
        for kind in 133..=137 {
            let mut message = Vec::new();
            PacketBuilder::ipv6(source, HOST6, 255)
                .icmpv6_raw(kind, 0, [0; 4])
                .write(&mut message, &rng.sized(32, 128))
                .unwrap();
            let id = rng.next() as u32;
            let fragments = V6Fragments::prefixed(&mut rng, source, id, 58);
            for atomic in [false, true] {
                let mut e = engine();
                let packet = if atomic {
                    fragments.fragment(0, false, &message[40..])
                } else {
                    fragments.whole(58, &message[40..])
                };
                v6_step(&mut e, Message::Packet6(buf(packet.clone()), false));
                if atomic {
                    assert!(e.take_received().is_none());
                } else {
                    match e.take_received() {
                        Some(Output::Neighbor(c)) => {
                            let position = 40 + fragments.headers.len();
                            assert_eq!(c.header.bytes(), &packet[..position]);
                            assert_eq!(c.bytes.bytes(), &message[40..]);
                            assert!(!c.fragment_header);
                            assert_eq!(c.source, Address::V6(u128::from_be_bytes(source)));
                            assert_eq!(c.destination, Address::V6(u128::from_be_bytes(HOST6)));
                        }
                        _ => panic!("no Neighbor Discovery message for its service"),
                    }
                }
                assert!(e.take_received().is_none());
                assert!(!e.emit_icmp());
                assert_eq!(recount(&mut e), e.storage());
                assert!(e.take_transmitted().is_none());
                assert!(e.slots.is_empty());
                assert_eq!(e.storage(), 0);
            }
        }
    }
}

fn v6_too_big(source: [u8; 16], mtu: u32, quote: &[u8]) -> Vec<u8> {
    let mut packet = Vec::new();
    PacketBuilder::ipv6(source, HOST6, 64)
        .icmpv6(Icmpv6Type::PacketTooBig { mtu })
        .write(&mut packet, quote)
        .unwrap();
    packet
}

fn v6_transport_error(e: &mut Engine, packet: &[u8], quote: &[u8]) {
    match e.take_received() {
        Some(Output::TransportError(error)) => {
            assert_eq!(error.protocol, quote[6]);
            assert_eq!(error.original_header.bytes(), &quote[..40]);
            assert_eq!(error.quoted.bytes(), &quote[40..]);
            assert_eq!(error.control.header.bytes(), &packet[..40]);
            assert_eq!(error.control.bytes.bytes(), &packet[40..]);
        }
        _ => panic!("no transport error"),
    }
    assert_eq!(recount(e), e.storage());
}

#[test]
fn packet_too_big_lowers_only_validated_paths_and_reports_only_actual_decreases() {
    let mut rng = Rng(0x706d_7475_7175_6f74);
    for _ in 0..160 {
        let remote = v6_source(&mut rng);
        for discover in [false, true] {
            let mut cfg = config();
            cfg.discover6 = discover;
            cfg.mtu6 = 1500 + rng.below(7500) as u32;
            let mut old = cfg.mtu6;
            let mut e = Engine::new(cfg, 0).unwrap();
            let data = v6_upper(&mut rng, HOST6, 17);
            v6_step(
                &mut e,
                Message::Send(Send {
                    source: Address::V6(u128::from_be_bytes(HOST6)),
                    destination: Address::V6(u128::from_be_bytes(remote)),
                    protocol: 17,
                    tos: rng.next() as u8,
                    hop_limit: Some(64),
                    dont_fragment: true,
                    options: empty(),
                    payload: Held {
                        buf: buf(data.clone()),
                        span: fictionet_codec::parse::Span {
                            start: 0,
                            end: data.len(),
                        },
                    },
                    receiver_limit: None,
                    initializing: false,
                }),
            );
            let sent = frame_bytes(&e.take_transmitted().expect("no sent IPv6 packet"));
            assert_eq!(recount(&mut e), e.storage());
            assert!(e.take_received().is_none());
            // Scenario 9 first, while the estimate is above 1280.
            for scenario in [9, 0, 1, 2, 3, 4, 5, 6, 7, 8] {
                let mut quote = sent.clone();
                quote.truncate(48 + rng.below((quote.len() - 47) as u64) as usize);
                let reported = match scenario {
                    0 => 0,
                    1 => 1279,
                    2 => 1280 + rng.below(220) as u32,
                    3 => 1280 + rng.below((old - 1279) as u64) as u32,
                    9 => 1280 + rng.below((old - 1279) as u64) as u32,
                    4 => old + 1 + rng.below(1000) as u32,
                    5 => old,
                    7 => rng.below(1280) as u32,
                    _ => 1280,
                };
                if scenario == 2 {
                    // A transport octet different from the sent packet cannot
                    // name it even when all immutable IPv6 fields match.
                    let changed = 40 + rng.below((quote.len() - 40) as u64) as usize;
                    quote[changed] ^= 1;
                } else {
                    // Hop Limit and ECN are mutable en route.
                    quote[7] = rng.next() as u8;
                    quote[1] ^= (rng.below(4) as u8) << 4;
                }
                if scenario == 8 {
                    quote[39] ^= 2;
                }
                if scenario == 9 {
                    // The Version is immutable (RFC 8201 4): a quote whose
                    // version is not 6 names no sent packet.
                    if !discover {
                        continue;
                    }
                    let version = (6 + 1 + rng.below(15) as u8) % 16;
                    quote[0] = (quote[0] & 15) | (version << 4);
                }
                let packet = v6_too_big(remote, reported, &quote);
                let before = e.storage();
                let old_paths = e.paths.len();
                let old_entry = std::format!("{:?}", e.paths.get(0));
                v6_step(&mut e, Message::Packet6(buf(packet.clone()), false));
                let valid = reported >= 1280 && scenario != 2 && scenario != 8 && scenario != 9;
                if discover && valid {
                    let reduced = old.min(reported).max(1280);
                    if reduced < old {
                        match e.take_received() {
                            Some(Output::PathMtuChanged(n)) => {
                                assert_eq!(n.source, Address::V6(u128::from_be_bytes(HOST6)));
                                assert_eq!(n.destination, Address::V6(u128::from_be_bytes(remote)));
                                assert_eq!(n.tos, 0);
                                assert_eq!(n.mtu, reduced);
                            }
                            _ => panic!("no notice for a lowered IPv6 path estimate"),
                        }
                        assert_eq!(recount(&mut e), e.storage());
                    }
                    old = reduced;
                    assert_eq!(e.paths.len(), 1);
                    assert_eq!(e.paths.get(0).unwrap().mtu, old);
                    v6_transport_error(&mut e, &packet, &quote);
                } else if discover {
                    assert_eq!(e.storage(), before);
                    assert_eq!(e.paths.len(), old_paths);
                    if old_paths != 0 {
                        assert_eq!(e.paths.get(0).unwrap().mtu, old);
                    }
                    // Estimate, last error, probe and increase are as they were.
                    assert_eq!(std::format!("{:?}", e.paths.get(0)), old_entry);
                } else {
                    v6_transport_error(&mut e, &packet, &quote);
                    assert!(e.paths.is_empty());
                    assert_eq!(e.storage(), before);
                }
                assert!(e.take_received().is_none());
                assert_eq!(e.icmp.len(), 0);
                assert_eq!(recount(&mut e), e.storage());
            }
        }
    }
}

#[test]
fn nested_reassembly_delivers_the_whole_packet_and_releases_both_reassemblies() {
    let mut rng = Rng(0x6e65_7374_6564_7636);
    for _ in 0..240 {
        let mut e = engine();
        let source = v6_source(&mut rng);
        let id = rng.next() as u32;
        let inner = V6Fragments::plain(source, id, 17);
        let outer = V6Fragments::prefixed(&mut rng, source, id.wrapping_add(1), 44);
        let data = v6_upper(&mut rng, source, 17);
        let split = 16 + 8 * rng.below(((data.len() - 17) / 8) as u64) as usize;
        let encapsulated = inner.fragment(0, true, &data[..split]);
        let outer_split = 16 + 8 * rng.below(((split - 8) / 8) as u64) as usize;
        let mut first = std::vec![
            inner.fragment(split, false, &data[split..]),
            outer.fragment(0, true, &encapsulated[40..40 + outer_split]),
        ];
        v6_shuffle(&mut rng, &mut first);
        for packet in first {
            v6_step(&mut e, Message::Packet6(buf(packet), false));
        }
        assert_eq!(e.slots.len(), 2);
        assert_eq!(e.fragments.len(), 2);
        assert!(e.take_received().is_none());
        v6_step(
            &mut e,
            Message::Packet6(
                buf(outer.fragment(outer_split, false, &encapsulated[40 + outer_split..])),
                false,
            ),
        );
        v6_delivered(&mut e, &outer.whole(17, &data), 40 + outer.headers.len());
        assert!(e.slots.is_empty());
        assert!(e.fragments.is_empty());
        assert_eq!(e.storage(), 0);
    }
}

#[test]
fn nested_reassembly_delivery_fits_exactly_after_both_completed_rows_are_freed() {
    let mut rng = Rng(0x6e65_7374_6275_6467);
    for _ in 0..160 {
        let source = v6_source(&mut rng);
        let id = rng.next() as u32;
        let inner = V6Fragments::plain(source, id, 17);
        let outer = V6Fragments::prefixed(&mut rng, source, id.wrapping_add(1), 44);
        let data = rng.sized(2048, 2048);
        let split = 16 + 8 * rng.below(((data.len() - 17) / 8) as u64) as usize;
        let encapsulated = inner.fragment(0, true, &data[..split]);
        let outer_split = 16 + 8 * rng.below(((split - 8) / 8) as u64) as usize;
        let whole = outer.whole(17, &data);
        let position = 40 + outer.headers.len();
        let mut probe = engine();
        v6_step(&mut probe, Message::Packet6(buf(whole.clone()), false));
        let output = probe.take_received().expect("no reference delivery");
        assert_eq!(recount(&mut probe), probe.storage());
        let charge = match &output {
            Output::Deliver(d, _) => delivered_storage(d) + 1 + output_storage(&output),
            _ => panic!("no reference UDP delivery"),
        };
        assert_eq!(charge, recount(&mut probe) + 1 + output_storage(&output));
        for short in [false, true] {
            let mut e = engine();
            let mut first = std::vec![
                inner.fragment(split, false, &data[split..]),
                outer.fragment(0, true, &encapsulated[40..40 + outer_split]),
            ];
            v6_shuffle(&mut rng, &mut first);
            for packet in first {
                v6_step(&mut e, Message::Packet6(buf(packet), false));
            }
            assert_eq!(e.slots.len(), 2);
            assert_eq!(e.fragments.len(), 2);
            let held = recount(&mut e);
            let released: u64 = chain_rows(&e.slots, e.slot_chain)
                .iter()
                .map(|row| slot_storage(e.slots.get(*row).unwrap()))
                .sum();
            assert_eq!(held, released);
            let budget = held - released + charge;
            assert!(budget >= MIN_STATE_BUDGET);
            assert!(budget > held);
            for row in chain_rows(&e.slots, e.slot_chain) {
                assert!(held - e.slot_charge(row) + charge > budget);
            }
            e.config.state_budget = budget - u64::from(short);
            let before = v6_state(&e);
            let last = outer.fragment(outer_split, false, &encapsulated[40 + outer_split..]);
            v6_step(&mut e, Message::Packet6(buf(last), false));
            if short {
                assert_eq!(v6_state(&e), before);
                assert!(e.take_received().is_none());
            } else {
                assert_eq!(e.storage(), budget);
                assert!(e.slots.is_empty());
                assert!(e.fragments.is_empty());
                v6_delivered(&mut e, &whole, position);
                assert_eq!(e.storage(), 0);
            }
            assert_eq!(recount(&mut e), e.storage());
        }
    }
}

#[test]
fn congestion_preserves_storage_slot_order_and_fragments_even_for_nested_completion() {
    let mut rng = Rng(0x636f_6e67_6573_7436);
    for _ in 0..80 {
        for full_queue in [false, true] {
            for scenario in 0..4 {
                let mut cfg = config();
                cfg.state_budget =
                    if full_queue { 32768 } else { MIN_STATE_BUDGET } + rng.below(256);
                let mut e = Engine::new(cfg, 0).unwrap();
                let source = v6_source(&mut rng);
                let id = rng.next() as u32;
                let inner = V6Fragments::plain(source, id, 17);
                let outer = V6Fragments::plain(source, id.wrapping_add(1), 44);
                let unrelated = V6Fragments::plain(source, id.wrapping_add(2), 17);
                let unrelated_data = rng.bytes(16);
                v6_step(
                    &mut e,
                    Message::Packet6(
                        buf(unrelated.fragment(8, false, &unrelated_data[8..])),
                        false,
                    ),
                );
                let data = rng.sized(1024, 128);
                let packet = match scenario {
                    0 => ipv6_packet(source, IpNumber(17), &data),
                    1 => {
                        let quote = ipv6_packet(HOST6, IpNumber(17), &data);
                        v6_too_big(source, 1280, &quote)
                    }
                    2 => {
                        v6_step(
                            &mut e,
                            Message::Packet6(buf(inner.fragment(0, true, &data[..16])), false),
                        );
                        inner.fragment(16, false, &data[16..])
                    }
                    _ => {
                        let encapsulated = inner.fragment(0, true, &data[..16]);
                        v6_step(
                            &mut e,
                            Message::Packet6(buf(inner.fragment(16, false, &data[16..])), false),
                        );
                        v6_step(
                            &mut e,
                            Message::Packet6(
                                buf(outer.fragment(0, true, &encapsulated[40..56])),
                                false,
                            ),
                        );
                        outer.fragment(16, false, &encapsulated[56..])
                    }
                };
                let held = match scenario {
                    2 => 2,
                    3 => 3,
                    _ => 1,
                };
                assert_eq!(e.slots.len(), held);
                assert_eq!(e.fragments.len(), held);
                if full_queue {
                    for _ in 0..64 {
                        let filler = ipv6_packet(source, IpNumber(17), &[]);
                        v6_step(&mut e, Message::Packet6(buf(filler), false));
                    }
                    assert_eq!(e.received.len(), 64);
                }
                let before = v6_state(&e);
                for _ in 0..3 {
                    v6_step(&mut e, Message::Packet6(buf(packet.clone()), false));
                    assert_eq!(
                        v6_state(&e),
                        before,
                        "congested result changed state: queue full {full_queue}, scenario {scenario}"
                    );
                }
                if full_queue {
                    for _ in 0..64 {
                        match e.take_received() {
                            Some(Output::Deliver(d, handle)) => {
                                assert!(d.payload.bytes().is_empty());
                                assert_eq!(recount(&mut e), e.storage());
                                v6_step(&mut e, Message::ReleaseDelivery(handle));
                            }
                            _ => panic!("congestion changed an already queued delivery"),
                        }
                    }
                    v6_step(&mut e, Message::Packet6(buf(packet.clone()), false));
                    if scenario == 1 {
                        v6_transport_error(&mut e, &packet, &packet[48..]);
                    } else {
                        v6_delivered(&mut e, &inner.whole(17, &data), 40);
                    }
                    assert_eq!(e.slots.len(), 1);
                    assert_eq!(e.fragments.len(), 1);
                    v6_step(
                        &mut e,
                        Message::Packet6(
                            buf(unrelated.fragment(0, true, &unrelated_data[..8])),
                            false,
                        ),
                    );
                    v6_delivered(&mut e, &unrelated.whole(17, &unrelated_data), 40);
                    assert!(e.slots.is_empty());
                    assert!(e.fragments.is_empty());
                    assert_eq!(e.storage(), 0);
                }
            }
        }
    }
}
