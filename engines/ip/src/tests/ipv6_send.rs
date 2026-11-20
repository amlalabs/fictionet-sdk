//! Properties of originated IPv6 packets and replies.

use super::*;

fn step(e: &mut Engine, message: Message<Buf>) {
    assert!(e.step(message));
    assert_eq!(recount(e), e.storage());
}

fn copy(r: &Send<Buf>) -> Send<Buf> {
    Send {
        source: r.source,
        destination: r.destination,
        protocol: r.protocol,
        tos: r.tos,
        hop_limit: r.hop_limit,
        dont_fragment: r.dont_fragment,
        options: r.options.clone(),
        payload: r.payload.clone(),
        receiver_limit: r.receiver_limit,
        initializing: r.initializing,
    }
}

fn send(e: &mut Engine, r: &Send<Buf>) {
    step(e, Message::Send(copy(r)));
}

fn peer(rng: &mut Rng) -> [u8; 16] {
    let mut address = HOST6;
    address[8..].copy_from_slice(&rng.next().to_be_bytes());
    address[15] |= 2;
    address
}

fn request(rng: &mut Rng, destination: [u8; 16], protocol: u8, data: &[u8]) -> Send<Buf> {
    let start = rng.below(32) as usize;
    let mut backing = rng.bytes(start);
    backing.extend_from_slice(data);
    backing.extend_from_slice(&rng.sized(1, 32));
    Send {
        source: Address::V6(u128::from_be_bytes(HOST6)),
        destination: Address::V6(u128::from_be_bytes(destination)),
        protocol,
        tos: rng.next() as u8,
        hop_limit: if rng.below(2) == 0 {
            None
        } else {
            Some(rng.next() as u8)
        },
        dont_fragment: rng.below(2) == 0,
        options: empty(),
        payload: Held {
            buf: buf(backing),
            span: fictionet_codec::parse::Span {
                start,
                end: start + data.len(),
            },
        },
        receiver_limit: Some((40 + data.len()) as u32),
        initializing: false,
    }
}

fn frames(e: &mut Engine) -> Vec<Vec<u8>> {
    let mut packets = Vec::new();
    while let Some(frame) = e.take_transmitted() {
        packets.push(frame_bytes(&frame));
        assert_eq!(recount(e), e.storage());
    }
    assert_eq!(recount(e), e.storage());
    packets
}

fn header(packet: &[u8], r: &Send<Buf>, default_hop: u8) {
    assert_eq!(packet[0] >> 4, 6);
    let ip = Ipv6Header::from_slice(packet).unwrap().0;
    assert_eq!(ip.traffic_class, r.tos);
    assert_eq!(ip.hop_limit, r.hop_limit.unwrap_or(default_hop));
    assert_eq!(Address::V6(u128::from_be_bytes(ip.source)), r.source);
    assert_eq!(
        Address::V6(u128::from_be_bytes(ip.destination)),
        r.destination
    );
}

fn receiver(destination: [u8; 16]) -> Engine {
    let mut cfg = config();
    cfg.own6.items[0] = u128::from_be_bytes(destination);
    cfg.emtu6 = 200_000;
    cfg.upper6 = cfg.upper6.with(253);
    Engine::new(cfg, 0).unwrap()
}

fn delivery(e: &mut Engine, r: &Send<Buf>) {
    let output = e.take_received();
    assert_eq!(recount(e), e.storage());
    match output {
        Some(Output::Deliver(d, handle)) => {
            assert_eq!(d.source, r.source);
            assert_eq!(d.destination, r.destination);
            assert_eq!(d.protocol, r.protocol);
            assert_eq!(d.payload.bytes(), r.payload.bytes());
            step(e, Message::ReleaseDelivery(handle));
        }
        _ => panic!(
            "no delivery of {} octets for protocol {}",
            r.payload.len(),
            r.protocol
        ),
    }
    assert!(e.take_received().is_none());
    assert_eq!(e.icmp.len(), 0);
    assert!(e.slots.is_empty());
    assert!(e.fragments.is_empty());
    assert_eq!(recount(e), e.storage());
    assert_eq!(e.storage(), 0);
}

fn refused(e: &mut Engine, r: &Send<Buf>) {
    // What the engine held before: with discovery on, the sent history.
    let before = e.storage();
    send(e, r);
    assert!(frames(e).is_empty());
    let output = e.take_received();
    assert_eq!(recount(e), e.storage());
    match output {
        Some(Output::Refused(back)) => {
            assert_eq!(back.source, r.source);
            assert_eq!(back.destination, r.destination);
            assert_eq!(back.protocol, r.protocol);
            assert_eq!(back.tos, r.tos);
            assert_eq!(back.hop_limit, r.hop_limit);
            assert_eq!(back.dont_fragment, r.dont_fragment);
            assert_eq!(back.options.bytes(), r.options.bytes());
            assert_eq!(back.payload.bytes(), r.payload.bytes());
            assert_eq!(back.receiver_limit, r.receiver_limit);
            assert_eq!(back.initializing, r.initializing);
        }
        _ => panic!(
            "no refusal for protocol {} and {} octets",
            r.protocol,
            r.payload.len()
        ),
    }
    assert!(e.take_received().is_none());
    assert_eq!(recount(e), e.storage());
    assert_eq!(e.storage(), before);
}

// Read options independently of the engine's header walk.
fn jumbo(packet: &[u8]) -> (u8, &[u8]) {
    assert_eq!(packet[6], 0);
    assert_eq!(&packet[4..6], &[0, 0]);
    let end = 48 + 8 * packet[41] as usize;
    assert!(end <= packet.len());
    let mut at = 42;
    let mut length = None;
    while at < end {
        let kind = packet[at];
        if kind == 0 {
            at += 1;
        } else {
            assert!(at + 2 <= end);
            let size = packet[at + 1] as usize;
            assert!(at + 2 + size <= end);
            if kind == 194 {
                assert_eq!(size, 4);
                assert_eq!(at % 4, 2);
                assert!(length.is_none());
                length = Some(u32::from_be_bytes(
                    packet[at + 2..at + 6].try_into().unwrap(),
                ));
            }
            at += 2 + size;
        }
    }
    let length = length.expect("no Jumbo option") as usize;
    assert!(length > 65535);
    assert_eq!(length, packet.len() - 40);
    (packet[40], &packet[end..])
}

fn fragments(packets: &[Vec<u8>], r: &Send<Buf>, hop: u8, mtu: usize) -> (u32, Vec<u8>) {
    assert!(
        packets.len() > 1,
        "no fragments for {} octets on MTU {mtu}",
        r.payload.len()
    );
    let mut ordered: Vec<_> = packets.iter().collect();
    ordered.sort_by_key(|p| u16::from_be_bytes([p[42], p[43]]) >> 3);
    let id = u32::from_be_bytes(ordered[0][44..48].try_into().unwrap());
    let mut data = Vec::new();
    for (i, p) in ordered.iter().enumerate() {
        assert!(p.len() > 48 && p.len() <= mtu);
        header(p, r, hop);
        assert_eq!(p[6], 44);
        assert_eq!(u16::from_be_bytes([p[4], p[5]]) as usize, p.len() - 40);
        assert_eq!(p[40], r.protocol);
        assert_eq!(p[41], 0);
        let flags = u16::from_be_bytes([p[42], p[43]]);
        assert_eq!(flags & 6, 0);
        assert_eq!((flags >> 3) as usize * 8, data.len());
        assert_eq!(flags & 1 != 0, i + 1 < ordered.len());
        assert_eq!(u32::from_be_bytes(p[44..48].try_into().unwrap()), id);
        if flags & 1 != 0 {
            assert_eq!((p.len() - 48) % 8, 0);
        }
        if i == 0 {
            let needed = match r.protocol {
                6 => 20.max(4 * (r.payload.bytes()[12] >> 4) as usize),
                17 | 58 => 8,
                _ => 0,
            };
            assert!(p.len() - 48 >= needed);
        }
        data.extend_from_slice(&p[48..]);
    }
    assert_eq!(data, r.payload.bytes());
    (id, data)
}

#[test]
fn whole_sends_preserve_the_requested_header_fields_and_payload() {
    let mut rng = Rng(0x7365_6e64_7768_6f6c);
    for case in 0..300 {
        let destination = peer(&mut rng);
        let mut cfg = config();
        cfg.mtu6 = [1280, 1500, 9000, 65575][case % 4];
        cfg.emtu6 = cfg.emtu6.max(cfg.mtu6);
        cfg.default_hop_limit = rng.next() as u8;
        cfg.discover6 = true;
        let source = peer(&mut rng);
        cfg.own6.items[0] = u128::from_be_bytes(source);
        let room = cfg.mtu6 as usize - 40;
        let length = match case % 5 {
            0 => 0,
            1 => 1,
            2 => room,
            3 => room - 1,
            _ => rng.below((room + 1) as u64) as usize,
        };
        let protocol = [0, 6, 17, 59, 253][case % 5];
        let data = rng.bytes(length);
        let mut r = request(&mut rng, destination, protocol, &data);
        r.source = Address::V6(u128::from_be_bytes(source));
        let hop = cfg.default_hop_limit;
        let mut e = Engine::new(cfg, 0).unwrap();
        send(&mut e, &r);
        let packets = frames(&mut e);
        assert_eq!(packets.len(), 1, "payload {length}, MTU {}", e.config.mtu6);
        let p = &packets[0];
        header(p, &r, hop);
        assert_eq!(p.len(), 40 + length);
        assert_eq!(u16::from_be_bytes([p[4], p[5]]) as usize, length);
        assert_eq!(p[6], protocol);
        assert_eq!(&p[40..], data);
        assert!(e.take_received().is_none());
        assert_eq!(recount(&mut e), e.storage());
    }
}

#[test]
fn jumbo_sends_insert_or_preserve_a_valid_option_and_refuse_missing_or_wrong_lengths() {
    let mut rng = Rng(0x7365_6e64_6a75_6d62);
    for case in 0..80 {
        let destination = peer(&mut rng);
        let length = if case == 0 {
            65536
        } else {
            65536 + rng.below(100_000) as usize
        };
        let mut cfg = config();
        cfg.mtu6 = (48 + length + rng.below(1000) as usize) as u32;
        cfg.emtu6 = cfg.mtu6;
        cfg.discover6 = true;
        let mut e = Engine::new(cfg, 0).unwrap();
        let protocol = [6, 17, 253][case % 3];
        let mut data = rng.bytes(length);
        if protocol == 17 {
            data[4..6].fill(0);
        }
        let r = request(&mut rng, destination, protocol, &data);
        send(&mut e, &r);
        let packets = frames(&mut e);
        assert_eq!(packets.len(), 1);
        let p = &packets[0];
        header(p, &r, e.hop_limit);
        assert_eq!(&p[40..44], &[protocol, 0, 194, 4]);
        let (next, upper) = jumbo(p);
        assert_eq!(next, protocol);
        assert_eq!(upper, data);
        let mut rx = receiver(destination);
        step(&mut rx, Message::Packet6(buf(p.clone()), false));
        delivery(&mut rx, &r);

        let hbh_length = 8 * (1 + rng.below(4) as usize);
        let option = 2 + 4 * rng.below(((hbh_length - 6) / 4 + 1) as u64) as usize;
        let mut supplied = std::vec![0; hbh_length];
        supplied[0] = protocol;
        supplied[1] = (hbh_length / 8 - 1) as u8;
        supplied[option..option + 2].copy_from_slice(&[194, 4]);
        supplied[option + 2..option + 6].copy_from_slice(&(length as u32).to_be_bytes());
        supplied.extend_from_slice(&data[..length - hbh_length]);
        let r = request(&mut rng, destination, 0, &supplied);
        send(&mut e, &r);
        let packets = frames(&mut e);
        assert_eq!(packets.len(), 1);
        let p = &packets[0];
        header(p, &r, e.hop_limit);
        assert_eq!(p.len(), 40 + length);
        assert_eq!(&p[40..], supplied);
        let (next, upper) = jumbo(p);
        assert_eq!(next, protocol);
        assert_eq!(upper, &supplied[hbh_length..]);
        let upper_request = request(&mut rng, destination, protocol, upper);
        step(&mut rx, Message::Packet6(buf(p.clone()), false));
        delivery(&mut rx, &upper_request);
        assert!(e.take_received().is_none());
        assert_eq!(recount(&mut e), e.storage());

        for wrong in [
            None,
            Some(65535),
            Some(length as u32 - 1),
            Some(length as u32 + 1),
        ] {
            let mut bad = supplied.clone();
            match wrong {
                None => bad[option..option + 6].fill(0),
                Some(value) => bad[option + 2..option + 6].copy_from_slice(&value.to_be_bytes()),
            }
            let r = request(&mut rng, destination, 0, &bad);
            refused(&mut e, &r);
        }
    }
}

#[test]
fn fragments_fit_the_path_include_the_transport_header_and_reassemble() {
    let mut rng = Rng(0x7365_6e64_6672_6167);
    for case in 0..240 {
        let destination = peer(&mut rng);
        let mut cfg = config();
        cfg.mtu6 = 1280 + rng.below(7721) as u32;
        cfg.discover6 = rng.below(2) == 0;
        cfg.id_seed.copy_from_slice(&rng.bytes(32));
        let mtu = cfg.mtu6 as usize;
        let length = match case % 4 {
            0 => mtu - 39,
            1 => 65535,
            2 => 2 * ((mtu - 48) / 8 * 8),
            _ => mtu - 39 + rng.below((65575 - mtu) as u64) as usize,
        };
        let protocol = if case % 2 == 0 { 17 } else { 6 };
        let mut data = rng.bytes(length);
        if protocol == 6 {
            data[12] = ((5 + rng.below(11)) as u8) << 4;
        } else {
            data[4..6].copy_from_slice(&(length as u16).to_be_bytes());
        }
        let r = request(&mut rng, destination, protocol, &data);
        let mut e = Engine::new(cfg, 0).unwrap();
        send(&mut e, &r);
        let mut packets = frames(&mut e);
        fragments(&packets, &r, e.hop_limit, mtu);
        for end in (1..packets.len()).rev() {
            packets.swap(end, rng.below((end + 1) as u64) as usize);
        }
        let mut rx = receiver(destination);
        for p in packets {
            step(&mut rx, Message::Packet6(buf(p), false));
        }
        delivery(&mut rx, &r);
        assert!(e.take_received().is_none());
        assert_eq!(recount(&mut e), e.storage());
    }
}

#[test]
fn fragmented_identifications_stay_unique_until_the_maximum_datagram_lifetime() {
    let mut rng = Rng(0x7365_6e64_6964_656e);
    for _ in 0..80 {
        let destination = peer(&mut rng);
        let mut cfg = config();
        cfg.id_seed.copy_from_slice(&rng.bytes(32));
        cfg.mdl_beyond_minute = rng.below(120_001) as u32;
        let mut e = Engine::new(cfg, 0).unwrap();
        let stream = e.ids.clone();
        let data = rng.sized(1501, 4096);
        let mut ids = Vec::new();
        for i in 0..12 {
            // Replaying the draws forces collisions, including the fallback search.
            e.ids = stream.clone();
            let r = request(
                &mut rng,
                destination,
                if i % 2 == 0 { 17 } else { 253 },
                &data,
            );
            send(&mut e, &r);
            let packets = frames(&mut e);
            let (id, _) = fragments(&packets, &r, e.hop_limit, e.config.mtu6 as usize);
            assert!(!ids.contains(&id));
            ids.push(id);
            assert!(e.take_received().is_none());
            assert_eq!(recount(&mut e), e.storage());
        }
        let r = request(&mut rng, destination, 17, &data);
        let almost = e.config.mdl() - 1;
        step(&mut e, Message::Tick(almost));
        e.ids = stream.clone();
        send(&mut e, &r);
        let (id, _) = fragments(&frames(&mut e), &r, e.hop_limit, e.config.mtu6 as usize);
        assert!(!ids.contains(&id));
        let after = e.config.mdl() + rng.below(1000);
        step(&mut e, Message::Tick(after));
        e.ids = stream;
        send(&mut e, &r);
        fragments(&frames(&mut e), &r, e.hop_limit, e.config.mtu6 as usize);
        assert!(e.take_received().is_none());
        assert_eq!(recount(&mut e), e.storage());
    }
}

#[test]
fn forbidden_addresses_errors_neighbor_fragments_and_unassured_sizes_are_refused() {
    let mut rng = Rng(0x7365_6e64_7265_6675);
    for case in 0..160 {
        let destination = peer(&mut rng);
        let data = rng.sized(8, 256);
        for scenario in 0..7 {
            let mut e = engine();
            e.config.mtu6 = 1280;
            let mut r = request(&mut rng, destination, 17, &data);
            match scenario {
                0 => r.destination = Address::V6(1),
                1 => r.source = Address::V6(0xff02_0000_0000_0000_0000_0000_0000_0001),
                2 => r.destination = Address::V6(0),
                3 => {
                    r.destination = Address::V6(
                        (0xff00u128 | ((rng.below(16) as u128) << 4)) << 112 | rng.next() as u128,
                    )
                }
                4 => {
                    let mut error = data.clone();
                    error[0] = if case < 128 {
                        case as u8
                    } else {
                        rng.below(128) as u8
                    };
                    r = request(&mut rng, destination, 58, &error);
                }
                5 => {
                    let mut nd = rng.sized(1241, 2048);
                    nd[0] = 133 + (case % 5) as u8;
                    r = request(&mut rng, destination, 58, &nd);
                }
                _ => {
                    let unassured = rng.sized(1461, 4096);
                    r = request(&mut rng, destination, 17, &unassured);
                    r.receiver_limit = if case % 2 == 0 {
                        None
                    } else {
                        Some((39 + unassured.len()) as u32)
                    };
                }
            }
            refused(&mut e, &r);
        }
    }
}

/// RFC 4291 2.5.2: the unspecified address is the source "of any IPv6
/// packets sent by an initializing host before it has learned its own
/// address". A send marked initializing goes out from `::` whatever it
/// carries: a Neighbor Solicitation for Duplicate Address Detection (135,
/// RFC 4862 5.4.2), a Router Solicitation (133, RFC 4861 4.1), a Multicast
/// Listener Report (143, RFC 3810 5.2.13) or another protocol. Without the
/// mark the same send is refused.
#[test]
fn an_initializing_host_sends_from_the_unspecified_address() {
    let mut rng = Rng(0x696e_6974_7372_6336);
    // ff02::2, all routers on the link.
    let destination = (0xff02u128 << 112 | 2).to_be_bytes();
    for (protocol, first) in [(58u8, 135u8), (58, 133), (58, 143), (17, 0)] {
        let mut e = engine();
        let mut data = rng.bytes(24);
        data[0] = first;
        let mut r = request(&mut rng, destination, protocol, &data);
        r.source = Address::V6(0);
        refused(&mut e, &r);
        r.initializing = true;
        send(&mut e, &r);
        let packets = frames(&mut e);
        assert_eq!(packets.len(), 1);
        assert_eq!(&packets[0][8..24], &[0u8; 16]);
        assert_eq!(&packets[0][24..40], &destination);
        assert_eq!(packets[0][6], protocol);
        assert_eq!(&packets[0][40..], &data[..]);
        assert!(e.take_received().is_none());
    }
}

#[test]
fn echo_replies_preserve_jumbo_data_whole_and_large_data_across_fragments() {
    let mut rng = Rng(0x6563_686f_7365_6e64);
    for case in 0..80 {
        let source = peer(&mut rng);
        for large in [false, true] {
            let length = if large {
                if case == 0 {
                    65536
                } else {
                    65536 + rng.below(100_000) as usize
                }
            } else if case == 0 {
                65535
            } else {
                1501 + rng.below(60_000) as usize
            };
            let data = rng.bytes(length - 8);
            let echo = etherparse::IcmpEchoHeader {
                id: rng.next() as u16,
                seq: rng.next() as u16,
            };
            let icmp = etherparse::Icmpv6Header::with_checksum(
                Icmpv6Type::EchoRequest(echo),
                source,
                HOST6,
                &data,
            )
            .unwrap();
            let mut body = icmp.to_bytes().to_vec();
            body.extend_from_slice(&data);
            let mut incoming = if large {
                let mut hbh = std::vec![58, 0, 194, 4];
                hbh.extend_from_slice(&((length + 8) as u32).to_be_bytes());
                hbh.extend_from_slice(&body);
                let mut p = ipv6_packet(source, IpNumber(0), &hbh);
                p[4..6].fill(0);
                p
            } else {
                ipv6_packet(source, IpNumber(58), &body)
            };
            incoming[7] = 1 + rng.below(255) as u8;
            let mut cfg = config();
            cfg.mtu6 = if large {
                (length + 48) as u32
            } else {
                1280 + rng.below(221) as u32
            };
            cfg.emtu6 = cfg.emtu6.max(cfg.mtu6);
            cfg.default_hop_limit = rng.next() as u8;
            cfg.discover6 = true;
            let mtu = cfg.mtu6 as usize;
            let mut e = Engine::new(cfg, 0).unwrap();
            step(&mut e, Message::Packet6(buf(incoming), false));
            assert!(e.take_received().is_none());
            assert_eq!(e.icmp.len(), 1);
            assert_eq!(recount(&mut e), e.storage());
            assert!(e.emit_icmp());
            assert_eq!(recount(&mut e), e.storage());
            let packets = frames(&mut e);
            let reply_header = etherparse::Icmpv6Header::with_checksum(
                Icmpv6Type::EchoReply(echo),
                HOST6,
                source,
                &data,
            )
            .unwrap();
            let mut expected = reply_header.to_bytes().to_vec();
            expected.extend_from_slice(&data);
            let mut r = request(&mut rng, source, 58, &expected);
            r.tos = 0;
            r.hop_limit = None;
            let reply = if large {
                assert_eq!(packets.len(), 1);
                header(&packets[0], &r, e.hop_limit);
                assert!(packets[0].len() <= mtu);
                assert_eq!(&packets[0][40..44], &[58, 0, 194, 4]);
                let (next, upper) = jumbo(&packets[0]);
                assert_eq!(next, 58);
                upper.to_vec()
            } else {
                fragments(&packets, &r, e.hop_limit, mtu).1
            };
            let parsed = Icmpv6Slice::from_slice(&reply).unwrap();
            assert!(parsed.is_checksum_valid(HOST6, source));
            assert_eq!(parsed.type_u8(), 129);
            assert_eq!(parsed.code_u8(), 0);
            assert_eq!(&reply[4..8], &body[4..8]);
            assert_eq!(parsed.payload(), data);
            assert_eq!(reply, expected);
            let mut rx = receiver(source);
            for p in packets.into_iter().rev() {
                step(&mut rx, Message::Packet6(buf(p), false));
            }
            let output = rx.take_received();
            assert_eq!(recount(&mut rx), rx.storage());
            match output {
                Some(Output::IcmpUser(c)) => {
                    assert_eq!(c.source, r.source);
                    assert_eq!(c.destination, r.destination);
                    assert_eq!(c.bytes.bytes(), expected);
                    assert_eq!(c.fragment_header, !large);
                }
                _ => panic!("no complete Echo Reply for the user"),
            }
            assert!(rx.take_received().is_none());
            assert!(rx.slots.is_empty());
            assert!(rx.fragments.is_empty());
            assert_eq!(recount(&mut rx), rx.storage());
            assert_eq!(rx.storage(), 0);
            assert!(!e.emit_icmp());
            assert_eq!(recount(&mut e), e.storage());
            assert!(e.take_received().is_none());
        }
    }
}

/// A Path MTU probe is a packet of exactly the probe's size on the wire
/// (`IpSpec.ProbeSendable`; RFC 8201 4). Past 65,535 octets of payload the
/// Jumbo header the send inserts is part of that size (RFC 2675 2-3), and a
/// request that brings its own Jumbo option goes as it is. A request of the
/// size without the inserted header is refused.
#[test]
fn ipv6_probes_are_their_size_on_the_wire_with_or_without_a_jumbo_header() {
    let mut rng = Rng(0x7072_6f62_656a_756d);
    for case in 0..30 {
        let destination = peer(&mut rng);
        let mut cfg = config();
        cfg.discover6 = true;
        cfg.mtu6 = 200_000;
        cfg.emtu6 = cfg.mtu6;
        let mut e = Engine::new(cfg, 0).unwrap();
        // A Packet Too Big about a sent packet lowers the path to 1500, and
        // five minutes later the path may be probed (RFC 8201 4).
        let data = rng.bytes(100);
        let r = request(&mut rng, destination, 17, &data);
        send(&mut e, &r);
        let sent = frames(&mut e);
        assert_eq!(sent.len(), 1);
        let mut too_big = Vec::new();
        PacketBuilder::ipv6(destination, HOST6, 64)
            .icmpv6(Icmpv6Type::PacketTooBig { mtu: 1500 })
            .write(&mut too_big, &sent[0])
            .unwrap();
        step(&mut e, Message::Packet6(buf(too_big), false));
        while e.take_received().is_some() {}
        assert_eq!(e.paths.len(), 1);
        assert_eq!(e.paths.get(0).unwrap().mtu, 1500);
        step(&mut e, Message::Tick(300_000));

        let jumbo_mtu = 65_584 + rng.below(100_000) as u32;
        let (mtu, protocol, data, wrong) = match case % 3 {
            0 => {
                let n = jumbo_mtu as usize - 48;
                (jumbo_mtu, 17, rng.bytes(n), rng.bytes(n + 8))
            }
            1 => {
                let n = jumbo_mtu as usize - 40;
                let mut data = std::vec![17, 0, 194, 4];
                data.extend_from_slice(&(n as u32).to_be_bytes());
                data.extend_from_slice(&rng.bytes(n - 8));
                let mut wrong = data.clone();
                wrong.pop();
                (jumbo_mtu, 0, data, wrong)
            }
            _ => {
                let mtu = 1501 + rng.below(8000) as u32;
                let n = mtu as usize - 40;
                (mtu, 17, rng.bytes(n), rng.bytes(n - 1))
            }
        };
        let paths = e.paths.len();
        let bad = request(&mut rng, destination, protocol, &wrong);
        step(&mut e, Message::Probe(bad, mtu));
        assert!(matches!(e.take_received(), Some(Output::Refused(_))));
        assert!(frames(&mut e).is_empty());
        assert_eq!(e.paths.len(), paths);
        assert_eq!(e.paths.get(0).unwrap().last_probe, None);

        let r = request(&mut rng, destination, protocol, &data);
        step(&mut e, Message::Probe(copy(&r), mtu));
        assert!(e.take_received().is_none());
        let packets = frames(&mut e);
        assert_eq!(packets.len(), 1);
        let p = &packets[0];
        assert_eq!(p.len(), mtu as usize);
        header(p, &r, e.hop_limit);
        match case % 3 {
            0 => {
                assert_eq!(&p[40..44], &[17, 0, 194, 4]);
                assert_eq!(jumbo(p), (17, &data[..]));
            }
            1 => {
                assert_eq!(&p[40..], &data[..]);
                assert_eq!(jumbo(p), (17, &data[8..]));
            }
            _ => {
                assert_eq!(p[6], 17);
                assert_eq!(&p[4..6], &(data.len() as u16).to_be_bytes());
                assert_eq!(&p[40..], &data[..]);
            }
        }
        let path = *e.paths.get(e.paths.len() - 1).unwrap();
        assert_eq!(path.mtu, 1500);
        assert_eq!(path.last_probe, Some(300_000));
        assert_eq!(path.probe_mtu, Some(mtu));
    }
}

/// RFC 2675 2-3 at the send boundary: a request's own Jumbo option must be
/// one a sender may write (four octets, at 4n+2, only one), a short payload
/// carries none (its Payload Length is not zero), and no Jumbo packet has
/// a Fragment header, inserted Jumbo header or not.
#[test]
fn invalid_jumbo_options_and_fragment_headers_under_jumbo_are_refused() {
    let mut rng = Rng(0x6a75_6d62_7265_6675);
    for _ in 0..40 {
        let destination = peer(&mut rng);
        let length = 65536 + rng.below(20_000) as usize;
        let mut cfg = config();
        cfg.mtu6 = (48 + length) as u32;
        cfg.emtu6 = cfg.mtu6;
        cfg.discover6 = true;
        let mut e = Engine::new(cfg, 0).unwrap();
        // A valid supplied header: Jumbo at offset 2 of eight octets.
        let mut good = std::vec![17, 0, 194, 4];
        good.extend_from_slice(&(length as u32).to_be_bytes());
        good.extend_from_slice(&rng.bytes(length - 8));
        let r = request(&mut rng, destination, 0, &good);
        send(&mut e, &r);
        assert_eq!(frames(&mut e).len(), 1);
        // Misaligned: PadN of one octet first puts the option at 4n+1.
        let mut misaligned = std::vec![17, 1, 1, 1, 0, 194, 4];
        misaligned.extend_from_slice(&(length as u32).to_be_bytes());
        misaligned.extend_from_slice(&[0; 5]);
        misaligned.extend_from_slice(&rng.bytes(length - 16));
        refused(&mut e, &request(&mut rng, destination, 0, &misaligned));
        // Opt Data Len 6, the length in its first four octets.
        let mut wide = std::vec![17, 1, 194, 6];
        wide.extend_from_slice(&(length as u32).to_be_bytes());
        wide.extend_from_slice(&[0; 8]);
        wide.extend_from_slice(&rng.bytes(length - 16));
        refused(&mut e, &request(&mut rng, destination, 0, &wide));
        // Two Jumbo options, both naming the length.
        let mut twice = std::vec![17, 1, 194, 4];
        twice.extend_from_slice(&(length as u32).to_be_bytes());
        twice.extend_from_slice(&[0, 0, 194, 4]);
        twice.extend_from_slice(&(length as u32).to_be_bytes());
        twice.extend_from_slice(&rng.bytes(length - 16));
        refused(&mut e, &request(&mut rng, destination, 0, &twice));
        // A Fragment header after the request's own Jumbo header.
        let mut fragment = good.clone();
        fragment[0] = 44;
        refused(&mut e, &request(&mut rng, destination, 0, &fragment));
        // A Fragment header first, under an inserted Jumbo header.
        let data = rng.bytes(length);
        refused(&mut e, &request(&mut rng, destination, 44, &data));
        // A Destination Options header, then a Fragment header.
        let mut chained = std::vec![44, 0, 1, 4, 0, 0, 0, 0];
        chained.extend_from_slice(&rng.bytes(length - 8));
        refused(&mut e, &request(&mut rng, destination, 60, &chained));
        // A short payload with a Jumbo option.
        let short_length = 8 + rng.below(1000) as usize;
        let mut short = std::vec![17, 0, 194, 4];
        short.extend_from_slice(&(short_length as u32).to_be_bytes());
        short.extend_from_slice(&rng.bytes(short_length - 8));
        refused(&mut e, &request(&mut rng, destination, 0, &short));
        // The same short payload with the option made PadN is sent.
        short[2] = 1;
        let r = request(&mut rng, destination, 0, &short);
        send(&mut e, &r);
        assert_eq!(frames(&mut e).len(), 1);
        assert!(e.take_received().is_none());
        assert_eq!(recount(&mut e), e.storage());
    }
}

/// RFC 8200 4.5: the fewest fragments. At EMTU_S 1,285 a fragment that is
/// not the last carries 1,232 octets and the last up to 1,237, so 2,465
/// octets go in two. With one free row in the transmit queue the send
/// waits, changing nothing; with two it goes.
#[test]
fn fragments_are_as_few_as_the_path_allows_and_a_send_waits_for_its_rows() {
    let mut rng = Rng(0x726f_7773_6672_6167);
    for _ in 0..20 {
        let destination = peer(&mut rng);
        let mut cfg = config();
        cfg.mtu6 = 1285;
        cfg.discover6 = true;
        let mut e = Engine::new(cfg, 0).unwrap();
        let mut data = rng.bytes(2465);
        data[4..6].copy_from_slice(&2465u16.to_be_bytes());
        let r = request(&mut rng, destination, 17, &data);
        // Fill all but one row of the queue with small sends.
        for _ in 0..63 {
            let small = rng.bytes(8);
            send(&mut e, &request(&mut rng, destination, 17, &small));
        }
        let before = e.storage();
        assert!(!e.step(Message::Send(copy(&r))));
        assert_eq!(e.storage(), before);
        assert!(e.take_received().is_none());
        assert_eq!(recount(&mut e), e.storage());
        assert!(e.take_transmitted().is_some());
        send(&mut e, &r);
        assert!(e.take_received().is_none());
        let packets = frames(&mut e);
        assert_eq!(packets.len(), 64);
        let sent = &packets[62..];
        assert_eq!(sent[0].len(), 48 + 1232);
        assert_eq!(sent[1].len(), 48 + 1233);
        fragments(sent, &r, e.hop_limit, 1285);
        let mut rx = receiver(destination);
        for p in sent {
            step(&mut rx, Message::Packet6(buf(p.clone()), false));
        }
        delivery(&mut rx, &r);
    }
}

/// RFC 8201 1: "Nodes not implementing Path MTU Discovery must use the IPv6
/// minimum link MTU ... as the maximum packet size." With discovery off a
/// packet of 1280 octets goes whole and one of 1281 goes in fragments of at
/// most 1280, on a link with a larger MTU and to a destination on that link
/// (link-local) as to any other. With discovery on the same 1281 octets go
/// whole.
#[test]
fn without_discovery_no_packet_passes_the_minimum_link_mtu() {
    let mut rng = Rng(0x6d69_6e6d_7475_3132);
    for case in 0..40 {
        let mut destination = peer(&mut rng);
        if case % 2 == 0 {
            // fe80::/10: on-link without Neighbor Discovery's word.
            destination[0] = 0xfe;
            destination[1] = 0x80;
        }
        for discover in [false, true] {
            let mut cfg = config();
            cfg.mtu6 = 1281 + rng.below(8000) as u32;
            cfg.discover6 = discover;
            let mut e = Engine::new(cfg, 0).unwrap();
            let fits = rng.bytes(1240);
            send(&mut e, &request(&mut rng, destination, 253, &fits));
            let packets = frames(&mut e);
            assert_eq!(packets.len(), 1);
            assert_eq!(packets[0].len(), 1280);
            let over = rng.bytes(1241);
            send(&mut e, &request(&mut rng, destination, 253, &over));
            let packets = frames(&mut e);
            if discover {
                assert_eq!(packets.len(), 1);
                assert_eq!(packets[0].len(), 1281);
            } else {
                assert_eq!(packets.len(), 2);
                for p in &packets {
                    assert!(p.len() <= 1280);
                    assert_eq!(p[6], 44);
                }
            }
        }
    }
}

/// RFC 8200 4.5: a request's Per-Fragment headers (through the last
/// Routing header, else the Hop-by-Hop header) repeat in every fragment
/// before the Fragment header, the last one's Next Header 44 and the
/// Fragment header naming what it named; the headers after them and the
/// upper-layer header go in the first fragment. A receiver reassembles the
/// packet and delivers the upper-layer data.
#[test]
fn per_fragment_headers_repeat_before_the_fragment_header() {
    let mut rng = Rng(0x7065_7266_7261_676d);
    for case in 0..60 {
        let destination = peer(&mut rng);
        let mut cfg = config();
        cfg.mtu6 = 1280 + rng.below(1000) as u32;
        cfg.id_seed.copy_from_slice(&rng.bytes(32));
        let mtu = cfg.mtu6 as usize;
        let extra = rng.below(4000) as usize;
        let upper = rng.bytes(mtu + extra);
        // In turn: Hop-by-Hop; Destination Options then Routing; Hop-by-Hop,
        // Routing, then Destination Options (fragmentable).
        let (protocol, headers, prefix, field) = match case % 3 {
            0 => (0, std::vec![17, 0, 1, 4, 0, 0, 0, 0], 8, 0),
            1 => (
                60,
                std::vec![43, 0, 1, 4, 0, 0, 0, 0, 17, 0, 0, 0, 0, 0, 0, 0],
                16,
                8,
            ),
            _ => (
                0,
                std::vec![
                    43, 0, 1, 4, 0, 0, 0, 0, 60, 0, 0, 0, 0, 0, 0, 0, 17, 0, 1, 4, 0, 0, 0, 0,
                ],
                16,
                8,
            ),
        };
        let mut data = headers.clone();
        data.extend_from_slice(&upper);
        let r = request(&mut rng, destination, protocol, &data);
        let mut e = Engine::new(cfg, 0).unwrap();
        send(&mut e, &r);
        assert!(e.take_received().is_none());
        let mut packets = frames(&mut e);
        assert!(packets.len() > 1);
        let id = u32::from_be_bytes(packets[0][44 + prefix..48 + prefix].try_into().unwrap());
        let mut carried = Vec::new();
        for (i, p) in packets.iter().enumerate() {
            assert!(p.len() <= mtu);
            header(p, &r, e.hop_limit);
            assert_eq!(p[6], protocol);
            assert_eq!(u16::from_be_bytes([p[4], p[5]]) as usize, p.len() - 40);
            let mut expected = headers[..prefix].to_vec();
            expected[field] = 44;
            assert_eq!(&p[40..40 + prefix], &expected[..]);
            let f = 40 + prefix;
            assert_eq!(p[f], headers[field]);
            let flags = u16::from_be_bytes([p[f + 2], p[f + 3]]);
            assert_eq!((flags >> 3) as usize * 8, carried.len());
            assert_eq!(flags & 1 != 0, i + 1 < packets.len());
            assert_eq!(u32::from_be_bytes(p[f + 4..f + 8].try_into().unwrap()), id);
            if flags & 1 != 0 {
                assert_eq!((p.len() - f - 8) % 8, 0);
            }
            carried.extend_from_slice(&p[f + 8..]);
        }
        assert_eq!(&carried[..], &data[prefix..]);
        for end in (1..packets.len()).rev() {
            packets.swap(end, rng.below((end + 1) as u64) as usize);
        }
        let mut rx = receiver(destination);
        for p in packets {
            step(&mut rx, Message::Packet6(buf(p), false));
        }
        let whole = request(&mut rng, destination, 17, &upper);
        delivery(&mut rx, &whole);
        assert_eq!(recount(&mut e), e.storage());
    }
}

/// RFC 6980 5: no fragments for a Neighbor Discovery message or a
/// Certification Path Solicitation, behind extension headers or not;
/// a Certification Path Advertisement (149) may go in fragments. A request
/// with a Fragment header of its own is not fragmented again.
#[test]
fn neighbor_discovery_behind_extension_headers_and_own_fragment_headers_are_refused() {
    let mut rng = Rng(0x6e64_6672_6167_6d73);
    for case in 0..40 {
        let destination = peer(&mut rng);
        let mut cfg = config();
        cfg.mtu6 = 1280;
        let mut e = Engine::new(cfg, 0).unwrap();
        let length = 1300 + rng.below(2000) as usize;
        let kind = [133, 134, 135, 136, 137, 148][case % 6];
        let mut message = rng.bytes(length);
        message[0] = kind;
        refused(&mut e, &request(&mut rng, destination, 58, &message));
        let mut hidden = std::vec![58, 0, 1, 4, 0, 0, 0, 0];
        hidden.extend_from_slice(&message);
        refused(&mut e, &request(&mut rng, destination, 60, &hidden));
        let mut own = std::vec![17, 0, 0, 0, 0, 0, 0, 1];
        own.extend_from_slice(&rng.bytes(length));
        refused(&mut e, &request(&mut rng, destination, 44, &own));
        message[0] = 149;
        send(&mut e, &request(&mut rng, destination, 58, &message));
        assert!(frames(&mut e).len() > 1);
        assert!(e.take_received().is_none());
        assert_eq!(recount(&mut e), e.storage());
    }
}
