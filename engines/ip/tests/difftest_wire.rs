mod support;

use support::*;

/// smoltcp src/wire/ipv4.rs:801,834,848,855; RFC 1122 §3.2.1.1:
/// "A datagram whose version number is not 4 MUST be silently discarded."
/// §3.2.1.2: "silently discard every datagram that has a bad checksum."
/// RFC 791 §3.1: "the minimum value for a correct header is 5"; Total Length includes header and data.
#[test]
fn malformed_ipv4_headers_are_silent() {
    let original = packet4(17, &udp(b"malformed header"));
    for case in 0..5 {
        let mut packet = original.clone();
        match case {
            0 => {
                packet[0] = 0x65;
                fix4(&mut packet);
            }
            1 => {
                packet[0] = 0x44;
                fix4(&mut packet);
            }
            2 => {
                packet[2..4].copy_from_slice(&19u16.to_be_bytes());
                fix4(&mut packet);
            }
            3 => {
                packet[2..4].copy_from_slice(&200u16.to_be_bytes());
                fix4(&mut packet);
            }
            4 => packet[10] ^= 1,
            _ => unreachable!(),
        }
        let mut e = engine(config());
        let _ = e.step(Message::Packet4(buf(packet), LinkCast::Unicast));
        silent(&mut e);
    }
}

/// smoltcp src/wire/ipv4.rs:785; RFC 791 §3.1:
/// "Total Length is the length of the datagram, measured in octets, including internet header and data."
#[test]
fn ipv4_link_padding_is_excluded_from_delivery() {
    let mut e = engine(config());
    let data = udp(b"payload before padding");
    let mut packet = packet4(17, &data);
    packet.extend_from_slice(&[0xd9; 41]);
    receive4(&mut e, packet, LinkCast::Unicast);
    delivered4(&mut e, &data);
}

/// smoltcp src/wire/ipv6.rs:1139,1155,1165,1175; RFC 8200 §3:
/// "Version ... Internet Protocol version number = 6."
/// "Payload Length ... Length of the IPv6 payload, i.e., the rest of the packet following this IPv6 header, in octets."
#[test]
fn malformed_ipv6_headers_are_discarded() {
    let original = packet6(17, &udp6(b"malformed header"));
    for case in 0..3 {
        let mut packet = original.clone();
        match case {
            0 => packet[0] = 0x40,
            1 => packet.truncate(39),
            2 => packet[4..6].copy_from_slice(&200u16.to_be_bytes()),
            _ => unreachable!(),
        }
        let mut e = engine(config());
        let _ = e.step(Message::Packet6(buf(packet), false));
        no_output(&mut e);
        // RFC 8200 does not specify an error for a truncated base header.
        for bytes in frames(&mut e) {
            let p = parse(&bytes);
            assert_eq!(p.protocol, 58);
            assert_eq!(p.destination, Address::V6(PEER6));
            assert_eq!(&p.payload[..2], &[4, 0]);
        }
    }
}

/// smoltcp src/wire/ipv6.rs:1123; RFC 8200 §3:
/// "Payload Length ... Length of the IPv6 payload ... in octets."
#[test]
fn ipv6_link_padding_is_excluded_from_delivery() {
    let mut e = engine(config());
    let data = udp6(b"IPv6 payload before padding");
    let mut packet = packet6(17, &data);
    packet.extend_from_slice(&[0xe1; 31]);
    receive6(&mut e, packet, false);
    delivered6(&mut e, &data);
}

/// smoltcp src/wire/icmpv4.rs:698; RFC 792, Echo or Echo Reply:
/// "The checksum is the 16-bit ones's complement of the one's complement sum of the ICMP message starting with the ICMP Type."
/// Its Echo format includes Identifier and Sequence Number, requiring eight octets.
#[test]
fn short_icmpv4_echo_has_no_reply() {
    for len in 0..8 {
        let mut e = engine(config());
        let mut short = icmp4(8, 0, 0, &[]);
        short.truncate(len);
        if len >= 4 {
            short[2..4].fill(0);
            let sum = checksum(&short);
            short[2..4].copy_from_slice(&sum.to_be_bytes());
        }
        let _ = e.step(Message::Packet4(buf(packet4(1, &short)), LinkCast::Unicast));
        no_output(&mut e);
        assert!(frames(&mut e).is_empty());
    }
}

/// smoltcp src/wire/icmpv4.rs:277; RFC 792, Echo or Echo Reply:
/// "The checksum is the 16-bit ones's complement of the one's complement sum of the ICMP message starting with the ICMP Type."
/// RFC 1122 §3.2.2 supplies no additional bad-checksum delivery rule; check that corrupt Echo is not answered.
#[test]
fn corrupt_icmpv4_echo_is_not_answered() {
    let mut e = engine(config());
    let mut echo = icmp4(8, 0, 12, b"corrupt checksum");
    echo[2] ^= 1;
    let _ = e.step(Message::Packet4(buf(packet4(1, &echo)), LinkCast::Unicast));
    assert!(frames(&mut e).is_empty());
}

/// smoltcp src/wire/icmpv6.rs:424,932; RFC 4443 §2.3:
/// "The checksum is the 16-bit one's complement of the one's complement sum of the entire ICMPv6 message" including its pseudo-header.
#[test]
fn corrupt_icmpv6_echo_is_silently_discarded() {
    let mut e = engine(config());
    let mut echo = icmp6(PEER6, HOST6, 128, 0, 12, b"corrupt checksum");
    echo[2] ^= 1;
    let _ = e.step(Message::Packet6(buf(packet6(58, &echo)), false));
    silent(&mut e);
}

/// smoltcp src/wire/icmpv6.rs:959; RFC 4443 §3.2:
/// "A node receiving this ICMPv6 message MUST notify the upper-layer process if the relevant process can be identified".
/// RFC 8201 §4: "it must reduce its estimate of the PMTU for the relevant path".
#[test]
#[ignore = "difftest finding 2, see board: RFC 4443 requires Packet Too Big notification; discovery enabled returned false"]
fn packet_too_big_is_reported_with_discovery_on_or_off() {
    for discovery in [false, true] {
        let mut c = config();
        c.discover6 = discovery;
        let mut e = engine(c);
        let destination = Address::V6(PEER6);
        let sent = sent_packet(&mut e, destination, 0, 1400);
        mtu_report(&mut e, &sent[..48], 1300);
        let mut transport = false;
        for o in outputs(&mut e) {
            match o {
                Output::TransportError(t) => {
                    transport = true;
                    assert_eq!(t.protocol, 17);
                    assert_eq!(t.quoted.bytes(), &sent[40..48]);
                    assert_eq!(t.original_header.bytes(), &sent[..40]);
                    assert_eq!(&t.control.bytes.bytes()[..2], &[2, 0]);
                }
                Output::PathMtuChanged(n) => {
                    assert_eq!((n.source, n.destination), (Address::V6(HOST6), destination));
                    assert!((1280..=1300).contains(&n.mtu));
                }
                o => panic!("unexpected {}", output_name(&o)),
            }
        }
        assert!(
            transport,
            "Packet Too Big was not reported to its transport"
        );
        if discovery {
            assert!((1280..=1300).contains(&path_mtu(&e, destination, 0)));
        }
        assert!(frames(&mut e).is_empty());
    }
}

/// smoltcp src/wire/icmpv6.rs:1028,1073; RFC 4443 §2.4(d):
/// "In cases where it is not possible to retrieve the upper-layer protocol type from the ICMPv6 message, the ICMPv6 message is silently dropped after any IPv6-layer processing."
#[test]
fn truncated_error_quotes_are_bounded_and_do_not_panic() {
    for length in [0, 1, 6, 7, 39, 40, 41, 47, 48] {
        let mut e = engine(config());
        let sent = sent_packet(&mut e, Address::V6(PEER6), 0, 1400);
        let message = icmp6(PEER6, HOST6, 2, 0, 1300, &sent[..length]);
        receive6(&mut e, packet6(58, &message), false);
        for o in outputs(&mut e) {
            match o {
                Output::TransportError(t) => {
                    assert!(length >= 7, "the quoted Next Header field is absent");
                    assert_eq!(t.protocol, 17);
                    let recovered = [t.original_header.bytes(), t.quoted.bytes()].concat();
                    assert_eq!(recovered, &sent[..length]);
                }
                Output::PathMtuChanged(n) => assert_eq!(n.destination, Address::V6(PEER6)),
                o => panic!("unexpected {}", output_name(&o)),
            }
        }
        assert!(frames(&mut e).is_empty());
    }
}

/// smoltcp src/wire/ipv6fragment.rs:218,231; RFC 6946 §4:
/// "A received atomic fragment should be 'reassembled' from the contents of that sole fragment."
#[test]
#[ignore = "difftest finding 1, see board: RFC 6946 requires processing the atomic fragment; Packet6 returned false"]
fn atomic_ipv6_fragment_is_delivered_whole() {
    let mut e = engine(config());
    let data = udp6(b"atomic IPv6 data");
    receive6(&mut e, fragment6(17, 77, 0, false, &data), false);
    delivered6(&mut e, &data);
}

/// smoltcp src/wire/ipv6fragment.rs:218,231; RFC 8200 §4.5:
/// "At the destination, fragment packets are reassembled into their original, unfragmented form".
#[test]
#[ignore = "difftest finding 1, see board: RFC 8200 requires reassembling IPv6 fragments; Packet6 returned false"]
fn two_ipv6_fragments_are_reassembled() {
    let data = udp6(b"two IPv6 pieces with a UDP header");
    for order in [[0, 1], [1, 0]] {
        let mut e = engine(config());
        let parts = fragments(&data, 24, true, 77);
        receive6(&mut e, parts[order[0]].clone(), false);
        silent(&mut e);
        receive6(&mut e, parts[order[1]].clone(), false);
        delivered6(&mut e, &data);
    }
}

/// smoltcp src/wire/ipv6hbh.rs:157, ipv6option.rs:457, ipv6ext_header.rs:260;
/// RFC 8200 §4.2: "The Pad1 option is used to insert 1 octet of padding";
/// "The PadN option is used to insert two or more octets of padding".
#[test]
#[ignore = "difftest finding 1, see board: RFC 8200 requires processing padded options headers; Packet6 returned false"]
fn pad_options_are_skipped_in_hop_and_destination_headers() {
    for next in [0, 60] {
        let mut e = engine(config());
        let data = udp6(b"after padding");
        let mut ext = vec![17, 0, 0, 1, 3, 0, 0, 0];
        ext.extend_from_slice(&data);
        receive6(&mut e, packet6(next, &ext), false);
        delivered6(&mut e, &data);
    }
}

/// smoltcp src/wire/ipv6routing.rs:569; RFC 8200 §4.4:
/// "If Segments Left is zero, the node must ignore the Routing header and proceed to process the next header".
#[test]
#[ignore = "difftest finding 1, see board: RFC 8200 requires ignoring the exhausted Routing header; Packet6 returned false"]
fn unknown_routing_type_with_no_segments_is_ignored() {
    let mut e = engine(config());
    let data = udp6(b"routing type ignored");
    let mut ext = vec![17, 0, 253, 0, 0, 0, 0, 0];
    ext.extend_from_slice(&data);
    receive6(&mut e, packet6(43, &ext), false);
    delivered6(&mut e, &data);
}

/// smoltcp src/wire/ipv6routing.rs:569; RFC 8200 §4.4:
/// "If Segments Left is non-zero, the node must discard the packet and send an ICMP Parameter Problem, Code 0" pointing to "the unrecognized Routing Type."
#[test]
#[ignore = "difftest finding 1, see board: RFC 8200 requires Routing Type Parameter Problem; Packet6 returned false"]
fn unknown_routing_type_with_segments_reports_type_pointer() {
    let mut e = engine(config());
    let mut ext = vec![17, 0, 253, 1, 0, 0, 0, 0];
    ext.extend_from_slice(&udp6(b"invalid route"));
    let packet = packet6(43, &ext);
    receive6(&mut e, packet.clone(), false);
    error6(&mut e, &packet, 0, 42);
}

/// smoltcp src/wire/ipv6option.rs:691, ipv6ext_header.rs:260; RFC 8200 §4.6:
/// "Options ... as described in Section 4.2."
/// §4.2 requires skip, silent discard, or code 2 according to the high two bits of Option Type.
#[test]
#[ignore = "difftest finding 1, see board: RFC 8200 requires Destination Options processing; Packet6 returned false"]
fn destination_options_apply_the_option_action_bits() {
    for option in [0x1e, 0x5e, 0x9e, 0xde] {
        for destination in [HOST6, ALL6] {
            let mut e = engine(config());
            let data = udp6_for(PEER6, destination, b"destination option data");
            let mut ext = vec![17, 0, option, 0, 1, 2, 0, 0];
            ext.extend_from_slice(&data);
            let packet = ipv6(PEER6, destination, 60, &ext);
            receive6(&mut e, packet.clone(), destination == ALL6);
            match option {
                0x1e => {
                    delivery(
                        &mut e,
                        Address::V6(PEER6),
                        Address::V6(destination),
                        17,
                        &data,
                    );
                    silent(&mut e);
                }
                0x9e => error6(&mut e, &packet, 2, 42),
                0xde if destination == HOST6 => error6(&mut e, &packet, 2, 42),
                _ => silent(&mut e),
            }
        }
    }
}
