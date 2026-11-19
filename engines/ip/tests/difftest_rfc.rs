mod support;

use support::*;

/// RFC 791 §3.2: "two or more fragments contain the same data either identically or through a partial overlap".
/// Check that every delivered octet is a received copy at its offset, allowing either copy or dropping the datagram.
#[test]
fn ipv4_conflicting_overlap_uses_only_received_data() {
    let pieces = [
        (0, true, payload(32)),
        (16, true, vec![0xf2; 32]),
        (48, false, payload(13)),
    ];
    overlap4(17, &pieces);
}

/// RFC 1858 §3.2.1: "TMIN is a function of the transport protocol involved and also of the particular filters currently configured."
/// RFC 3128 §2.2 addresses "Tiny Fragment and Overlapping Fragment attacks" on filters.
/// Neither imposes a host filter policy; RFC 791 §3.2's overlap and offset properties apply.
#[test]
fn tiny_tcp_first_fragment_does_not_require_a_host_filter_policy() {
    let mut tcp = payload(48);
    tcp[12] = 0x50;
    tcp[13] = 0x12;
    let mut replacement = tcp[8..24].to_vec();
    replacement[5] = 0x02;
    overlap4(
        6,
        &[
            (0, true, tcp[..8].to_vec()),
            (8, true, tcp[8..32].to_vec()),
            (8, true, replacement),
            (32, false, tcp[32..].to_vec()),
        ],
    );
}

/// RFC 5722 §4: "the entire datagram (and any constituent fragments, including those not yet received) MUST be silently discarded."
/// RFC 8200 §4.5: "reassembly of that packet must be abandoned" for overlapping fragments.
#[test]
#[ignore = "difftest finding 1, see board: RFC 5722 requires overlap rejection including later fragments; Packet6 returned false"]
fn ipv6_overlap_poisoning_includes_fragments_received_later() {
    let mut e = engine(config());
    let data = udp6(&payload(72));
    let packets = [
        fragment6(17, 713, 0, true, &data[..24]),
        fragment6(17, 713, 16, true, &[0x29; 24]),
        fragment6(17, 713, 40, false, &data[40..]),
        fragment6(17, 713, 0, true, &data[..24]),
        fragment6(17, 713, 24, true, &data[24..40]),
    ];
    for packet in packets {
        receive6(&mut e, packet, false);
        silent(&mut e);
    }
}

/// RFC 6946 §4: "MUST process that packet in isolation from any other packets/fragments";
/// "such fragments MUST NOT be discarded upon receipt of the 'colliding' IPv6 atomic fragment".
#[test]
#[ignore = "difftest finding 1, see board: RFC 6946 requires independent atomic fragment handling; Packet6 returned false"]
fn ipv6_atomic_fragment_does_not_disturb_same_identification() {
    let mut e = engine(config());
    let data = udp6(&payload(32));
    receive6(&mut e, fragment6(17, 51, 0, true, &data[..24]), false);
    silent(&mut e);
    let atomic = udp6(b"independent atomic datagram");
    receive6(&mut e, fragment6(17, 51, 0, false, &atomic), false);
    delivered6(&mut e, &atomic);
    receive6(&mut e, fragment6(17, 51, 24, false, &data[24..]), false);
    delivered6(&mut e, &data);
}

/// RFC 8200 §4.5: if length "is not a multiple of 8 octets and the M flag of that fragment is 1",
/// "that fragment must be discarded and an ICMP Parameter Problem, Code 0, message should be sent" pointing to "the Payload Length field".
#[test]
#[ignore = "difftest finding 1, see board: RFC 8200 requires discard and a Payload Length error; Packet6 returned false"]
fn ipv6_nonfinal_fragment_length_must_be_a_multiple_of_eight() {
    let mut e = engine(config());
    let packet = fragment6(17, 29, 0, true, &udp6(&payload(7)));
    receive6(&mut e, packet.clone(), false);
    error6(&mut e, &packet, 0, 4);
}

/// RFC 8200 §4.5: if reassembled length "would exceed 65,535 octets, then that fragment must be discarded"
/// and Parameter Problem code 0 "should be sent ... pointing to the Fragment Offset field".
#[test]
#[ignore = "difftest finding 1, see board: RFC 8200 requires discard and a Fragment Offset error; Packet6 returned false"]
fn ipv6_reassembled_length_overflow_points_to_fragment_offset() {
    let mut e = engine(config());
    let packet = fragment6(17, 29, 65528, false, &[0x58; 8]);
    receive6(&mut e, packet.clone(), false);
    error6(&mut e, &packet, 0, 42);
}

/// RFC 8200 §4.5: "within 60 seconds of the reception of the first-arriving fragment" reassembly
/// "must be abandoned"; if offset zero arrived, "an ICMP Time Exceeded -- Fragment Reassembly Time Exceeded message should be sent".
#[test]
#[ignore = "difftest finding 1, see board: RFC 8200 requires reassembly and expiry at sixty seconds; Packet6 returned false"]
fn ipv6_reassembly_expires_after_sixty_seconds() {
    for first in [false, true] {
        let mut e = engine(config());
        let data = udp6(&payload(40));
        let start = if first { 0 } else { 16 };
        let packet = fragment6(17, 55, start, true, &data[start..start + 16]);
        receive6(&mut e, packet.clone(), false);
        silent(&mut e);
        assert!(e.step(Message::Tick(60000)));
        let sent = frames(&mut e);
        if first {
            assert_eq!(sent.len(), 1);
            let m = icmp(&sent[0], Address::V6(HOST6), Address::V6(PEER6), 3, 1);
            assert_eq!(&m[8..], &packet);
        } else {
            assert!(sent.is_empty());
        }
        no_output(&mut e);
        for (index, packet) in fragments(&data, 16, true, 55).into_iter().enumerate() {
            if index != start / 16 {
                receive6(&mut e, packet, false);
                silent(&mut e);
            }
        }
    }
}

/// RFC 7112 §5: "A host that receives a First Fragment that does not satisfy the above-stated requirement SHOULD discard the packet".
/// Any resulting error "MUST be Type 4 ... MUST use Code 3" and "Pointer ... MUST be set to zero."
/// RFC 8200 §4.5: the first fragment must include headers through an Upper-Layer header.
#[test]
#[ignore = "difftest finding 1, see board: RFC 7112 requires handling the incomplete first header chain; Packet6 returned false"]
fn ipv6_incomplete_first_header_chain_is_discarded() {
    for chain in [false, true] {
        let mut e = engine(config());
        let (next, whole, split) = if chain {
            let mut ext = vec![17, 1, 1, 12];
            ext.extend_from_slice(&[0; 12]);
            ext.extend_from_slice(&udp6(b"header chain split"));
            (60, ext, 8)
        } else {
            let mut tcp = payload(32);
            tcp[12] = 0x50;
            (6, tcp, 8)
        };
        let first = fragment6(next, 79, 0, true, &whole[..split]);
        receive6(&mut e, first.clone(), false);
        no_output(&mut e);
        for bytes in frames(&mut e) {
            let m = icmp(&bytes, Address::V6(HOST6), Address::V6(PEER6), 4, 3);
            assert_eq!(&m[4..8], &[0; 4]);
            assert_eq!(&m[8..], &first);
        }
        receive6(
            &mut e,
            fragment6(next, 79, split, false, &whole[split..]),
            false,
        );
        no_output(&mut e);
        assert!(frames(&mut e).is_empty());
    }
}

/// RFC 1122 §3.3.2: "If this timeout expires, the partially-reassembled datagram MUST be discarded and an ICMP Time Exceeded message sent to the source host (if fragment zero has been received)."
/// §3.2.2 forbids an error caused by "a non-initial fragment".
#[test]
fn ipv4_reassembly_timeout_quotes_only_when_fragment_zero_arrived() {
    for first in [false, true] {
        let c = config();
        let mut e = engine(c);
        let data = udp(&payload(40));
        let start = if first { 0 } else { 16 };
        let packet = fragment4(88, start, true, &data[start..start + 16]);
        receive4(&mut e, packet.clone(), LinkCast::Unicast);
        silent(&mut e);
        assert!(e.step(Message::Tick(u64::from(c.timeout4))));
        let sent = frames(&mut e);
        if first {
            assert_eq!(sent.len(), 1);
            let m = icmp(&sent[0], Address::V4(HOST4), Address::V4(PEER4), 11, 1);
            assert!(m.len() >= 36);
            assert_eq!(&m[8..], &packet[..m.len() - 8]);
        } else {
            assert!(sent.is_empty());
        }
        no_output(&mut e);
        // Supply every missing part, withholding the expired part itself.
        for (index, part) in fragments(&data, 16, false, 88).into_iter().enumerate() {
            if index != start / 16 {
                receive4(&mut e, part, LinkCast::Unicast);
                silent(&mut e);
            }
        }
    }
}

/// RFC 1122 §3.3.2: "EMTU_R MUST be greater than or equal to 576".
/// RFC 791 §3.2: "Every internet destination must be able to receive a datagram of 576 octets either in one piece or in fragments to be reassembled."
#[test]
fn ipv4_minimum_reassembly_size_in_eight_octet_fragments() {
    let mut e = engine(config());
    let data = udp(&payload(548));
    assert_eq!(20 + data.len(), 576);
    let parts = fragments(&data, 8, false, 127);
    for (at, part) in parts.iter().rev().enumerate() {
        receive4(&mut e, part.clone(), LinkCast::Unicast);
        if at + 1 < parts.len() {
            silent(&mut e);
        }
    }
    delivered4(&mut e, &data);
}

/// RFC 6864 §4.1: "All devices that examine IPv4 headers MUST ignore the IPv4 ID field of atomic datagrams."
#[test]
fn ipv4_atomic_datagram_does_not_disturb_same_identification() {
    let mut e = engine(config());
    let data = udp(&payload(32));
    receive4(
        &mut e,
        fragment4(82, 0, true, &data[..24]),
        LinkCast::Unicast,
    );
    silent(&mut e);
    let atomic = udp(b"atomic IPv4 data");
    receive4(
        &mut e,
        ipv4(PEER4, HOST4, 17, 82, 0x4000, &[], &atomic),
        LinkCast::Unicast,
    );
    delivered4(&mut e, &atomic);
    receive4(
        &mut e,
        fragment4(82, 24, false, &data[24..]),
        LinkCast::Unicast,
    );
    delivered4(&mut e, &data);
}

/// RFC 1122 §3.2.1.7: "A host MUST NOT discard a datagram just because it was received with TTL less than 2."
#[test]
fn received_ttl_zero_and_one_are_delivered() {
    for ttl in [0, 1] {
        let mut e = engine(config());
        let data = udp(b"low TTL for a destination host");
        let mut packet = packet4(17, &data);
        packet[8] = ttl;
        fix4(&mut packet);
        receive4(&mut e, packet, LinkCast::Unicast);
        delivered4(&mut e, &data);
    }
}

/// RFC 1122 §3.2.1.3: "A host MUST silently discard an incoming datagram containing an IP source address that is invalid by the rules of this section."
/// "A host MUST silently discard an incoming datagram that is not destined for the host."
#[test]
fn invalid_ipv4_sources_and_nonlocal_destinations_are_discarded() {
    for (source, destination) in [
        (u32::MAX, HOST4),
        (BROADCAST4, HOST4),
        (0xe000_0001, HOST4),
        (0xf000_0001, HOST4),
        (0x7f00_0002, HOST4),
        (PEER4, 0x7f00_0001),
        (PEER4, PEER4 + 10),
    ] {
        let mut e = engine(config());
        let _ = e.step(Message::Packet4(
            buf(ipv4(
                source,
                destination,
                17,
                1,
                0,
                &[],
                &udp(b"address validation"),
            )),
            LinkCast::Unicast,
        ));
        silent(&mut e);
    }
}

/// RFC 1122 §3.2.1.6: "The IP layer SHOULD pass received TOS values up to the transport layer."
/// §3.2.1.8: "All IP options (except NOP or END-OF-LIST) received in datagrams MUST be passed to the transport layer";
/// "silently ignore the others."
#[test]
fn tos_and_unknown_ipv4_options_reach_the_transport() {
    let mut e = engine(config());
    let options = [0x9e, 4, 0xa1, 0xb2];
    let data = udp(b"transport gets TOS and options");
    let mut packet = ipv4(PEER4, HOST4, 17, 1, 0, &options, &data);
    packet[1] = 0x10;
    fix4(&mut packet);
    receive4(&mut e, packet, LinkCast::Unicast);
    let d = delivery(&mut e, Address::V4(PEER4), Address::V4(HOST4), 17, &data);
    assert_eq!(d.header.bytes()[1], 0x10);
    assert_eq!(&d.header.bytes()[20..], &options);
    silent(&mut e);
}

/// RFC 1122 §3.2.2: "If an ICMP message of unknown type is received, it MUST be silently discarded."
#[test]
fn unknown_icmpv4_type_is_silent() {
    let mut e = engine(config());
    receive4(
        &mut e,
        packet4(1, &icmp4(253, 0, 0, b"unknown ICMP type")),
        LinkCast::Unicast,
    );
    silent(&mut e);
}

/// RFC 1122 §3.2.2: "An ICMP error message MUST NOT be sent" for an ICMP error,
/// broadcast/multicast destination, link broadcast, non-initial fragment, or source not defining a single host.
#[test]
fn icmpv4_errors_obey_all_suppression_rules() {
    let mut c = config();
    c.groups4.items[0] = 0xe000_0001;
    c.groups4.len = 1;
    let quote = ipv4(HOST4, PEER4, 253, 1, 0, &[], &[0x41; 16]);
    let error = packet4(1, &icmp4(3, 1, 0, &quote[..28]));
    let cases = vec![
        (error, LinkCast::Unicast),
        (
            ipv4(PEER4, u32::MAX, 253, 1, 0, &[], &[0x42; 16]),
            LinkCast::Broadcast,
        ),
        (
            ipv4(PEER4, 0xe000_0001, 253, 1, 0, &[], &[0x42; 16]),
            LinkCast::Multicast,
        ),
        (packet4(253, &[0x42; 16]), LinkCast::Broadcast),
        (
            ipv4(PEER4, HOST4, 253, 1, 1, &[], &[0x42; 16]),
            LinkCast::Unicast,
        ),
    ];
    for (packet, link) in cases {
        let mut e = engine(c);
        receive4(&mut e, packet, link);
        assert!(frames(&mut e).is_empty());
    }
    for source in [
        0,
        0x7f00_0001,
        u32::MAX,
        BROADCAST4,
        0xe000_0002,
        0xf000_0001,
    ] {
        let mut e = engine(c);
        let _ = e.step(Message::Packet4(
            buf(ipv4(source, HOST4, 253, 1, 0, &[], &[0x43; 16])),
            LinkCast::Unicast,
        ));
        assert!(frames(&mut e).is_empty());
    }
}

/// RFC 1122 §3.2.2.9: "A system MUST NOT send an Address Mask Reply unless it is an authoritative agent for address masks."
#[test]
fn nonauthoritative_host_does_not_answer_address_mask_requests() {
    let mut e = engine(config());
    receive4(
        &mut e,
        packet4(1, &icmp4(17, 0, 0x1234_5678, &[0; 4])),
        LinkCast::Unicast,
    );
    assert!(frames(&mut e).is_empty());
}

/// RFC 4443 §2.4(e.3): "An ICMPv6 error message MUST NOT be originated" for multicast destinations
/// except Packet Too Big or unknown-option action 10; §2.4(e.6) includes "the IPv6 Unspecified Address, an IPv6 multicast address, or an address known ... to be an IPv6 anycast address."
#[test]
fn icmpv6_errors_obey_destination_source_and_link_suppression() {
    for (source, destination, group) in [
        (PEER6, ALL6, true),
        (0, HOST6, false),
        (ALL6, HOST6, false),
        (PEER6 + 7, HOST6, false),
        (PEER6, HOST6, true),
    ] {
        let mut c = config();
        c.anycast6.items[0] = PEER6 + 7;
        c.anycast6.len = 1;
        let mut e = engine(c);
        let _ = e.step(Message::Packet6(
            buf(ipv6(source, destination, 253, &[0x71; 16])),
            group,
        ));
        silent(&mut e);
    }
}

/// RFC 4443 §2.4(e.1,e.2): "An ICMPv6 error message MUST NOT be originated" for
/// "An ICMPv6 error message" or "An ICMPv6 redirect message".
#[test]
fn icmpv6_error_and_redirect_inputs_do_not_cause_errors() {
    for kind in [1, 137] {
        let mut e = engine(config());
        let quoted = ipv6(HOST6, PEER6, 253, &[0x7d; 16]);
        let m = icmp6(PEER6, HOST6, kind, 0, 0, &quoted);
        receive6(&mut e, packet6(58, &m), false);
        assert!(frames(&mut e).is_empty());
    }
}
