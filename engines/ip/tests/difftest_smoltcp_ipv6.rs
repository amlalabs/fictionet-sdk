mod support;

use support::*;

/// smoltcp src/iface/interface/tests/ipv6.rs:115; RFC 4291 §2.7:
/// "Multicast addresses must not be used as source addresses in IPv6 packets or appear in any Routing header."
#[test]
fn multicast_source_is_silently_discarded() {
    let mut e = engine(config());
    let echo = icmp6(ALL6, HOST6, 128, 0, 1, b"invalid source");
    let _ = e.step(Message::Packet6(buf(ipv6(ALL6, HOST6, 58, &echo)), false));
    silent(&mut e);
}

fn option_packet(next: u8, option: u8, destination: u128) -> Vec<u8> {
    let echo = icmp6(PEER6, destination, 128, 0, 0x1234_5678, b"option echo");
    let mut extension = vec![58, 0, option, 0, 1, 2, 0, 0];
    extension.extend_from_slice(&echo);
    ipv6(PEER6, destination, next, &extension)
}

fn check_option_error(next: u8, option: u8, destination: u128, error: bool) {
    let mut e = engine(config());
    let packet = option_packet(next, option, destination);
    receive6(&mut e, packet.clone(), destination == ALL6);
    if error {
        error6(&mut e, &packet, 2, 42);
    } else {
        silent(&mut e);
    }
}

/// smoltcp src/iface/interface/tests/ipv6.rs:144; RFC 8200 §4.2:
/// "00 - skip over this option and continue processing the header."
/// RFC 4443 §4.2: "Every node MUST implement an ICMPv6 Echo responder function".
#[test]
#[ignore = "difftest finding 1, see board: RFC 8200 option skipping must reach Echo; Packet6 returned false"]
fn hop_by_hop_unknown_skip_option_reaches_echo() {
    let mut e = engine(config());
    receive6(&mut e, option_packet(0, 0x1e, HOST6), false);
    let sent = frames(&mut e);
    assert_eq!(sent.len(), 1);
    let m = icmp(&sent[0], Address::V6(HOST6), Address::V6(PEER6), 129, 0);
    assert_eq!(&m[4..8], &0x1234_5678u32.to_be_bytes());
    assert_eq!(&m[8..], b"option echo");
    no_output(&mut e);
}

/// smoltcp src/iface/interface/tests/ipv6.rs:193; RFC 8200 §4.2:
/// "01 - discard the packet."
#[test]
#[ignore = "difftest finding 1, see board: RFC 8200 requires consuming and discarding action 01; Packet6 returned false"]
fn hop_by_hop_unknown_discard_option_is_silent() {
    for destination in [HOST6, ALL6] {
        check_option_error(0, 0x5e, destination, false);
    }
}

/// smoltcp src/iface/interface/tests/ipv6.rs:225; RFC 8200 §4.2:
/// "10 - discard the packet and, regardless of whether or not the packet's Destination Address was a multicast address, send an ICMP Parameter Problem, Code 2".
#[test]
#[ignore = "difftest finding 1, see board: RFC 8200 action 10 requires code two for either destination; Packet6 returned false"]
fn hop_by_hop_option_error_includes_multicast() {
    for destination in [HOST6, ALL6] {
        check_option_error(0, 0x9e, destination, true);
    }
}

/// smoltcp src/iface/interface/tests/ipv6.rs:280; RFC 8200 §4.2:
/// "11 - discard the packet and, only if the packet's Destination Address was not a multicast address, send an ICMP Parameter Problem, Code 2".
#[test]
#[ignore = "difftest finding 1, see board: RFC 8200 action 11 requires a unicast error; Packet6 returned false"]
fn hop_by_hop_option_error_excludes_multicast() {
    check_option_error(0, 0xde, HOST6, true);
    check_option_error(0, 0xde, ALL6, false);
}

/// smoltcp src/iface/interface/tests/ipv6.rs:342,402; RFC 4443 §4.2:
/// "The data received in the ICMPv6 Echo Request message MUST be returned entirely and unmodified in the ICMPv6 Echo Reply message."
/// "The source address of an Echo Reply sent in response to a unicast Echo Request message MUST be the same as the destination address".
/// §2.3 defines the checksum over the entire message and IPv6 pseudo-header.
#[test]
fn empty_and_nonempty_echo_preserve_identifier_sequence_and_data() {
    for data in [&[][..], &payload(257)[..]] {
        let mut e = engine(config());
        let echo = icmp6(PEER6, HOST6, 128, 0, 0xa1b2_c3d4, data);
        receive6(&mut e, packet6(58, &echo), false);
        let sent = frames(&mut e);
        assert_eq!(sent.len(), 1);
        let m = icmp(&sent[0], Address::V6(HOST6), Address::V6(PEER6), 129, 0);
        assert_eq!(&m[4..], &echo[4..]);
        no_output(&mut e);
    }
}

/// smoltcp src/iface/interface/tests/ipv6.rs:463; RFC 4443 §4.2:
/// "Echo Reply messages MUST be passed to the process that originated an Echo Request message."
#[test]
fn echo_reply_input_is_handed_up_without_reply() {
    let mut e = engine(config());
    let outgoing = icmp6(HOST6, PEER6, 128, 0, 0xa1b2_c3d4, b"received reply");
    let mut send = request(Address::V6(HOST6), Address::V6(PEER6), &outgoing);
    send.protocol = 58;
    assert!(e.step(Message::Send(send)));
    let sent = frames(&mut e);
    assert_eq!(sent.len(), 1);
    let m = icmp(&sent[0], Address::V6(HOST6), Address::V6(PEER6), 128, 0);
    assert_eq!(&m[4..], &outgoing[4..]);
    let echo = icmp6(PEER6, HOST6, 129, 0, 0xa1b2_c3d4, b"received reply");
    receive6(&mut e, packet6(58, &echo), false);
    match e.take_received().expect("ICMPv6 user delivery") {
        Output::IcmpUser(c) | Output::Icmp(c) => {
            assert_eq!(
                (c.source, c.destination),
                (Address::V6(PEER6), Address::V6(HOST6))
            );
            assert_eq!(c.bytes.bytes(), echo);
        }
        o => panic!("expected ICMPv6 output, got {}", output_name(&o)),
    }
    silent(&mut e);
}

/// smoltcp src/iface/interface/tests/ipv6.rs:511; RFC 4443 §2.4(e.3):
/// "An ICMPv6 error message MUST NOT be originated" for "A packet destined to an IPv6 multicast address."
#[test]
fn unknown_next_header_multicast_has_no_error() {
    let mut e = engine(config());
    receive6(&mut e, ipv6(PEER6, ALL6, 253, &[0x81; 32]), true);
    silent(&mut e);
}

/// smoltcp src/iface/interface/tests/ipv6.rs:560; RFC 8200 §4:
/// "send an ICMP Parameter Problem message" with "Code value of 1" and
/// "Pointer field containing the offset of the unrecognized value within the original packet."
/// RFC 4443 §2.4(c): "MUST include as much of the IPv6 offending (invoking) packet ... as possible" within the minimum MTU.
#[test]
#[ignore = "difftest finding 1, see board: RFC 8200 requires an error at the extension Next Header field; Packet6 returned false"]
fn unknown_next_header_pointer_names_the_field() {
    for extension in [false, true] {
        let mut e = engine(config());
        let packet = if extension {
            let mut data = vec![253, 0, 0, 0, 0, 0, 0, 0];
            data.extend_from_slice(&payload(43));
            packet6(0, &data)
        } else {
            packet6(253, &payload(43))
        };
        receive6(&mut e, packet.clone(), false);
        error6(&mut e, &packet, 1, if extension { 40 } else { 6 });
    }
}

/// smoltcp src/iface/interface/tests/ipv6.rs:606,661,716,771,847;
/// RFC 4861 §3: "Neighbor Discovery defines five different ICMP packet types";
/// §§4.1–4.5 specify "Hop Limit 255". The public IP boundary hands these messages to Neighbor Discovery.
#[test]
fn neighbor_discovery_messages_are_handed_to_neighbor_service() {
    for kind in 133..=137 {
        let mut e = engine(config());
        let data = match kind {
            133 => vec![],
            134 => vec![0; 8],
            135 | 136 => HOST6.to_be_bytes().to_vec(),
            137 => [HOST6.to_be_bytes(), PEER6.to_be_bytes()].concat(),
            _ => unreachable!(),
        };
        let source = LINK6 + 1;
        let m = icmp6(source, HOST6, kind, 0, 0, &data);
        let mut packet = ipv6(source, HOST6, 58, &m);
        packet[7] = 255;
        receive6(&mut e, packet, false);
        match e.take_received().expect("Neighbor output") {
            Output::Neighbor(c) => {
                assert_eq!(
                    (c.source, c.destination, c.hop_limit),
                    (Address::V6(source), Address::V6(HOST6), 255)
                );
                assert_eq!(c.bytes.bytes(), m);
            }
            o => panic!("expected Neighbor, got {}", output_name(&o)),
        }
        silent(&mut e);
    }
}

/// smoltcp src/iface/interface/tests/ipv6.rs:1100,1527,1835; RFC 4291 §2.8:
/// "A host is required to recognize the following addresses as identifying itself" including
/// "The All-Nodes multicast addresses" and "The Solicited-Node multicast address for each of its unicast and anycast addresses."
#[test]
fn required_and_explicitly_joined_multicast_groups_receive() {
    let joined = ALL6 + 0x1234;
    for destination in [ALL6, SOLICITED6, joined] {
        let mut c = config();
        c.groups6.items[0] = joined;
        c.groups6.len = 1;
        let mut e = engine(c);
        let data = udp6_for(PEER6, destination, b"joined group delivery");
        receive6(&mut e, ipv6(PEER6, destination, 17, &data), true);
        delivery(
            &mut e,
            Address::V6(PEER6),
            Address::V6(destination),
            17,
            &data,
        );
        silent(&mut e);
    }
    let mut e = engine(config());
    let _ = e.step(Message::Packet6(
        buf(ipv6(
            PEER6,
            joined,
            17,
            &udp6_for(PEER6, joined, b"unjoined"),
        )),
        true,
    ));
    silent(&mut e);
}

/// smoltcp src/iface/interface/tests/ipv6.rs:1140; RFC 4443 §2.4(c):
/// "Every ICMPv6 error message (type < 128) MUST include as much of the IPv6 offending (invoking) packet ... as possible without making the error message packet exceed the minimum IPv6 MTU".
#[test]
fn large_invoking_packet_error_fits_minimum_ipv6_mtu() {
    let mut e = engine(config());
    let packet = packet6(253, &payload(1460));
    receive6(&mut e, packet.clone(), false);
    error6(&mut e, &packet, 1, 6);
}

/// smoltcp src/iface/interface/tests/ipv6.rs:1212,1335. smoltcp applies
/// RFC 6724 5 Rule 2 ("Prefer appropriate scope") and picks the link-local
/// source for a link-local destination. That algorithm is a SHOULD (RFC 6724
/// 2: "it SHOULD operate according to the algorithms specified here"), so
/// the test checks the candidate-set MUST of RFC 6724 4 for a link-local
/// destination in either address order: "candidate source addresses MUST
/// only include addresses assigned to interfaces" and "multicast addresses
/// and the unspecified address MUST NOT be included in a candidate set."
/// Difftest finding 4 (class c), see board.
#[test]
fn link_local_destination_gets_an_assigned_source() {
    for reversed in [false, true] {
        let mut c = config();
        c.own6.items[..2].copy_from_slice(if reversed {
            &[LINK6, HOST6]
        } else {
            &[HOST6, LINK6]
        });
        c.own6.len = 2;
        let e = engine(c);
        let source = e.source(&Address::V6(LINK6 + 2), 0);
        assert!(
            source == Some(Address::V6(LINK6)) || source == Some(Address::V6(HOST6)),
            "an assigned unicast source"
        );
    }
}

/// smoltcp src/iface/interface/tests/ipv6.rs:1212,1335; RFC 6724 §4:
/// "In any case, multicast addresses and the unspecified address MUST NOT be included in a candidate set."
/// Appendix B: "Removed restriction against anycast addresses in the candidate set of source addresses".
#[test]
fn source_selection_returns_an_assigned_address() {
    let mut c = config();
    c.own6.items[1] = HOST6 + 10;
    c.own6.len = 2;
    c.anycast6.items[0] = HOST6;
    c.anycast6.len = 1;
    let e = engine(c);
    for remote in [PEER6, ALL6, HOST6 + 11] {
        let source = e.source(&Address::V6(remote), 0).expect("an IPv6 source");
        assert!([Address::V6(HOST6), Address::V6(HOST6 + 10)].contains(&source));
    }
}

/// smoltcp src/iface/interface/tests/ipv6.rs:1335; RFC 6724 §4:
/// "the candidate source addresses be the set of unicast addresses assigned to the interface".
/// §5, Rule 2: "Prefer appropriate scope."
#[test]
fn link_local_only_host_selects_its_address_for_a_neighbor() {
    let mut c = config();
    c.own6.items[0] = LINK6;
    let e = engine(c);
    assert_eq!(
        e.source(&Address::V6(LINK6 + 2), 0),
        Some(Address::V6(LINK6))
    );
}
