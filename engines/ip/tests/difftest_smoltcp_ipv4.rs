mod support;

use etherparse::Ipv4Slice;
use support::*;

/// smoltcp src/iface/interface/tests/ipv4.rs:70; RFC 1122 §3.2.2:
/// "An ICMP error message MUST NOT be sent" for "a datagram destined to an IP broadcast or IP multicast address".
#[test]
fn broadcast_unknown_protocol_is_silent() {
    for (destination, link) in [
        (u32::MAX, LinkCast::Unicast),
        (BROADCAST4, LinkCast::Unicast),
        (HOST4, LinkCast::Broadcast),
    ] {
        let mut e = engine(config());
        receive4(
            &mut e,
            ipv4(PEER4, destination, 253, 1, 0, &[], &[9; 16]),
            link,
        );
        silent(&mut e);
    }
}

/// smoltcp src/iface/interface/tests/ipv4.rs:111; RFC 1122 §3.2.2.1:
/// "A host SHOULD generate Destination Unreachable messages" with code 2 "when the designated transport protocol is not supported".
/// §3.2.2: "Every ICMP error message includes the Internet header and at least the first 8 data octets".
/// RFC 792, Destination Unreachable, defines the message checksum.
#[test]
fn unknown_protocol_quotes_header_and_data() {
    for data in [&[][..], &payload(31)[..]] {
        let mut e = engine(config());
        let packet = packet4(253, data);
        receive4(&mut e, packet.clone(), LinkCast::Unicast);
        error4(&mut e, &packet, PEER4, 2);
    }
}

/// smoltcp src/iface/interface/tests/ipv4.rs:173 and tests/mod.rs:70;
/// RFC 1122 §3.2.1.3: "an IP broadcast address valid for the connected network" is destined for the host;
/// "A host MUST silently discard an incoming datagram that is not destined for the host."
/// §3.3.6: "A host MUST recognize any of these forms in the destination address of an incoming datagram."
#[test]
fn subnet_and_limited_broadcast_udp_delivery() {
    let data = udp(b"subnet broadcast");
    for destination in [u32::MAX, BROADCAST4] {
        let mut e = engine(config());
        receive4(
            &mut e,
            ipv4(PEER4, destination, 17, 1, 0, &[], &data),
            LinkCast::Broadcast,
        );
        delivery(
            &mut e,
            Address::V4(PEER4),
            Address::V4(destination),
            17,
            &data,
        );
        silent(&mut e);
    }
    let mut e = engine(config());
    let _ = e.step(Message::Packet4(
        buf(ipv4(PEER4, 0xc633_64ff, 17, 1, 0, &[], &data)),
        LinkCast::Unicast,
    ));
    silent(&mut e);
}

/// smoltcp src/iface/interface/tests/ipv4.rs:280; RFC 1122 §4.1.3.1:
/// "UDP SHOULD send an ICMP Port Unreachable message."
/// §3.2.2 forbids errors for "a datagram destined to an IP broadcast or IP multicast address"
/// and "a datagram sent as a link-layer broadcast"; RFC 792 defines type 3, code 3 and its checksum.
#[test]
fn transport_port_unreachable_quotes_unicast_only() {
    for (destination, link) in [
        (HOST4, LinkCast::Unicast),
        (u32::MAX, LinkCast::Broadcast),
        (BROADCAST4, LinkCast::Unicast),
        (HOST4, LinkCast::Broadcast),
    ] {
        let mut e = engine(config());
        let data = udp(b"listener absent");
        let packet = ipv4(PEER4, destination, 17, 1, 0, &[], &data);
        receive4(&mut e, packet.clone(), link);
        match e.take_received() {
            Some(Output::Deliver(d, handle)) => {
                assert_eq!(
                    (d.source, d.destination, d.protocol),
                    (Address::V4(PEER4), Address::V4(destination), 17)
                );
                assert_eq!(d.payload.bytes(), data);
                assert!(frames(&mut e).is_empty());
                let taken = e.step(Message::PortUnreachable4(handle, link));
                assert_taken(&mut e, taken);
            }
            None if destination == HOST4 && link == LinkCast::Broadcast => {}
            Some(other) => panic!("expected UDP delivery, got {}", output_name(&other)),
            None => panic!("UDP was not delivered"),
        }
        if destination == HOST4 && link == LinkCast::Unicast {
            error4(&mut e, &packet, PEER4, 3);
        } else {
            silent(&mut e);
        }
    }
}

/// smoltcp src/iface/interface/tests/ipv4.rs:387; RFC 1122 §3.2.2.6:
/// "An ICMP Echo Request destined to an IP broadcast or IP multicast address MAY be silently discarded."
/// "The IP source address in an ICMP Echo Reply MUST be the same as the specific-destination address".
#[test]
fn broadcast_echo_reply_is_optional_and_uses_unicast_source() {
    for destination in [u32::MAX, BROADCAST4] {
        let mut e = engine(config());
        let echo = icmp4(8, 0, 0xabcd_1234, b"broadcast echo");
        receive4(
            &mut e,
            ipv4(PEER4, destination, 1, 1, 0, &[], &echo),
            LinkCast::Broadcast,
        );
        let sent = frames(&mut e);
        assert!(sent.len() <= 1);
        for bytes in sent {
            let reply = icmp(&bytes, Address::V4(HOST4), Address::V4(PEER4), 0, 0);
            assert_eq!(&reply[4..], &echo[4..]);
        }
        no_output(&mut e);
    }
}

/// smoltcp src/iface/interface/tests/ipv4.rs:640; RFC 1122 §3.2.2.6:
/// "Echo Reply messages MUST be passed to the ICMP user interface";
/// "Every host MUST implement an ICMP Echo server function that receives Echo Requests and sends corresponding Echo Replies."
#[test]
fn echo_reply_is_handed_up_and_echo_request_is_answered() {
    let mut e = engine(config());
    let echo = icmp4(0, 0, 0x2345_6789, b"received echo reply");
    receive4(&mut e, packet4(1, &echo), LinkCast::Unicast);
    match e.take_received().expect("ICMP user delivery") {
        Output::IcmpUser(c) | Output::Icmp(c) => {
            assert_eq!(
                (c.source, c.destination),
                (Address::V4(PEER4), Address::V4(HOST4))
            );
            assert_eq!(c.bytes.bytes(), echo);
        }
        other => panic!("expected ICMP user delivery, got {}", output_name(&other)),
    }
    silent(&mut e);
    let echo = icmp4(8, 0, 0x2345_6789, b"answer this echo");
    receive4(&mut e, packet4(1, &echo), LinkCast::Unicast);
    let sent = frames(&mut e);
    assert_eq!(sent.len(), 1);
    let reply = icmp(&sent[0], Address::V4(HOST4), Address::V4(PEER4), 0, 0);
    assert_eq!(&reply[4..], &echo[4..]);
    no_output(&mut e);
}

/// smoltcp src/iface/interface/tests/ipv4.rs:811; RFC 791 §3.1:
/// "Total Length is the length of the datagram, measured in octets, including internet header and data."
/// "The checksum field is the 16 bit one's complement of the one's complement sum of all 16 bit words in the header."
#[test]
fn sent_total_length_and_header_checksum() {
    for size in [0, 1, 7, 512, 1480] {
        let mut e = engine(config());
        let data = payload(size);
        assert!(e.step(Message::Send(request(
            Address::V4(HOST4),
            Address::V4(PEER4),
            &data
        ))));
        let sent = frames(&mut e);
        assert_eq!(sent.len(), 1);
        let p = parse(&sent[0]);
        assert_eq!(
            (p.source, p.destination, p.protocol),
            (Address::V4(HOST4), Address::V4(PEER4), 17)
        );
        assert_eq!(p.payload, data);
        no_output(&mut e);
    }
}

/// smoltcp src/iface/interface/tests/ipv4.rs:915,962; RFC 1122 §3.2.2.1:
/// code 2 is for "when the designated transport protocol is not supported".
/// Supported transports receive their datagrams; §3.2.2.1 code 3 requires a transport unable to demultiplex.
#[test]
fn supported_transports_receive_without_an_ip_error() {
    for protocol in [6, 17] {
        let mut e = engine(config());
        let data = payload(37);
        receive4(&mut e, packet4(protocol, &data), LinkCast::Unicast);
        delivery(
            &mut e,
            Address::V4(PEER4),
            Address::V4(HOST4),
            protocol,
            &data,
        );
        silent(&mut e);
    }
}

fn check_fragments(mtu: u32, size: usize) {
    let mut c = config();
    c.mtu4 = mtu;
    let mut e = engine(c);
    let data = payload(size);
    let mut send = request(Address::V4(HOST4), Address::V4(PEER4), &data);
    send.dont_fragment = false;
    assert!(e.step(Message::Send(send)));
    let sent = frames(&mut e);
    assert!(!sent.is_empty(), "no fragments sent");
    let mut pieces = sent
        .iter()
        .map(|bytes| {
            assert!(bytes.len() <= mtu as usize);
            let _ = parse(bytes);
            Ipv4Slice::from_slice(bytes).unwrap()
        })
        .collect::<Vec<_>>();
    pieces.sort_by_key(|p| p.header().fragments_offset().value());
    let id = pieces[0].header().identification();
    let mut rebuilt = Vec::new();
    for (index, p) in pieces.iter().enumerate() {
        let h = p.header();
        assert_eq!(usize::from(h.fragments_offset().value()) * 8, rebuilt.len());
        assert_eq!(h.identification(), id);
        assert_eq!(
            (h.protocol().0, h.source(), h.destination()),
            (17, HOST4.to_be_bytes(), PEER4.to_be_bytes())
        );
        let more = index + 1 != pieces.len();
        assert_eq!(h.more_fragments(), more);
        if more {
            assert!(p.payload().payload.len().is_multiple_of(8));
        }
        rebuilt.extend_from_slice(p.payload().payload);
    }
    assert_eq!(rebuilt, data);
    no_output(&mut e);
}

/// smoltcp src/iface/interface/tests/ipv4.rs:1139; RFC 791 §2.3:
/// "The fragment offset field tells the receiver the position of a fragment in the original datagram."
/// §3.2: "Fragments are counted in units of 8 octets."
#[test]
fn outbound_fragments_reconstruct_payload() {
    check_fragments(1500, 4201);
}

/// smoltcp src/iface/interface/tests/ipv4.rs:1541; RFC 791 §2.3:
/// "The first portion of the data is placed in the first new internet datagram, and the second portion of the data is placed in the second new internet datagram."
/// §3.2: "Fragments are counted in units of 8 octets."
#[test]
fn outbound_fragment_alignment_for_even_and_odd_mtus() {
    for mtu in [576, 1280, 1500, 1006] {
        check_fragments(mtu, 4099);
    }
}

/// smoltcp src/iface/interface/tests/ipv4.rs:1274; RFC 1122 §3.3.2:
/// "The IP layer MUST implement reassembly of IP datagrams."
#[test]
fn two_fragments_in_either_order() {
    let data = udp(b"two fragments in either order");
    let parts = fragments(&data, 24, false, 71);
    for order in [[0, 1], [1, 0]] {
        let mut e = engine(config());
        receive4(&mut e, parts[order[0]].clone(), LinkCast::Unicast);
        silent(&mut e);
        receive4(&mut e, parts[order[1]].clone(), LinkCast::Unicast);
        delivered4(&mut e, &data);
    }
}

/// smoltcp src/iface/interface/tests/ipv4.rs:1389; RFC 1122 §3.2.2:
/// "Every ICMP error message includes the Internet header and at least the first 8 data octets".
/// §3.3.3: "the IP layer SHOULD use EMTU_S <= 576 whenever the destination address is not on a connected network".
#[test]
fn off_link_error_fits_default_send_limit() {
    let mut e = engine(config());
    let source = 0xc633_6402;
    let packet = ipv4(source, HOST4, 253, 1, 0, &[], &payload(1480));
    receive4(&mut e, packet.clone(), LinkCast::Unicast);
    let sent = frames(&mut e);
    assert_eq!(sent.len(), 1);
    assert!(sent[0].len() <= 576);
    let m = icmp(&sent[0], Address::V4(HOST4), Address::V4(source), 3, 2);
    assert!(m.len() >= 8 + 28);
    assert_eq!(&m[8..], &packet[..m.len() - 8]);
    no_output(&mut e);
}

/// smoltcp src/iface/interface/tests/ipv4.rs:1463,1511; RFC 1122 §3.3.4.3:
/// "a corresponding source address may be chosen" for a directly connected remote.
/// §3.2.1.3: "the IP source address MUST be one of its own IP addresses".
#[test]
fn source_selection_uses_an_owned_address_or_none() {
    let mut c = config();
    c.local4.items[1] = Local4 {
        address: 0xc633_6401,
        mask: 0xffff_ff00,
    };
    c.local4.len = 2;
    let e = engine(c);
    for remote in [PEER4, 0xc633_6402, 0xcb00_7101] {
        let source = e.source(&Address::V4(remote), 0).expect("IPv4 source");
        assert!([Address::V4(HOST4), Address::V4(0xc633_6401)].contains(&source));
    }
    c.local4 = List::<Local4>::EMPTY;
    let e = engine(c);
    assert_eq!(e.source(&Address::V4(PEER4), 0), None);
}
