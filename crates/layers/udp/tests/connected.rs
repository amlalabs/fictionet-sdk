//! The connected UDP binding: a logical datagram forwarded in a UDP
//! datagram between two fixed endpoints, and taken back out on the peer.
#![allow(missing_docs, clippy::pedantic, clippy::nursery)]

use fictionet_core::Address;
use fictionet_core::layer::{Arrival, Layer, Learns, Sending, Takes};
use fictionet_interface_datagrams::{
    Datagram, DatagramDelivery, DatagramEndpoints, DatagramSource, DfMode, Errored, IcmpMessage,
    IpSend, Leading, SendRefusal, Specific, TooBig, Up, Upward,
};
use fictionet_interface_packets::LinkCast;
use fictionet_layer_udp::{ConnectedUdp, Peer};

const INNER: u8 = 6;
const LEFT: Address = Address::V4([10, 0, 0, 1]);
const RIGHT: Address = Address::V4([10, 0, 0, 2]);
/// The first octets of a datagram the binding carried.
const INSIDE: [u8; 8] = *b"segment.";
const OUTER_LEFT: Peer = Peer {
    address: Address::V4([10, 0, 0, 3]),
    port: 10003,
};
const OUTER_RIGHT: Peer = Peer {
    address: Address::V4([10, 0, 0, 4]),
    port: 10004,
};

fn pair(limit: u32) -> (ConnectedUdp, ConnectedUdp) {
    (
        ConnectedUdp::new(OUTER_LEFT, OUTER_RIGHT, LEFT, RIGHT, INNER, limit).unwrap(),
        ConnectedUdp::new(OUTER_RIGHT, OUTER_LEFT, RIGHT, LEFT, INNER, limit).unwrap(),
    )
}

fn request(payload: u32) -> IpSend<u32, Leading> {
    IpSend {
        source: LEFT,
        destination: RIGHT,
        protocol: INNER,
        tos: 0,
        hop_limit: None,
        df_mode: DfMode::Do,
        options: Leading::NONE,
        payload,
        receiver_limit: None,
        initializing: false,
    }
}

/// The endpoints of a packet from `source` to `destination`.
fn ends(source: Address, destination: Address) -> DatagramEndpoints {
    match (source, destination) {
        (Address::V4(source), Address::V4(destination)) => DatagramEndpoints::V4 {
            source: u32::from_be_bytes(source),
            destination: u32::from_be_bytes(destination),
        },
        (Address::V6(source), Address::V6(destination)) => DatagramEndpoints::V6 {
            source: u128::from_be_bytes(source),
            destination: u128::from_be_bytes(destination),
        },
        _ => panic!("one family"),
    }
}

/// A UDP endpoint on IPv6.
fn peer6(last: u8, port: u16) -> Peer {
    let mut octets = [0xfd; 16];
    octets[15] = last;
    Peer {
        address: Address::V6(octets),
        port,
    }
}

fn outer(packet: &[u8]) -> Datagram<&[u8]> {
    Datagram {
        packet,
        endpoints: ends(OUTER_LEFT.address, OUTER_RIGHT.address),
        traffic_class: 0,
        delivery: DatagramDelivery::Unicast,
        source_class: DatagramSource::Unicast,
        start: 0,
        end: packet.len() as u32,
        specific: Specific::Destination,
        link: LinkCast::Unicast,
        reply_allowed: true,
        directed_broadcast: false,
        source_directed_broadcast: false,
        from_outside: true,
        source_anycast: false,
        options_start: 20,
        options_apart: 0,
    }
}

#[test]
fn a_forwarded_datagram_arrives_with_its_logical_endpoints() {
    let (mut left, mut right) = pair(1_000);
    let inner = *b"inner transport octets";
    let sent = request(inner.len() as u32);
    let Sending::Now(header) = Layer::header(&mut left, &sent) else {
        panic!("the binding must admit the datagram");
    };
    assert_eq!(header.len, 8);
    assert_eq!(header.requested.source, OUTER_LEFT.address);
    assert_eq!(header.requested.destination, OUTER_RIGHT.address);
    assert_eq!(header.requested.protocol, 17);
    assert_eq!(header.requested.payload, inner.len() as u32 + 8);

    let mut frame = vec![0u8; header.len + inner.len()];
    frame[header.len..].copy_from_slice(&inner);
    Layer::wrap(&mut left, 1, &sent, &mut frame);

    let arrival = Takes::arrive(
        &mut right,
        1,
        Up::Upward(Upward::Transport {
            protocol: 17,
            d: outer(&frame),
        }),
    );
    let Arrival::Up(Up::Upward(Upward::Transport { protocol, d })) = arrival else {
        panic!("the binding must hand up the inner datagram");
    };
    assert_eq!(protocol, INNER);
    assert_eq!(d.datagram(), &inner);
    assert_eq!(d.endpoints.addresses(), (LEFT, RIGHT));
    assert!(matches!(d.delivery, DatagramDelivery::Unicast));
}

#[test]
fn a_datagram_from_another_port_is_dropped() {
    let (_, mut right) = pair(1_000);
    let other_port = Peer {
        address: OUTER_LEFT.address,
        port: OUTER_LEFT.port + 2,
    };
    let mut other = ConnectedUdp::new(other_port, OUTER_RIGHT, LEFT, RIGHT, INNER, 1_000).unwrap();
    let inner = [7u8; 12];
    let sent = request(inner.len() as u32);
    let mut frame = vec![0u8; 8 + inner.len()];
    frame[8..].copy_from_slice(&inner);
    Layer::wrap(&mut other, 1, &sent, &mut frame);
    let arrival = Takes::arrive(
        &mut right,
        1,
        Up::Upward(Upward::Transport {
            protocol: 17,
            d: outer(&frame),
        }),
    );
    assert!(matches!(arrival, Arrival::Done));
}

#[test]
fn refusals_carry_the_inner_capacity() {
    let (mut left, _) = pair(100);
    assert!(matches!(
        Layer::header(&mut left, &request(93)),
        Sending::Never(SendRefusal::TooLarge(92))
    ));
    assert_eq!(
        Layer::forward_refusal(&left, SendRefusal::TooLarge(100)),
        SendRefusal::TooLarge(92)
    );
    assert_eq!(
        Layer::forward_refusal(&left, SendRefusal::NoRoute),
        SendRefusal::NoRoute
    );
    let mut wrong = request(10);
    wrong.protocol = 17;
    assert!(matches!(
        Layer::header(&mut left, &wrong),
        Sending::Never(SendRefusal::Arguments)
    ));
}

#[test]
fn forwarding_preserves_the_requested_hop_limit() {
    let (mut left, _) = pair(100);
    let mut sent = request(10);
    for limit in [None, Some(1), Some(255)] {
        sent.hop_limit = limit;
        let Sending::Now(header) = left.header(&sent) else {
            panic!("the datagram fits");
        };
        assert_eq!(header.requested.hop_limit, limit);
    }
}

#[test]
fn an_empty_datagram_fits_when_there_is_only_room_for_the_udp_header() {
    assert!(ConnectedUdp::new(OUTER_LEFT, OUTER_RIGHT, LEFT, RIGHT, INNER, 7).is_none());
    let (mut left, right) = pair(8);
    let mut frame = [0; 8];
    assert!(left.write_header(&request(0), &[], &mut frame, &[]));
    let received = right.receive(outer(&frame)).unwrap();
    assert!(received.datagram().is_empty());
    assert!(matches!(
        left.header(&request(1)),
        Sending::Never(SendRefusal::TooLarge(0))
    ));
}

#[test]
fn the_carrying_services_limit_bounds_what_is_forwarded() {
    let (mut left, _) = pair(100);
    left.apply_outer_limit(50);
    assert!(matches!(left.header(&request(42)), Sending::Now(_)));
    assert!(matches!(
        left.header(&request(43)),
        Sending::Never(SendRefusal::TooLarge(42))
    ));
    left.apply_outer_limit(200);
    assert!(matches!(left.header(&request(192)), Sending::Now(_)));
    assert!(left.learned().is_none(), "a limit is no lesson for IP");
}

/// What a binding hands up of an ICMP error: the protocol and endpoints it is
/// for, the message, and the octets quoted.
type HandedUp = (u8, (Address, Address), IcmpMessage, Vec<u8>);

/// Hands `left` the ICMP error `icmp` about a datagram from `from` to `to`
/// with this Checksum field, which carried `INSIDE`.
fn error_about(
    left: &mut ConnectedUdp,
    (from, to): (Peer, Peer),
    checksum: u16,
    icmp: IcmpMessage,
) -> Option<HandedUp> {
    let ipv6 = matches!(to.address, Address::V6(_));
    let header_len = if ipv6 { 40 } else { 20 };
    let upper = 8 + header_len;
    let mut packet = vec![0u8; upper];
    for field in [from.port, to.port, 8 + INSIDE.len() as u16, checksum] {
        packet.extend(field.to_be_bytes());
    }
    packet.extend(INSIDE);
    let arrival = Takes::arrive(
        left,
        1,
        Up::Upward(Upward::Error {
            protocol: 17,
            e: Errored {
                packet: &packet,
                control_endpoints: ends(to.address, from.address),
                quoted_endpoints: ends(from.address, to.address),
                quoted_ip_len: if ipv6 { 0 } else { 100 },
                quoted_header_len: header_len as u16,
                icmp,
                start: 0,
                upper: upper as u32,
                end: packet.len() as u32,
                protocol: 17,
                hop_limit: 64,
                fragment_header: false,
                specific: Specific::Destination,
            },
        }),
    );
    match arrival {
        Arrival::Done => None,
        Arrival::Up(Up::Upward(Upward::Error { protocol, e })) => {
            assert_eq!(e.protocol, protocol);
            let between = e.quoted_endpoints.addresses();
            Some((protocol, between, e.message(), e.quoted().to_vec()))
        }
        _ => panic!("an error goes up as an error"),
    }
}

/// Hands `left` a router's Fragmentation Needed or Packet Too Big about a
/// datagram from `from` to `to`, with next-hop MTU `mtu`, and takes what
/// `left` learned of the path.
fn path_error(left: &mut ConnectedUdp, from: Peer, to: Peer, mtu: u32) -> Option<TooBig> {
    let (kind, code) = if matches!(to.address, Address::V6(_)) {
        (2, 0)
    } else {
        (3, 4)
    };
    let rest = mtu.to_be_bytes();
    error_about(left, (from, to), 1, IcmpMessage { kind, code, rest });
    left.learned()
}

#[test]
fn a_path_error_lowers_the_limit_of_its_own_flow_alone() {
    let (mut left, _) = pair(1_000);
    let port = |peer: Peer| Peer { port: 9, ..peer };
    let address = |peer: Peer| Peer {
        address: LEFT,
        ..peer
    };
    for (from, to) in [
        (port(OUTER_LEFT), OUTER_RIGHT),
        (OUTER_LEFT, port(OUTER_RIGHT)),
        (address(OUTER_LEFT), OUTER_RIGHT),
        (OUTER_LEFT, address(OUTER_RIGHT)),
    ] {
        assert!(path_error(&mut left, from, to, 68).is_none());
        assert!(matches!(left.header(&request(992)), Sending::Now(_)));
    }
    let lesson = path_error(&mut left, OUTER_LEFT, OUTER_RIGHT, 68).unwrap();
    assert_eq!((lesson.destination, lesson.mtu), (OUTER_RIGHT.address, 68));
    assert!(left.learned().is_none(), "the lesson is taken once");
    assert!(matches!(
        left.header(&request(41)),
        Sending::Never(SendRefusal::TooLarge(40))
    ));
}

#[test]
fn a_path_error_keeps_the_least_mtu_of_ipv4() {
    let (mut left, _) = pair(1_000);
    path_error(&mut left, OUTER_LEFT, OUTER_RIGHT, 28);
    assert!(matches!(left.header(&request(40)), Sending::Now(_)));
    assert!(matches!(
        left.header(&request(41)),
        Sending::Never(SendRefusal::TooLarge(40))
    ));
}

#[test]
fn a_path_error_below_the_least_mtu_of_ipv6_is_ignored() {
    let (local, remote) = (peer6(3, 10003), peer6(4, 10004));
    let mut left = ConnectedUdp::new(local, remote, LEFT, RIGHT, INNER, 1_400).unwrap();
    path_error(&mut left, local, remote, 1_279);
    assert!(matches!(left.header(&request(1_392)), Sending::Now(_)));
    path_error(&mut left, local, remote, 1_280);
    assert!(matches!(
        left.header(&request(1_233)),
        Sending::Never(SendRefusal::TooLarge(1_232))
    ));
}

#[test]
fn a_datagram_without_a_checksum_is_taken_over_ipv4_alone() {
    for (from, to, taken) in [
        (OUTER_LEFT, OUTER_RIGHT, true),
        (peer6(3, 10003), peer6(4, 10004), false),
    ] {
        let binding = ConnectedUdp::new(to, from, RIGHT, LEFT, INNER, 1_000).unwrap();
        let mut frame = [0u8; 12];
        frame[0..2].copy_from_slice(&from.port.to_be_bytes());
        frame[2..4].copy_from_slice(&to.port.to_be_bytes());
        frame[5] = 12;
        let mut takes = |checksum: u8| {
            frame[7] = checksum;
            let arrived = Datagram {
                endpoints: ends(from.address, to.address),
                ..outer(&frame)
            };
            binding.receive(arrived).is_some()
        };
        assert_eq!(takes(0), taken);
        assert!(!takes(1), "a wrong checksum");
    }
}

#[test]
fn an_icmp_error_goes_up_as_one_about_the_carried_datagram() {
    let (local6, remote6) = (peer6(3, 10003), peer6(4, 10004));
    let other = |peer: Peer| Peer { port: 9, ..peer };
    for (local, remote, messages) in [
        (
            OUTER_LEFT,
            OUTER_RIGHT,
            [(3, 3), (3, 1), (3, 4), (11, 0), (12, 0)],
        ),
        (local6, remote6, [(1, 4), (1, 3), (2, 0), (3, 0), (4, 0)]),
    ] {
        let mut left = ConnectedUdp::new(local, remote, LEFT, RIGHT, INNER, 1_400).unwrap();
        let ipv4 = matches!(local.address, Address::V4(_));
        let message = |(kind, code)| IcmpMessage {
            kind,
            code,
            rest: [0, 0, 5, 0],
        };
        for icmp in messages.map(message) {
            let up = Some((INNER, (LEFT, RIGHT), icmp, INSIDE.to_vec()));
            assert_eq!(error_about(&mut left, (local, remote), 1, icmp), up);
            for pair in [
                (other(local), remote),
                (local, other(remote)),
                (remote, local),
            ] {
                assert_eq!(error_about(&mut left, pair, 1, icmp), None);
            }
            // The binding sends no zero checksum: over IPv6 the quote is not
            // its own (RFC 6936 section 4, item 10).
            let unchecked = error_about(&mut left, (local, remote), 0, icmp);
            assert_eq!(unchecked.is_some(), ipv4);
        }
        // Source Quench is an ICMPv4 message (RFC 6633 section 5).
        if ipv4 {
            let quench = error_about(&mut left, (local, remote), 1, message((4, 0)));
            assert_eq!(quench, None);
        }
    }
}

#[test]
fn a_datagram_from_a_loopback_address_outside_the_host_is_dropped() {
    let peer = |address, port| Peer { address, port };
    let mut loopback6 = [0; 16];
    loopback6[15] = 1;
    for (from, to) in [
        (peer(Address::V4([127, 0, 0, 1]), 10_002), OUTER_LEFT),
        (peer(Address::V6(loopback6), 10_004), peer6(3, 10_003)),
    ] {
        let sender = ConnectedUdp::new(from, to, LEFT, RIGHT, INNER, 1_400).unwrap();
        let binding = ConnectedUdp::new(to, from, RIGHT, LEFT, INNER, 1_400).unwrap();
        let mut frame = [0; 9];
        let (header, payload) = frame.split_at_mut(8);
        assert!(sender.write_header(&request(1), &[], header, payload));
        let takes = |from_outside| {
            let arrived = Datagram {
                endpoints: ends(from.address, to.address),
                from_outside,
                ..outer(&frame)
            };
            binding.receive(arrived).is_some()
        };
        assert!(takes(false), "the host sends to itself");
        assert!(!takes(true), "RFC 1122 4.1.3.6");
    }
}

/// The transport inside gets the options of the IPv4 header with the datagram, as they came
/// (RFC 1122 4.1.3.2).
#[test]
fn a_received_datagram_has_its_ip_options() {
    let (left, right) = pair(1_000);
    let inner = *b"inner transport octets";
    let mut frame = vec![0u8; 8 + inner.len()];
    let (header, payload) = frame.split_at_mut(8);
    payload.copy_from_slice(&inner);
    assert!(left.write_header(&request(inner.len() as u32), &[], header, payload));

    for options in [&[148, 4, 0, 0][..], &[7, 7, 8, 10, 0, 0, 9, 0], &[]] {
        let mut packet = vec![0u8; 20];
        packet[0] = 0x45 + (options.len() / 4) as u8;
        packet.extend(options);
        let start = packet.len() as u32;
        packet.extend(&frame);
        let inside = right
            .receive(Datagram {
                start,
                ..outer(&packet)
            })
            .unwrap();
        assert_eq!(inside.datagram(), &inner);
        assert_eq!(inside.datagram_options(), options);
    }
}

/// The options that a SEND begins with go on to IP, still in front (RFC 1122 4.1.3.2), and the
/// UDP header stands behind them.
#[test]
fn the_ip_options_of_a_send_stay_in_front_of_the_udp_header() {
    let (mut left, right) = pair(1_000);
    let options = [148, 4, 0, 0];
    let sent = IpSend {
        options: Leading::new(4).unwrap(),
        ..request(4 + 8)
    };
    let Sending::Now(header) = Layer::header(&mut left, &sent) else {
        panic!("the binding must admit the datagram");
    };
    assert_eq!(header.requested.options.octets(), 4);
    assert_eq!(header.requested.payload, 8 + 4 + 8);

    let mut unit = vec![0u8; 8];
    unit.extend(options);
    unit.extend(INSIDE);
    Layer::wrap(&mut left, 1, &sent, &mut unit);
    assert_eq!(unit[..4], options);
    let inside = right.receive(outer(&unit[4..])).unwrap();
    assert_eq!(inside.datagram(), INSIDE);
}

/// A unit that the binding refuses stays as it was, its IP options in their place, so the same
/// unit can be given again.
#[test]
fn a_refused_wrap_leaves_the_unit_as_it_was() {
    let sent = IpSend {
        options: Leading::new(4).unwrap(),
        ..request(4 + 8)
    };
    let refused = [
        (1_000, IpSend { tos: 3, ..sent }),
        (
            1_000,
            IpSend {
                payload: 13,
                ..sent
            },
        ),
        (19, sent),
    ];
    let mut unit = vec![0u8; 8];
    unit.extend([148, 4, 0, 0]);
    unit.extend(INSIDE);
    for (limit, sent) in refused {
        let (mut left, _) = pair(limit);
        let mut out = unit.clone();
        Layer::wrap(&mut left, 1, &sent, &mut out);
        assert_eq!(out, unit);
    }
}

/// A source route changes where a datagram arrives over IPv4 alone (RFC 791 3.1): between two
/// IPv6 endpoints the header is the one without it.
#[test]
fn a_source_route_is_none_of_ipv6() {
    let sender =
        ConnectedUdp::new(peer6(1, 10003), peer6(2, 10004), LEFT, RIGHT, INNER, 1480).unwrap();
    let route = [131, 7, 4, 10, 9, 9, 2, 0];
    let routed = IpSend {
        options: Leading::new(8).unwrap(),
        ..request(8 + INSIDE.len() as u32)
    };
    let (mut with, mut without) = ([0; 8], [0; 8]);
    assert!(sender.write_header(&routed, &route, &mut with, &INSIDE));
    assert!(sender.write_header(&request(INSIDE.len() as u32), &[], &mut without, &INSIDE));
    assert_eq!(with, without);
}
