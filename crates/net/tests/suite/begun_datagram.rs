//! The fragments of one datagram go one way, that of the first: Linux
//! chooses the route before it cuts the datagram (`ip_do_fragment`,
//! net/ipv4/ip_output.c). RFC 1122 section 3.3.1: "The IP layer chooses the
//! correct next hop for each datagram it sends".
//!
//! In each test the device takes one frame of an Echo Reply in fragments for
//! a peer behind a router, and then something changes.
#![allow(missing_docs, clippy::pedantic, clippy::nursery)]

use std::collections::VecDeque;

use core::net::Ipv6Addr;
use fictionet_core::{Address, Cidr, Endpoint, Time};
use fictionet_net::address::{EthernetAddress, HardwareAddress};
use fictionet_net::phy::Medium;
use fictionet_net::socket::udp::{UdpBuffers, UdpOptions};
use fictionet_net::{Net, OwnedNet, Route};

use super::own_address::{
    HOST_MAC, Link, OWN4, OWN6, PEER6, Slow, fold, frame_v4, frame_v6, long_echo_request, own, sum,
    udp_packet_v4, udp_packet_v6, v4_packet, v6_packet,
};

const UDP: UdpBuffers = UdpBuffers::new();

const PEER4: [u8; 4] = [10, 99, 0, 5];

/// The neighbor `last` of the host, 10.0.0.`last` or fd00::`last`.
fn near(v6: bool, last: u8) -> Address {
    if v6 {
        Address::from(Ipv6Addr::new(0xfd00, 0, 0, 0, 0, 0, 0, last.into()))
    } else {
        Address::V4([10, 0, 0, last])
    }
}

/// The route to the peer, by `via_router` until `until`.
fn route(via_router: Address, until: Option<u64>) -> Route {
    let peer = match via_router {
        Address::V4(_) => Cidr::new(Address::V4(PEER4), 32),
        Address::V6(_) => Cidr::new(Address::V6(PEER6), 128),
    };
    Route {
        cidr: peer.unwrap(),
        via_router,
        expires_at: until.map(Time::from_millis),
    }
}

/// The hardware address that the tests name for the neighbor `last`.
const fn station(last: u8) -> [u8; 6] {
    [2, 0, 0, 0, 0, last]
}

/// Of the frames `sent`, those with a packet for the peer: the station each
/// went to, and where its fragment starts.
fn for_the_peer(sent: &[Vec<u8>]) -> Vec<([u8; 6], usize)> {
    let packet = |f: &Vec<u8>| {
        let start = match (f[12], f[13]) {
            (8, 0) if f[30..34] == PEER4 => {
                usize::from(u16::from_be_bytes([f[20], f[21]]) & 0x1fff) * 8
            }
            (0x86, 0xdd) if f[38..54] == PEER6 && f[20] == 44 => {
                usize::from(u16::from_be_bytes([f[56], f[57]]) & 0xfff8)
            }
            _ => return None,
        };
        Some((f[..6].try_into().unwrap(), start))
    };
    sent.iter().filter_map(packet).collect()
}

/// The neighbor `last` asks for the host's hardware address, and so names
/// its own.
fn hello(v6: bool, last: u8) -> Vec<u8> {
    let mut frame = if v6 {
        let mut from = OWN6;
        from[15] = last;
        let body = [
            &[135, 0, 0, 0, 0, 0, 0, 0],
            &OWN6[..],
            &[1, 1],
            &station(last),
        ]
        .concat();
        let mut packet = v6_packet(from, OWN6, 58, &body, Some(2));
        packet[7] = 255;
        frame_v6(Medium::Ethernet, packet)
    } else {
        let mut asks = vec![0xff; 12];
        asks.extend([8, 6, 0, 1, 8, 0, 6, 4, 0, 1]);
        asks.extend(station(last));
        asks.extend([10, 0, 0, last]);
        asks.extend([0; 6]);
        asks.extend(OWN4);
        asks.resize(60, 0);
        asks
    };
    frame[6..12].copy_from_slice(&station(last));
    frame
}

/// The long IPv4 Echo Request from `source` instead of the peer.
fn echo_request_from(source: [u8; 4]) -> [Vec<u8>; 2] {
    long_echo_request(false).map(|mut frame| {
        frame[26..30].copy_from_slice(&source);
        frame[24..26].fill(0);
        let check = fold(sum(0, &frame[14..34]));
        frame[24..26].copy_from_slice(&check.to_be_bytes());
        frame
    })
}

/// A host whose route to the peer is by its neighbor 2, and its device, at
/// 20,000 ms. It knows the stations of the neighbors that `known` names.
fn host(v6: bool, known: &[u8]) -> (OwnedNet, Slow) {
    let mut slow = Slow {
        link: Link {
            medium: Medium::Ethernet,
            rx: VecDeque::new(),
            frame: Vec::new(),
            sent: Vec::new(),
        },
        room: usize::MAX,
    };
    let mut net = Net::builder(
        HardwareAddress::Ethernet(EthernetAddress(HOST_MAC)),
        super::secrets_of(1, 1),
    )
    .udp_capacity(1)
    .packet_bytes(4000)
    .build(&mut slow, Time::ZERO)
    .unwrap();
    net.set_ip_addrs(&[
        Cidr::new(own(false), 24).unwrap(),
        Cidr::new(own(true), 64).unwrap(),
    ])
    .unwrap();
    net.set_routes(&[route(near(v6, 2), None)]).unwrap();
    for now in 0..20_000 {
        if now == 19_900 {
            slow.link
                .rx
                .extend(known.iter().map(|&last| hello(v6, last)));
        }
        net.poll(Time::from_millis(now), &mut slow);
    }
    slow.link.sent.clear();
    (net, slow)
}

/// Polls at `now` with room for `room` frames.
fn poll(net: &mut OwnedNet, slow: &mut Slow, now: u64, room: usize) {
    slow.room = room;
    net.poll(Time::from_millis(now), slow);
}

/// `host`, when the first fragment of the reply to the peer's long Echo
/// Request has gone to the neighbor 2.
fn begun(v6: bool) -> (OwnedNet, Slow) {
    let (mut net, mut slow) = host(v6, &[2, 3]);
    slow.link.rx.extend(long_echo_request(v6));
    poll(&mut net, &mut slow, 20_000, 1);
    assert_eq!(for_the_peer(&slow.link.sent), [(station(2), 0)]);
    slow.link.sent.clear();
    (net, slow)
}

/// Whether the rest goes to the neighbor 2 now, and nothing elsewhere.
fn goes_on(net: &mut OwnedNet, slow: &mut Slow, now: u64) -> bool {
    poll(net, slow, now, usize::MAX);
    let sent = for_the_peer(&slow.link.sent);
    sent.len() == 1 && sent[0].0 == station(2) && sent[0].1 != 0
}

/// Another route, and none at all, change nothing for the rest.
#[test]
fn the_rest_keeps_its_hop_when_the_routes_change() {
    for v6 in [false, true] {
        for routes in [vec![route(near(v6, 3), None)], vec![]] {
            let (mut net, mut slow) = begun(v6);
            net.set_routes(&routes).unwrap();
            assert!(
                goes_on(&mut net, &mut slow, 20_001),
                "v6={v6} {routes:?}: {:?}",
                for_the_peer(&slow.link.sent)
            );
        }
    }
}

/// The route names another router, and then the host itself: the rest goes
/// to the first router, and not to the one that never had a fragment.
#[test]
fn the_rest_keeps_its_hop_when_the_route_turns_to_the_host_by_another_router() {
    for v6 in [false, true] {
        let (mut net, mut slow) = begun(v6);
        net.set_routes(&[route(near(v6, 3), None)]).unwrap();
        poll(&mut net, &mut slow, 20_001, 0);
        net.set_routes(&[route(own(v6), None)]).unwrap();
        net.set_any_ip(true);
        assert!(
            goes_on(&mut net, &mut slow, 20_002),
            "v6={v6}: {:?}",
            for_the_peer(&slow.link.sent)
        );
    }
}

/// A Redirect names another router for the path (RFC 792): the next datagram
/// goes there, and the rest of this one does not.
#[test]
fn the_rest_keeps_its_hop_when_a_redirect_comes() {
    let (mut net, mut slow) = host(false, &[2, 3]);
    slow.link.rx.extend(long_echo_request(false));
    poll(&mut net, &mut slow, 20_000, 1);
    let mut redirect = vec![5, 1, 0, 0, 10, 0, 0, 3];
    redirect.extend(&slow.link.sent[0][14..42]);
    let check = fold(sum(0, &redirect));
    redirect[2..4].copy_from_slice(&check.to_be_bytes());
    slow.link.sent.clear();
    slow.link.rx.push_back(frame_v4(
        Medium::Ethernet,
        v4_packet([10, 0, 0, 2], OWN4, 1, &redirect),
    ));
    slow.link.rx.extend(long_echo_request(false));
    poll(&mut net, &mut slow, 20_001, 0);
    poll(&mut net, &mut slow, 20_002, usize::MAX);
    assert_eq!(
        for_the_peer(&slow.link.sent),
        [(station(2), 1480), (station(3), 0), (station(3), 1480)]
    );
}

/// The route turns to the host itself and expires between two later
/// fragments: both go to the station of the first.
#[test]
fn the_rest_keeps_its_hop_when_the_new_route_expires() {
    let (mut net, mut slow) = host(false, &[2]);
    let mut icmp = vec![8, 0, 0, 0, 0, 7, 0, 1];
    icmp.resize(3408, 0x5a);
    let check = fold(sum(0, &icmp));
    icmp[2..4].copy_from_slice(&check.to_be_bytes());
    for start in [0, 1448, 2896] {
        let end = icmp.len().min(start + 1448);
        let more = u16::from(end < icmp.len());
        let mut packet = v4_packet(PEER4, OWN4, 1, &icmp[start..end]);
        packet[6..8].copy_from_slice(&(start as u16 / 8 + more * 0x2000).to_be_bytes());
        packet[10..12].fill(0);
        let check = fold(sum(0, &packet[..20]));
        packet[10..12].copy_from_slice(&check.to_be_bytes());
        slow.link.rx.push_back(frame_v4(Medium::Ethernet, packet));
    }
    poll(&mut net, &mut slow, 20_000, 1);
    net.set_routes(&[route(own(false), Some(20_100))]).unwrap();
    net.set_any_ip(true);
    for now in [20_200, 20_300, 20_400] {
        poll(&mut net, &mut slow, now, 1);
    }
    assert_eq!(
        for_the_peer(&slow.link.sent),
        [(station(2), 0), (station(2), 1480), (station(2), 2960)]
    );
}

/// A reply in fragments waits for the router, whose lookup has failed, and a
/// datagram for another neighbor waits for the device, which takes nothing.
/// Then the router says hello. With `sent_last` a datagram went just before,
/// and the reply has the turn. What goes to the peer.
fn after_a_failed_lookup(sent_last: bool) -> Vec<([u8; 6], usize)> {
    let (mut net, mut slow) = host(false, &[3]);
    // A short reply first: the host asks for the router, and gives up.
    let mut short = vec![8, 0, 0, 0, 0, 7, 0, 1];
    let check = fold(sum(0, &short));
    short[2..4].copy_from_slice(&check.to_be_bytes());
    slow.link.rx.push_back(frame_v4(
        Medium::Ethernet,
        v4_packet(PEER4, OWN4, 1, &short),
    ));
    let mut now = 20_000;
    while now < 23_200 {
        poll(&mut net, &mut slow, now, usize::MAX);
        now += 1;
    }
    let udp = net.bind_udp(4000, UDP, UdpOptions::new()).unwrap();
    let to = Endpoint::new(near(false, 3), 9);
    if sent_last {
        net.udp_mut(&udp).send_to(b"x", to).unwrap();
        poll(&mut net, &mut slow, now, usize::MAX);
    }
    net.udp_mut(&udp).send_to(b"x", to).unwrap();
    slow.link.rx.extend(long_echo_request(false));
    poll(&mut net, &mut slow, now, 0);
    slow.link.rx.push_back(hello(false, 2));
    for later in 1..5 {
        poll(&mut net, &mut slow, now + later, usize::MAX);
    }
    for_the_peer(&slow.link.sent)
}

/// The reply has the turn, so its first fragment is tried and refused. The
/// rest goes with it: no receiver can put it together.
#[test]
fn nothing_goes_of_a_datagram_whose_first_fragment_was_refused() {
    assert_eq!(after_a_failed_lookup(true), []);
}

/// The datagram has the turn, and the poll ends at it. The reply is first
/// tried when the router is known, and goes whole.
#[test]
fn a_datagram_not_tried_while_the_device_was_full_goes_whole() {
    let whole = [(station(2), 0), (station(2), 1480)];
    assert_eq!(after_a_failed_lookup(false), whole);
}

/// Only the hop is kept: when the host gives up the address that the first
/// fragment came from, nothing more goes.
#[test]
fn the_rest_is_dropped_with_its_source() {
    for v6 in [false, true] {
        let (mut net, mut slow) = begun(v6);
        let other = |v6, whole| Cidr::new(near(v6, 7), whole).unwrap();
        net.set_ip_addrs(&[other(false, 24), other(true, 64)])
            .unwrap();
        poll(&mut net, &mut slow, 20_001, usize::MAX);
        assert_eq!(for_the_peer(&slow.link.sent), [], "v6={v6}");
    }
}

/// An address that the host takes as its own sends to a closed port. The
/// error crosses no link, so it does not wait for the rest of a datagram that
/// has begun to leave, and the rest still goes.
#[test]
fn an_error_inside_the_host_passes_the_rest() {
    let taken4 = [10, 99, 0, 3];
    let taken6 = [0xfd, 0, 0, 0x99, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3];
    for v6 in [false, true] {
        let (mut net, mut slow) = begun(v6);
        let udp = net.bind_udp(4000, UDP, UdpOptions::new()).unwrap();
        let (taken, frame) = if v6 {
            let packet = udp_packet_v6(taken6, OWN6, 4000, 9);
            (Address::V6(taken6), frame_v6(Medium::Ethernet, packet))
        } else {
            let packet = udp_packet_v4(taken4, OWN4, 4000, 9);
            (Address::V4(taken4), frame_v4(Medium::Ethernet, packet))
        };
        let inside = Route {
            cidr: Cidr::new(taken, if v6 { 128 } else { 32 }).unwrap(),
            ..route(own(v6), None)
        };
        net.set_routes(&[route(near(v6, 2), None), inside]).unwrap();
        net.set_any_ip(true);
        slow.link.rx.push_back(frame);
        poll(&mut net, &mut slow, 20_001, 0);
        let error = net.udp_mut(&udp).take_error().unwrap();
        assert!(error.is_some(), "v6={v6}");
        assert!(goes_on(&mut net, &mut slow, 20_002), "v6={v6}");
    }
}

/// The router's address becomes the broadcast address of a network of the
/// host between two fragments. RFC 1122 section 3.3.6: "When a host sends a
/// datagram to a link-layer broadcast address, the IP destination address
/// MUST be a legal IP broadcast or IP multicast address." IPv6 has no
/// broadcast addresses.
#[test]
fn the_rest_does_not_go_to_every_station() {
    let (mut net, mut slow) = host(false, &[2, 3]);
    net.set_routes(&[route(near(false, 3), None)]).unwrap();
    slow.link.rx.extend(long_echo_request(false));
    poll(&mut net, &mut slow, 20_000, 1);
    assert_eq!(for_the_peer(&slow.link.sent), [(station(3), 0)]);
    slow.link.sent.clear();
    net.set_ip_addrs(&[Cidr::new(own(false), 30).unwrap()])
        .unwrap();
    poll(&mut net, &mut slow, 20_001, usize::MAX);
    assert_eq!(for_the_peer(&slow.link.sent), []);
}

/// The router's address and the destination both become broadcast addresses
/// between two fragments, of two networks. A broadcast address is no
/// router's (Linux takes none for a next hop, `fib_check_nh_v4_gw`,
/// net/ipv4/fib_semantics.c), so the rest has no way to go.
#[test]
fn the_rest_has_no_router_at_a_broadcast_address() {
    let (mut net, mut slow) = host(false, &[2, 3]);
    let peers = Cidr::new(Address::V4([10, 99, 0, 0]), 24).unwrap();
    net.set_routes(&[Route {
        cidr: peers,
        ..route(near(false, 3), None)
    }])
    .unwrap();
    slow.link.rx.extend(echo_request_from([10, 99, 0, 7]));
    poll(&mut net, &mut slow, 20_000, 1);
    assert_eq!(slow.link.sent.len(), 1);
    assert_eq!(slow.link.sent[0][..6], station(3));
    slow.link.sent.clear();
    net.set_ip_addrs(&[
        Cidr::new(own(false), 30).unwrap(),
        Cidr::new(Address::V4([10, 99, 0, 6]), 30).unwrap(),
    ])
    .unwrap();
    poll(&mut net, &mut slow, 20_001, usize::MAX);
    assert_eq!(slow.link.sent, Vec::<Vec<u8>>::new());
}

/// The host takes the router's address as one of its own between two
/// fragments: the rest goes to the station of the first.
#[test]
fn the_rest_keeps_its_hop_when_the_host_takes_the_routers_address() {
    for v6 in [false, true] {
        let (mut net, mut slow) = begun(v6);
        net.set_ip_addrs(&[
            Cidr::new(own(false), 24).unwrap(),
            Cidr::new(near(false, 2), 24).unwrap(),
            Cidr::new(own(true), 64).unwrap(),
            Cidr::new(near(true, 2), 64).unwrap(),
        ])
        .unwrap();
        assert!(
            goes_on(&mut net, &mut slow, 20_001),
            "v6={v6}: {:?}",
            for_the_peer(&slow.link.sent)
        );
    }
}

/// The router's address is a broadcast address of the host for a moment
/// between two fragments. The rest was dropped then, and does not go later.
#[test]
fn the_rest_is_lost_when_the_routers_address_was_a_broadcast_address() {
    let (mut net, mut slow) = host(false, &[2, 3]);
    net.set_routes(&[route(near(false, 3), None)]).unwrap();
    slow.link.rx.extend(long_echo_request(false));
    poll(&mut net, &mut slow, 20_000, 1);
    assert_eq!(for_the_peer(&slow.link.sent), [(station(3), 0)]);
    slow.link.sent.clear();
    for len in [30, 24] {
        net.set_ip_addrs(&[Cidr::new(own(false), len).unwrap()])
            .unwrap();
    }
    for now in 20_001..20_010 {
        slow.link.rx.push_back(hello(false, 3));
        poll(&mut net, &mut slow, now, usize::MAX);
    }
    assert_eq!(for_the_peer(&slow.link.sent), []);
}

/// The peer is a neighbor, and its address becomes a broadcast address of
/// the host between two fragments, or stops being one. Each fragment goes to
/// the station that the address has when the fragment goes (RFC 894: "The
/// broadcast Internet address ... should be mapped to the broadcast Ethernet
/// address").
#[test]
fn the_rest_goes_to_the_station_that_the_peers_address_has_now() {
    let every = [0xff; 6];
    for (lens, stations) in [
        ([24, 30], [station(3), every]),
        ([30, 24], [every, station(3)]),
    ] {
        let (mut net, mut slow) = host(false, &[2, 3]);
        slow.link.rx.extend(echo_request_from([10, 0, 0, 3]));
        poll(&mut net, &mut slow, 20_000, 0);
        for (now, len, room) in [(20_001, lens[0], 1), (20_002, lens[1], usize::MAX)] {
            net.set_ip_addrs(&[Cidr::new(own(false), len).unwrap()])
                .unwrap();
            poll(&mut net, &mut slow, now, room);
        }
        slow.link.rx.push_back(hello(false, 3));
        poll(&mut net, &mut slow, 20_003, usize::MAX);
        poll(&mut net, &mut slow, 20_004, usize::MAX);
        let sent: Vec<_> = slow
            .link
            .sent
            .iter()
            .filter(|f| f[12..14] == [8, 0])
            .map(|f| (f[..6].to_vec(), u16::from_be_bytes([f[20], f[21]])))
            .collect();
        let expected = [
            (stations[0].to_vec(), 0x2000),
            (stations[1].to_vec(), 1480 / 8),
        ];
        assert_eq!(sent, expected, "{lens:?}");
    }
}

/// The same when the host no longer knows the router's station. It asks for
/// it, and neither answers itself nor sends the rest to itself: no answer
/// comes, and the rest is dropped.
#[test]
fn the_rest_goes_nowhere_when_the_host_asks_for_its_own_address() {
    let (mut net, mut slow) = begun(false);
    net.set_ip_addrs(&[
        Cidr::new(own(false), 24).unwrap(),
        Cidr::new(near(false, 2), 24).unwrap(),
    ])
    .unwrap();
    poll(&mut net, &mut slow, 120_000, 0);
    slow.link.sent.clear();
    for now in 120_001..130_000 {
        poll(&mut net, &mut slow, now, usize::MAX);
    }
    let mut asks = hello(false, 1);
    asks[6..12].copy_from_slice(&HOST_MAC);
    asks[22..28].copy_from_slice(&HOST_MAC);
    asks[38..42].copy_from_slice(&[10, 0, 0, 2]);
    assert_eq!(slow.link.sent, vec![asks; 3]);
}

/// The host takes the peer's address too, and has forgotten the router's
/// station. The rest waits for the router's answer, and then goes to it, for
/// the first fragment has gone there: it does not turn back into the host.
#[test]
fn the_rest_waits_for_the_router_when_the_host_takes_the_peers_address() {
    let (mut net, mut slow) = begun(false);
    net.set_ip_addrs(&[
        Cidr::new(own(false), 24).unwrap(),
        Cidr::new(Address::V4(PEER4), 32).unwrap(),
    ])
    .unwrap();
    poll(&mut net, &mut slow, 120_000, 0);
    slow.link.sent.clear();
    poll(&mut net, &mut slow, 120_001, usize::MAX);
    assert_eq!(for_the_peer(&slow.link.sent), []);
    assert_eq!(slow.link.sent.len(), 1);
    slow.link.rx.push_back(hello(false, 2));
    assert!(goes_on(&mut net, &mut slow, 120_002));
}

/// An Echo Request in fragments from 169.254.255.255, "the broadcast address
/// for the Link-Local prefix" (RFC 3927 section 2.6.2), gets no answer: no
/// broadcast address is a source (RFC 1122 section 3.2.1.3).
#[test]
fn the_link_local_broadcast_address_gets_no_answer() {
    let (mut net, mut slow) = host(false, &[]);
    slow.link.rx.extend(echo_request_from([169, 254, 255, 255]));
    poll(&mut net, &mut slow, 20_000, usize::MAX);
    assert!(slow.link.rx.is_empty());
    assert!(slow.link.sent.is_empty());
}

/// The peer's Echo Request with `data` octets, in fragments of at most 1448.
fn echo_request6(data: usize) -> Vec<Vec<u8>> {
    let mut icmp = vec![128, 0, 0, 0, 0, 7, 0, 1];
    icmp.resize(8 + data, 0x5a);
    let whole = v6_packet(PEER6, OWN6, 58, &icmp, Some(2));
    let parts = whole[40..].chunks(1448).enumerate();
    parts
        .map(|(at, part)| {
            let more = u16::from((at + 1) * 1448 < icmp.len());
            let offset = ((at * 1448) as u16 + more).to_be_bytes();
            let mut body = vec![58, 0, offset[0], offset[1], 0, 0, 0, 9];
            body.extend(part);
            frame_v6(Medium::Ethernet, v6_packet(PEER6, OWN6, 44, &body, None))
        })
        .collect()
}

/// The host turned `any_ip` on and holds the router's address, so the peer is
/// the host itself now, and its next Echo Reply crosses no link. It is due at
/// once, also when the rest of a datagram waited for the router until another
/// router reported a smaller path MTU, which ends that datagram (RFC 8201
/// section 4).
#[test]
fn a_reply_inside_the_host_does_not_wait_for_a_datagram_that_is_gone() {
    for begun in [false, true] {
        let (mut net, mut slow) = host(true, &[2, 3]);
        if begun {
            slow.link.rx.extend(echo_request6(3500));
            poll(&mut net, &mut slow, 20_000, 1);
            assert_eq!(for_the_peer(&slow.link.sent), [(station(2), 0)]);
        }
        net.set_ip_addrs(&[
            Cidr::new(own(true), 64).unwrap(),
            Cidr::new(near(true, 2), 64).unwrap(),
        ])
        .unwrap();
        net.set_any_ip(true);
        // The router does not answer, so the host forgets its station.
        for now in (115_000..120_000).step_by(1000) {
            poll(&mut net, &mut slow, now, 0);
            poll(&mut net, &mut slow, now, 1);
        }
        if begun {
            let mut router = OWN6;
            router[15] = 3;
            let mut report = vec![2, 0, 0, 0, 0, 0, 5, 0];
            report.extend(&slow.link.sent[0][14..1214]);
            slow.link.rx.push_back(frame_v6(
                Medium::Ethernet,
                v6_packet(router, OWN6, 58, &report, Some(2)),
            ));
        }
        poll(&mut net, &mut slow, 120_002, usize::MAX);
        assert_eq!(for_the_peer(&slow.link.sent).len(), usize::from(begun));
        slow.link.rx.extend(echo_request6(8));
        let now = Time::from_millis(120_003);
        net.poll_ingress_single(now, &mut slow);
        assert_eq!(net.poll_at(now), Some(now), "begun={begun}");
    }
}
