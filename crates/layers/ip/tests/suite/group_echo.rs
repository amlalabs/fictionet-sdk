//! An `ICMPv6` Echo Request to a group the host is in. RFC 4443 section
//! 4.2: "An Echo Reply SHOULD be sent in response to an Echo Request message
//! sent to an IPv6 multicast or anycast address. In this case, the source
//! address of the reply MUST be a unicast address belonging to the interface
//! on which the Echo Request message was received." Linux
//! `icmpv6_echo_reply` answers (`echo_ignore_multicast` is 0 by default).
#![allow(missing_docs, clippy::pedantic, clippy::nursery)]

use fictionet_core::layer::{Arrival, Layer, Takes};
use fictionet_interface_packets::{AddressReport, IpInput, ToIp};
use fictionet_layer_ip::{
    Arenas, Cidr4, Cidr6, Config, FREE, Ip, Limits, Memory, Message, NO_CIDR4, NO_CIDR6,
    NO_MESSAGE, NO_ROUTE4, NO_ROUTE6, Route4, Route6, Slot, layout,
};
use fictionet_proto_ip::{icmp, ipv6};

struct Heap;

impl Memory for Heap {
    type Addresses4 = Vec<Cidr4>;
    type Addresses6 = Vec<Cidr6>;
    type Routes4 = Vec<Route4>;
    type Routes6 = Vec<Route6>;
    type Slots = Vec<Slot>;
    type Reassembly = Vec<u8>;
    type Messages = Vec<Message>;
    type MessageBytes = Vec<u8>;
    type PathMtu4 = Vec<fictionet_layer_ip::PathMtu4>;
    type PathMtu6 = Vec<fictionet_layer_ip::Pmtu6>;
}

fn heap(limits: &Limits) -> Arenas<Heap> {
    let need = layout(limits);
    Arenas {
        addresses4: vec![NO_CIDR4; need.addresses4],
        addresses6: vec![NO_CIDR6; need.addresses6],
        routes4: vec![NO_ROUTE4; need.routes4],
        routes6: vec![NO_ROUTE6; need.routes6],
        slots: vec![FREE; need.slots],
        reassembly: vec![0; need.reassembly_bytes],
        messages: vec![NO_MESSAGE; need.messages],
        message_bytes: vec![0; need.messages_bytes],
        path_mtu4: vec![fictionet_layer_ip::NO_PMTU4; need.path_mtu_entries.0],
        path_mtu6: vec![fictionet_layer_ip::NO_PMTU6; need.path_mtu_entries.1],
    }
}

const LIMITS: Limits = Limits::new(1504);

/// The host's address, and the requester's on the same link.
const ME: u128 = 0xfe80_0000_0000_0000_0000_0000_0000_0002;
const PEER: u128 = 0xfe80_0000_0000_0000_0000_0000_0000_0010;
/// Another address of the host, configured before `ME`: RFC 6724 section 5
/// puts neither before the other for `PEER`, and the host takes the first.
const FIRST: u128 = 0xfe80_0000_0000_0000_0000_0000_0000_0011;
const ALL_NODES: u128 = 0xff02_0000_0000_0000_0000_0000_0000_0001;
/// The solicited-node group of `ME` (RFC 4291 section 2.7.1).
const SOLICITED: u128 = 0xff02_0000_0000_0000_0000_0001_ff00_0002;
/// A group the host joins.
const JOINED: u128 = 0xff02_0000_0000_0000_0000_0000_0001_0003;

const fn on_link(address: u128) -> Cidr6 {
    Cidr6 {
        address,
        prefix: 64,
    }
}

/// A host with `addresses`, in the group `JOINED`, its default router
/// `gateway` (zero for none).
fn host_with(addresses: &[Cidr6], gateway: u128) -> Ip<Heap> {
    let mut config = Config::new(1500);
    config.gateway6 = gateway;
    Ip::build(
        config,
        &LIMITS,
        heap(&LIMITS),
        &[],
        addresses,
        &[],
        &[JOINED],
    )
    .expect("builds")
}

fn host() -> Ip<Heap> {
    host_with(&[on_link(ME)], 0)
}

fn packet(next: u8, source: u128, destination: u128, payload: &[u8]) -> Vec<u8> {
    let mut p = vec![0u8; 40 + payload.len()];
    p[40..].copy_from_slice(payload);
    assert!(ipv6::write(
        &mut p,
        &ipv6::Outgoing {
            traffic_class: 0,
            flow_label: 0,
            next_header: next,
            hop_limit: 64,
            source,
            destination,
        }
    ));
    p
}

/// The `ICMPv6` message of an Echo Request with eight octets of data.
fn request(source: u128, destination: u128) -> Vec<u8> {
    let mut m = vec![128u8, 0, 0, 0, 0x12, 0x34, 0, 1, 1, 2, 3, 4, 5, 6, 7, 8];
    assert!(icmp::seal6(source, destination, &mut m));
    m
}

fn arrive(ip: &mut Ip<Heap>, p: &[u8]) {
    let got = ip.arrive(
        0,
        ToIp::Packet(IpInput::Ipv6 {
            bytes: p,
            multicast: true,
        }),
    );
    assert!(
        matches!(got, Arrival::Done),
        "an Echo Request goes no further"
    );
}

/// Every message IP owes, taken now.
fn drain(ip: &mut Ip<Heap>) -> Vec<Vec<u8>> {
    let mut out = Vec::new();
    while let Some(head) = ip.prepare(0) {
        let mut b = vec![0u8; head.len];
        ip.emit(0, &mut b);
        out.push(b);
        assert!(out.len() < 64, "the queue does not drain");
    }
    out
}

/// What the host sends for a whole Echo Request.
fn answers(ip: &mut Ip<Heap>, source: u128, destination: u128) -> Vec<Vec<u8>> {
    arrive(
        ip,
        &packet(58, source, destination, &request(source, destination)),
    );
    drain(ip)
}

/// What the host sends for an Echo Request that comes in two fragments.
fn answers_in_fragments(ip: &mut Ip<Heap>, source: u128, destination: u128) -> Vec<Vec<u8>> {
    let m = request(source, destination);
    // Offset 0 with More Fragments, then offset 1 (in eight octets) without.
    let first = [&[58, 0, 0, 1, 0, 0, 0, 7], &m[..8]].concat();
    let last = [&[58, 0, 0, 8, 0, 0, 0, 7], &m[8..]].concat();
    arrive(ip, &packet(44, source, destination, &first));
    assert_eq!(drain(ip), Vec::<Vec<u8>>::new(), "half a request");
    arrive(ip, &packet(44, source, destination, &last));
    drain(ip)
}

/// The one Echo Reply, from `from` to `to`.
#[track_caller]
fn assert_reply(sent: &[Vec<u8>], from: u128, to: u128) {
    assert_eq!(sent.len(), 1, "one Echo Reply");
    let h = ipv6::fixed(&sent[0]).unwrap();
    assert_eq!((h.source, h.destination, h.next_header), (from, to, 58));
    let m = &sent[0][40..];
    assert_eq!(m[..2], [129, 0]);
    assert_eq!(icmp::checksum6(from, to, m), 0);
    assert_eq!(m[4..], request(to, from)[4..], "the same data");
}

#[track_caller]
fn assert_silent(sent: &[Vec<u8>]) {
    assert_eq!(sent, Vec::<Vec<u8>>::new());
}

#[test]
fn a_reassembled_echo_request_to_a_group_is_answered() {
    for group in [ALL_NODES, SOLICITED, JOINED] {
        assert_reply(&answers_in_fragments(&mut host(), PEER, group), ME, PEER);
    }
}

/// A group the host is not in: nothing, until it joins and after it leaves.
#[test]
fn an_echo_request_to_a_group_the_host_is_not_in_is_not_answered() {
    let other = JOINED + 1;
    let mut ip = host();
    assert_silent(&answers(&mut ip, PEER, other));
    assert_silent(&answers_in_fragments(&mut ip, PEER, other));
    // The solicited-node group of an address of another node.
    assert_silent(&answers(&mut ip, PEER, SOLICITED + 1));
    assert!(ip.host.join_group6(other));
    assert_reply(&answers(&mut ip, PEER, other), ME, PEER);
    assert!(ip.host.leave_group6(other));
    assert_silent(&answers(&mut ip, PEER, other));
}

/// A tentative or duplicate address is not one of the interface's (RFC 4862
/// section 5.4), so a host with no other has no source to answer from.
#[test]
fn a_group_echo_is_never_answered_from_a_tentative_or_duplicate_address() {
    let mut ip = host_with(&[], 0);
    ip.configure6(0, &[on_link(FIRST), on_link(ME)], 0);
    assert_silent(&answers(&mut ip, PEER, ALL_NODES));
    assert_silent(&answers_in_fragments(&mut ip, PEER, ALL_NODES));
    let _ = ip.arrive(0, ToIp::Address(AddressReport::Assigned(ME)));
    assert_reply(&answers(&mut ip, PEER, ALL_NODES), ME, PEER);
    let _ = ip.arrive(0, ToIp::Address(AddressReport::Assigned(FIRST)));
    assert_reply(&answers(&mut ip, PEER, ALL_NODES), FIRST, PEER);
    for address in [FIRST, ME] {
        let _ = ip.arrive(
            0,
            ToIp::Address(AddressReport::Duplicate {
                address,
                ipv6_disabled: false,
            }),
        );
        let sent = answers(&mut ip, PEER, ALL_NODES);
        if address == FIRST {
            assert_reply(&sent, ME, PEER);
        } else {
            assert_silent(&sent);
        }
    }
}

/// RFC 6724 section 5, Rule 3: "Avoid deprecated addresses."
#[test]
fn a_group_echo_is_answered_from_a_deprecated_address_only_without_another() {
    let mut ip = host_with(&[on_link(FIRST), on_link(ME)], 0);
    assert_reply(&answers(&mut ip, PEER, ALL_NODES), FIRST, PEER);
    let _ = ip.arrive(0, ToIp::Address(AddressReport::Deprecated(FIRST)));
    assert_reply(&answers(&mut ip, PEER, ALL_NODES), ME, PEER);
    let _ = ip.arrive(0, ToIp::Address(AddressReport::Deprecated(ME)));
    assert_reply(&answers(&mut ip, PEER, ALL_NODES), FIRST, PEER);
}

/// An address the host only takes packets for under `any_ip` is not one of
/// its interface's: it answers what is sent to it, and never a group.
#[test]
fn a_group_echo_is_never_answered_from_an_any_ip_address() {
    const TAKEN: u128 = 0x2001_0db8_0001_0000_0000_0000_0000_0009;
    const REQUESTER: u128 = TAKEN + 1;
    let mut ip = host_with(&[on_link(ME)], PEER);
    assert!(ip.host.add_route6(
        0,
        Route6 {
            prefix: TAKEN - 9,
            prefix_len: 64,
            gateway: ME,
            expires_at: u64::MAX,
        }
    ));
    ip.set_any_ip(0, true);
    assert_reply(&answers(&mut ip, REQUESTER, TAKEN), TAKEN, REQUESTER);
    assert_reply(&answers(&mut ip, REQUESTER, ALL_NODES), ME, REQUESTER);
}

/// `::` and `::1` are no destinations on a network (RFC 4291 sections 2.5.2
/// and 2.5.3).
#[test]
fn a_group_echo_from_the_unspecified_or_loopback_address_is_not_answered() {
    let mut ip = host();
    for source in [0, 1] {
        assert_silent(&answers(&mut ip, source, ALL_NODES));
        assert_silent(&answers_in_fragments(&mut ip, source, ALL_NODES));
    }
    assert_reply(&answers(&mut ip, PEER, ALL_NODES), ME, PEER);
}

/// A requester off the link is answered through the default router, and not
/// without one.
#[test]
fn a_group_echo_without_a_first_hop_is_not_answered() {
    const FAR: u128 = 0x2001_0db8_0000_0000_0000_0000_0000_0009;
    let mut alone = host();
    assert_silent(&answers(&mut alone, FAR, ALL_NODES));
    let mut routed = host_with(&[on_link(ME)], PEER);
    assert_reply(&answers(&mut routed, FAR, ALL_NODES), ME, FAR);
}

/// The host owes at most the messages its memory has places for; one that
/// comes with none free is not answered, and the next one is.
#[test]
fn a_group_echo_with_no_place_for_the_reply_is_not_answered() {
    let mut ip = host();
    let whole = packet(58, PEER, ALL_NODES, &request(PEER, ALL_NODES));
    for _ in 0..ip.host.icmp.most + 2 {
        arrive(&mut ip, &whole);
    }
    assert_eq!(drain(&mut ip).len(), ip.host.icmp.most);
    assert_reply(&answers(&mut ip, PEER, ALL_NODES), ME, PEER);
}
