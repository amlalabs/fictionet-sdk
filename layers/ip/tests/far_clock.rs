//! A call at `now = u64::MAX` (the deadline that never comes) runs at
//! `u64::MAX - 1`, as the framework's `callTime` reads it: no time IP
//! records (its clock, a reassembly's start, a path MTU's time) equals the
//! never-deadline.
#![allow(missing_docs, clippy::pedantic, clippy::nursery)]

use fictionet_codec::checksum::internet;
use fictionet_core::Address;
use fictionet_core::layer::{Layer, Takes};
use fictionet_interface_datagrams::IpSend;
use fictionet_interface_packets::{IpInput, LinkCast, ToIp};
use fictionet_layer_ip::{
    Arenas, Cidr4, Cidr6, Config, FREE, Ip, Limits, Memory, Message, NO_CIDR4, NO_CIDR6,
    NO_MESSAGE, NO_ROUTE4, NO_ROUTE6, Route4, Route6, Slot, layout,
};

const ME: u32 = 0x0a00_0001;
const YOU: u32 = 0x0a00_0002;
const ME6: u128 = 0xfe80_0000_0000_0000_0000_0000_0000_0001;
const FAR: u64 = u64::MAX;

/// The layer's arenas in vectors, sized once when it is made.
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
    type Groups4 = Vec<u32>;
    type Groups6 = Vec<u128>;
    type Peers = Vec<fictionet_layer_ip::Peer>;
}

/// Arenas of vectors with what `layout` says `limits` need.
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
        groups4: vec![fictionet_layer_ip::NO_GROUP4; need.multicast_groups.0],
        groups6: vec![fictionet_layer_ip::NO_GROUP6; need.multicast_groups.1],
        peers: vec![fictionet_layer_ip::NO_PEER; need.peers],
    }
}

/// The layer for an MTU of 1500, reassembling 1504 data octets: this
/// host at `ME`/24 and `ME6`/64.
fn layer() -> Ip<Heap> {
    let limits = Limits::new(1500, 1504);
    let mut l = Ip::new(Config::new(1500), &limits, heap(&limits)).expect("the arenas fit");
    assert!(l.host.add4(Cidr4 {
        address: ME,
        prefix: 24,
    }));
    assert!(l.host.add6(Cidr6 {
        address: ME6,
        prefix: 64,
    }));
    l
}

/// The first of two fragments of a UDP datagram from `YOU` to `ME`.
fn first_fragment() -> Vec<u8> {
    let mut p = vec![0u8; 28];
    p[0] = 0x45;
    p[2..4].copy_from_slice(&28u16.to_be_bytes());
    p[4..6].copy_from_slice(&7u16.to_be_bytes());
    p[6] = 0x20;
    p[8] = 64;
    p[9] = 17;
    p[12..16].copy_from_slice(&YOU.to_be_bytes());
    p[16..20].copy_from_slice(&ME.to_be_bytes());
    let sum = internet(&p[..20]);
    p[10..12].copy_from_slice(&sum.to_be_bytes());
    p
}

fn send(from: u32, to: u32) -> IpSend<u32, ()> {
    IpSend {
        source: Address::v4(from),
        destination: Address::v4(to),
        protocol: 6,
        tos: 0,
        hop_limit: None,
        dont_fragment: false,
        options: (),
        payload: 20,
        receiver_limit: None,
        initializing: false,
    }
}

#[test]
fn a_tick_at_far_keeps_the_clock_below_far() {
    let mut l = layer();
    assert_eq!(l.host.tick(FAR), FAR - 1);
    assert_eq!(l.host.now, FAR - 1);
}

#[test]
fn a_clock_set_at_far_reads_far_minus_one() {
    let mut l = layer();
    l.host.set_now(FAR);
    assert_eq!(l.host.now, FAR - 1);
}

#[test]
fn a_fragment_at_far_starts_its_reassembly_at_far_minus_one() {
    let mut l = layer();
    let p = first_fragment();
    let _ = l.arrive(
        FAR,
        ToIp::Packet(IpInput::Ipv4 {
            bytes: &p,
            link: LinkCast::Unicast,
        }),
    );
    assert_eq!(l.host.now, FAR - 1);
    let started: Vec<u64> = l
        .reasm
        .slots
        .iter()
        .filter(|s| s.phase != fictionet_layer_ip::Phase::Free)
        .map(|s| s.first)
        .collect();
    assert_eq!(started, vec![FAR - 1]);
}

#[test]
fn a_datagram_wrapped_at_far_moves_the_clock_to_far_minus_one() {
    let mut l = layer();
    let mut out = vec![0u8; 40];
    l.wrap(FAR, &send(ME, YOU), &mut out);
    assert_eq!(l.host.now, FAR - 1);
}

#[test]
fn reassembly_expired_at_far_runs_at_far_minus_one() {
    let mut l = layer();
    let p = first_fragment();
    let _ = l.arrive(
        0,
        ToIp::Packet(IpInput::Ipv4 {
            bytes: &p,
            link: LinkCast::Unicast,
        }),
    );
    l.expire(FAR);
    assert_eq!(l.host.now, FAR - 1);
}

#[test]
fn a_prepare_at_far_reads_the_clock_at_far_minus_one() {
    let mut l = layer();
    assert!(l.host.add_route4(Route4 {
        prefix: 0,
        prefix_len: 0,
        gateway: 0x0a00_00fe,
        expires_at: FAR,
    }));
    let _ = l.prepare(FAR);
    assert_eq!(l.host.now, FAR - 1);
}
