//! A call at an older time than IP's clock does not move the clock back:
//! `Host::set_now` and the end of a reassembly keep the later of the clock
//! and the call's time, so a route that has expired stays expired.
#![allow(missing_docs, clippy::pedantic, clippy::nursery)]

use fictionet_codec::checksum::internet;
use fictionet_core::layer::Takes;
use fictionet_interface_packets::{IpInput, LinkCast, ToIp};
use fictionet_layer_ip::{
    Arenas, Cidr4, Cidr6, Config, FREE, Ip, Limits, Memory, Message, NO_CIDR4, NO_CIDR6,
    NO_MESSAGE, NO_ROUTE4, NO_ROUTE6, Route4, Route6, Slot, layout,
};

const ME: u32 = 0x0a00_0001;
const YOU: u32 = 0x0a00_0002;
const GATEWAY: u32 = 0x0a00_00fe;
const FAR4: u32 = 0x0b00_0001;
const ME6: u128 = 0xfe80_0000_0000_0000_0000_0000_0000_0001;
const GATEWAY6: u128 = 0xfe80_0000_0000_0000_0000_0000_0000_00fe;
const FAR6: u128 = 0x2001_0db8_0000_0000_0000_0000_0000_0001;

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
    }
}

/// The layer for an MTU of 1500: this host at `ME`/24 and `ME6`/64.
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

fn arrive4(l: &mut Ip<Heap>, now: u64, bytes: &[u8]) {
    let _ = l.arrive(
        now,
        ToIp::Packet(IpInput::Ipv4 {
            bytes,
            link: LinkCast::Unicast,
        }),
    );
}

fn arrive6(l: &mut Ip<Heap>, now: u64, bytes: &[u8]) {
    let _ = l.arrive(
        now,
        ToIp::Packet(IpInput::Ipv6 {
            bytes,
            multicast: false,
        }),
    );
}

#[test]
fn an_older_ipv4_arrival_does_not_revive_an_expired_route() {
    let mut l = layer();
    assert!(l.host.add_route4(Route4 {
        prefix: 0x0b00_0000,
        prefix_len: 8,
        gateway: GATEWAY,
        expires_at: 800,
    }));
    assert_eq!(l.host.next_hop4_v4(FAR4), Some(GATEWAY));
    arrive4(&mut l, 1000, &[0x45, 0, 0]);
    assert_eq!(l.host.now, 1000);
    assert_eq!(l.host.next_hop4_v4(FAR4), None);
    arrive4(&mut l, 500, &[0x45, 0, 0]);
    assert_eq!(l.host.now, 1000);
    assert_eq!(l.host.next_hop4_v4(FAR4), None);
}

#[test]
fn an_older_ipv6_arrival_does_not_revive_an_expired_route() {
    let mut l = layer();
    assert!(l.host.add_route6(Route6 {
        prefix: 0x2001_0db8 << 96,
        prefix_len: 32,
        gateway: GATEWAY6,
        expires_at: 800,
    }));
    assert_eq!(
        l.host.next_hop6(FAR6),
        Some(fictionet_core::Address::v6(GATEWAY6))
    );
    arrive6(&mut l, 1000, &[0x60, 0, 0]);
    assert_eq!(l.host.now, 1000);
    assert_eq!(l.host.next_hop6(FAR6), None);
    arrive6(&mut l, 500, &[0x60, 0, 0]);
    assert_eq!(l.host.now, 1000);
    assert_eq!(l.host.next_hop6(FAR6), None);
}

#[test]
fn an_older_reassembly_expiry_does_not_revive_an_expired_route() {
    let mut l = layer();
    arrive4(&mut l, 0, &first_fragment());
    assert_eq!(l.host.config.reassembly_timeout_ms, 60_000);
    assert!(l.host.add_route4(Route4 {
        prefix: 0x0b00_0000,
        prefix_len: 8,
        gateway: GATEWAY,
        expires_at: 70_000,
    }));
    arrive4(&mut l, 80_000, &[0x45, 0, 0]);
    assert_eq!(l.host.now, 80_000);
    assert_eq!(l.host.next_hop4_v4(FAR4), None);
    l.expire(65_000);
    assert_eq!(l.host.now, 80_000);
    assert_eq!(l.host.next_hop4_v4(FAR4), None);
}
