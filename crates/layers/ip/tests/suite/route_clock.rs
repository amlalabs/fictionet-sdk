//! A call at an older time than IP's clock does not move the clock back:
//! `Host::set_now` and the end of a reassembly keep the later of the clock
//! and the call's time, so a route that has expired stays expired. An IPv6 next hop
//! cached while its route was good is not used once the clock has reached
//! the route's expiry, whichever call moved the clock.
#![allow(missing_docs, clippy::pedantic, clippy::nursery)]

use fictionet_codec::checksum::internet;
use fictionet_core::Address;
use fictionet_core::layer::{Arrival, Holds, Layer, PairRefusal, Sending, Takes, Told};
use fictionet_interface_datagrams::{DfMode, IpSend, Leading, SendRefusal, TooBig};
use fictionet_interface_packets::{IpInput, LinkCast, ToIp};
use fictionet_layer_ip::{
    Arenas, Cidr4, Cidr6, Config, FREE, Ip, Limits, Memory, Message, NO_CIDR4, NO_CIDR6,
    NO_MESSAGE, NO_ROUTE4, NO_ROUTE6, Refused, Route4, Route6, Slot, layout,
};

const ME: u32 = 0x0a00_0001;
const YOU: u32 = 0x0a00_0002;
const GATEWAY: u32 = 0x0a00_00fe;
const FAR4: u32 = 0x0b00_0001;
const ME6: u128 = 0xfe80_0000_0000_0000_0000_0000_0000_0001;
const GATEWAY6: u128 = 0xfe80_0000_0000_0000_0000_0000_0000_00fe;
const FAR6: u128 = 0x2001_0db8_0000_0000_0000_0000_0000_0001;
const YOU6: u128 = 0xfe80_0000_0000_0000_0000_0000_0000_0002;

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
    layer_with(Config::new(1500))
}

/// The same layer with `config`.
fn layer_with(config: Config) -> Ip<Heap> {
    let limits = Limits::new(1504);
    let mut l = Ip::new(config, &limits, heap(&limits)).expect("the arenas fit");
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
    assert!(l.host.add_route4(
        0,
        Route4 {
            prefix: 0x0b00_0000,
            prefix_len: 8,
            gateway: GATEWAY,
            expires_at: 800,
        }
    ));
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
    assert!(l.host.add_route6(
        0,
        Route6 {
            prefix: 0x2001_0db8 << 96,
            prefix_len: 32,
            gateway: GATEWAY6,
            expires_at: 800,
        }
    ));
    assert_eq!(l.host.next_hop6(FAR6), Some(Address::v6(GATEWAY6)));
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
    assert!(l.host.add_route4(
        0,
        Route4 {
            prefix: 0x0b00_0000,
            prefix_len: 8,
            gateway: GATEWAY,
            expires_at: 70_000,
        }
    ));
    arrive4(&mut l, 80_000, &[0x45, 0, 0]);
    assert_eq!(l.host.now, 80_000);
    assert_eq!(l.host.next_hop4_v4(FAR4), None);
    l.expire(65_000);
    assert_eq!(l.host.now, 80_000);
    assert_eq!(l.host.next_hop4_v4(FAR4), None);
}

/// A send of 20 octets from `source` to `destination`.
fn send(source: Address, destination: Address) -> IpSend<u32, Leading> {
    IpSend {
        source,
        destination,
        protocol: 17,
        tos: 0,
        hop_limit: None,
        df_mode: DfMode::Want,
        options: Leading::NONE,
        payload: 20,
        receiver_limit: None,
        initializing: false,
    }
}

fn send4() -> IpSend<u32, Leading> {
    send(Address::v4(ME), Address::v4(YOU))
}

fn send6() -> IpSend<u32, Leading> {
    send(Address::v6(ME6), Address::v6(FAR6))
}

/// An IPv4 packet of `protocol` from `YOU` to `ME` with `data`; `fragment`
/// is its flags and fragment offset.
fn packet4(protocol: u8, fragment: u16, data: &[u8]) -> Vec<u8> {
    let mut p = vec![0u8; 20];
    p[0] = 0x45;
    p[2..4].copy_from_slice(&(20 + data.len() as u16).to_be_bytes());
    p[4..6].copy_from_slice(&7u16.to_be_bytes());
    p[6..8].copy_from_slice(&fragment.to_be_bytes());
    p[8] = 64;
    p[9] = protocol;
    p[12..16].copy_from_slice(&YOU.to_be_bytes());
    p[16..20].copy_from_slice(&ME.to_be_bytes());
    let sum = internet(&p);
    p[10..12].copy_from_slice(&sum.to_be_bytes());
    p.extend_from_slice(data);
    p
}

/// An ICMP Echo from `YOU` to `ME`.
fn echo4() -> Vec<u8> {
    let mut m = [8, 0, 0, 0, 0, 1, 0, 1];
    let sum = internet(&m);
    m[2..4].copy_from_slice(&sum.to_be_bytes());
    packet4(1, 0, &m)
}

/// Sends to `FAR6` at 60000 by a route that expires at 70000, so its next
/// hop is the one cached.
fn cache_hop6(l: &mut Ip<Heap>) {
    assert!(l.host.add_route6(
        0,
        Route6 {
            prefix: 0x2001_0db8 << 96,
            prefix_len: 32,
            gateway: GATEWAY6,
            expires_at: 70_000,
        }
    ));
    l.wrap(60_000, &send6(), &mut [0u8; 60]);
    assert_eq!(l.host.now, 60_000);
    let Sending::Now(h) = l.header(&send6()) else {
        panic!("the route is good until 70000");
    };
    assert_eq!(h.requested.next_hop, Address::v6(GATEWAY6));
}

/// The clock is at 80000 and nothing goes to `FAR6`: its route expired at
/// 70000.
#[track_caller]
fn no_route6(l: &mut Ip<Heap>) {
    assert_eq!(l.host.now, 80_000);
    assert_eq!(l.host.next_hop6(FAR6), None);
    assert!(
        matches!(l.header(&send6()), Sending::Never(SendRefusal::NoRoute)),
        "a send uses the next hop of a route that expired at 70000"
    );
}

#[test]
fn an_ipv4_send_past_the_expiry_leaves_no_ipv6_next_hop() {
    let mut l = layer();
    cache_hop6(&mut l);
    l.wrap(80_000, &send4(), &mut [0u8; 40]);
    no_route6(&mut l);
}

#[test]
fn hop6_does_not_answer_an_expired_next_hop() {
    let mut l = layer();
    cache_hop6(&mut l);
    assert_eq!(
        l.host.hop6(&Address::v6(ME6), FAR6),
        Some(Address::v6(GATEWAY6))
    );
    l.wrap(80_000, &send4(), &mut [0u8; 40]);
    assert_eq!(l.host.now, 80_000);
    assert_eq!(l.host.hop6(&Address::v6(ME6), FAR6), None);
}

#[test]
fn an_older_call_after_the_expiry_leaves_no_ipv6_next_hop() {
    let mut l = layer();
    cache_hop6(&mut l);
    l.wrap(80_000, &send4(), &mut [0u8; 40]);
    arrive6(&mut l, 65_000, &[0x60, 0, 0]);
    no_route6(&mut l);
}

#[test]
fn an_ipv4_echo_past_the_expiry_leaves_no_ipv6_next_hop() {
    let mut l = layer();
    cache_hop6(&mut l);
    arrive4(&mut l, 80_000, &echo4());
    no_route6(&mut l);
}

#[test]
fn an_ipv4_fragment_past_the_expiry_leaves_no_ipv6_next_hop() {
    let mut l = layer();
    cache_hop6(&mut l);
    arrive4(&mut l, 80_000, &first_fragment());
    no_route6(&mut l);
}

#[test]
fn a_reassembly_ended_past_the_expiry_leaves_no_ipv6_next_hop() {
    let mut l = layer();
    arrive4(&mut l, 0, &first_fragment());
    cache_hop6(&mut l);
    l.expire(80_000);
    no_route6(&mut l);
}

#[test]
fn a_path_mtu_told_past_the_expiry_leaves_no_ipv6_next_hop() {
    let mut l = layer();
    cache_hop6(&mut l);
    l.told(
        80_000,
        TooBig {
            destination: Address::v4(YOU),
            mtu: 1400,
            quoted: (1500, 20),
        },
    );
    no_route6(&mut l);
}

#[test]
fn a_message_emitted_past_the_expiry_leaves_no_ipv6_next_hop() {
    let mut l = layer();
    cache_hop6(&mut l);
    arrive4(&mut l, 60_000, &echo4());
    let h = l.prepare(60_000).expect("the echo reply is owed");
    l.emit(80_000, &mut vec![0u8; h.len]);
    no_route6(&mut l);
}

#[test]
fn a_datagram_refused_past_the_expiry_leaves_no_ipv6_next_hop() {
    let mut l = layer();
    cache_hop6(&mut l);
    let p = packet4(99, 0, &[0; 8]);
    let Arrival::Up(up) = l.arrive(
        60_000,
        ToIp::Packet(IpInput::Ipv4 {
            bytes: &p,
            link: LinkCast::Unicast,
        }),
    ) else {
        panic!("a datagram for the transports");
    };
    l.refused(80_000, PairRefusal::Neither(up));
    no_route6(&mut l);
}

#[test]
fn a_reassembled_datagram_refused_past_the_expiry_leaves_no_ipv6_next_hop() {
    let mut l = layer();
    cache_hop6(&mut l);
    arrive4(&mut l, 60_000, &packet4(99, 0x2000, &[0; 8]));
    arrive4(&mut l, 60_000, &packet4(99, 1, &[0; 8]));
    assert!(l.held().is_some());
    l.release(80_000, Some(Some(Refused::Protocol)));
    no_route6(&mut l);
}

/// Under `any_ip` a send from an address the host only takes in reads the
/// route table each time, so it has no next hop once the route has expired.
#[test]
fn an_any_ip_source_has_no_next_hop_past_the_expiry() {
    let taken = 0x2001_0db8_9999_0000_0000_0000_0000_0007;
    let mut l = layer_with(Config::new(1500));
    l.set_any_ip(0, true);
    assert!(l.host.add_route6(
        0,
        Route6 {
            prefix: 0x2001_0db8_9999 << 80,
            prefix_len: 48,
            gateway: ME6,
            expires_at: u64::MAX,
        }
    ));
    cache_hop6(&mut l);
    let from_taken = send(Address::v6(taken), Address::v6(FAR6));
    l.wrap(60_000, &from_taken, &mut [0u8; 60]);
    let Sending::Now(h) = l.header(&from_taken) else {
        panic!("the route is good until 70000");
    };
    assert_eq!(h.requested.next_hop, Address::v6(GATEWAY6));
    l.wrap(80_000, &send4(), &mut [0u8; 40]);
    assert!(matches!(
        l.header(&from_taken),
        Sending::Never(SendRefusal::NoRoute)
    ));
    no_route6(&mut l);
}

/// The end of an IPv4 route is a wake: a send can wait for the link to find
/// its gateway.
#[test]
fn the_wake_names_the_end_of_an_ipv4_route() {
    let mut l = layer();
    let before = l.wake();
    assert!(l.host.add_route4(
        0,
        Route4 {
            prefix: 0x0b00_0000,
            prefix_len: 8,
            gateway: GATEWAY,
            expires_at: 150,
        }
    ));
    let request = send(Address::v4(ME), Address::v4(FAR4));
    assert!(matches!(l.header(&request), Sending::Now(_)));
    assert_eq!(l.wake(), 150);
    assert!(l.prepare(150).is_none());
    assert!(matches!(
        l.header(&request),
        Sending::Never(SendRefusal::NoRoute)
    ));
    assert_eq!(l.wake(), before);
}

/// The end of an IPv6 route is a wake too.
#[test]
fn the_wake_names_the_end_of_an_ipv6_route() {
    let mut l = layer();
    let before = l.wake();
    assert!(l.host.add_route6(
        0,
        Route6 {
            prefix: 0x2001_0db8 << 96,
            prefix_len: 32,
            gateway: GATEWAY6,
            expires_at: 150,
        }
    ));
    assert_eq!(l.wake(), 150);
    l.prepare(150);
    assert_eq!(l.wake(), before);
}

/// A change of the addresses drops the cached next hop: nothing goes from
/// an address given up, and one held again gets the route table's answer.
#[test]
fn an_address_change_leaves_no_ipv6_next_hop() {
    let mut l = layer();
    cache_hop6(&mut l);
    l.configure6(60_000, &[], 0);
    assert!(matches!(
        l.header(&send6()),
        Sending::Never(SendRefusal::Arguments)
    ));
    assert_eq!(l.host.hop6(&Address::v6(ME6), FAR6), None);
    assert!(l.host.add6(Cidr6 {
        address: ME6,
        prefix: 64,
    }));
    let Sending::Now(h) = l.header(&send6()) else {
        panic!("the route is good until 70000");
    };
    assert_eq!(h.requested.next_hop, Address::v6(GATEWAY6));
    l.wrap(80_000, &send4(), &mut [0u8; 40]);
    no_route6(&mut l);
}

/// A route added after a call at 1000 ended at 1000 already: a send right
/// after the add does not go by it.
#[test]
fn a_send_after_a_route_that_ended_before_it_was_added_goes_by_the_default_gateway() {
    let mut old = Vec::new();
    for name in ["an IPv4 arrival", "prepare"] {
        for (at, hop4, hop6) in [(999, YOU, YOU6), (1000, GATEWAY, GATEWAY6)] {
            let mut config = Config::new(1500);
            config.gateway4 = GATEWAY;
            config.gateway6 = GATEWAY6;
            let mut l = layer_with(config);
            if name == "prepare" {
                let _ = l.prepare(at);
            } else {
                arrive4(&mut l, at, &[0x45, 0, 0]);
            }
            assert!(l.host.add_route4(
                at,
                Route4 {
                    prefix: 0x0b00_0000,
                    prefix_len: 8,
                    gateway: YOU,
                    expires_at: 1000,
                }
            ));
            assert!(l.host.add_route6(
                at,
                Route6 {
                    prefix: 0x2001_0db8 << 96,
                    prefix_len: 32,
                    gateway: YOU6,
                    expires_at: 1000,
                }
            ));
            let to_far4 = send(Address::v4(ME), Address::v4(FAR4));
            for (request, hop) in [(to_far4, Address::v4(hop4)), (send6(), Address::v6(hop6))] {
                let Sending::Now(h) = l.header(&request) else {
                    panic!("{name}: there is a route at {at}");
                };
                if h.requested.next_hop != hop {
                    old.push((name, at, h.requested.next_hop));
                }
            }
        }
    }
    assert_eq!(old, [], "sends by a route that has ended");
}
