//! A call at `now = u64::MAX` (the deadline that never comes) runs at
//! `u64::MAX - 1`, as the framework's `callTime` reads it: no time IP
//! records (its clock, a reassembly's start, a path MTU's time) equals the
//! never-deadline.
#![allow(missing_docs, clippy::pedantic, clippy::nursery)]

use fictionet_codec::checksum::internet;
use fictionet_core::Address;
use fictionet_core::layer::{Layer, Sending, Takes, Told};
use fictionet_interface_datagrams::{DfMode, IpSend, Leading, TooBig};
use fictionet_interface_packets::{IpInput, LinkCast, ToIp};
use fictionet_layer_ip::{
    Arenas, Cidr4, Cidr6, Config, FREE, Ip, Limits, Memory, Message, NO_CIDR4, NO_CIDR6,
    NO_MESSAGE, NO_ROUTE4, NO_ROUTE6, Route4, Route6, SLOTS, Slot, layout, reassembly_bytes,
};

const ME: u32 = 0x0a00_0001;
const YOU: u32 = 0x0a00_0002;
const ME6: u128 = 0xfe80_0000_0000_0000_0000_0000_0000_0001;
const FAR: u64 = u64::MAX;
const GATEWAY: u32 = 0x0a00_00fe;
const LAST_GATEWAY: u32 = 0x0a00_00fd;
const OFF_LINK: u32 = 0x0b00_0001;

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

/// Arenas of vectors with the places and octets `limits` name, as the stack
/// sizes IP's arenas (`fictionet_stack::ip_layer`): the reassembly octets
/// for `limits.slots` = `SLOTS` slots of `limits.data_max` data octets.
fn heap(limits: &Limits) -> Arenas<Heap> {
    assert_eq!(limits.slots, SLOTS);
    Arenas {
        addresses4: vec![NO_CIDR4; limits.addresses4],
        addresses6: vec![NO_CIDR6; limits.addresses6],
        routes4: vec![NO_ROUTE4; limits.routes4],
        routes6: vec![NO_ROUTE6; limits.routes6],
        slots: vec![FREE; limits.slots],
        reassembly: vec![0; reassembly_bytes(limits.data_max)],
        messages: vec![NO_MESSAGE; limits.messages],
        message_bytes: vec![0; layout(limits).messages_bytes],
        path_mtu4: vec![fictionet_layer_ip::NO_PMTU4; limits.path_mtu_entries.0],
        path_mtu6: vec![fictionet_layer_ip::NO_PMTU6; limits.path_mtu_entries.1],
    }
}

/// The layer for an MTU of 1500, reassembling 1504 data octets: this
/// host at `ME`/24 and `ME6`/64.
fn layer() -> Ip<Heap> {
    let limits = Limits::new(1504);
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

fn send(from: u32, to: u32) -> IpSend<u32, Leading> {
    IpSend {
        source: Address::v4(from),
        destination: Address::v4(to),
        protocol: 6,
        tos: 0,
        hop_limit: None,
        df_mode: DfMode::Want,
        options: Leading::NONE,
        payload: 20,
        receiver_limit: None,
        initializing: false,
    }
}

/// A default route through `GATEWAY` that never expires: `expires_at` is
/// `FAR`, and a route is kept while IP's clock is below it.
const PERMANENT: Route4 = Route4 {
    prefix: 0,
    prefix_len: 0,
    gateway: GATEWAY,
    expires_at: FAR,
};

/// A route to `OFF_LINK`'s /8 through `LAST_GATEWAY`, longer than
/// `PERMANENT`'s, kept only while IP's clock is below `FAR - 1`.
const LAST: Route4 = Route4 {
    prefix: 0x0b00_0000,
    prefix_len: 8,
    gateway: LAST_GATEWAY,
    expires_at: FAR - 1,
};

/// Adds `PERMANENT` and `LAST`, before the call whose clock is checked.
fn add_routes(l: &mut Ip<Heap>) {
    assert!(l.host.add_route4(0, PERMANENT));
    assert!(l.host.add_route4(0, LAST));
}

/// IP's clock is exactly `FAR - 1`: a send off the link goes through
/// `PERMANENT`, so the clock is below `FAR` (at `FAR` no route is left), and
/// not through `LAST`, so the clock reached `FAR - 1` (below it, the longer
/// `LAST` would be taken).
fn clock_at_far_minus_one(l: &mut Ip<Heap>) {
    match l.header(&send(ME, OFF_LINK)) {
        Sending::Now(h) => assert_eq!(
            h.requested.next_hop,
            Address::v4(GATEWAY),
            "a clock below FAR - 1 keeps LAST"
        ),
        Sending::Later => panic!("later"),
        Sending::Never(why) => panic!("never, the clock is at FAR: {why:?}"),
    }
}

/// A transport's Packet Too Big taken at `FAR` (discarded: below the IPv6
/// minimum MTU) ticks IP's clock to `FAR - 1`.
#[test]
fn a_tick_at_far_keeps_the_clock_below_far() {
    let mut l = layer();
    add_routes(&mut l);
    l.told(
        FAR,
        TooBig {
            destination: Address::v6(ME6 + 1),
            mtu: 1000,
            quoted: (0, 0),
        },
    );
    clock_at_far_minus_one(&mut l);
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
    add_routes(&mut l);
    let mut out = vec![0u8; 40];
    l.wrap(FAR, &send(ME, YOU), &mut out);
    clock_at_far_minus_one(&mut l);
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
    add_routes(&mut l);
    let _ = l.prepare(FAR);
    clock_at_far_minus_one(&mut l);
}
