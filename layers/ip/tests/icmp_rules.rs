//! The limits on the ICMP messages IP sends and the ICMP messages it
//! acts on: errors under a family budget and a per-host limit, echo
//! replies under the per-host limit, a place kept for the host's own
//! reports, Redirects checked as Linux checks them, source-routed
//! datagrams dropped, and a path MTU learned only once a transport takes
//! the error that reports it.
#![allow(missing_docs, clippy::pedantic, clippy::nursery)]

use fictionet_codec::checksum::internet;
use fictionet_core::IcmpSource;
use fictionet_core::layer::{Arrival, Layer, PairRefusal, Takes};
use fictionet_interface_packets::{IpInput, LinkCast, ToIp};
use fictionet_layer_ip::{
    Arenas, Cidr4, Cidr6, Config, ErrorRate, FREE, Ip, Limits, Memory, Message, NO_CIDR4, NO_CIDR6,
    NO_MESSAGE, NO_ROUTE4, NO_ROUTE6, Route4, Route6, Slot, layout,
};

const ME: u32 = 0x0a00_0001;
const YOU: u32 = 0x0a00_0002;
const GATEWAY: u32 = 0x0a00_00fe;
const FAR: u32 = 0xcb00_710a;
const ME6: u128 = 0x2001_0db8_0000_0000_0000_0000_0000_0001;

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

type Layer4 = Ip<Heap>;

/// This host at `ME`/24 and `ME6`/64, its gateway `GATEWAY`, on `config`.
fn layer_with(mut config: Config) -> Layer4 {
    config.gateway4 = GATEWAY;
    let limits = Limits::new(1500, 1504);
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

fn layer() -> Layer4 {
    layer_with(Config::new(1500))
}

fn v4in(p: &[u8]) -> ToIp<&[u8]> {
    ToIp::Packet(IpInput::Ipv4 {
        bytes: p,
        link: LinkCast::Unicast,
    })
}

/// An IPv4 datagram with `options` (a multiple of four octets).
fn v4_with(protocol: u8, source: u32, destination: u32, options: &[u8], data: &[u8]) -> Vec<u8> {
    let header = 20 + options.len();
    let mut p = vec![0u8; header + data.len()];
    p[0] = 0x40 | (header / 4) as u8;
    p[2..4].copy_from_slice(&((header + data.len()) as u16).to_be_bytes());
    p[8] = 64;
    p[9] = protocol;
    p[12..16].copy_from_slice(&source.to_be_bytes());
    p[16..20].copy_from_slice(&destination.to_be_bytes());
    p[20..header].copy_from_slice(options);
    let sum = internet(&p[..header]);
    p[10..12].copy_from_slice(&sum.to_be_bytes());
    p[header..].copy_from_slice(data);
    p
}

fn v4(protocol: u8, source: u32, destination: u32, data: &[u8]) -> Vec<u8> {
    v4_with(protocol, source, destination, &[], data)
}

/// The first fragment, offset zero with more to come, of datagram `id`.
fn first_fragment(source: u32, id: u16, data: &[u8]) -> Vec<u8> {
    let mut p = v4(17, source, ME, data);
    p[4..6].copy_from_slice(&id.to_be_bytes());
    p[6] = 0x20;
    p[10] = 0;
    p[11] = 0;
    let sum = internet(&p[..20]);
    p[10..12].copy_from_slice(&sum.to_be_bytes());
    p
}

/// Every message owed at `now`, emitted.
fn drain(l: &mut Layer4, now: u64) -> Vec<Vec<u8>> {
    let mut out = Vec::new();
    while let Some(h) = l.prepare(now) {
        let mut b = vec![0u8; h.len];
        l.emit(now, &mut b);
        out.push(b);
    }
    out
}

/// A UDP datagram from `source` no transport takes, refused at `now`: IP
/// owes Protocol Unreachable for it, within the limits.
fn refuse(l: &mut Layer4, now: u64, source: u32) {
    let p = v4(17, source, ME, &[0, 1, 0, 2, 0, 8, 0, 0]);
    let Arrival::Up(up) = l.arrive(now, v4in(&p)) else {
        panic!("up");
    };
    l.refused(now, PairRefusal::Neither(up));
}

fn echo_request(data: &[u8]) -> Vec<u8> {
    let mut echo = vec![8, 0, 0, 0, 0x12, 0x34, 0, 1];
    echo.extend_from_slice(data);
    let sum = internet(&echo);
    echo[2..4].copy_from_slice(&sum.to_be_bytes());
    echo
}

#[test]
fn an_ipv4_reassembly_time_exceeded_goes_through_the_error_limit() {
    // Linux sends it with icmp_send, under the limits every error takes.
    let mut config = Config::new(1500);
    config.icmp_error_rate = ErrorRate {
        burst: 1,
        per_second: 1,
    };
    let mut l = layer_with(config);
    l.arrive(1000, v4in(&first_fragment(YOU, 21, &[3; 16])));
    l.arrive(1000, v4in(&first_fragment(0x0a00_0003, 22, &[3; 16])));
    let out = drain(&mut l, 31_000);
    assert_eq!(out.len(), 1, "one token, one Time Exceeded");
    assert_eq!((out[0][20], out[0][21]), (11, 1));
}

#[test]
fn errors_to_one_host_are_limited_apart_from_the_family_budget() {
    // Linux inet_peer_xrlim_allow with icmp_ratelimit, one second, and
    // XRLIM_BURST_FACTOR, six.
    let mut config = Config::new(1500);
    config.icmp_error_rate = ErrorRate {
        burst: 100,
        per_second: 100,
    };
    let mut l = layer_with(config);
    let mut sent = 0;
    for _ in 0..10 {
        refuse(&mut l, 0, YOU);
        sent += drain(&mut l, 0).len();
    }
    assert_eq!(sent, 6, "six at once to one host");
    refuse(&mut l, 999, YOU);
    assert!(drain(&mut l, 999).is_empty(), "the next a second on");
    refuse(&mut l, 1000, YOU);
    assert_eq!(drain(&mut l, 1000).len(), 1);
    refuse(&mut l, 1000, 0x0a00_0003);
    assert_eq!(drain(&mut l, 1000).len(), 1, "another host has its own");
}

#[test]
fn each_error_takes_one_or_two_tokens_drawn_from_its_own_source() {
    // Linux icmp_global_consume draws each error's cost at random, so an
    // observer counting the errors it draws cannot count the others
    // (CVE-2020-25705). Here the cost is never zero: every error takes a
    // token, so no more than the burst go at once.
    let count = |source: Option<[u8; 32]>| {
        let mut config = Config::new(1500);
        config.icmp_error_rate = ErrorRate {
            burst: 20,
            per_second: 1,
        };
        let mut l = layer_with(config);
        if let Some(seed) = source {
            l.set_icmp_source(IcmpSource::new(seed));
        }
        let mut sent = 0;
        for host in 2..40 {
            refuse(&mut l, 0, 0x0a00_0000 | host);
            sent += drain(&mut l, 0).len();
        }
        sent
    };
    assert_eq!(count(None), 20);
    let drawn = count(Some([7; 32]));
    assert!((10..20).contains(&drawn), "{drawn} errors from 20 tokens");
}

#[test]
fn echo_replies_to_one_host_are_limited() {
    let mut l = layer();
    let p = v4(1, YOU, ME, &echo_request(b"hi"));
    let mut replies = 0;
    for _ in 0..10 {
        assert!(matches!(l.arrive(0, v4in(&p)), Arrival::Done));
        replies += drain(&mut l, 0).len();
    }
    assert_eq!(replies, 6);
    let other = v4(1, 0x0a00_0003, ME, &echo_request(b"hi"));
    assert!(matches!(l.arrive(0, v4in(&other)), Arrival::Done));
    assert_eq!(drain(&mut l, 0).len(), 1, "another host has its own");
}

#[test]
fn errors_never_crowd_a_report_out_of_the_outbox() {
    let mut l = layer();
    for host in 2..12 {
        refuse(&mut l, 0, 0x0a00_0000 | host);
    }
    assert!(l.host.icmp.len > 0);
    assert!(
        l.host.emit_igmp_report(0xe000_0105),
        "a place for the report"
    );
}

/// A Redirect from `from` for datagrams from this host to `FAR` naming
/// `gateway`.
fn redirect(from: u32, gateway: u32) -> Vec<u8> {
    let quoted = v4(17, ME, FAR, &[0; 8]);
    let mut icmp = vec![5, 1, 0, 0];
    icmp.extend_from_slice(&gateway.to_be_bytes());
    icmp.extend_from_slice(&quoted);
    let sum = internet(&icmp);
    icmp[2..4].copy_from_slice(&sum.to_be_bytes());
    v4(1, from, ME, &icmp)
}

#[test]
fn a_redirect_to_no_other_host_on_the_link_is_refused() {
    // Linux __ip_do_redirect: not the current gateway, not multicast,
    // broadcast or this network, and (inet_addr_type) a unicast address
    // that is not this host's.
    for bad in [
        ME,
        0x0a00_00ff,
        u32::MAX,
        0xe000_0005,
        0x0000_0007,
        0x7f00_0001,
        GATEWAY,
    ] {
        let mut l = layer();
        assert_eq!(l.host.next_hop4_for_at(ME, FAR, 0, 0), Some(GATEWAY));
        l.arrive(0, v4in(&redirect(GATEWAY, bad)));
        assert_eq!(
            l.host.next_hop4_for_at(ME, FAR, 0, 0),
            Some(GATEWAY),
            "a Redirect to {bad:#x} is refused"
        );
    }
    let mut l = layer();
    l.arrive(0, v4in(&redirect(GATEWAY, 0x0a00_0005)));
    assert_eq!(l.host.next_hop4_for_at(ME, FAR, 0, 0), Some(0x0a00_0005));
}

#[test]
fn a_source_routed_datagram_is_dropped() {
    // Linux accept_source_route 0: ip_rcv_options drops a datagram with a
    // Loose or Strict Source and Record Route, so no reply goes to an
    // address the route names. The route is complete: its pointer is past
    // its one address.
    const ROUTER: u32 = 0x0a00_0009;
    let mut lsrr = vec![131, 7, 8];
    lsrr.extend_from_slice(&ROUTER.to_be_bytes());
    lsrr.push(0);
    let mut ssrr = lsrr.clone();
    ssrr[0] = 137;
    for route in [&lsrr, &ssrr] {
        let mut l = layer();
        let echo = v4_with(1, YOU, ME, route, &echo_request(b"hi"));
        assert!(matches!(l.arrive(0, v4in(&echo)), Arrival::Done));
        assert!(l.prepare(0).is_none(), "no reply");
        let udp = v4_with(17, YOU, ME, route, &[0, 1, 0, 2, 0, 8, 0, 0]);
        assert!(matches!(l.arrive(0, v4in(&udp)), Arrival::Done));
    }
}

/// A Fragmentation Needed from `GATEWAY` quoting a TCP segment this host
/// sent to `FAR`, reporting `mtu`.
fn fragmentation_needed(mtu: u16) -> Vec<u8> {
    let mut quoted = v4(6, ME, FAR, &[0x10, 0, 0, 80, 0, 0, 0, 1]);
    quoted[2..4].copy_from_slice(&1500u16.to_be_bytes());
    let mut icmp = vec![3, 4, 0, 0, 0, 0];
    icmp.extend_from_slice(&mtu.to_be_bytes());
    icmp.extend_from_slice(&quoted);
    let sum = internet(&icmp);
    icmp[2..4].copy_from_slice(&sum.to_be_bytes());
    v4(1, GATEWAY, ME, &icmp)
}

#[test]
fn a_fragmentation_needed_no_transport_took_changes_no_path() {
    // Linux tcp_v4_err checks the quoted sequence number before
    // tcp_v4_mtu_reduced, and __udp4_lib_err finds the socket before
    // ipv4_sk_update_pmtu: IP's arrival alone lowers no path.
    let mut l = layer();
    let p = fragmentation_needed(1000);
    assert!(matches!(l.arrive(0, v4in(&p)), Arrival::Up(_)));
    assert_eq!(l.host.payload_max4(FAR), 1480);
}
