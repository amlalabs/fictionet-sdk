//! The IP layer alone: IPv4 and IPv6 packets up to a transport or dropped,
//! ICMP echo answered, a transport's refusal answered with Destination
//! Unreachable, and headers written for the transports' units.
#![allow(missing_docs, clippy::pedantic, clippy::nursery)]

use fictionet_codec::checksum::internet;
use fictionet_core::Address;
use fictionet_core::endpoints::{ipv4_id_bucket, ipv4_id_start};
use fictionet_core::layer::{Arrival, Header, Holds, Layer, PairRefusal, Retry, Sending, Takes};
use fictionet_interface_datagrams::{
    DfMode, IpSend, Leading, PortUnreachable, SendRefusal, Up, Upward,
};
use fictionet_interface_packets::{
    AddressUnreachable, Frame, IpInput, LinkCast, ToIp, UnreachableReason,
};
use fictionet_layer_ip::{
    Above, Arenas, Cidr4, Cidr6, Config, FREE, GroupReport, ID4_BUCKETS, Ip, Limits, Memory,
    Message, NO_CIDR4, NO_CIDR6, NO_MESSAGE, NO_ROUTE4, NO_ROUTE6, Route4, Route6, SLOTS, Slot,
    common_prefix_len6, layout, lookup4, lookup6, prefer6, scope6, select_source4, select_source6,
};
use fictionet_proto_ip::ip::Direction;
use fictionet_proto_ip::ipv4;

use super::repeated::Repeated;

/// The header the IPv4 codec reads of `p`, as a host it is for reads it.
fn header4(p: &[u8]) -> Option<ipv4::Header> {
    ipv4::decode(p, Direction::Deliver).ok()
}

/// What a transport that took `record` as about a packet it sent hands IP:
/// the path a Fragmentation Needed or Packet Too Big in it reports.
fn report(record: &Above<'_>) -> Option<fictionet_interface_datagrams::TooBig> {
    match record {
        Up::Upward(Upward::Error { e, .. }) => e.too_big(),
        _ => None,
    }
}

const ME: u32 = 0x0a00_0001;
const YOU: u32 = 0x0a00_0002;
const ME6: u128 = 0xfe80_0000_0000_0000_0000_0000_0000_0001;
const YOU6: u128 = 0xfe80_0000_0000_0000_0000_0000_0000_0002;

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

/// The layer for an MTU of 1500, reassembling 1504 data octets: this
/// host at `ME`/24 and `ME6`/64.
fn layer() -> Ip<Heap> {
    layer_with(Config::new(1500))
}

/// The layer `layer` makes, on the configuration `config` its user gives.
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

fn ip() -> Ip<Heap> {
    layer()
}

/// A packet from the link as IP takes it: IPv4 in a frame to this host
/// alone.
fn arrive4<'a>(
    l: &mut Ip<Heap>,
    p: &'a [u8],
) -> Arrival<Above<'a>, fictionet_interface_packets::Taken> {
    l.arrive(
        0,
        ToIp::Packet(IpInput::Ipv4 {
            bytes: p,
            link: LinkCast::Unicast,
        }),
    )
}

/// IPv6 in a frame to this host alone.
fn arrive6<'a>(
    l: &mut Ip<Heap>,
    p: &'a [u8],
) -> Arrival<Above<'a>, fictionet_interface_packets::Taken> {
    l.arrive(
        0,
        ToIp::Packet(IpInput::Ipv6 {
            bytes: p,
            multicast: false,
        }),
    )
}

/// What IP hands up for `p`, which must go up.
fn handed<'a>(a: Arrival<Above<'a>, fictionet_interface_packets::Taken>) -> Above<'a> {
    match a {
        Arrival::Up(r) => r,
        _ => panic!("handed up"),
    }
}

fn v4(protocol: u8, source: u32, destination: u32, payload: &[u8]) -> Vec<u8> {
    let mut p = vec![0u8; 20 + payload.len()];
    p[0] = 0x45;
    p[2..4].copy_from_slice(&((20 + payload.len()) as u16).to_be_bytes());
    p[8] = 64;
    p[9] = protocol;
    p[12..16].copy_from_slice(&source.to_be_bytes());
    p[16..20].copy_from_slice(&destination.to_be_bytes());
    let sum = internet(&p[..20]);
    p[10..12].copy_from_slice(&sum.to_be_bytes());
    p[20..].copy_from_slice(payload);
    p
}

fn v6(next: u8, source: u128, destination: u128, payload: &[u8]) -> Vec<u8> {
    let mut p = vec![0u8; 40 + payload.len()];
    p[0] = 0x60;
    p[4..6].copy_from_slice(&(payload.len() as u16).to_be_bytes());
    p[6] = next;
    p[7] = 64;
    p[8..24].copy_from_slice(&source.to_be_bytes());
    p[24..40].copy_from_slice(&destination.to_be_bytes());
    p[40..].copy_from_slice(payload);
    p
}

#[test]
fn a_datagram_to_us_goes_up_with_its_addresses() {
    let mut l = ip();
    let p = v4(17, YOU, ME, &[1; 12]);
    match arrive4(&mut l, &p) {
        Arrival::Up(r) => {
            let Up::Upward(Upward::Transport { protocol, d }) = r else {
                panic!("a datagram for a transport");
            };
            assert_eq!(protocol, 17);
            assert_eq!((d.start, d.end), (20, 32));
            assert_eq!(d.packet, &p[..]);
            let (src, dst) = d.addresses();
            assert_eq!((src, dst), (Address::v4(YOU), Address::v4(ME)));
            assert!(d.reply_allowed);
        }
        _ => panic!("up"),
    }
}

#[test]
fn malformed_or_misaddressed_datagrams_are_dropped() {
    let mut l = ip();
    let good = v4(17, YOU, ME, &[1; 12]);
    let mut bad_sum = good.clone();
    bad_sum[10] ^= 1;
    let mut bad_version = good.clone();
    bad_version[0] = 0x55;
    let mut long_total = good.clone();
    long_total[3] = 200;
    let other = v4(17, YOU, 0x0a00_0009, &[1; 12]);
    let group_source = v4(17, 0xe000_0001, ME, &[1; 12]);
    let mut fragment = v4(17, YOU, ME, &[1; 12]);
    fragment[6] = 0x20;
    let sum = {
        fragment[10] = 0;
        fragment[11] = 0;
        internet(&fragment[..20])
    };
    fragment[10..12].copy_from_slice(&sum.to_be_bytes());
    for p in [
        bad_sum,
        bad_version,
        long_total,
        other,
        group_source,
        fragment,
    ] {
        assert!(matches!(arrive4(&mut l, &p), Arrival::Done));
    }
    assert!(header4(&good).is_some());
}

/// IPv4 from the link as `link`.
fn arrive4_as<'a>(
    l: &mut Ip<Heap>,
    link: LinkCast,
    p: &'a [u8],
) -> Arrival<Above<'a>, fictionet_interface_packets::Taken> {
    l.arrive(0, ToIp::Packet(IpInput::Ipv4 { bytes: p, link }))
}

#[test]
fn invalid_sources_and_link_broadcast_unicasts_are_dropped() {
    let mut l = ip();
    // RFC 1122 3.2.1.3: loopback, directed-broadcast, limited-broadcast and
    // multicast sources are invalid.
    for from in [0x7f00_0001, 0x0a00_00ff, u32::MAX, 0xe000_0001] {
        let p = v4(17, from, ME, &[1; 8]);
        assert!(matches!(arrive4(&mut l, &p), Arrival::Done));
    }
    // RFC 1122 3.2.1.3 (g): a loopback destination never arrives from a link.
    let p = v4(17, YOU, 0x7f00_0001, &[1; 8]);
    assert!(matches!(arrive4(&mut l, &p), Arrival::Done));
    // RFC 1122 3.3.6: a unicast destination sent as a link-layer broadcast.
    let p = v4(17, YOU, ME, &[1; 8]);
    assert!(matches!(
        arrive4_as(&mut l, LinkCast::Broadcast, &p),
        Arrival::Done
    ));
    let p = v4(17, YOU, u32::MAX, &[1; 8]);
    assert!(matches!(
        arrive4_as(&mut l, LinkCast::Broadcast, &p),
        Arrival::Up(_)
    ));
}

#[test]
fn own_ipv4_sources_are_allowed_only_on_a_loopback_link() {
    let mut l = ip();
    let unicast = v4(17, ME, ME, &[1; 8]);
    assert!(matches!(arrive4(&mut l, &unicast), Arrival::Done));
    let broadcast = v4(17, ME, u32::MAX, &[1; 8]);
    assert!(matches!(
        arrive4_as(&mut l, LinkCast::Broadcast, &broadcast),
        Arrival::Done
    ));
    l.set_acquiring4(true);
    let acquisition = v4(17, ME, YOU, &[1; 8]);
    assert!(matches!(arrive4(&mut l, &acquisition), Arrival::Done));
    let mut looped = layer_with(Config {
        loopback: true,
        ..Config::new(1500)
    });
    assert!(matches!(arrive4(&mut looped, &unicast), Arrival::Up(_)));
    assert!(matches!(
        arrive4_as(&mut looped, LinkCast::Broadcast, &broadcast),
        Arrival::Up(_)
    ));
}

/// RFC 4291 section 2.7 with erratum 3480: a packet to an interface-local
/// group is for this host only on a loopback link, and only to the all-nodes
/// one, the only one it is in. No error is owed about any other.
#[test]
fn a_loopback_link_takes_a_packet_to_the_interface_local_all_nodes_group() {
    const ALL_NODES: u128 = 0xff01 << 112 | 1;
    // An option of action 10 earns an error even about a packet to a group.
    let refused = [17, 0, 0x80, 4, 0, 0, 0, 0];
    for loopback in [false, true] {
        let mut l = layer_with(Config {
            loopback,
            ..Config::new(1500)
        });
        for destination in [ALL_NODES, 0xff01 << 112 | 2, 0xff11 << 112 | 0x101] {
            assert!(!l.host.join_group6(destination));
            let taken = loopback && destination == ALL_NODES;
            if loopback {
                let p = v6(17, YOU6, destination, &[1; 8]);
                assert_eq!(matches!(arrive6(&mut l, &p), Arrival::Up(_)), taken);
            }
            let p = v6(60, YOU6, destination, &refused);
            assert!(matches!(arrive6(&mut l, &p), Arrival::Done));
            let owed = l.prepare(0).map(|h| h.len);
            if let Some(len) = owed {
                l.emit(0, &mut vec![0; len]);
            }
            assert_eq!(
                owed.is_some(),
                taken,
                "an error about one to {destination:#x}, loopback {loopback}"
            );
        }
    }
}

#[test]
fn what_ip_says_of_a_datagram_follows_rfc_1122() {
    let mut l = ip();
    // RFC 1122 3.2.2 forbids an error for a datagram sent as a link-layer
    // broadcast; Linux's __icmp_send sends none for one in any frame not
    // to this host alone ("if (skb_in->pkt_type != PACKET_HOST) goto
    // out;"), a link-layer multicast too.
    let p = v4(17, YOU, ME, &[1; 8]);
    let up = handed(arrive4_as(&mut l, LinkCast::Multicast, &p));
    let Up::Upward(Upward::Transport { d, .. }) = up else {
        panic!("a datagram");
    };
    assert!(!d.reply_allowed);
    l.refused(0, PairRefusal::Neither(up));
    assert!(
        l.prepare(0).is_none(),
        "an error for a link-layer multicast"
    );
    let up = handed(arrive4(&mut l, &p));
    let Up::Upward(Upward::Transport { d, .. }) = up else {
        panic!("a datagram");
    };
    assert!(d.reply_allowed);
    // A this-network source does not define a single host.
    let p = v4(17, 0x0000_0005, ME, &[1; 8]);
    let up = handed(arrive4(&mut l, &p));
    let Up::Upward(Upward::Transport { d, .. }) = up else {
        panic!("a datagram");
    };
    assert!(!d.reply_allowed);
    l.refused(0, PairRefusal::Neither(up));
    assert!(l.prepare(0).is_none(), "no error to a this-network source");
    // RFC 1122 3.3.6: {0, 0} is a broadcast a host SHOULD accept.
    let p = v4(17, YOU, 0, &[1; 8]);
    let Up::Upward(Upward::Transport { d, .. }) = handed(arrive4(&mut l, &p)) else {
        panic!("a datagram");
    };
    assert!(d.directed_broadcast && !d.reply_allowed);
}

#[test]
fn transport_receives_ip_and_link_destination_class() {
    let mut ip = ip();
    for (destination, link, unicast) in [
        (ME, LinkCast::Unicast, true),
        (ME, LinkCast::Multicast, false),
        (0x0a00_00ff, LinkCast::Unicast, false),
        (u32::MAX, LinkCast::Unicast, false),
        (0xe000_0001, LinkCast::Unicast, false),
    ] {
        let packet = v4(6, YOU, destination, &[0; 20]);
        let Up::Upward(Upward::Transport { d, .. }) = handed(arrive4_as(&mut ip, link, &packet))
        else {
            panic!("a datagram");
        };
        assert_eq!(
            d.to_host() && matches!(d.link, LinkCast::Unicast),
            unicast,
            "IPv4 {destination:#x}"
        );
    }
    for (destination, multicast, unicast) in [
        (ME6, false, true),
        (ME6, true, false),
        (0xff02 << 112 | 1, false, false),
    ] {
        let packet = v6(6, YOU6, destination, &[0; 20]);
        let Up::Upward(Upward::Transport { d, .. }) = handed(ip.arrive(
            0,
            ToIp::Packet(IpInput::Ipv6 {
                bytes: &packet,
                multicast,
            }),
        )) else {
            panic!("a datagram");
        };
        assert_eq!(
            d.to_host() && matches!(d.link, LinkCast::Unicast),
            unicast,
            "IPv6 {destination:#x}"
        );
    }
}

#[test]
fn a_send_with_mixed_versions_gets_no_header() {
    let mut l = ip();
    let mut d = send(ME, YOU);
    d.source = Address::v6(ME6);
    assert!(matches!(
        l.header(&d),
        Sending::Never(SendRefusal::Arguments)
    ));
}

#[test]
fn broadcasts_go_up() {
    let mut l = ip();
    for to in [u32::MAX, 0x0a00_00ff] {
        assert!(matches!(
            arrive4(&mut l, &v4(17, YOU, to, &[0; 8])),
            Arrival::Up(_)
        ));
    }
}

#[test]
fn an_echo_is_answered_with_its_data() {
    let mut l = ip();
    let mut echo = vec![8, 0, 0, 0, 0x12, 0x34, 0, 1, b'h', b'i'];
    let sum = internet(&echo);
    echo[2..4].copy_from_slice(&sum.to_be_bytes());
    assert!(matches!(
        arrive4(&mut l, &v4(1, YOU, ME, &echo)),
        Arrival::Done
    ));
    let h = l.prepare(0).expect("a reply is owed");
    assert_eq!(h.requested.next_hop, Address::v4(YOU));
    let mut out = vec![0u8; h.len];
    l.emit(0, &mut out);
    let reply = header4(&out).expect("a well-formed reply");
    assert_eq!(
        (reply.source, reply.destination, reply.protocol),
        (ME, YOU, 1)
    );
    assert_eq!(
        &out[20..],
        &{
            let mut r = echo.clone();
            r[0] = 0;
            r[2] = 0;
            r[3] = 0;
            let s = internet(&r);
            r[2..4].copy_from_slice(&s.to_be_bytes());
            r
        }[..]
    );
}

/// An address of the host is its own first hop, whatever router the host has,
/// as in Linux, whose `local` table comes before any other. An answer to one
/// keeps that hop when the owed messages are checked again.
#[test]
fn an_answer_to_another_address_of_the_host_goes_to_that_address() {
    let other = 0x0a01_0001;
    let mut l = layer_with(Config {
        loopback: true,
        gateway4: 0x0a00_00fe,
        ..Config::new(1500)
    });
    assert!(l.host.add4(Cidr4 {
        address: other,
        prefix: 24,
    }));
    let request = v4(1, other, ME, &echo_request(b"ping"));
    assert!(matches!(arrive4(&mut l, &request), Arrival::Done));
    let hop = |l: &mut Ip<Heap>| l.prepare(0).map(|unit| unit.requested.next_hop);
    let written = hop(&mut l);
    l.set_any_ip(0, false);
    assert_eq!(
        (written, hop(&mut l)),
        (Some(Address::v4(other)), Some(Address::v4(other)))
    );
}

/// A wait for one hop holds back only messages to that hop. When the message
/// that waited is dropped, the one behind it is ready, as `wake` and
/// `prepare` say too.
#[test]
fn a_message_behind_a_dropped_one_that_waited_is_ready() {
    let far = 0x0808_0808;
    let mut l = layer_with(Config {
        gateway4: 0x0a00_00fe,
        ..Config::new(1500)
    });
    for from in [far, YOU] {
        let request = v4(1, from, ME, &echo_request(b"ping"));
        assert!(matches!(arrive4(&mut l, &request), Arrival::Done));
    }
    let first = l.prepare(0).expect("the reply to the far host");
    assert_eq!(first.requested.next_hop, Address::v4(0x0a00_00fe));
    l.deferred_for(0, Retry::OnLowerProgress);
    assert!(!l.ready(0), "it waits for the link");
    l.set_gateway4(0, 0, None);
    assert_eq!((l.host.icmp.len, l.wake()), (1, 0), "one reply is due now");
    assert!(l.ready(0), "and it is ready");
    let second = l.prepare(0).expect("the reply on the link");
    assert_eq!(second.requested.next_hop, Address::v4(YOU));
}

/// An Echo Request of any code is answered, as Linux answers it: RFC 792
/// gives the request code 0 and says nothing of another. The Echo Reply has
/// code 0, the one RFC 792 gives it.
#[test]
fn an_echo_request_of_any_code_is_answered() {
    for code in 0..=255u8 {
        let mut l = ip();
        let mut echo = vec![8, code, 0, 0, 0x12, 0x34, 0, 1, b'h', b'i'];
        let sum = internet(&echo);
        echo[2..4].copy_from_slice(&sum.to_be_bytes());
        let _ = arrive4(&mut l, &v4(1, YOU, ME, &echo));
        let h = l.prepare(0).expect("a reply is owed");
        let mut out = vec![0u8; h.len];
        l.emit(0, &mut out);
        assert_eq!(out[20..22], [0, 0], "an Echo Reply of code 0 to {code}");
        assert_eq!(out[24..], echo[4..]);
    }
}

/// An Echo Request to a broadcast or multicast address is discarded (RFC
/// 1122 section 3.2.2.6 lets it be), whatever its code.
#[test]
fn an_echo_request_of_any_code_to_many_hosts_is_discarded() {
    for to in [u32::MAX, 0x0a00_00ff, 0xe000_0001] {
        for code in 0..=255u8 {
            let mut l = ip();
            let mut echo = vec![8, code, 0, 0, 0x12, 0x34, 0, 1, b'h', b'i'];
            let sum = internet(&echo);
            echo[2..4].copy_from_slice(&sum.to_be_bytes());
            assert!(matches!(
                arrive4(&mut l, &v4(1, YOU, to, &echo)),
                Arrival::Done
            ));
            assert!(l.prepare(0).is_none(), "code {code} to {to:x}");
        }
    }
}

/// RFC 1122 section 3.2.2.6: "Every host MUST implement an ICMP Echo server
/// function": requests that come together are each answered, while there is
/// a place for the reply.
#[test]
fn echo_requests_that_come_together_are_each_answered() {
    let mut l = ip();
    for k in 0..4 {
        let p = v4(1, YOU + k, ME, &echo_request(b"hi"));
        assert!(matches!(arrive4(&mut l, &p), Arrival::Done));
    }
    for k in 0..4 {
        let h = l.prepare(0).expect("a reply is owed");
        assert_eq!(h.requested.next_hop, Address::v4(YOU + k));
        let mut out = vec![0u8; h.len];
        l.emit(0, &mut out);
    }
    assert!(l.prepare(0).is_none());
}

/// A reply longer than any datagram this host puts together takes no octets
/// from the others: as many requests as there are places, each as long as the
/// link carries, are answered behind one of 4,000 octets.
#[test]
fn an_echo_too_long_to_receive_takes_no_room_from_the_others() {
    let echo6 = |data: &[u8]| {
        let mut p = v6(58, YOU6, ME6, &echo_request(data));
        p[40] = 128;
        p[42..44].fill(0);
        let mut summed = p[8..40].to_vec();
        summed.extend_from_slice(&(p.len() as u32 - 40).to_be_bytes());
        summed.extend_from_slice(&58u32.to_be_bytes());
        summed.extend_from_slice(&p[40..]);
        p[42..44].copy_from_slice(&internet(&summed).to_be_bytes());
        p
    };
    for six in [false, true] {
        let mut l = ip();
        for data in std::iter::once(4000).chain([1400; fictionet_layer_ip::QUEUE]) {
            let data = vec![7; data];
            if six {
                assert!(matches!(arrive6(&mut l, &echo6(&data)), Arrival::Done));
            } else {
                let p = v4(1, YOU, ME, &echo_request(&data));
                assert!(matches!(arrive4(&mut l, &p), Arrival::Done));
            }
        }
        let mut replies = 0;
        while let Some(h) = l.prepare(0) {
            let mut out = vec![0u8; h.len];
            l.emit(0, &mut out);
            replies += usize::from(h.len == if six { 1448 } else { 1428 });
        }
        assert_eq!(replies, fictionet_layer_ip::QUEUE, "IPv6: {six}");
    }
}

/// Echo Replies are not held back by the limit on ICMP errors, as in Linux,
/// whose default `icmp_ratemask` leaves type 0 out: twenty requests in one
/// millisecond, twice the errors that may leave at once, are each answered.
#[test]
fn echo_replies_are_not_rate_limited() {
    let mut l = ip();
    for k in 0..20 {
        let p = v4(1, YOU, ME, &echo_request(b"hi"));
        assert!(matches!(arrive4(&mut l, &p), Arrival::Done));
        let h = l.prepare(0).unwrap_or_else(|| panic!("no reply {k}"));
        let mut out = vec![0u8; h.len];
        l.emit(0, &mut out);
        assert_eq!(out[20], 0, "an Echo Reply");
    }
}

/// An Echo Request of `data` with its checksum.
fn echo_request(data: &[u8]) -> Vec<u8> {
    let mut echo = vec![8, 0, 0, 0, 0x12, 0x34, 0, 1];
    echo.extend_from_slice(data);
    let sum = internet(&echo);
    echo[2..4].copy_from_slice(&sum.to_be_bytes());
    echo
}

/// With the one place for an owed message taken, an Echo Request waits, and
/// time does not move for it. A Redirect needs no place (RFC 1122 3.2.2.2), so
/// it is read at once. A message whose checksum does not verify, or that ends
/// before its eighth octet, is dropped at once (RFC 1122 3.2.2), and time moves.
#[test]
fn a_damaged_ipv4_control_message_is_dropped_while_no_place_is_free() {
    let summed = |mut message: Vec<u8>| {
        message[2..4].fill(0);
        let sum = internet(&message);
        message[2..4].copy_from_slice(&sum.to_be_bytes());
        message
    };
    for (kind, waits) in [(8, 11), (5, 0)] {
        let mut good = vec![kind, 0, 0, 0, 10, 0, 0, 9];
        good.extend_from_slice(&v4(17, ME, 0x0a01_0001, &[1; 8]));
        let good = summed(good);
        let mut wrong = good.clone();
        wrong[2] ^= 0x55;
        let short = summed(good[..6].to_vec());
        for (name, message, wake) in [
            ("good", good, waits),
            ("checksum", wrong, 0),
            ("short", short, 0),
        ] {
            let mut limits = Limits::new(1504);
            limits.messages = 1 + limits.slots;
            let mut l = Ip::new(Config::new(1500), &limits, heap(&limits)).expect("the arenas fit");
            assert!(l.host.add4(Cidr4 {
                address: ME,
                prefix: 24,
            }));
            let mut arrive = |now, message: &[u8]| {
                let p = v4(1, YOU, ME, message);
                let link = LinkCast::Unicast;
                let a = l.arrive(now, ToIp::Packet(IpInput::Ipv4 { bytes: &p, link }));
                assert!(matches!(a, Arrival::Done));
                if now == 10 {
                    assert!(l.prepare(10).is_some(), "the echo reply is owed");
                    l.deferred(10);
                }
                l.wake()
            };
            assert_eq!(arrive(10, &echo_request(b"hi")), 11);
            assert_eq!(arrive(20, &message), wake, "type {kind}, {name}");
        }
    }
}

#[test]
fn ipv4_source_routes_are_discarded_before_delivery_or_reply() {
    for kind in [131, 137] {
        let with_route = |mut packet: Vec<u8>| {
            // The pointer is past the only hop, so the source route is complete.
            packet.splice(20..20, [kind, 7, 8, 10, 0, 0, 9, 0]);
            packet[0] = 0x47;
            let length = packet.len() as u16;
            packet[2..4].copy_from_slice(&length.to_be_bytes());
            packet[10..12].fill(0);
            let sum = internet(&packet[..28]);
            packet[10..12].copy_from_slice(&sum.to_be_bytes());
            packet
        };

        let mut host = ip();
        let datagram = with_route(v4(17, YOU, ME, &[0, 1, 0, 2, 0, 8, 0, 0]));
        assert!(matches!(arrive4(&mut host, &datagram), Arrival::Done));

        let echo = with_route(v4(1, YOU, ME, &echo_request(b"hi")));
        assert!(matches!(arrive4(&mut host, &echo), Arrival::Done));
        assert!(host.prepare(0).is_none());

        let mut acquiring = unaddressed();
        acquiring.set_acquiring4(true);
        let offer = with_route(offer_to(0x0a00_0005));
        assert!(matches!(arrive4(&mut acquiring, &offer), Arrival::Done));
    }
}

#[test]
fn an_echo_from_this_network_is_not_answered() {
    // RFC 1122 3.2.1.3: {0, n} is a source only, never a reply's
    // destination.
    let mut l = ip();
    let p = v4(1, 0x0000_0005, ME, &echo_request(b"hi"));
    assert!(matches!(arrive4(&mut l, &p), Arrival::Done));
    assert!(l.prepare(0).is_none());
}

#[test]
fn an_echo_too_long_to_send_whole_is_answered_in_fragments() {
    // RFC 1122 3.2.2.6: "Data received in an ICMP Echo Request MUST be
    // entirely included in the resulting Echo Reply."
    let limits = Limits::new(1504);
    let mut l = Ip::new(Config::new(68), &limits, heap(&limits)).expect("the arenas fit");
    assert!(l.host.add4(Cidr4 {
        address: ME,
        prefix: 24,
    }));
    let data: Vec<u8> = (0..100u8).collect();
    let p = v4(1, YOU, ME, &echo_request(&data));
    assert!(matches!(arrive4(&mut l, &p), Arrival::Done));
    let mut reply = Vec::new();
    let mut identifications = Vec::new();
    while let Some(h) = l.prepare(0) {
        assert!(h.len <= 68, "the MTU of the link");
        let mut out = vec![0u8; h.len];
        l.emit(0, &mut out);
        let fragment = header4(&out).expect("a well-formed fragment");
        assert_eq!((fragment.source, fragment.destination), (ME, YOU));
        assert_eq!(usize::from(fragment.fragment_offset) * 8, reply.len());
        reply.extend_from_slice(&out[20..]);
        assert_eq!(fragment.more_fragments, reply.len() < 108);
        identifications.push(fragment.identification);
    }
    assert_eq!(identifications, [identifications[0]; 3]);
    assert_eq!(
        (reply[0], reply[1], &reply[4..8]),
        (0, 0, &[0x12, 0x34, 0, 1][..])
    );
    assert_eq!(&reply[8..], &data);
    assert_eq!(internet(&reply), 0);
}

/// A host on a link with an MTU of 68 that owes a reply in 21 fragments and
/// then a short one.
fn a_long_and_a_short_reply() -> Ip<Heap> {
    let limits = Limits::new(1504);
    let mut l = Ip::new(Config::new(68), &limits, heap(&limits)).expect("the arenas fit");
    assert!(l.host.add4(Cidr4 {
        address: ME,
        prefix: 24,
    }));
    for data in [&[7; 1000][..], &[9; 8]] {
        let p = v4(1, YOU, ME, &echo_request(data));
        assert!(matches!(arrive4(&mut l, &p), Arrival::Done));
    }
    l
}

/// Sends what goes next, and answers its data and where they start.
fn sent_next(l: &mut Ip<Heap>, now: u64) -> Option<(usize, Vec<u8>)> {
    let mut out = vec![0; l.prepare(now)?.len];
    l.emit(now, &mut out);
    let h = header4(&out).expect("a well-formed packet");
    Some((usize::from(h.fragment_offset) * 8, out[20..].to_vec()))
}

/// No receiver can put a datagram together when a fragment of it can never
/// go, so the rest goes with that one, and the next message has its turn.
#[test]
fn a_reply_in_fragments_is_refused_once() {
    for before in [0, 1, 10, 20] {
        let mut l = a_long_and_a_short_reply();
        for i in 0..before {
            let (at, data) = sent_next(&mut l, 0).expect("a fragment");
            assert_eq!((at, data.len()), (i * 48, 48));
        }
        assert!(l.prepare(0).is_some());
        l.unsent(0, SendRefusal::NoRoute);
        let (at, data) = sent_next(&mut l, 0).expect("the short reply");
        assert_eq!((at, &data[8..]), (0, &[9; 8][..]), "{before} went");
        assert!(l.prepare(0).is_none(), "nothing is owed any more");
    }
    let mut l = a_long_and_a_short_reply();
    let mut refused = 0;
    while l.prepare(0).is_some() {
        l.unsent(0, SendRefusal::NoRoute);
        refused += 1;
    }
    assert_eq!(refused, 2, "one refusal for each message");
}

/// A layer below that has no room yet refuses nothing: the fragment waits,
/// and the datagram goes on with it.
#[test]
fn a_fragment_that_is_put_off_still_goes() {
    let mut l = a_long_and_a_short_reply();
    for i in 0..21 {
        let now = i as u64;
        assert!(l.prepare(now).is_some());
        l.deferred(now);
        assert!(l.prepare(now).is_none(), "nothing more at this time");
        let (at, data) = sent_next(&mut l, now + 1).expect("the same fragment");
        assert_eq!((at, data.len()), (i * 48, 48));
    }
    let (at, data) = sent_next(&mut l, 21).expect("the short reply");
    assert_eq!((at, &data[8..]), (0, &[9; 8][..]));
    assert!(l.prepare(21).is_none());
}

/// The router of a reply becomes the host itself. "The IP layer chooses the
/// correct next hop for each datagram it sends" (RFC 1122 3.3.1), so a reply
/// that waits turns to the host. The rest of one of which a fragment has left
/// keeps its router, as in Linux, which routes a datagram once.
#[test]
fn the_rest_of_a_reply_keeps_a_router_that_becomes_the_hosts_own_address() {
    let router = |router| {
        ToIp::Parameters(fictionet_interface_packets::LinkParameters {
            link_mtu: 1280,
            cur_hop_limit: 0,
            router,
        })
    };
    for (six, begun) in [(false, false), (false, true), (true, false), (true, true)] {
        let mut l = layer_with(Config {
            gateway4: G1,
            ..Config::new(1280)
        });
        l.configure6(
            0,
            &[Cidr6 {
                address: GLOBAL6,
                prefix: 64,
            }],
            0,
        );
        let assigned = fictionet_interface_packets::AddressReport::Assigned(GLOBAL6);
        let _ = l.arrive(0, ToIp::Address(assigned));
        let _ = l.arrive(0, router(YOU6));
        let mut echo = echo_request(&[7; 1400]);
        let (was, own) = if six {
            echo[0] = 128;
            echo[2..4].fill(0);
            let sum = fictionet_proto_ip::icmp::checksum6(FAR6, GLOBAL6, &echo);
            echo[2..4].copy_from_slice(&sum.to_be_bytes());
            let request = v6(58, FAR6, GLOBAL6, &echo);
            assert!(matches!(arrive6(&mut l, &request), Arrival::Done));
            (Address::v6(YOU6), Address::v6(GLOBAL6))
        } else {
            let request = v4(1, FAR, ME, &echo);
            assert!(matches!(arrive4(&mut l, &request), Arrival::Done));
            (Address::v4(G1), Address::v4(ME))
        };
        if begun {
            let first = l.prepare(0).expect("a reply is owed");
            assert_eq!(first.requested.next_hop, was);
            l.emit(0, &mut vec![0; first.len]);
        }
        l.set_gateway4(0, ME, None);
        let _ = l.arrive(0, router(GLOBAL6));
        let hop = owed(&l).first().expect("the reply is still owed").0;
        let expected = if begun { was } else { own };
        assert_eq!(hop, expected, "IPv6: {six}, begun: {begun}");
    }
}

#[test]
fn a_refusal_is_answered_with_destination_unreachable() {
    let mut l = ip();
    let p = v4(17, YOU, ME, &[0, 1, 0, 2, 0, 12, 0, 0, 9, 9, 9, 9]);
    let Up::Upward(Upward::Transport { d, .. }) = handed(arrive4(&mut l, &p)) else {
        panic!("a datagram");
    };
    l.refused(0, PairRefusal::Refused(PortUnreachable { datagram: d }));
    let h = l.prepare(0).expect("an error is owed");
    let mut out = vec![0u8; h.len];
    l.emit(0, &mut out);
    assert_eq!((out[20], out[21]), (3, 3));
    assert_eq!(&out[28..], &p[..], "the whole datagram");
    assert_eq!(internet(&out[20..]), 0);
    let unknown = v4(99, YOU, ME, &[0; 8]);
    let up = handed(arrive4(&mut l, &unknown));
    l.refused(0, PairRefusal::Neither(up));
    let h = l.prepare(0).unwrap();
    let mut out = vec![0u8; h.len];
    l.emit(0, &mut out);
    assert_eq!((out[20], out[21]), (3, 2));
    let broadcast = v4(17, YOU, u32::MAX, &[0; 8]);
    let b = ToIp::Packet(IpInput::Ipv4 {
        bytes: &broadcast[..],
        link: LinkCast::Broadcast,
    });
    let up = handed(l.arrive(0, b));
    l.refused(0, PairRefusal::Neither(up));
    assert!(
        l.prepare(0).is_none(),
        "RFC 1122 3.2.2: no error for a broadcast"
    );
}

/// The layer of `layer`, with room for four ICMP messages owed.
fn layer_owing_four() -> Ip<Heap> {
    let limits = Limits {
        messages: 4 + SLOTS,
        ..Limits::new(1504)
    };
    let mut l = Ip::new(Config::new(1500), &limits, heap(&limits)).expect("the arenas fit");
    assert!(l.host.add4(Cidr4 {
        address: ME,
        prefix: 24,
    }));
    l
}

/// A UDP datagram from `source` comes in and its port has no user; whether an ICMP message is
/// ready to leave.
fn no_such_port(l: &mut Ip<Heap>, source: u32) -> bool {
    let p = v4(17, source, ME, &[9; 12]);
    let Up::Upward(Upward::Transport { d, .. }) = handed(arrive4(l, &p)) else {
        panic!("the datagram goes up");
    };
    l.refused(0, PairRefusal::Refused(PortUnreachable { datagram: d }));
    l.prepare(0).is_some()
}

/// The limit is on the rate of the errors sent (RFC 1812 section 4.3.2.8, which is for routers):
/// one with no first hop is not sent, so it does not count.
#[test]
fn an_error_with_no_first_hop_does_not_use_up_the_rate() {
    let off_the_link = 0xc633_6409;
    assert!(
        no_such_port(&mut layer_owing_four(), YOU),
        "alone, the error goes"
    );
    let mut l = layer_owing_four();
    for _ in 0..10 {
        assert!(
            !no_such_port(&mut l, off_the_link),
            "no first hop, so no error"
        );
    }
    assert!(
        no_such_port(&mut l, YOU),
        "no error has left yet, so this one may"
    );
}

/// Ten more errors than there is room for: only the ones owed count.
#[test]
fn an_error_with_no_room_does_not_use_up_the_rate() {
    let mut l = layer_owing_four();
    for _ in 0..4 + 10 {
        let _ = no_such_port(&mut l, YOU);
    }
    let mut owed = 0;
    while let Some(message) = l.prepare(0) {
        l.emit(0, &mut vec![0; message.len]);
        owed += 1;
    }
    assert_eq!(owed, 4, "four places for owed messages");
    assert!(
        no_such_port(&mut l, YOU),
        "four errors have left, so a fifth may"
    );
}

#[test]
fn revalidating_owed_ipv6_updates_the_hop_without_changing_octets() {
    let mut l = ip();
    let source = 0x2001_0db8_0001_0000_0000_0000_0000_0001;
    let remote = 0x2001_0db8_0002_0000_0000_0000_0000_0001;
    let old_router = YOU6;
    let new_router = YOU6 + 1;
    let link = |router| {
        ToIp::Parameters(fictionet_interface_packets::LinkParameters {
            link_mtu: 1500,
            cur_hop_limit: 64,
            router,
        })
    };
    l.configure6(
        0,
        &[Cidr6 {
            address: source,
            prefix: 64,
        }],
        0,
    );
    assert!(matches!(
        l.arrive(
            0,
            ToIp::Address(fictionet_interface_packets::AddressReport::Assigned(source))
        ),
        Arrival::Done
    ));
    assert!(matches!(l.arrive(0, link(old_router)), Arrival::Done));
    let packet = v6(17, remote, source, &[0, 1, 0, 2, 0, 8, 0, 0]);
    let Up::Upward(Upward::Transport { d, .. }) = handed(arrive6(&mut l, &packet)) else {
        panic!("a datagram");
    };
    l.refused(0, PairRefusal::Refused(PortUnreachable { datagram: d }));
    assert_eq!(
        l.host.icmp.front().unwrap().requested.next_hop,
        Address::v6(old_router)
    );
    let before = l.host.icmp.first_bytes().to_vec();

    assert!(matches!(l.arrive(0, link(new_router)), Arrival::Done));

    let ready = l.prepare(0).expect("the error is still owed");
    assert_eq!(ready.requested.next_hop, Address::v6(new_router));
    let mut out = vec![0; ready.len];
    l.emit(0, &mut out);
    assert_eq!(out, before);
}

#[test]
fn revalidating_owed_ipv6_keeps_an_unspecified_source_mld_report() {
    let mut l = ip();
    // The address is configured and its uniqueness not yet reported (RFC
    // 4862 5.4): IP holds no IPv6 address.
    l.configure6(
        0,
        &[Cidr6 {
            address: ME6,
            prefix: 64,
        }],
        0,
    );
    assert!(l.host.addresses6().is_empty());
    let report = GroupReport::Join6(0xff02_0000_0000_0000_0000_0000_0000_0003);
    l.host.reports.add(report);

    l.host.revalidate_owed(0, fictionet_layer_ip::Version::V6);

    let ready = l.prepare(0).expect("the report is still owed");
    assert_eq!(
        ready.requested.next_hop,
        Address::v6(fictionet_layer_ip::mld::ALL_MLDV2_ROUTERS)
    );
    let mut out = vec![0; ready.len];
    l.emit(0, &mut out);
    assert_eq!(out[8..24], [0; 16], "from the unspecified address");
}

#[test]
fn headers_are_written_for_the_transports() {
    let mut l = ip();
    let d = send(ME, YOU);
    let h = now(l.header(&d));
    assert_eq!(
        (h.len, h.requested.next_hop, h.requested.bytes),
        (20, Address::v4(YOU), 40)
    );
    let mut out = vec![0u8; 40];
    l.wrap(0, &d, &mut out);
    let w = header4(&out).unwrap();
    assert_eq!(
        (w.total_len, w.protocol, w.source, w.destination),
        (40, 6, ME, YOU)
    );
    let far = send(ME, 0x0808_0808);
    assert!(
        matches!(l.header(&far), Sending::Never(SendRefusal::NoRoute)),
        "no route without a gateway"
    );
    let mut routed = layer_with(Config {
        gateway4: 0x0a00_00fe,
        ..Config::new(1500)
    });
    assert_eq!(
        now(routed.header(&far)).requested.next_hop,
        Address::v4(0x0a00_00fe)
    );
}

/// RFC 1122 3.3.1.1: "if the destination is on a connected network, the
/// datagram is sent directly to the destination host". A destination that
/// went by the gateway goes directly once an address on its network is added.
#[test]
fn an_added_address_makes_its_network_direct() {
    let mut l = layer_with(Config {
        gateway4: 0x0a00_00fe,
        ..Config::new(1500)
    });
    let (also, to) = (0x0a00_0101, 0x0a00_0107);
    let first = send(ME, to);
    assert_eq!(
        now(l.header(&first)).requested.next_hop,
        Address::v4(0x0a00_00fe)
    );
    l.wrap(0, &first, &mut [0; 40]);
    assert!(l.host.add4(Cidr4 {
        address: also,
        prefix: 24,
    }));
    assert_eq!(
        now(l.header(&send(also, to))).requested.next_hop,
        Address::v4(to)
    );
}

/// RFC 1122 3.3.6: "When a host sends a datagram to a link-layer broadcast
/// address, the IP destination address MUST be a legal IP broadcast or IP
/// multicast address." A gateway that is a broadcast address (the limited
/// broadcast, or the directed broadcast of the host's network) goes to the
/// link-layer broadcast address, so a datagram to a unicast destination off
/// the link has no next hop through it.
#[test]
fn rfc1122_no_broadcast_gateway_for_a_unicast_destination() {
    let far = send(ME, 0x0808_0808);
    for gateway in [0x0a00_00ff, u32::MAX] {
        let mut routed = layer_with(Config {
            gateway4: gateway,
            ..Config::new(1500)
        });
        assert!(
            matches!(routed.header(&far), Sending::Never(SendRefusal::NoRoute)),
            "a datagram to 8.8.8.8 through the broadcast gateway {gateway:#x}"
        );
    }
}

fn now(answer: Sending<Frame<u32>, SendRefusal>) -> Header<Frame<u32>> {
    match answer {
        Sending::Now(h) => h,
        other => panic!("a header now, not {other:?}"),
    }
}

#[test]
fn an_ipv4_send_uses_the_learned_path_limit() {
    let mut ip = layer();
    let mut request = send(ME, YOU);
    request.payload = 781;
    assert_eq!(now(ip.header(&request)).requested.bytes, 801);

    let sent = v4(6, ME, YOU, &[0; 1000]);
    let mut notice = vec![3, 4, 0, 0, 0, 0];
    notice.extend_from_slice(&800u16.to_be_bytes());
    notice.extend_from_slice(&sent[..28]);
    let checksum = internet(&notice);
    notice[2..4].copy_from_slice(&checksum.to_be_bytes());
    let error = v4(1, YOU, ME, &notice);
    let Arrival::Up(record) = arrive4(&mut ip, &error) else {
        panic!("up to TCP");
    };
    let Up::Upward(Upward::Error { e, .. }) = &record else {
        panic!("the ICMP error quotes a TCP segment");
    };
    assert_eq!(e.transport_limit(), Some(780));
    assert_eq!(e.quoted(), &error[48..]);
    assert_eq!(e.quoted().as_ptr(), error[48..].as_ptr());
    // TCP took it (Linux tcp_v4_err's sequence check).
    let report = report(&record).unwrap();
    ip.path_too_big(0, report);
    assert_eq!(ip.max_sizes4(0, (ME, YOU, 0)).1, 780);
    assert!(matches!(
        ip.header(&request),
        Sending::Never(SendRefusal::TooLarge(_))
    ));
    assert!(matches!(
        ip.header(&request),
        Sending::Never(SendRefusal::TooLarge(780))
    ));

    // A destination sharing the cache slot keeps the link limit.
    let mut other = send(ME, YOU + 61);
    other.payload = request.payload;
    assert_eq!(now(ip.header(&other)).requested.bytes, 801);

    request.payload -= 1;
    let admitted = now(ip.header(&request));
    let mut packet = vec![0; admitted.requested.bytes as usize];
    ip.wrap(0, &request, &mut packet);
    let header = header4(&packet).unwrap();
    assert_eq!(header.total_len, 800);
    assert!(header.dont_fragment);
    assert!(!header.more_fragments);
    assert_eq!(header.fragment_offset, 0);
    assert_eq!(header.identification, 0);
}

/// A Fragmentation Needed reporting an IPv4 MTU below 552 leaves the path
/// at 552, Linux's `net.ipv4.route.min_pmtu`. In discovery mode `Want`,
/// datagrams to that path can be fragmented and get their own identification
/// (RFC 1191 section 3, RFC 791 section 3.2, RFC 6864 section 4.1). A first
/// report of 552 or more keeps DF set.
#[test]
fn an_ipv4_report_below_552_keeps_552_and_clears_df() {
    for (reported, path, df) in [
        (68u16, 552u16, false),
        (300, 552, false),
        (551, 552, false),
        (552, 552, true),
        (600, 600, true),
    ] {
        let mut ip = layer();
        let mut request = send(ME, YOU);
        let sent = v4(6, ME, YOU, &[0; 1000]);
        let mut notice = vec![3, 4, 0, 0, 0, 0];
        notice.extend_from_slice(&reported.to_be_bytes());
        notice.extend_from_slice(&sent[..28]);
        let checksum = internet(&notice);
        notice[2..4].copy_from_slice(&checksum.to_be_bytes());
        let error = v4(1, YOU, ME, &notice);
        let Arrival::Up(record) = arrive4(&mut ip, &error) else {
            panic!("up to TCP");
        };
        ip.path_too_big(0, report(&record).unwrap());
        assert_eq!(
            ip.max_sizes4(0, (ME, YOU, 0)).1,
            u32::from(path) - 20,
            "reported {reported}"
        );
        request.payload = u32::from(path) - 20 + 1;
        assert!(
            matches!(
                ip.header(&request),
                Sending::Never(SendRefusal::TooLarge(_))
            ),
            "reported {reported}"
        );
        request.payload = u32::from(path) - 20;
        let mut ids = Vec::new();
        for _ in 0..2 {
            let admitted = now(ip.header(&request));
            let mut packet = vec![0; admitted.requested.bytes as usize];
            ip.wrap(0, &request, &mut packet);
            let header = header4(&packet).unwrap();
            assert_eq!(header.total_len, usize::from(path), "reported {reported}");
            assert_eq!(header.dont_fragment, df, "reported {reported}");
            ids.push(header.identification);
        }
        if df {
            assert_eq!(ids, vec![0, 0], "atomic datagrams keep ID 0 (RFC 6864)");
        } else {
            assert_ne!(
                ids[0], ids[1],
                "non-atomic datagrams take distinct IDs (RFC 6864)"
            );
        }
    }
}

#[test]
fn ipv4_df_modes_use_the_same_path_limit_and_distinct_header_rules() {
    let mut ip = layer();
    let emit = |ip: &mut Ip<Heap>, at, mode| {
        let mut request = send(ME, YOU);
        request.df_mode = mode;
        request.protocol = if mode == DfMode::Want { 6 } else { 17 };
        let mut packet = [0; 40];
        ip.wrap(at, &request, &mut packet);
        let header = header4(&packet).unwrap();
        (header.dont_fragment, header.identification)
    };
    let report = |mtu| fictionet_interface_datagrams::TooBig {
        destination: Address::v4(YOU),
        mtu,
        quoted: (1500, 20),
    };

    assert_eq!(emit(&mut ip, 0, DfMode::Want), (true, 0));
    let udp = first_id([0; 32], (ME, YOU, 17), 0);
    assert_eq!(emit(&mut ip, 0, DfMode::Dont), (false, udp));
    ip.path_too_big(1, report(68));
    for mode in [DfMode::Do, DfMode::Dont, DfMode::Want] {
        let mut request = send(ME, YOU);
        request.df_mode = mode;
        request.payload = 533;
        assert!(matches!(
            ip.header(&request),
            Sending::Never(SendRefusal::TooLarge(_))
        ));
    }
    assert_eq!(emit(&mut ip, 1, DfMode::Do), (true, 0));
    let tcp = first_id([0; 32], (ME, YOU, 6), 1);
    assert_eq!(emit(&mut ip, 1, DfMode::Want), (false, tcp));
    assert_eq!(emit(&mut ip, 1, DfMode::Dont), (false, udp.wrapping_add(1)));

    ip.path_too_big(2, report(552));
    assert_eq!(emit(&mut ip, 2, DfMode::Want), (false, tcp.wrapping_add(1)));
    let expired = 1 + fictionet_layer_ip::PATH_MTU_EXPIRY_MS;
    assert_eq!(emit(&mut ip, expired, DfMode::Want), (true, 0));
    let again = first_id([0; 32], (ME, YOU, 17), expired);
    assert_eq!(emit(&mut ip, expired, DfMode::Dont), (false, again));
}

/// The first Identification a counter gives at `now`, for `(source,
/// destination, protocol)` under the IP key `key` (`id4`'s hash, as the
/// core computes it).
fn first_id(key: [u8; 32], tuple: (u32, u32, u8), now: u64) -> u16 {
    let key = fictionet_core::siphash::fold_key(&key);
    let bucket = ipv4_id_bucket(key, tuple.0, tuple.1, tuple.2) as usize % ID4_BUCKETS;
    ipv4_id_start(key, bucket as u32, now)
}

/// Whether two tuples draw from one counter under `key`.
fn same_counter(key: [u8; 32], a: (u32, u32, u8), b: (u32, u32, u8)) -> bool {
    let key = fictionet_core::siphash::fold_key(&key);
    ipv4_id_bucket(key, a.0, a.1, a.2) as usize % ID4_BUCKETS
        == ipv4_id_bucket(key, b.0, b.1, b.2) as usize % ID4_BUCKETS
}

/// The Identification of one datagram without DF from `ME` to `YOU` over
/// `protocol` at `at`; it is never held back.
fn id_at(ip: &mut Ip<Heap>, protocol: u8, at: u64) -> u16 {
    id_of(ip, (ME, YOU, protocol), at)
}

/// The Identification of one datagram without DF of `tuple` at `at`; it is
/// never held back.
fn id_of(ip: &mut Ip<Heap>, tuple: (u32, u32, u8), at: u64) -> u16 {
    let (source, destination, protocol) = tuple;
    let mut request = send(source, destination);
    request.df_mode = DfMode::Dont;
    request.protocol = protocol;
    assert!(matches!(ip.header(&request), Sending::Now(_)), "held back");
    let mut packet = [0; 40];
    ip.wrap(at, &request, &mut packet);
    let header = header4(&packet).unwrap();
    assert!(!header.dont_fragment);
    header.identification
}

/// A tuple's counter steps by one per datagram while its Identifications
/// may be alive, and wraps after 65,536 without waiting (RFC 6864 section
/// 4.3 up to the wrap; past it Linux's `__ip_select_ident` sends on).
#[test]
fn ipv4_identifications_step_by_one_and_wrap_without_waiting() {
    let mut ip = layer();
    let first = first_id([0; 32], (ME, YOU, 6), 100);
    for n in 0..=65_537u32 {
        let expected = first.wrapping_add(n as u16);
        assert_eq!(id_at(&mut ip, 6, 100), expected, "datagram {n}");
    }
}

/// A counter starts again at a secret value once every Identification it
/// gave has outlived its lifetime (RFC 791 section 3.2: unique "for the time
/// the datagram (or any fragment of it) could be alive"), and not before:
/// each datagram moves the end to its own send time plus the lifetime.
#[test]
fn a_counter_starts_again_only_once_its_identifications_outlived_their_lifetime() {
    let mut ip = layer();
    let first = id_at(&mut ip, 17, 100);
    assert_eq!(first, first_id([0; 32], (ME, YOU, 17), 100));
    assert_eq!(id_at(&mut ip, 17, 100 + 119_999), first.wrapping_add(1));
    let end = 100 + 119_999 + 120_000;
    assert_eq!(id_at(&mut ip, 17, end - 1), first.wrapping_add(2));
    let end = end - 1 + 120_000;
    assert_eq!(
        id_at(&mut ip, 17, end),
        first_id([0; 32], (ME, YOU, 17), end)
    );
}

/// The lifetime is the reassembly timeout when that is past 120 s: a
/// counter waits that long before it starts again.
#[test]
fn a_longer_reassembly_timeout_keeps_a_counter_longer() {
    let mut config = Config::new(1500);
    config.reassembly_timeout_ms = 200_000;
    let mut ip = layer_with(config);
    let first = id_at(&mut ip, 17, 0);
    assert_eq!(id_at(&mut ip, 17, 199_999), first.wrapping_add(1));
    let end = 199_999 + 200_000;
    assert_eq!(
        id_at(&mut ip, 17, end),
        first_id([0; 32], (ME, YOU, 17), end)
    );
}

/// Tuples hashed to one counter share its steps; tuples on other counters
/// step on their own (Linux `ip_idents_reserve`).
#[test]
fn tuples_share_steps_exactly_when_they_share_a_counter() {
    let key = [0; 32];
    let tuples =
        (1..=254u32).flat_map(|host| (0..=255u8).map(move |p| (ME, 0x0a00_0000 | host, p)));
    let mine = (ME, YOU, 6);
    let shared = tuples
        .clone()
        .find(|&t| t != mine && same_counter(key, mine, t))
        .expect("some tuple shares the counter of TCP to YOU");
    let apart = tuples
        .clone()
        .find(|&t| !same_counter(key, mine, t))
        .expect("some tuple has another counter");
    let mut ip = layer();
    let a = id_of(&mut ip, mine, 10);
    let b = id_of(&mut ip, apart, 10);
    assert_eq!(b, first_id(key, apart, 10));
    assert_eq!(id_of(&mut ip, shared, 10), a.wrapping_add(1));
    assert_eq!(id_of(&mut ip, mine, 10), a.wrapping_add(2));
    assert_eq!(id_of(&mut ip, apart, 10), b.wrapping_add(1));
}

/// There are 64 counters, and a sender sees it in the Identifications on
/// the wire: a tuple whose hash agrees with TCP to `YOU` modulo 64 but not
/// modulo 256 shares its steps, and one that agrees modulo 32 but not
/// modulo 64 steps on its own.
#[test]
fn sixty_four_counters_show_on_the_wire() {
    let key = [0; 32];
    let folded = fictionet_core::siphash::fold_key(&key);
    let hash = |t: (u32, u32, u8)| ipv4_id_bucket(folded, t.0, t.1, t.2) as usize;
    let tuples =
        (1..=254u32).flat_map(|host| (0..=255u8).map(move |p| (ME, 0x0a00_0000 | host, p)));
    let mine = (ME, YOU, 6);
    let shared = tuples
        .clone()
        .find(|&t| hash(t) % 64 == hash(mine) % 64 && hash(t) % 256 != hash(mine) % 256)
        .expect("a tuple on TCP to YOU's counter of 64 but not of 256");
    let apart = tuples
        .clone()
        .find(|&t| hash(t) % 32 == hash(mine) % 32 && hash(t) % 64 != hash(mine) % 64)
        .expect("a tuple on TCP to YOU's counter of 32 but not of 64");
    let mut ip = layer();
    let a = id_of(&mut ip, mine, 10);
    let b = id_of(&mut ip, apart, 10);
    assert_eq!(id_of(&mut ip, shared, 10), a.wrapping_add(1));
    assert_eq!(id_of(&mut ip, mine, 10), a.wrapping_add(2));
    assert_eq!(id_of(&mut ip, apart, 10), b.wrapping_add(1));
}

/// The key the caller gives picks the counters and their starts: two keys
/// give different Identifications.
#[test]
fn the_key_picks_the_identifications() {
    let firsts = |key: [u8; 32]| {
        let mut config = Config::new(1500);
        config.ipv4_id_key = key;
        let mut ip = layer_with(config);
        let ids: Vec<u16> = (0..8).map(|p| id_at(&mut ip, p, 5)).collect();
        for (p, id) in ids.iter().enumerate() {
            assert_eq!(*id, first_id(key, (ME, YOU, p as u8), 5));
        }
        ids
    };
    assert_ne!(firsts([1; 32]), firsts([2; 32]));
}

#[test]
fn an_ipv6_send_uses_the_learned_path_limit_until_it_expires() {
    let mut ip = layer();
    let mut request = send(ME, YOU);
    request.source = Address::v6(ME6);
    request.destination = Address::v6(YOU6);
    request.payload = 1300 - 40;
    assert_eq!(now(ip.header(&request)).requested.bytes, 1300);

    // A transport took a Packet Too Big reporting 1280 for this path.
    let learned_at = 100;
    ip.path_too_big(
        learned_at,
        fictionet_interface_datagrams::TooBig {
            destination: Address::v6(YOU6),
            mtu: 1280,
            quoted: (0, 0),
        },
    );
    assert!(matches!(
        ip.header(&request),
        Sending::Never(SendRefusal::TooLarge(_))
    ));
    assert!(matches!(
        ip.header(&request),
        Sending::Never(SendRefusal::TooLarge(1240))
    ));
    request.payload = 1280 - 40;
    let admitted = now(ip.header(&request));
    assert_eq!(admitted.requested.bytes, 1280);
    let mut packet = vec![0; admitted.requested.bytes as usize];
    ip.wrap(learned_at, &request, &mut packet);
    assert_eq!(packet.len(), 1280);

    // Once the estimate expires the path is back at the link's MTU.
    ip.host
        .path_mtu_clock(learned_at + fictionet_layer_ip::PATH_MTU_EXPIRY_MS);
    request.payload = 1300 - 40;
    assert_eq!(now(ip.header(&request)).requested.bytes, 1300);
}

#[test]
fn path_mtu_reports_before_expiry_keep_the_family_specific_cache_rules() {
    let learned_at = 100;
    let expires = learned_at + fictionet_layer_ip::PATH_MTU_EXPIRY_MS;
    let learned_mtu = 1330;

    for report in [learned_mtu, 1400] {
        let mut ip = layer();
        let original4 = ip.max_sizes4(0, (ME, YOU, 0)).1;
        let original6 = ip.max_sizes6(YOU6).1;
        let report4 = |mtu| fictionet_interface_datagrams::TooBig {
            destination: Address::v4(YOU),
            mtu,
            quoted: (1500, 20),
        };
        let report6 = |mtu| fictionet_interface_datagrams::TooBig {
            destination: Address::v6(YOU6),
            mtu,
            quoted: (0, 0),
        };

        ip.path_too_big(learned_at, report4(learned_mtu));
        ip.path_too_big(learned_at, report6(learned_mtu));
        ip.path_too_big(expires - 1000, report4(report));
        ip.path_too_big(expires - 1000, report6(report));
        assert_eq!(ip.max_sizes4(expires - 1000, (ME, YOU, 0)).1, 1310);
        assert_eq!(ip.max_sizes6(YOU6).1, 1290);
        let places = ip.host.pmtu6_entries();
        let entry = places[(YOU6 % places.len() as u128) as usize];
        assert_eq!(entry.too_big_at, learned_at);

        ip.host.path_mtu_clock(expires);
        assert_eq!(ip.max_sizes6(YOU6).1, original6);
        let after_expiry4 = if report == learned_mtu {
            1310
        } else {
            original4
        };
        assert_eq!(ip.max_sizes4(expires, (ME, YOU, 0)).1, after_expiry4);
    }
}

#[test]
fn ipv4_same_mtu_renews_only_after_half_the_expiry() {
    let learned_at = 100;
    let expiry = fictionet_layer_ip::PATH_MTU_EXPIRY_MS;
    let report = fictionet_interface_datagrams::TooBig {
        destination: Address::v4(YOU),
        mtu: 1330,
        quoted: (1500, 20),
    };

    // Before half the expiry, the same MTU does not extend the deadline.
    let mut ip = layer();
    let original = ip.max_sizes4(0, (ME, YOU, 0)).1;
    ip.path_too_big(learned_at, report);
    ip.path_too_big(learned_at + expiry / 2 - 1, report);
    ip.host.path_mtu_clock(learned_at + expiry);
    assert_eq!(ip.max_sizes4(learned_at + expiry, (ME, YOU, 0)).1, original);

    // At half the expiry, the same MTU renews the entry for a full expiry.
    let mut ip = layer();
    ip.path_too_big(learned_at, report);
    let renew_at = learned_at + expiry / 2;
    ip.path_too_big(renew_at, report);
    ip.host.path_mtu_clock(learned_at + expiry);
    assert_eq!(ip.max_sizes4(learned_at + expiry, (ME, YOU, 0)).1, 1310);
    ip.host.path_mtu_clock(renew_at + expiry - 1);
    assert_eq!(ip.max_sizes4(renew_at + expiry - 1, (ME, YOU, 0)).1, 1310);
    ip.host.path_mtu_clock(renew_at + expiry);
    assert_eq!(ip.max_sizes4(renew_at + expiry, (ME, YOU, 0)).1, original);
}

#[test]
fn ipv4_estimate_outlasts_its_last_too_big_by_five_minutes() {
    // RFC 1191 3: no increase "less than 5 minutes after a Datagram Too Big
    // message has been received for the given destination". The same report
    // just before half the expiry is not renewed natively; the estimate still
    // holds five minutes after it.
    let learned_at = 100;
    let expiry = fictionet_layer_ip::PATH_MTU_EXPIRY_MS;
    let report = fictionet_interface_datagrams::TooBig {
        destination: Address::v4(YOU),
        mtu: 1330,
        quoted: (1500, 20),
    };
    let mut ip = layer();
    let original = ip.max_sizes4(0, (ME, YOU, 0)).1;
    ip.path_too_big(learned_at, report);
    let last = learned_at + expiry / 2 - 1;
    ip.path_too_big(last, report);
    let five_minutes = 300_000;
    ip.host.path_mtu_clock(last + five_minutes - 1);
    assert_eq!(ip.max_sizes4(last + five_minutes - 1, (ME, YOU, 0)).1, 1310);
    ip.host.path_mtu_clock(learned_at + expiry);
    assert_eq!(ip.max_sizes4(learned_at + expiry, (ME, YOU, 0)).1, original);
}

#[test]
fn build_enforces_path_mtu_expiry_minima() {
    let limits = Limits::new(1504);
    let addrs4 = [Cidr4 {
        address: ME,
        prefix: 24,
    }];
    let addrs6 = [Cidr6 {
        address: ME6,
        prefix: 64,
    }];

    for rejected in [(0, 0), (599_999, 300_000), (600_000, 299_999)] {
        let mut cfg = Config::new(1500);
        cfg.path_mtu_expiry_ms = rejected;
        assert!(
            Ip::build(cfg, &limits, heap(&limits), &addrs4, &addrs6, &[], &[]).is_none(),
            "expiry {rejected:?} below minimum must be rejected"
        );
    }

    let mut cfg = Config::new(1500);
    cfg.path_mtu_expiry_ms = (600_000, 300_000);
    let mut ip = Ip::build(cfg, &limits, heap(&limits), &addrs4, &addrs6, &[], &[])
        .expect("minimum expiry (600_000, 300_000) is accepted");
    let original4 = ip.max_sizes4(0, (ME, YOU, 0)).1;
    let original6 = ip.max_sizes6(YOU6).1;
    let learned_at = 100;
    ip.path_too_big(
        learned_at,
        fictionet_interface_datagrams::TooBig {
            destination: Address::v4(YOU),
            mtu: 1330,
            quoted: (1500, 20),
        },
    );
    ip.path_too_big(
        learned_at,
        fictionet_interface_datagrams::TooBig {
            destination: Address::v6(YOU6),
            mtu: 1330,
            quoted: (0, 0),
        },
    );

    ip.host.path_mtu_clock(learned_at + 299_999);
    assert_eq!(ip.max_sizes6(YOU6).1, 1290);
    assert_eq!(ip.max_sizes4(learned_at + 299_999, (ME, YOU, 0)).1, 1310);

    ip.host.path_mtu_clock(learned_at + 300_000);
    assert_eq!(ip.max_sizes6(YOU6).1, original6);
    assert_eq!(ip.max_sizes4(learned_at + 300_000, (ME, YOU, 0)).1, 1310);

    ip.host.path_mtu_clock(learned_at + 599_999);
    assert_eq!(ip.max_sizes4(learned_at + 599_999, (ME, YOU, 0)).1, 1310);

    ip.host.path_mtu_clock(learned_at + 600_000);
    assert_eq!(
        ip.max_sizes4(learned_at + 600_000, (ME, YOU, 0)).1,
        original4
    );
}

#[test]
fn path_mtu_does_not_expire_early_near_u64_max() {
    assert!(fictionet_layer_ip::holds6(
        fictionet_layer_ip::Pmtu6 {
            mtu: 1280,
            too_big_at: u64::MAX,
        },
        u64::MAX,
        fictionet_layer_ip::PATH_MTU_EXPIRY_MIN6_MS,
    ));
    assert!(fictionet_layer_ip::holds6(
        fictionet_layer_ip::Pmtu6 {
            mtu: 1280,
            too_big_at: u64::MAX - 10,
        },
        u64::MAX - 1,
        fictionet_layer_ip::PATH_MTU_EXPIRY_MIN6_MS,
    ));

    let mut ip = layer();
    let learned_at = u64::MAX - 1_000;
    let report4 = fictionet_interface_datagrams::TooBig {
        destination: Address::v4(YOU),
        mtu: 1330,
        quoted: (1500, 20),
    };
    let report6 = fictionet_interface_datagrams::TooBig {
        destination: Address::v6(YOU6),
        mtu: 1330,
        quoted: (0, 0),
    };

    ip.path_too_big(learned_at, report4);
    ip.path_too_big(learned_at, report6);
    ip.host.path_mtu_clock(u64::MAX);
    assert_eq!(ip.max_sizes4(u64::MAX, (ME, YOU, 0)).1, 1310);
    assert_eq!(ip.max_sizes6(YOU6).1, 1290);
}

#[test]
fn a_send_ip_can_never_make_is_refused_with_sends_error() {
    let mut l = ip();
    let mut big = send(ME, YOU);
    big.payload = u32::try_from(l.host.config.mtu).unwrap();
    assert!(
        matches!(l.header(&big), Sending::Never(SendRefusal::TooLarge(_))),
        "over the MTU"
    );
    let mut huge = send(ME, YOU);
    huge.payload = 70_000;
    assert!(
        matches!(l.header(&huge), Sending::Never(SendRefusal::TooLarge(_))),
        "over 65,535"
    );
    assert!(
        matches!(
            l.header(&send(0, YOU)),
            Sending::Never(SendRefusal::Arguments)
        ),
        "RFC 1122 3.2.1.3 (a): the unspecified source only while initializing"
    );
    let mut mixed = send(ME, YOU);
    mixed.destination = Address::v6(YOU6);
    assert!(
        matches!(l.header(&mixed), Sending::Never(SendRefusal::Arguments)),
        "two families"
    );
    let mut zero_ttl = send(ME, YOU);
    zero_ttl.hop_limit = Some(0);
    assert!(
        matches!(l.header(&zero_ttl), Sending::Never(SendRefusal::Arguments)),
        "RFC 1122 3.2.1.7: TTL must not be zero"
    );
    assert!(
        matches!(
            l.header(&send(YOU, YOU)),
            Sending::Never(SendRefusal::Arguments)
        ),
        "RFC 1122 3.2.1.3: source must be one of the host's addresses"
    );
    assert!(
        matches!(
            l.header(&send(ME, 0x7f00_0001)),
            Sending::Never(SendRefusal::Arguments)
        ),
        "RFC 1122 3.2.1.3 (g): loopback destination"
    );
}

#[test]
fn source_quench_is_discarded_and_unknown_icmp6_error_goes_up() {
    let mut l = ip();
    // RFC 6633 section 8: ICMP Source Quench (type 4) MUST be silently discarded.
    let mut sq = vec![4, 0, 0, 0, 0, 0, 0, 0];
    sq.extend_from_slice(&v4(17, ME, YOU, &[0; 8]));
    let sum = internet(&sq);
    sq[2..4].copy_from_slice(&sum.to_be_bytes());
    assert!(matches!(
        arrive4(&mut l, &v4(1, YOU, ME, &sq)),
        Arrival::Done
    ));
    // RFC 4443 section 2.4 (a): unknown ICMPv6 error (< 128) MUST go up.
    let mut err6 = vec![100, 0, 0, 0, 0, 0, 0, 0];
    err6.extend_from_slice(&v6(17, ME6, YOU6, &[0; 8]));
    let csum = fictionet_proto_ip::icmp::checksum6(YOU6, ME6, &err6);
    err6[2..4].copy_from_slice(&csum.to_be_bytes());
    assert!(matches!(
        arrive6(&mut l, &v6(58, YOU6, ME6, &err6)),
        Arrival::Up(Up::Upward(Upward::Error { protocol: 17, .. }))
    ));
}

#[test]
fn ipv4_icmp_requires_the_complete_tcp_sequence_before_delivery() {
    let mut l = ip();
    for (protocol, length) in [(6, 4), (6, 5), (6, 6), (6, 7), (6, 8), (17, 7)] {
        let original = v4(protocol, ME, YOU, &[0; 20]);
        let mut message = vec![3, 3, 0, 0, 0, 0, 0, 0];
        message.extend_from_slice(&original[..20 + length]);
        let checksum = internet(&message);
        message[2..4].copy_from_slice(&checksum.to_be_bytes());
        let outer = v4(1, YOU, ME, &message);
        let outcome = arrive4(&mut l, &outer);
        if protocol == 6 && length < 8 {
            assert!(matches!(outcome, Arrival::Done), "{length} quoted octets");
        } else {
            let Up::Upward(Upward::Error {
                protocol: actual,
                e,
            }) = handed(outcome)
            else {
                panic!("an error for the quoted transport");
            };
            assert_eq!(actual, protocol);
            assert_eq!(e.quoted(), &original[20..20 + length]);
        }
    }
}

#[test]
fn ipv6_icmp_requires_the_complete_tcp_sequence_before_delivery() {
    let mut l = ip();
    for (protocol, length) in [(6, 4), (6, 5), (6, 6), (6, 7), (6, 8), (17, 7)] {
        let original = v6(protocol, ME6, YOU6, &[0; 20]);
        let mut message = vec![1, 4, 0, 0, 0, 0, 0, 0];
        message.extend_from_slice(&original[..40 + length]);
        let checksum = fictionet_proto_ip::icmp::checksum6(YOU6, ME6, &message);
        message[2..4].copy_from_slice(&checksum.to_be_bytes());
        let outer = v6(58, YOU6, ME6, &message);
        let outcome = arrive6(&mut l, &outer);
        if protocol == 6 && length < 8 {
            assert!(matches!(outcome, Arrival::Done), "{length} quoted octets");
        } else {
            let Up::Upward(Upward::Error {
                protocol: actual,
                e,
            }) = handed(outcome)
            else {
                panic!("an error for the quoted transport");
            };
            assert_eq!(actual, protocol);
            assert_eq!(e.quoted(), &original[40..40 + length]);
        }
    }
}

#[test]
fn ipv6_walks_its_extension_headers() {
    let mut l = ip();
    let mut hbh = vec![17, 0, 1, 4, 0, 0, 0, 0];
    hbh.extend_from_slice(&[0; 8]);
    let p = v6(0, YOU6, ME6, &hbh);
    match arrive6(&mut l, &p) {
        Arrival::Up(r) => {
            let Up::Upward(Upward::Transport { protocol, d }) = r else {
                panic!("a datagram");
            };
            assert_eq!((d.start, protocol), (48, 17));
        }
        _ => panic!("up past the hop-by-hop header"),
    }
    let mut skip_no = vec![17, 0, 0x80, 4, 0, 0, 0, 0];
    skip_no.extend_from_slice(&[0; 8]);
    assert!(
        matches!(arrive6(&mut l, &v6(0, YOU6, ME6, &skip_no)), Arrival::Done),
        "an option not to skip"
    );
    let h = l.prepare(0).expect("action 10: a Parameter Problem");
    let mut out = vec![0u8; h.len];
    l.emit(0, &mut out);
    assert_eq!((out[40], out[41]), (4, 2));
    assert_eq!(&out[44..48], &42u32.to_be_bytes(), "the option's type");
    let mut routing = vec![17, 0, 0, 1, 0, 0, 0, 0];
    routing.extend_from_slice(&[0; 8]);
    assert!(
        matches!(arrive6(&mut l, &v6(43, YOU6, ME6, &routing)), Arrival::Done),
        "segments left"
    );
    let h = l.prepare(0).expect("an unrecognized Routing Type");
    let mut out = vec![0u8; h.len];
    l.emit(0, &mut out);
    assert_eq!((out[40], out[41]), (4, 0));
    assert_eq!(&out[44..48], &42u32.to_be_bytes(), "the Routing Type");
    let elsewhere = v6(17, YOU6, 0xfe80_0000_0000_0000_0000_0000_0000_0009, &[0; 8]);
    assert!(matches!(arrive6(&mut l, &elsewhere), Arrival::Done));
}

/// An option that stops the processing of a packet is read before the octets
/// the packet claims are counted: this one has 56 and claims 2^32 - 1.
#[test]
fn an_unrecognized_option_after_a_jumbo_payload_length_is_answered() {
    let mut l = ip();
    let options = [
        59, 1, 0xc2, 4, 0xff, 0xff, 0xff, 0xff, 0x9e, 6, 0, 0, 0, 0, 0, 0,
    ];
    let mut p = v6(0, YOU6, ME6, &options);
    p[4..6].fill(0);
    assert!(matches!(arrive6(&mut l, &p), Arrival::Done));
    let h = l.prepare(0).expect("a Parameter Problem");
    let mut out = vec![0u8; h.len];
    l.emit(0, &mut out);
    assert_eq!((out[40], out[41]), (4, 2));
    assert_eq!(out[44..48], 48u32.to_be_bytes());
}

/// A packet of 2^32 - 1 octets of payload, all Routing headers, with an
/// unrecognized Routing Type in the one at `wrong`. The headers from 48 on
/// lie each 2048 octets, so blocks of 2 MiB repeat and share their memory.
fn routing_headers_past_32_bits(wrong: usize) -> Repeated {
    let mut block = vec![0u8; 1 << 21];
    for at in (48..block.len()).step_by(2048) {
        block[at..at + 2].copy_from_slice(&[43, 255]);
    }
    let mut p = Repeated::new(&block, 40 + 0xffff_ffff);
    p[..48].copy_from_slice(&v6(0, YOU6, ME6, &[43, 0, 0xc2, 4, 0xff, 0xff, 0xff, 0xff]));
    p[4..6].fill(0);
    // The last header before 2^32 ends there, and one more follows.
    p[(1 << 32) - 2000 + 1] = (2000 / 8 - 1) as u8;
    p[1 << 32] = 17;
    p[wrong + 2..wrong + 4].fill(1);
    p
}

#[test]
fn an_error_at_an_octet_past_32_bits_is_not_answered() {
    let mut l = ip();
    let last = (1 << 32) - 2000;
    let p = routing_headers_past_32_bits(last);
    assert!(matches!(arrive6(&mut l, &p), Arrival::Done));
    let h = l.prepare(0).expect("a Parameter Problem");
    let mut out = vec![0u8; h.len];
    l.emit(0, &mut out);
    assert_eq!((out[40], out[41]), (4, 0));
    assert_eq!(out[44..48], (last as u32 + 2).to_be_bytes());

    let mut l = ip();
    let p = routing_headers_past_32_bits(1 << 32);
    assert!(matches!(arrive6(&mut l, &p), Arrival::Done));
    assert!(l.prepare(0).is_none());
}

/// A Fragment header cut short, by the packet's end or by its Payload
/// Length, earns a Parameter Problem, code 0, pointing at the header: RFC
/// 8200 4.5 says nothing of a cut header, and Linux's ipv6_frag_rcv sends
/// one ("if (!pskb_may_pull(skb, (skb_transport_offset(skb) +
/// sizeof(struct frag_hdr)))) goto fail_hdr;", then
/// `icmpv6_param_prob(skb, ICMPV6_HDR_FIELD, skb_network_header_len(skb))`).
#[test]
fn a_fragment_header_cut_short_is_answered() {
    let mut payload_cut = v6(44, YOU6, ME6, &[17, 0, 0, 1, 0, 0, 0, 9]);
    payload_cut[4..6].copy_from_slice(&4u16.to_be_bytes());
    let mut after_options = v6(60, YOU6, ME6, &[44, 0, 1, 4, 0, 0, 0, 0, 17, 0]);
    after_options[4..6].copy_from_slice(&10u16.to_be_bytes());
    for (p, pointer) in [
        (v6(44, YOU6, ME6, &[17, 0, 0, 1]), 40u32),
        (payload_cut, 40),
        (after_options, 48),
    ] {
        let mut l = ip();
        assert!(matches!(arrive6(&mut l, &p), Arrival::Done));
        let h = l.prepare(0).expect("a Parameter Problem");
        let mut out = vec![0u8; h.len];
        l.emit(0, &mut out);
        assert_eq!((out[40], out[41]), (4, 0), "{p:?}");
        assert_eq!(&out[44..48], &pointer.to_be_bytes(), "{p:?}");
    }
}

/// No Parameter Problem goes about a packet that holds an ICMPv6 error
/// behind an Authentication Header of a length RFC 4302 section 2.2 does
/// not allow in IPv6: RFC 4443 section 2.4 (e.1) bars an error about an
/// error, and Linux's `is_ineligible` finds it, stepping over the header by
/// its length octet (`ipv6_skip_exthdr`).
#[test]
fn an_error_behind_an_odd_authentication_header_gets_no_error() {
    // Destination Options with an option that asks for code 2, then an
    // Authentication Header of `4 * (length + 2)` octets, then ICMPv6.
    for length in 0..=4u8 {
        for (kind, answered) in [(1u8, false), (137, false), (128, true)] {
            let mut body = vec![51, 0, 0x87, 4, 0, 0, 0, 0, 58, length];
            body.resize(8 + 4 * (usize::from(length) + 2), 0);
            body.extend([kind, 0, 0, 0, 0, 0, 0, 0]);
            let mut l = ip();
            let p = v6(60, YOU6, ME6, &body);
            assert!(matches!(arrive6(&mut l, &p), Arrival::Done));
            assert_eq!(l.prepare(0).is_some(), answered, "{length} {kind}");
        }
    }
}

/// The layer takes its arenas once and refuses any smaller than the
/// layout of its limits; the reassembly arena is `slot_bytes` of the data
/// a slot holds, a whole number of eight-octet blocks, for each slot.
/// Whether `Ip::new`, the configured constructor, makes a layer on a link
/// of `mtu` with `limits`.
fn made(mtu: usize, limits: Limits) -> bool {
    Ip::new(Config::new(mtu), &limits, heap(&limits)).is_some()
}

/// Limits that reassemble a datagram of a link of `mtu`.
fn fits(mtu: usize) -> Limits {
    Limits::new(fictionet_layer_ip::reassembly_data(mtu))
}

/// The configured constructor takes a 1500- and a 9000-octet link.
#[test]
fn the_configured_constructor_takes_1500_and_9000() {
    assert!(made(1500, fits(1500)));
    assert!(made(9000, fits(9000)));
}

/// The ICMP messages have the octets for sixteen replies to the longest
/// datagram: at most an IPv6 header and the longest payload in whole blocks of
/// eight octets (RFC 8200 section 3). Every slot has those of a long Time
/// Exceeded besides. A queue that grows starts with these and four errors.
#[test]
fn the_messages_have_room_for_sixteen_of_the_longest_reply() {
    for data in [1480, 8984, 65_472, 65_535, usize::MAX] {
        let need = layout(&Limits::new(data));
        let reply = need.data_max + 40;
        assert!(reply <= 40 + 65_536, "{data}");
        assert_eq!(need.kept_bytes, 4 * 1280, "{data}");
        assert_eq!(need.messages_bytes, 16 * reply + need.kept_bytes, "{data}");
        assert_eq!(need.first_messages_bytes, 4 * 1280 + 4 * 576, "{data}");
    }
}

/// An MTU past 65,535 octets (RFC 791 section 3.1) is refused, as
/// `Ip::build` refuses it.
#[test]
fn the_configured_constructor_refuses_an_mtu_past_the_ip_length() {
    assert!(!made(
        65_536,
        Limits::new(fictionet_layer_ip::reassembly_data(9000))
    ));
}

/// No reassembly slot is refused (RFC 1122 section 3.3.2: "The IP layer
/// MUST implement reassembly"), as `Ip::build` refuses it.
#[test]
fn the_configured_constructor_refuses_no_reassembly_slot() {
    assert!(!made(
        1500,
        Limits {
            slots: 0,
            ..fits(1500)
        }
    ));
}

/// Whether `Ip::new` refuses `limits` with arenas for [`fits`].
fn refused(limits: &Limits) -> bool {
    Ip::new(Config::new(1500), limits, heap(&fits(1500))).is_none()
}

/// A reassembly arena past `usize::MAX` octets has a layout of `usize::MAX`
/// octets, and no layer is made with such limits.
#[test]
fn slots_whose_octets_do_not_fit_a_usize_are_refused() {
    let limits = Limits {
        slots: usize::MAX / 1000,
        ..fits(1500)
    };
    assert_eq!(layout(&limits).reassembly_bytes, usize::MAX);
    assert!(refused(&limits));
}

/// An ICMP message arena past `usize::MAX` octets has a layout of
/// `usize::MAX` octets, and no layer is made with such limits.
#[test]
fn messages_whose_octets_do_not_fit_a_usize_are_refused() {
    let limits = Limits {
        messages: usize::MAX / 2,
        ..fits(1500)
    };
    assert_eq!(layout(&limits).messages_bytes, usize::MAX);
    assert!(refused(&limits));
}

#[test]
fn arenas_smaller_than_the_layout_are_refused() {
    let limits = Limits {
        addresses4: 2,
        addresses6: 1,
        routes4: 2,
        routes6: 2,
        slots: 3,
        data_max: 1001,
        messages: 5,
        ..Limits::new(1001)
    };
    let need = layout(&limits);
    assert_eq!(need.data_max, 1000);
    assert_eq!(
        need.reassembly_bytes,
        4 * fictionet_layer_ip::slot_bytes(1000)
    );
    assert_eq!(need.messages_bytes, 5 * 1040);
    let make = |a: Arenas<Heap>| Ip::new(Config::new(1000), &limits, a).is_some();
    assert!(make(heap(&limits)));
    let short = [
        |a: &mut Arenas<Heap>| {
            a.addresses4.pop();
        },
        |a: &mut Arenas<Heap>| {
            a.addresses6.pop();
        },
        |a: &mut Arenas<Heap>| {
            a.routes4.pop();
        },
        |a: &mut Arenas<Heap>| {
            a.routes6.pop();
        },
        |a: &mut Arenas<Heap>| {
            a.slots.pop();
        },
        |a: &mut Arenas<Heap>| {
            a.reassembly.pop();
        },
        |a: &mut Arenas<Heap>| {
            a.messages.pop();
        },
        |a: &mut Arenas<Heap>| {
            a.message_bytes.pop();
        },
        |a: &mut Arenas<Heap>| {
            a.path_mtu4.pop();
        },
        |a: &mut Arenas<Heap>| {
            a.path_mtu6.pop();
        },
    ];
    for (i, cut) in short.iter().enumerate() {
        let mut a = heap(&limits);
        cut(&mut a);
        assert!(!make(a), "arena {i} short");
    }
}

#[test]
fn oversized_arenas_respect_address_and_route_limits() {
    let limits = Limits {
        addresses4: 1,
        addresses6: 1,
        routes4: 1,
        routes6: 1,
        ..Limits::new(1504)
    };
    let oversized = || {
        let mut arenas = heap(&limits);
        arenas.addresses4.push(NO_CIDR4);
        arenas.addresses6.push(NO_CIDR6);
        arenas.routes4.push(NO_ROUTE4);
        arenas.routes6.push(NO_ROUTE6);
        arenas
    };
    let config = Config::new(1500);
    let mut l = Ip::new(config, &limits, oversized()).expect("the arenas fit");
    let first4 = Cidr4 {
        address: ME,
        prefix: 24,
    };
    let second4 = Cidr4 {
        address: ME + 1,
        ..first4
    };
    let first6 = Cidr6 {
        address: ME6,
        prefix: 64,
    };
    let second6 = Cidr6 {
        address: ME6 + 1,
        ..first6
    };
    let route4 = Route4 {
        prefix: 0xc000_0200,
        prefix_len: 24,
        gateway: ME + 1,
        expires_at: u64::MAX,
    };
    let route6 = Route6 {
        prefix: 0x2001_0db8_abcd_0000_0000_0000_0000_0000,
        prefix_len: 48,
        gateway: ME6 + 1,
        expires_at: u64::MAX,
    };
    assert!(l.host.add4(first4));
    assert!(l.host.add6(first6));
    assert!(l.host.add_route4(0, route4));
    assert!(l.host.add_route6(0, route6));
    let added = [
        l.host.add4(second4),
        l.host.add6(second6),
        l.host.add_route4(
            0,
            Route4 {
                prefix: 0xc633_6400,
                ..route4
            },
        ),
        l.host.add_route6(
            0,
            Route6 {
                prefix: 0x2001_0db8_ffff_0000_0000_0000_0000_0000,
                ..route6
            },
        ),
    ];
    assert_eq!(added, [false; 4]);
    assert_eq!(l.host.addresses4(), &[first4]);
    assert_eq!(l.host.addresses6(), &[first6]);
    assert_eq!(l.host.routes4(), &[route4]);
    assert_eq!(l.host.routes6(), &[route6]);
    assert!(
        Ip::build(
            config,
            &limits,
            oversized(),
            &[first4, second4],
            &[first6, second6],
            &[],
            &[],
        )
        .is_none()
    );
}

/// RFC 1122 section 3.2.1.3 and RFC 4291 sections 2.5 and 2.7: `add4` and
/// `add6` refuse what `Ip::build` refuses, the same rule, and change
/// nothing: a loopback, multicast, limited broadcast or unspecified IPv4
/// address, the address's own directed broadcast, a prefix over 32, an
/// address that is a held address's directed broadcast, an address whose
/// directed broadcast is held; a multicast, unspecified or loopback IPv6
/// address, a prefix over 128.
#[test]
fn add4_and_add6_refuse_addresses_a_host_may_not_hold() {
    let limits = Limits {
        addresses4: 2,
        addresses6: 2,
        ..Limits::new(1504)
    };
    let v4 = |address, prefix| Cidr4 { address, prefix };
    let v6 = |address, prefix| Cidr6 { address, prefix };
    let empty = || Ip::new(Config::new(1500), &limits, heap(&limits)).expect("the arenas fit");
    assert!(
        Ip::build(
            Config::new(1500),
            &limits,
            heap(&limits),
            &[v4(0x0a00_0001, 24)],
            &[v6(ME6, 64)],
            &[],
            &[],
        )
        .is_some()
    );
    for bad in [
        v4(0x7f00_0001, 8),
        v4(0xe000_0005, 24),
        v4(0xffff_ffff, 32),
        v4(0, 0),
        v4(0x0a00_00ff, 24),
        v4(0x0a00_0001, 40),
    ] {
        let mut l = empty();
        assert!(!l.host.add4(bad), "{bad:?}");
        assert_eq!(l.host.addresses4(), &[], "{bad:?}");
        assert!(
            Ip::build(
                Config::new(1500),
                &limits,
                heap(&limits),
                &[bad],
                &[],
                &[],
                &[]
            )
            .is_none()
        );
    }
    let mut l = empty();
    assert!(l.host.add4(v4(0x0a00_0001, 24)));
    assert!(!l.host.add4(v4(0x0a00_00ff, 32)));
    assert_eq!(l.host.addresses4(), &[v4(0x0a00_0001, 24)]);
    let mut l = empty();
    assert!(l.host.add4(v4(0x0a00_00ff, 32)));
    assert!(!l.host.add4(v4(0x0a00_0001, 24)));
    assert_eq!(l.host.addresses4(), &[v4(0x0a00_00ff, 32)]);
    for bad in [
        v6(0xff02 << 112 | 1, 64),
        v6(0, 0),
        v6(1, 128),
        v6(ME6, 129),
    ] {
        let mut l = empty();
        assert!(!l.host.add6(bad), "{bad:?}");
        assert_eq!(l.host.addresses6(), &[], "{bad:?}");
        assert!(
            Ip::build(
                Config::new(1500),
                &limits,
                heap(&limits),
                &[],
                &[bad],
                &[],
                &[]
            )
            .is_none()
        );
    }
}

/// The ICMP messages owed are as many as their arena has places: with
/// one, of three echo requests one reply goes, the others are lost.
#[test]
fn the_icmp_ring_is_its_arenas_size() {
    let limits = Limits {
        messages: 1 + SLOTS,
        ..Limits::new(1504)
    };
    let mut l = Ip::new(Config::new(1500), &limits, heap(&limits)).unwrap();
    assert!(l.host.add4(Cidr4 {
        address: ME,
        prefix: 24,
    }));
    for seq in 0..3u8 {
        let mut echo = vec![8, 0, 0, 0, 0x12, 0x34, 0, seq, b'h', b'i'];
        let sum = internet(&echo);
        echo[2..4].copy_from_slice(&sum.to_be_bytes());
        let _ = arrive4(&mut l, &v4(1, YOU, ME, &echo));
    }
    let mut sent = 0;
    while let Some(h) = l.prepare(0) {
        let mut out = vec![0; h.len];
        l.emit(0, &mut out);
        sent += 1;
    }
    assert_eq!(sent, 1);
}

#[test]
fn static_routes4_lpm_and_expiry() {
    let gw_default = 0x0a00_00fe;
    let gw_16 = 0x0a00_0010;
    let gw_24 = 0x0a00_0024;
    let mut l = layer_with(Config {
        gateway4: gw_default,
        ..Config::new(1500)
    });
    assert!(l.host.add_route4(
        0,
        Route4 {
            prefix: 0xc0a8_0000,
            prefix_len: 16,
            gateway: gw_16,
            expires_at: u64::MAX,
        }
    ));
    assert!(l.host.add_route4(
        0,
        Route4 {
            prefix: 0xc0a8_0500,
            prefix_len: 24,
            gateway: gw_24,
            expires_at: 1000,
        }
    ));
    l.host.set_now(500);
    assert_eq!(l.host.next_hop4(0xc0a8_0509), Some(Address::v4(gw_24)));
    assert_eq!(l.host.next_hop4(0xc0a8_0609), Some(Address::v4(gw_16)));
    assert_eq!(l.host.next_hop4(0x0101_0101), Some(Address::v4(gw_default)));
    // Once now >= expires_at (1000), /24 expires and falls back to /16.
    l.host.set_now(1000);
    assert_eq!(l.host.next_hop4(0xc0a8_0509), Some(Address::v4(gw_16)));
    assert_eq!(
        lookup4(l.host.routes4(), l.host.routes4_len, 0, 0xc0a8_0509, 999),
        Some(gw_24)
    );
    assert_eq!(
        lookup4(l.host.routes4(), l.host.routes4_len, 0, 0xc0a8_0509, 1000),
        Some(gw_16)
    );
}

/// The link's report on `hop`: it did not answer if `silent`, else the link
/// gave the lookup up.
fn unresolved(l: &mut Ip<Heap>, hop: u32, silent: bool) {
    unresolved_at(l, l.host.now, hop, silent);
}

fn unresolved_at(l: &mut Ip<Heap>, now: u64, hop: u32, silent: bool) {
    let notice = AddressUnreachable {
        next_hop: Address::v4(hop),
        reason: if silent {
            UnreachableReason::NoAnswer
        } else {
            UnreachableReason::PlaceNeeded
        },
        packet: &[][..],
    };
    assert!(matches!(
        l.arrive(now, ToIp::Unreachable(notice)),
        Arrival::Done
    ));
}

/// RFC 1122 section 3.3.1.5: another default gateway is chosen when the one
/// in use fails. The routes themselves stay in the order set.
#[test]
fn a_default_route_is_passed_over_only_when_its_router_is_silent() {
    let far = 0x0101_0101;
    let [a, b, c, net] = [0x0a00_0002, 0x0a00_0003, 0x0a00_0004, 0x0a00_0010];
    let route = |prefix, prefix_len, gateway, expires_at| Route4 {
        prefix,
        prefix_len,
        gateway,
        expires_at,
    };
    let table = [
        route(0, 0, a, u64::MAX),
        route(0xc0a8_0000, 16, net, u64::MAX),
        route(0, 0, b, 1000),
        route(0, 0, c, u64::MAX),
    ];
    let mut l = ip();
    for route in table {
        assert!(l.host.add_route4(0, route));
    }
    l.host.set_now(500);
    let hop = |l: &Ip<Heap>, to| l.host.next_hop4_v4_at(to, l.host.now);
    assert_eq!(hop(&l, far), Some(a));
    unresolved(&mut l, a, false);
    unresolved(&mut l, b, true);
    unresolved(&mut l, net, true);
    assert_eq!(hop(&l, far), Some(a), "it has not failed");
    for (silent, next) in [(a, b), (b, c), (c, a), (a, b)] {
        unresolved(&mut l, silent, true);
        assert_eq!(hop(&l, far), Some(next));
        assert_eq!(hop(&l, 0xc0a8_0001), Some(net), "a longer prefix");
        assert_eq!(l.host.routes4(), table);
    }
    l.host.set_now(1000);
    assert_eq!(hop(&l, far), Some(c), "b expired");
    unresolved(&mut l, c, true);
    assert_eq!(hop(&l, far), Some(a));
    l.host.clear_routes4();
    for route in table {
        assert!(l.host.add_route4(1000, route));
    }
    assert_eq!(hop(&l, far), Some(a), "set anew");
}

/// The default route in use is the one at the time of the notice: a route
/// that expired since IP's last call is no longer in use.
#[test]
fn a_silent_router_is_judged_by_the_time_of_the_notice() {
    let [a, b, c] = [0x0a00_0002, 0x0a00_0003, 0x0a00_0004];
    let mut l = ip();
    for (gateway, expires_at) in [(a, 1000), (b, u64::MAX), (c, u64::MAX)] {
        assert!(l.host.add_route4(
            0,
            Route4 {
                prefix: 0,
                prefix_len: 0,
                gateway,
                expires_at,
            }
        ));
    }
    l.host.set_now(999);
    unresolved_at(&mut l, 1000, b, true);
    assert_eq!(l.host.next_hop4_v4_at(0x0101_0101, 1000), Some(c));
}

#[test]
fn static_routes6_lpm_and_expiry() {
    let mut l = ip();
    let gw_32 = 0xfe80_0000_0000_0000_0000_0000_0000_0032;
    let gw_48 = 0xfe80_0000_0000_0000_0000_0000_0000_0048;
    assert!(l.host.add_route6(
        0,
        Route6 {
            prefix: 0x2001_0db8_0000_0000_0000_0000_0000_0000,
            prefix_len: 32,
            gateway: gw_32,
            expires_at: u64::MAX,
        }
    ));
    assert!(l.host.add_route6(
        0,
        Route6 {
            prefix: 0x2001_0db8_abcd_0000_0000_0000_0000_0000,
            prefix_len: 48,
            gateway: gw_48,
            expires_at: 2000,
        }
    ));
    let dst = 0x2001_0db8_abcd_0001_0000_0000_0000_0005;
    assert_eq!(l.host.next_hop6_at(dst, 1999), Some(Address::v6(gw_48)));
    assert_eq!(l.host.next_hop6_at(dst, 2000), Some(Address::v6(gw_32)));
    assert_eq!(
        lookup6(l.host.routes6(), l.host.routes6_len, 0, dst, 1999),
        Some(gw_48)
    );
    assert_eq!(
        lookup6(l.host.routes6(), l.host.routes6_len, 0, dst, 2000),
        Some(gw_32)
    );
}

#[test]
fn any_ip_accepts_routed_unicast_v4_and_v6() {
    let remote_v4 = 0xc633_6405;
    let pkt4 = v4(17, YOU, remote_v4, b"hello");
    // Without any_ip, non-local destination is dropped.
    assert!(matches!(arrive4(&mut ip(), &pkt4), Arrival::Done));
    let mut l = layer_with(Config::new(1500));
    l.set_any_ip(0, true);
    // Still dropped without a route pointing to our own address.
    assert!(matches!(arrive4(&mut l, &pkt4), Arrival::Done));
    assert!(l.host.add_route4(
        0,
        Route4 {
            prefix: 0xc633_6400,
            prefix_len: 24,
            gateway: ME,
            expires_at: u64::MAX,
        }
    ));
    // Now accepted as unicast!
    assert!(matches!(arrive4(&mut l, &pkt4), Arrival::Up(_)));
    // Link-layer broadcast still rejected (RFC 1122 3.3.6).
    let bcast = l.arrive(
        0,
        ToIp::Packet(IpInput::Ipv4 {
            bytes: &pkt4,
            link: LinkCast::Broadcast,
        }),
    );
    assert!(matches!(bcast, Arrival::Done));

    // IPv6 any_ip
    let remote_v6 = 0x2001_0db8_9999_0000_0000_0000_0000_0007;
    let pkt6 = v6(17, YOU6, remote_v6, b"hello6");
    assert!(matches!(arrive6(&mut l, &pkt6), Arrival::Done));
    assert!(l.host.add_route6(
        0,
        Route6 {
            prefix: 0x2001_0db8_9999_0000_0000_0000_0000_0000,
            prefix_len: 48,
            gateway: ME6,
            expires_at: u64::MAX,
        }
    ));
    assert!(matches!(arrive6(&mut l, &pkt6), Arrival::Up(_)));
}

/// Under `any_ip`, a static route that has expired by the arrival's time
/// takes no datagram: the route is read at the time the datagram arrives,
/// on IPv4 as on IPv6.
#[test]
fn any_ip_takes_nothing_through_an_expired_route() {
    let mut l = layer_with(Config::new(1500));
    l.set_any_ip(0, true);
    let remote_v4 = 0xc633_6405;
    let pkt4 = v4(17, YOU, remote_v4, b"hello");
    assert!(l.host.add_route4(
        0,
        Route4 {
            prefix: 0xc633_6400,
            prefix_len: 24,
            gateway: ME,
            expires_at: 2000,
        }
    ));
    let remote_v6 = 0x2001_0db8_9999_0000_0000_0000_0000_0007;
    let pkt6 = v6(17, YOU6, remote_v6, b"hello6");
    assert!(l.host.add_route6(
        0,
        Route6 {
            prefix: 0x2001_0db8_9999_0000_0000_0000_0000_0000,
            prefix_len: 48,
            gateway: ME6,
            expires_at: 2000,
        }
    ));
    let at4 = |l: &mut Ip<Heap>, now: u64| {
        matches!(
            l.arrive(
                now,
                ToIp::Packet(IpInput::Ipv4 {
                    bytes: &pkt4,
                    link: LinkCast::Unicast,
                }),
            ),
            Arrival::Up(_)
        )
    };
    let at6 = |l: &mut Ip<Heap>, now: u64| {
        matches!(
            l.arrive(
                now,
                ToIp::Packet(IpInput::Ipv6 {
                    bytes: &pkt6,
                    multicast: false,
                }),
            ),
            Arrival::Up(_)
        )
    };
    assert!(at4(&mut l, 1000), "IPv4 through a live route");
    assert!(at6(&mut l, 1000), "IPv6 through a live route");
    assert!(!at4(&mut l, 3000), "IPv4 through an expired route");
    assert!(!at6(&mut l, 3000), "IPv6 through an expired route");
}

/// Under `any_ip`, a host that takes a datagram for an address it does not
/// hold, because the address's route points at one of its own, answers
/// from that address: the reply's next hop is the peer on the host's own
/// prefix, not the host itself. Without `any_ip` the same source is
/// refused, as a source not assigned to the host (RFC 1122 3.2.1.3).
#[test]
fn any_ip_answers_from_the_address_it_took() {
    let site = 0xc633_6405;
    let site6 = 0x2001_0db8_9999_0000_0000_0000_0000_0007;
    let reply = send(site, YOU);
    let mut reply6 = send(site, YOU);
    reply6.source = Address::v6(site6);
    reply6.destination = Address::v6(YOU6);
    let routed = |config| {
        let mut l = layer_with(config);
        assert!(l.host.add_route4(
            0,
            Route4 {
                prefix: 0xc633_6400,
                prefix_len: 24,
                gateway: ME,
                expires_at: u64::MAX,
            }
        ));
        assert!(l.host.add_route6(
            0,
            Route6 {
                prefix: 0x2001_0db8_9999_0000_0000_0000_0000_0000,
                prefix_len: 48,
                gateway: ME6,
                expires_at: u64::MAX,
            }
        ));
        l
    };
    let mut l = routed(Config::new(1500));
    assert!(matches!(
        l.header(&reply),
        Sending::Never(SendRefusal::Arguments)
    ));
    assert!(matches!(
        l.header(&reply6),
        Sending::Never(SendRefusal::Arguments)
    ));

    let mut l = routed(Config::new(1500));
    l.set_any_ip(0, true);
    assert!(matches!(
        arrive4(&mut l, &v4(6, YOU, site, &[0; 20])),
        Arrival::Up(_)
    ));
    let h = now(l.header(&reply));
    assert_eq!(h.requested.next_hop, Address::v4(YOU));
    let mut out = vec![0u8; h.requested.bytes as usize];
    l.wrap(0, &reply, &mut out);
    let w = header4(&out).unwrap();
    assert_eq!((w.source, w.destination), (site, YOU));

    assert!(matches!(
        arrive6(&mut l, &v6(6, YOU6, site6, &[0; 20])),
        Arrival::Up(_)
    ));
    let h = now(l.header(&reply6));
    assert_eq!(h.requested.next_hop, Address::v6(YOU6));

    // A source no route gives to the host stays refused.
    assert!(matches!(
        l.header(&send(0xcb00_7109, YOU)),
        Sending::Never(SendRefusal::Arguments)
    ));
}

/// An address the host takes in is on its own network, as one it holds is:
/// its route's router, the host itself, is no next hop.
#[test]
fn any_ip_reaches_an_address_it_takes_in_directly() {
    let site = 0xc633_6405;
    let mut l = layer_with(Config::new(1500));
    l.set_any_ip(0, true);
    assert!(l.host.add_route4(
        0,
        Route4 {
            prefix: 0xc633_6400,
            prefix_len: 24,
            gateway: ME,
            expires_at: u64::MAX,
        }
    ));
    for own in [ME, site] {
        let h = now(l.header(&send(own, own)));
        assert_eq!(h.requested.next_hop, Address::v4(own));
    }
}

#[test]
fn rfc6724_source_selection_and_multihomed_v4() {
    let ll = Cidr6 {
        address: 0xfe80_0000_0000_0000_0000_0000_0000_0001,
        prefix: 64,
    };
    let g1 = Cidr6 {
        address: 0x2001_0db8_0001_0000_0000_0000_0000_0001,
        prefix: 64,
    };
    let g2 = Cidr6 {
        address: 0x2001_0db8_0002_0000_0000_0000_0000_0001,
        prefix: 64,
    };
    let addrs6 = [ll, g1, g2];
    assert_eq!(scope6(ll.address), 0x02);
    assert_eq!(scope6(g1.address), 0x0e);
    assert_eq!(common_prefix_len6(ll.address, 64, ll.address + 1), 64);
    // Rule 1: same address
    assert_eq!(select_source6(&addrs6, 3, g2.address), Some(g2.address));
    assert!(prefer6(g2, g1, g2.address));
    // Rule 2: appropriate scope (link-local dst prefers link-local src; global dst prefers global src)
    assert_eq!(
        select_source6(&addrs6, 3, 0xfe80_0000_0000_0000_0000_0000_0000_0099),
        Some(ll.address)
    );
    assert_eq!(
        select_source6(&addrs6, 3, 0x2606_4700_0000_0000_0000_0000_0000_1111),
        Some(g1.address)
    );
    // Rule 8: longest matching prefix among equal-scope candidates
    assert_eq!(
        select_source6(&addrs6, 3, 0x2001_0db8_0002_0000_0000_0000_0000_0042),
        Some(g2.address)
    );

    // Multi-homed IPv4 source selection
    let a1 = Cidr4 {
        address: 0x0a00_0001,
        prefix: 8,
    };
    let a2 = Cidr4 {
        address: 0x0a01_0201,
        prefix: 24,
    };
    let addrs4 = [a1, a2];
    assert_eq!(select_source4(&addrs4, 2, 0x0a01_0299), Some(a2.address));
    assert_eq!(select_source4(&addrs4, 2, 0x0a99_0001), Some(a1.address));
    assert_eq!(select_source4(&addrs4, 2, 0x0101_0101), Some(a1.address));
}

/// An RFC 4884 extension structure: version 2, Reserved zero, its checksum,
/// and one 8-octet object (Class-Num 1, C-Type 1).
fn extension_structure() -> Vec<u8> {
    let mut e = vec![0x20, 0, 0, 0, 0, 8, 1, 1, 0xde, 0xad, 0xbe, 0xef];
    let sum = internet(&e);
    e[2..4].copy_from_slice(&sum.to_be_bytes());
    e
}

/// A Time Exceeded as a router that appends RFC 4884 extensions sends it:
/// the length attribute set to 128 octets, the original datagram zero padded
/// to 128 octets, then the extension structure (RFC 4884 sections 4, 7, 8).
fn time_exceeded_with_extension(header: [u8; 8], original: &[u8]) -> Vec<u8> {
    let mut m = header.to_vec();
    m.extend_from_slice(original);
    m.resize(8 + 128, 0);
    m.extend_from_slice(&extension_structure());
    m
}

/// RFC 4884 section 5 and RFC 1122 3.2.2.4 / RFC 4443 2.4 (d): an ICMP Time
/// Exceeded carrying an extension structure still goes up to the transport
/// of the quoted datagram, with the quoted header where it is and the
/// original UDP header right after it.
#[test]
fn a_time_exceeded_with_an_rfc_4884_extension_goes_up_to_udp() {
    const ROUTER: u32 = 0x0a00_00fe;
    const ROUTER6: u128 = 0xfe80_0000_0000_0000_0000_0000_0000_00fe;
    let udp = [4u8, 210, 0, 53, 0, 8, 0x12, 0x34];
    let mut l = ip();

    let original = v4(17, ME, YOU, &udp);
    let mut m = time_exceeded_with_extension([11, 0, 0, 0, 0, 32, 0, 0], &original);
    let sum = internet(&m);
    m[2..4].copy_from_slice(&sum.to_be_bytes());
    let p = v4(1, ROUTER, ME, &m);
    let Up::Upward(Upward::Error { protocol: 17, e }) = handed(arrive4(&mut l, &p)) else {
        panic!("RFC 1122 3.2.2.4: the error goes to UDP");
    };
    assert_eq!((e.start, e.upper, e.end), (20, 48, p.len() as u32));
    assert_eq!(e.original_header(), &original[..20]);
    assert_eq!(&e.quoted()[..8], &udp);

    let original6 = v6(17, ME6, YOU6, &udp);
    let mut m6 = time_exceeded_with_extension([3, 0, 0, 0, 16, 0, 0, 0], &original6);
    let sum6 = fictionet_proto_ip::icmp::checksum6(ROUTER6, ME6, &m6);
    m6[2..4].copy_from_slice(&sum6.to_be_bytes());
    let p6 = v6(58, ROUTER6, ME6, &m6);
    let Up::Upward(Upward::Error { protocol: 17, e }) = handed(arrive6(&mut l, &p6)) else {
        panic!("RFC 4443 2.4 (d): the error goes to UDP");
    };
    assert_eq!((e.start, e.upper, e.end), (40, 88, p6.len() as u32));
    assert_eq!(e.original_header(), &original6[..40]);
    assert_eq!(&e.quoted()[..8], &udp);
}

/// IPv4 headers the host must silently discard (RFC 1122 section 3.2.1.1
/// version, 3.2.1.2 checksum; RFC 791 IHL and Total Length; options that
/// run past the header): nothing goes up and nothing is answered. A TTL
/// of 0 or 1 is no reason to discard (RFC 1122 section 3.2.1.7: "A host
/// MUST NOT discard a datagram just because it was received with TTL less
/// than 2").
#[test]
fn malformed_ipv4_headers_are_dropped_silently() {
    fn resum(p: &mut [u8]) {
        let ihl = usize::from(p[0] & 15) * 4;
        let ihl = ihl.clamp(20, p.len());
        p[10] = 0;
        p[11] = 0;
        let sum = internet(&p[..ihl]);
        p[10..12].copy_from_slice(&sum.to_be_bytes());
    }
    let good = v4(17, YOU, ME, &[1; 12]);
    let mut cases: Vec<(&str, Vec<u8>)> = Vec::new();
    let mut p = good.clone();
    p[0] = 0x55;
    resum(&mut p);
    cases.push(("version 5", p));
    for ihl in 0..5u8 {
        let mut p = good.clone();
        p[0] = 0x40 | ihl;
        resum(&mut p);
        cases.push(("IHL under 5", p));
    }
    let mut p = good.clone();
    p[0] = 0x4f;
    resum(&mut p);
    cases.push(("IHL past the packet", p));
    let mut p = good.clone();
    p[2..4].copy_from_slice(&19u16.to_be_bytes());
    resum(&mut p);
    cases.push(("Total Length under the header", p));
    let mut p = good.clone();
    p[2..4].copy_from_slice(&33u16.to_be_bytes());
    resum(&mut p);
    cases.push(("Total Length past the frame", p));
    let mut p = good.clone();
    p[11] ^= 1;
    cases.push(("bad checksum", p));
    let mut p = good.clone();
    p.truncate(19);
    cases.push(("nineteen octets", p));
    // Options: a header of 24 octets whose option runs past it.
    let mut with_options = vec![0u8; 24];
    with_options[0] = 0x46;
    with_options[2..4].copy_from_slice(&(24u16 + 12).to_be_bytes());
    with_options[8] = 64;
    with_options[9] = 17;
    with_options[12..16].copy_from_slice(&YOU.to_be_bytes());
    with_options[16..20].copy_from_slice(&ME.to_be_bytes());
    with_options.extend_from_slice(&[1; 12]);
    for option in [[7u8, 8, 4, 0], [7, 0, 0, 0], [7, 1, 0, 0], [68, 2, 1, 0]] {
        let mut p = with_options.clone();
        p[20..24].copy_from_slice(&option);
        resum(&mut p);
        cases.push(("an option past the header", p));
    }
    for (name, p) in &cases {
        let mut l = ip();
        let r = arrive4(&mut l, p);
        assert!(matches!(r, Arrival::Done), "{name}: {p:?}");
        assert!(l.prepare(0).is_none(), "{name}: an answer");
    }
    for ttl in [0u8, 1] {
        let mut p = good.clone();
        p[8] = ttl;
        resum(&mut p);
        let mut l = ip();
        assert!(matches!(arrive4(&mut l, &p), Arrival::Up(_)), "TTL {ttl}");
    }
}

/// An IPv4 layer with no address yet, as a host acquiring one is.
fn unaddressed() -> Ip<Heap> {
    let limits = Limits::new(1504);
    Ip::new(Config::new(1500), &limits, heap(&limits)).expect("the arenas fit")
}

/// RFC 1122 3.2.1.3 (a) and (b): {0, 0} and {0, Host-number} "MUST NOT be
/// sent, except as a source address as part of an initialization procedure
/// by which the host learns its own IP address". IP sends from this
/// network only an initializing UDP datagram from 0.0.0.0 to the limited
/// broadcast address; it never looks at a port.
#[test]
fn only_an_initializing_udp_broadcast_goes_from_this_network() {
    let mut l = unaddressed();
    let initializing = |from: u32, to: u32, protocol: u8| {
        let mut s = send(from, to);
        s.protocol = protocol;
        s.initializing = true;
        s
    };
    let ok = initializing(0, u32::MAX, 17);
    let h = now(l.header(&ok));
    assert_eq!(h.requested.next_hop, Address::v4(u32::MAX));
    for (s, why) in [
        (initializing(0, YOU, 17), "an initializing unicast"),
        (initializing(0x0000_0005, u32::MAX, 17), "{0, Host-number}"),
        (initializing(0, u32::MAX, 6), "not UDP"),
        (send(0, u32::MAX), "not initializing"),
    ] {
        let mut s = s;
        if why == "not initializing" {
            s.protocol = 17;
        }
        assert!(
            matches!(l.header(&s), Sending::Never(SendRefusal::Arguments)),
            "{why}"
        );
    }
    // A held source sends as before, initializing or not.
    let mut held = ip();
    let mut renew = send(ME, YOU);
    renew.protocol = 17;
    assert!(matches!(held.header(&renew), Sending::Now(_)));
}

/// A UDP datagram for port 68 from `YOU` to `to`.
fn offer_to(to: u32) -> Vec<u8> {
    let mut udp = vec![0u8; 12];
    udp[0..2].copy_from_slice(&67u16.to_be_bytes());
    udp[2..4].copy_from_slice(&68u16.to_be_bytes());
    udp[4..6].copy_from_slice(&12u16.to_be_bytes());
    v4(17, YOU, to, &udp)
}

/// RFC 2131 section 4.1: a server may unicast its DHCPOFFER and DHCPACK
/// "to the client's hardware address and 'yiaddr' address" before the
/// client holds that address. While a binding acquires the address on a
/// link that addresses its frames, IP takes such a UDP datagram, in a
/// frame to this interface alone, for that binding (`Specific::Acquiring`),
/// with no ICMP error allowed; anything else not destined for the host is
/// still discarded (RFC 1122 3.2.1.3), and the address never becomes the
/// host's.
#[test]
fn an_acquiring_host_takes_a_unicast_for_the_acquisition_alone() {
    use fictionet_interface_datagrams::Specific;
    let offered = 0x0a00_0005;
    let mut l = unaddressed();
    let p = offer_to(offered);
    // Not acquiring: discarded.
    assert!(matches!(arrive4(&mut l, &p), Arrival::Done));
    l.set_acquiring4(true);
    match handed(arrive4(&mut l, &p)) {
        Up::Upward(Upward::Transport { protocol: 17, d }) => {
            assert_eq!(d.specific, Specific::Acquiring);
            assert!(!d.reply_allowed, "no ICMP error answers it");
            assert_eq!(d.specific_destination(), None);
        }
        _ => panic!("a UDP datagram for the acquisition"),
    }
    assert!(!l.host.holds4(offered), "the address is not the host's");
    // In a link-layer broadcast: discarded (RFC 1122 3.3.6).
    assert!(matches!(
        arrive4_as(&mut l, LinkCast::Broadcast, &p),
        Arrival::Done
    ));
    // Not UDP: discarded.
    let tcp = v4(6, YOU, offered, &[0; 20]);
    assert!(matches!(arrive4(&mut l, &tcp), Arrival::Done));
    // A fragment: discarded.
    let mut frag = offer_to(offered);
    frag[6] = 0x20;
    let sum = {
        frag[10] = 0;
        frag[11] = 0;
        internet(&frag[..20])
    };
    frag[10..12].copy_from_slice(&sum.to_be_bytes());
    assert!(matches!(arrive4(&mut l, &frag), Arrival::Done));
    // A multicast or loopback destination, or an invalid source: discarded.
    for (from, to) in [
        (YOU, 0xe000_00fb),
        (YOU, 0x7f00_0001),
        (0x7f00_0001, offered),
    ] {
        let mut udp = vec![0u8; 12];
        udp[2..4].copy_from_slice(&68u16.to_be_bytes());
        udp[4..6].copy_from_slice(&12u16.to_be_bytes());
        let q = v4(17, from, to, &udp);
        assert!(matches!(arrive4(&mut l, &q), Arrival::Done), "{to:x}");
    }
    // The acquisition ended: discarded.
    l.set_acquiring4(false);
    assert!(matches!(arrive4(&mut l, &p), Arrival::Done));
}

/// RFC 4291 2.5.2, RFC 4862 5.4.2, RFC 4861 6.3.7 and 4.1: IPv6 sends from
/// the unspecified address `::` only a datagram of address initialization,
/// the datagram itself saying so: an initializing ICMPv6 datagram with Hop
/// Limit 255 to a solicited-node group (Duplicate Address Detection's
/// Neighbor Solicitation) or to all-routers (a Router Solicitation). The
/// initialization flag alone is not enough.
#[test]
fn only_dad_and_router_solicitations_go_from_unspecified6() {
    let mut l = ip();
    let from_unspec = |to: u128, protocol: u8, hop: Option<u8>, init: bool| {
        let mut s = send(ME, YOU);
        s.source = Address::v6(0);
        s.destination = Address::v6(to);
        s.protocol = protocol;
        s.hop_limit = hop;
        s.initializing = init;
        s
    };
    let solicited: u128 = 0xff02_0000_0000_0000_0000_0001_ff00_0001;
    let all_routers: u128 = 0xff02_0000_0000_0000_0000_0000_0000_0002;
    for s in [
        from_unspec(solicited, 58, Some(255), true),
        from_unspec(all_routers, 58, Some(255), true),
    ] {
        assert!(!matches!(
            l.header(&s),
            Sending::Never(SendRefusal::Arguments)
        ));
    }
    for (s, why) in [
        (
            from_unspec(solicited, 58, Some(255), false),
            "not initializing",
        ),
        (from_unspec(solicited, 6, Some(255), true), "not ICMPv6"),
        (
            from_unspec(solicited, 58, Some(64), true),
            "hop limit not 255",
        ),
        (
            from_unspec(YOU6, 58, Some(255), true),
            "unicast destination",
        ),
    ] {
        assert!(
            matches!(l.header(&s), Sending::Never(SendRefusal::Arguments)),
            "{why}"
        );
    }
}

/// RFC 4862 5.4.5 and RFC 4861 6.3.6: IP's IPv6 addresses and default router
/// follow what the link reports. An address `Ip::build` held from the start
/// that the link finds a duplicate is no longer IP's, and with no configured
/// IPv6 gateway the router the link hands up becomes IP's default router.
#[test]
fn ipv6_addresses_and_default_router_follow_the_link() {
    let limits = Limits::new(1504);
    let mine = Cidr6 {
        address: ME6,
        prefix: 64,
    };
    let mut l = Ip::build(
        Config::new(1500),
        &limits,
        heap(&limits),
        &[],
        &[mine],
        &[],
        &[],
    )
    .expect("a valid configuration");
    assert_eq!(l.host.config.gateway6, 0, "no configured IPv6 gateway");
    assert_eq!(l.host.addresses6(), &[mine]);
    let _ = l.arrive(
        10,
        ToIp::Address(fictionet_interface_packets::AddressReport::Duplicate {
            address: ME6,
            ipv6_disabled: false,
        }),
    );
    assert!(
        l.host.addresses6().is_empty(),
        "RFC 4862 5.4.5: a duplicate is not assigned"
    );
    let router = YOU6;
    let _ = l.arrive(
        20,
        ToIp::Parameters(fictionet_interface_packets::LinkParameters {
            link_mtu: 1500,
            cur_hop_limit: 0,
            router,
        }),
    );
    assert_eq!(
        l.host.config.gateway6, router,
        "RFC 4861 6.3.6: the link's default router"
    );
}

/// RFC 4862 5.4, 5.4.5: IP holds the configured addresses the link reported
/// unique, in the order configured; an address reported unique again comes
/// back in its place, not at the end.
#[test]
fn ipv6_addresses_stay_in_their_configured_order() {
    let limits = Limits::new(1504);
    let at = |n: u128| Cidr6 {
        address: 0x2001_0db8_0000_0000_0000_0000_0000_0000 + n,
        prefix: 64,
    };
    let mut l = Ip::build(
        Config::new(1500),
        &limits,
        heap(&limits),
        &[],
        &[at(1), at(2), at(3)],
        &[],
        &[],
    )
    .expect("a valid configuration");
    let report = |l: &mut Ip<Heap>, r| {
        let _ = l.arrive(0, ToIp::Address(r));
    };
    report(
        &mut l,
        fictionet_interface_packets::AddressReport::Duplicate {
            address: at(2).address,
            ipv6_disabled: false,
        },
    );
    assert_eq!(l.host.addresses6(), &[at(1), at(3)]);
    report(
        &mut l,
        fictionet_interface_packets::AddressReport::Invalid(at(1).address),
    );
    assert_eq!(l.host.addresses6(), &[at(3)]);
    report(
        &mut l,
        fictionet_interface_packets::AddressReport::Assigned(at(2).address),
    );
    assert_eq!(l.host.addresses6(), &[at(2), at(3)]);
    report(
        &mut l,
        fictionet_interface_packets::AddressReport::Assigned(at(1).address),
    );
    assert_eq!(l.host.addresses6(), &[at(1), at(2), at(3)]);
    assert_eq!(
        l.host.configured6().changes,
        4,
        "each change reconfigured IP"
    );
    report(
        &mut l,
        fictionet_interface_packets::AddressReport::Assigned(at(1).address),
    );
    assert_eq!(
        l.host.configured6().changes,
        4,
        "a report that changes nothing does not"
    );
}

/// RFC 4861 5.3, 6.3.5: when the default router changes, the owed IPv6
/// messages go to the new first hop; an owed message from an address IP
/// no longer holds is dropped (RFC 4862 5.4.5: a duplicate is not
/// assigned, so nothing is sent from it).
#[test]
fn owed_ipv6_messages_follow_a_reconfiguration() {
    let limits = Limits::new(1504);
    let a = 0x2001_0db8_0001_0000_0000_0000_0000_0001;
    let b = 0x2001_0db8_0001_0000_0000_0000_0000_0002;
    let remote = 0x2001_0db8_0002_0000_0000_0000_0000_0001;
    let mut l = Ip::build(
        Config::new(1500),
        &limits,
        heap(&limits),
        &[],
        &[
            Cidr6 {
                address: a,
                prefix: 64,
            },
            Cidr6 {
                address: b,
                prefix: 64,
            },
        ],
        &[],
        &[],
    )
    .expect("a valid configuration");
    let parameters = |router| {
        ToIp::Parameters(fictionet_interface_packets::LinkParameters {
            link_mtu: 1500,
            cur_hop_limit: 0,
            router,
        })
    };
    let _ = l.arrive(0, parameters(YOU6));
    let refuse = |l: &mut Ip<Heap>, to: u128| {
        let packet = v6(17, remote, to, &[0, 1, 0, 2, 0, 8, 0, 0]);
        let Up::Upward(Upward::Transport { d, .. }) = handed(arrive6(l, &packet)) else {
            panic!("a datagram");
        };
        l.refused(0, PairRefusal::Refused(PortUnreachable { datagram: d }));
    };
    refuse(&mut l, a);
    assert_eq!(
        l.host.icmp.front().unwrap().requested.next_hop,
        Address::v6(YOU6)
    );
    let _ = l.arrive(0, parameters(YOU6 + 1));
    assert_eq!(
        l.host.icmp.front().unwrap().requested.next_hop,
        Address::v6(YOU6 + 1),
        "the new default router"
    );
    let _ = l.arrive(
        0,
        ToIp::Address(fictionet_interface_packets::AddressReport::Duplicate {
            address: a,
            ipv6_disabled: false,
        }),
    );
    assert!(l.prepare(0).is_none(), "nothing goes from a duplicate");
}

/// A datagram from a Class E source, 240/4 short of the limited broadcast,
/// goes up and an Echo Request from one is answered: RFC 1122 3.2.1.3
/// reserves the class "for experimental use" and does not name it as an
/// invalid source, and Linux's ip_route_input_slow takes one (it refuses
/// a multicast or limited broadcast source only). No ICMP error goes to
/// one (RFC 1122 3.2.2: "a datagram whose source address does not define a
/// single host -- e.g., ... a Class E address").
#[test]
fn a_class_e_source_is_taken_and_answered_but_gets_no_error() {
    let mut l = layer_with(Config {
        gateway4: 0x0a00_00fe,
        ..Config::new(1500)
    });
    let far = 0xf000_0001;
    let datagram = v4(17, far, ME, &[1; 8]);
    let up = handed(arrive4(&mut l, &datagram));
    let Up::Upward(Upward::Transport { d, .. }) = up else {
        panic!("a datagram");
    };
    assert!(!d.reply_allowed);
    l.refused(0, PairRefusal::Neither(up));
    assert!(l.prepare(0).is_none(), "an error to a Class E source");
    let p = v4(1, far, ME, &echo_request(b"hi"));
    assert!(matches!(arrive4(&mut l, &p), Arrival::Done));
    let h = l.prepare(0).expect("an Echo Reply");
    let mut out = vec![0u8; h.len];
    l.emit(0, &mut out);
    let reply = header4(&out).expect("a well-formed reply");
    assert_eq!((reply.destination, out[20]), (far, 0));
    // The limited broadcast stays no source.
    let p = v4(17, u32::MAX, ME, &[1; 8]);
    assert!(matches!(arrive4(&mut l, &p), Arrival::Done));
}

/// An acquiring host takes a unicast UDP datagram from a Class E
/// (240.0.0.0/4) source for the acquisition, as the host path
/// (`addressed4`) and Linux take one; the limited broadcast source and a
/// multicast source are still discarded.
#[test]
fn an_acquiring_host_takes_a_unicast_from_a_class_e_source() {
    use fictionet_interface_datagrams::Specific;
    let destination = 0x0a00_0005;
    let mut l = unaddressed();
    l.set_acquiring4(true);
    let from = |source: u32| {
        let mut udp = vec![0u8; 12];
        udp[0..2].copy_from_slice(&67u16.to_be_bytes());
        udp[2..4].copy_from_slice(&68u16.to_be_bytes());
        udp[4..6].copy_from_slice(&12u16.to_be_bytes());
        v4(17, source, destination, &udp)
    };
    let p = from(0xf000_0001); // 240.0.0.1
    match arrive4(&mut l, &p) {
        Arrival::Done => panic!("a Class E source is taken for the acquisition"),
        a => match handed(a) {
            Up::Upward(Upward::Transport { protocol: 17, d }) => {
                assert_eq!(d.specific, Specific::Acquiring);
            }
            _ => panic!("a UDP datagram for the acquisition"),
        },
    }
    for source in [u32::MAX, 0xe000_00fb] {
        assert!(
            matches!(arrive4(&mut l, &from(source)), Arrival::Done),
            "{source:x}"
        );
    }
}

// ---- any_ip as a call on IP ----

fn arenas_fit(config: Config) -> Option<Ip<Heap>> {
    let limits = Limits::new(1504);
    Ip::build(
        config,
        &limits,
        heap(&limits),
        &[Cidr4 {
            address: ME,
            prefix: 24,
        }],
        &[],
        &[],
        &[],
    )
}

#[test]
fn build_refuses_any_ip_and_the_call_turns_it_on() {
    let mut config = Config::new(1500);
    let mut l = arenas_fit(config).expect("built");
    assert!(!l.any_ip());
    l.set_any_ip(0, true);
    assert!(l.any_ip() && l.host.config.any_ip);
    config.any_ip = true;
    assert!(arenas_fit(config).is_none());
}

struct Rng(u64);
impl Rng {
    fn below(&mut self, n: u64) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        (self.0 >> 11) % n
    }
    fn of<T: Copy>(&mut self, xs: &[T]) -> T {
        xs[self.below(xs.len() as u64) as usize]
    }
}

const G1: u32 = 0x0a00_00fe;
const G2: u32 = 0x0a00_00fd;
const FAR: u32 = 0xc633_6405;
const GLOBAL6: u128 = 0x2001_0db8_0001_0000_0000_0000_0000_0001;
const FAR6: u128 = 0x2001_0db8_0002_0000_0000_0000_0000_0001;

/// Every octet of the messages owed, in order, with their hops.
fn owed(l: &Ip<Heap>) -> Vec<(Address, Vec<u8>)> {
    let i = &l.host.icmp;
    (0..i.len)
        .map(|k| {
            let hop = i.queue[(i.start + k) % i.count].hop;
            (hop, i.bytes_at(k).to_vec())
        })
        .collect()
}

/// What a step of the host may read or write but the setting itself.
fn seen(l: &Ip<Heap>) -> String {
    let h = &l.host;
    let mut c = h.config;
    c.any_ip = false;
    let r = (
        h.redirect4_set,
        h.redirect4_src,
        h.redirect4_dst,
        h.redirect4_tos,
        h.redirect4_gw,
    );
    let slots = &l.reasm.slots;
    format!(
        "{c:?} {:?} {:?} {:?} {:?} {:?} {:?} {:?} {:?} {:?} {r:?} {:?} {:?} {:?} {:?} {slots:?} {:?} {:?} {:?}",
        h.addresses4(),
        h.addresses6(),
        h.last4,
        h.last6,
        h.limit,
        h.limit4,
        h.payload_max,
        h.now,
        (h.last4_until, h.last6_until, h.want_wake),
        h.link_mtu6,
        h.configured6(),
        h.pmtu6_entries(),
        (&h.groups4, h.groups4_len, &h.groups6, h.groups6_len),
        (l.reasm.holding, l.reasm.earliest),
        l.deferred_at,
        owed(l)
    )
}

fn step(l: &mut Ip<Heap>, r: &mut Rng, now: u64) -> String {
    let s4 = r.of(&[YOU, FAR, FAR, G1, ME, FAR + 1, 0x7f00_0001, 0]);
    let d4 = r.of(&[
        ME,
        ME,
        ME,
        YOU,
        FAR,
        0x0a00_00ff,
        u32::MAX,
        0xe000_0001,
        0x0a00_0009,
    ]);
    let s6 = r.of(&[YOU6, FAR6, FAR6, ME6, 0]);
    let d6 = r.of(&[
        ME6,
        GLOBAL6,
        GLOBAL6,
        YOU6,
        FAR6,
        0xff02_0000_0000_0000_0000_0000_0000_0001,
    ]);
    let arrives = |l: &mut Ip<Heap>, p: &[u8], refuse: bool| {
        let link = LinkCast::Unicast;
        let input = if p[0] >> 4 == 4 {
            IpInput::Ipv4 { bytes: p, link }
        } else {
            IpInput::Ipv6 {
                bytes: p,
                multicast: false,
            }
        };
        match l.arrive(now, ToIp::Packet(input)) {
            Arrival::Up(up) => {
                let said = format!("{up:?}");
                if refuse {
                    match up {
                        Up::Upward(Upward::Transport { d, .. }) => {
                            l.refused(now, PairRefusal::Refused(PortUnreachable { datagram: d }));
                        }
                        up => l.refused(now, PairRefusal::Neither(up)),
                    }
                }
                said
            }
            _ => "not up".into(),
        }
    };
    match r.below(15) {
        0 | 1 => arrives(l, &v4(1, s4, d4, &echo_request(b"hi")), false),
        2 | 3 => arrives(
            l,
            &v4(17, s4, d4, &[0, 1, 0, 2, 0, 12, 0, 0, 9, 9, 9, 9]),
            true,
        ),
        4 => arrives(
            l,
            &v6(17, s6, d6, &[0, 1, 0, 2, 0, 12, 0, 0, 9, 9, 9, 9]),
            true,
        ),
        5 => arrives(l, &v6(99, s6, d6, &[0; 12]), true),
        6 => {
            // A Redirect for a path the host answers on.
            let (by, to) = r.of(&[(G1, G2), (G2, G1), (G1, YOU)]);
            let mut m = vec![5, 1, 0, 0];
            m.extend(to.to_be_bytes());
            let quoted = if r.below(2) == 0 {
                (ME, FAR)
            } else {
                (FAR, ME)
            };
            m.extend(v4(1, quoted.0, quoted.1, &[0; 8]));
            let sum = internet(&m);
            m[2..4].copy_from_slice(&sum.to_be_bytes());
            arrives(l, &v4(1, by, ME, &m), false)
        }
        7 => {
            let mut p = v4(17, s4, d4, &[7; 24]);
            p[4..6].copy_from_slice(&(r.below(3) as u16).to_be_bytes());
            p[6..8].copy_from_slice(&r.of(&[0x2000u16, 3, 0x2003]).to_be_bytes());
            p[10..12].fill(0);
            let sum = internet(&p[..20]);
            p[10..12].copy_from_slice(&sum.to_be_bytes());
            arrives(l, &p, true)
        }
        8 => {
            let mut request = send(r.of(&[ME, FAR, YOU, 0]), r.of(&[YOU, FAR, d4]));
            request.payload = 8;
            let said = l.header(&request);
            if let Sending::Now(h) = &said {
                let mut out = vec![0; h.len + 8];
                l.wrap(now, &request, &mut out);
                return format!("{said:?} {out:?}");
            }
            format!("{said:?}")
        }
        9 => {
            let mut request = send(0, 0);
            request.source = Address::v6(r.of(&[ME6, GLOBAL6, FAR6]));
            request.destination = Address::v6(r.of(&[YOU6, FAR6]));
            request.payload = 8;
            format!("{:?}", l.header(&request))
        }
        10 => {
            use fictionet_interface_packets::{AddressReport, LinkParameters};
            let report = match r.below(6) {
                0 | 1 => ToIp::Address(AddressReport::Assigned(GLOBAL6)),
                2 => ToIp::Address(AddressReport::Invalid(GLOBAL6)),
                3 => ToIp::Address(AddressReport::Assigned(ME6)),
                _ => ToIp::Parameters(LinkParameters {
                    link_mtu: 1500,
                    cur_hop_limit: 64,
                    router: r.of(&[YOU6, YOU6 + 1, 0]),
                }),
            };
            format!("{}", matches!(l.arrive(now, report), Arrival::Done))
        }
        11 => {
            l.host.reports.add(GroupReport::Join4(0xefff_0001));
            l.host.reports.add(if r.below(2) == 0 {
                GroupReport::Join6(0xff02 << 112 | 3)
            } else {
                GroupReport::Leave6(0xff02 << 112 | 3)
            });
            format!("{}", l.host.reports.len)
        }
        12 | 13 => match l.prepare(now) {
            None => "nothing owed".into(),
            Some(h) => {
                let mut out = vec![0u8; h.len];
                l.emit(now, &mut out);
                format!("{h:?} {out:?}")
            }
        },
        _ => {
            l.expire(now);
            format!("{}", l.wake())
        }
    }
}

/// With no static route a host whose `any_ip` is turned on and off at any
/// time answers every call as one that never had it, and holds the same.
#[test]
fn any_ip_changes_nothing_without_a_static_route() {
    let mut with_owed = 0;
    for seed in 1..=100u64 {
        let mut config = Config::new(1500);
        config.gateway4 = if seed % 4 == 0 { 0 } else { G1 };
        let make = || {
            let mut l = layer_with(config);
            let six = |address| Cidr6 {
                address,
                prefix: 64,
            };
            l.configure6(0, &[six(ME6), six(GLOBAL6)], 0);
            l
        };
        let (mut plain, mut set) = (make(), make());
        let mut choose = Rng(seed.wrapping_mul(0x9e37_79b9_7f4a_7c15) | 1);
        let mut now = 0;
        for at in 0..120 {
            now += choose.of(&[0, 0, 1, 20, 1000, 40_000]);
            if choose.below(3) == 0 {
                let before = owed(&set);
                let on = choose.below(2) == 0;
                set.set_any_ip(now, on);
                with_owed += usize::from(!before.is_empty());
                assert_eq!(before, owed(&set), "seed {seed} call {at}");
                assert_eq!(set.any_ip(), on);
                assert_eq!(
                    seen(&set),
                    seen(&plain),
                    "seed {seed} call {at}: after set_any_ip"
                );
            }
            let mut a = Rng(choose.0);
            let mut b = Rng(choose.0);
            assert_eq!(
                step(&mut set, &mut a, now),
                step(&mut plain, &mut b, now),
                "seed {seed} call {at}"
            );
            assert_eq!(seen(&set), seen(&plain), "seed {seed} call {at}: state");
            for (hop, m) in owed(&set) {
                let (held, none) = if let Address::V4(_) = hop {
                    let h = header4(&m).unwrap();
                    (set.host.holds4(h.source), h.source == 0 && h.protocol == 2)
                } else {
                    let a = |i: usize| u128::from_be_bytes(m[i..i + 16].try_into().unwrap());
                    (
                        set.host.holds6(a(8)),
                        a(8) == 0 && a(24) == fictionet_layer_ip::mld::ALL_MLDV2_ROUTERS,
                    )
                };
                assert!(
                    held | none,
                    "seed {seed} call {at}: owed from an address not held, by {hop:?}"
                );
            }
            choose.0 = a.0;
        }
    }
    assert!(with_owed > 1000);
}

/// With a static route to one of its own addresses, the messages owed from
/// an address the host takes in under `any_ip` go once it is off, and the
/// others stay with their octets and order.
#[test]
fn turning_any_ip_off_drops_what_is_owed_from_addresses_taken_in() {
    let mut config = Config::new(1500);
    config.gateway4 = G1;
    let mut l = layer_with(config);
    assert!(l.host.add_route4(
        0,
        Route4 {
            prefix: FAR & 0xffff_ff00,
            prefix_len: 24,
            gateway: ME,
            expires_at: u64::MAX,
        }
    ));
    let ask = |l: &mut Ip<Heap>, to| {
        let _ = arrive4(l, &v4(1, YOU, to, &echo_request(b"hi")));
    };
    ask(&mut l, ME);
    ask(&mut l, FAR);
    let sources = |l: &Ip<Heap>| {
        owed(l)
            .iter()
            .map(|(_, m)| header4(m).unwrap().source)
            .collect::<Vec<_>>()
    };
    assert_eq!(sources(&l), [ME]);
    l.set_any_ip(0, true);
    ask(&mut l, FAR);
    ask(&mut l, ME);
    assert_eq!(sources(&l), [ME, FAR, ME]);
    let before = owed(&l);
    l.set_any_ip(0, true);
    assert_eq!(owed(&l), before, "on again changes nothing");
    l.set_any_ip(0, false);
    assert_eq!(owed(&l), [before[0].clone(), before[2].clone()]);
}

// ---- Ip::new and the configurations Ip::build refuses ----

type Change = fn(&mut Config);

/// Each configuration `Ip::build` refuses with no address, by its reason.
const REFUSED: [(&str, Change); 9] = [
    ("hop limit 0", |c| c.hop_limit = 0),
    ("reassembly timeout 0", |c| c.reassembly_timeout_ms = 0),
    ("reassembly timeout u64::MAX / 2 + 1", |c| {
        c.reassembly_timeout_ms = u64::MAX / 2 + 1
    }),
    ("reassembly timeout u64::MAX", |c| {
        c.reassembly_timeout_ms = u64::MAX
    }),
    ("IPv4 path MTU held 599999 ms", |c| {
        c.path_mtu_expiry_ms.0 = 599_999
    }),
    ("IPv6 path MTU held 299999 ms", |c| {
        c.path_mtu_expiry_ms.1 = 299_999
    }),
    ("any_ip on", |c| c.any_ip = true),
    ("MTU 67", |c| c.mtu = 67),
    ("MTU 0", |c| c.mtu = 0),
];

#[test]
fn the_configured_constructor_refuses_what_build_refuses() {
    let limits = Limits::new(1504);
    let mut taken = Vec::new();
    for (why, change) in REFUSED {
        let mut config = Config::new(1500);
        change(&mut config);
        assert!(
            Ip::build(config, &limits, heap(&limits), &[], &[], &[], &[]).is_none(),
            "{why}"
        );
        if Ip::new(config, &limits, heap(&limits)).is_some() {
            taken.push(why);
        }
    }
    println!("Ip::new takes: {taken:?}");
    assert!(
        taken.is_empty(),
        "Ip::new takes what Ip::build refuses: {taken:?}"
    );
}

/// The values at the edge are taken by both, and a link of 68 to 575
/// octets by `Ip::new` alone.
#[test]
fn the_configured_constructor_takes_the_edges() {
    let limits = Limits::new(1504);
    let edges: [Change; 6] = [
        |c| c.hop_limit = 1,
        |c| c.reassembly_timeout_ms = 1,
        |c| c.reassembly_timeout_ms = u64::MAX / 2,
        |c| c.path_mtu_expiry_ms = (600_000, 300_000),
        |c| c.mtu = 576,
        |c| c.mtu = 1500,
    ];
    for change in edges {
        let mut config = Config::new(1500);
        change(&mut config);
        assert!(Ip::build(config, &limits, heap(&limits), &[], &[], &[], &[]).is_some());
        assert!(Ip::new(config, &limits, heap(&limits)).is_some());
    }
    for mtu in [68, 575] {
        assert!(Ip::build(Config::new(mtu), &limits, heap(&limits), &[], &[], &[], &[]).is_none());
        assert!(Ip::new(Config::new(mtu), &limits, heap(&limits)).is_some());
    }
}

// ---- the IPv4 default gateway as a call on IP ----

/// The ICMP message of type `kind` and code 1 with `word` in its second four
/// octets, about a datagram from `from` to `to`.
fn about(kind: u8, word: u32, from: u32, to: u32) -> Vec<u8> {
    let mut m = vec![kind, 1, 0, 0];
    m.extend(word.to_be_bytes());
    m.extend(v4(17, from, to, &[0; 8]));
    let sum = internet(&m);
    m[2..4].copy_from_slice(&sum.to_be_bytes());
    m
}

/// An ICMP Redirect from `by` about a datagram from `from` to `to`, naming
/// the gateway `named`, arrives at the host.
fn redirect_for(l: &mut Ip<Heap>, by: u32, from: u32, to: u32, named: u32) {
    let _ = arrive4(l, &v4(1, by, ME, &about(5, named, from, to)));
}

/// A Redirect the host learned after the caller took one out came from the
/// old gateway too: a new gateway leaves it no more than the one taken,
/// whether that one is handed back in or not.
#[test]
fn a_new_gateway_leaves_no_redirect_learned_since() {
    for handed in [false, true] {
        let mut config = Config::new(1500);
        config.gateway4 = G1;
        let mut l = layer_with(config);
        redirect_for(&mut l, G1, ME, FAR, G2);
        let taken = l.host.take_redirect4(0);
        assert!(taken.is_some());
        redirect_for(&mut l, G1, ME, FAR + 1, G2);
        assert_eq!(l.host.next_hop4_for(ME, FAR + 1, 0), Some(Address::v4(G2)));
        l.set_gateway4(0, YOU, if handed { taken } else { None });
        assert_eq!(
            l.host.next_hop4_for(ME, FAR + 1, 0),
            Some(Address::v4(YOU)),
            "handed the one taken: {handed}"
        );
    }
}

/// A Redirect stays only for a path that goes by a router without it (RFC
/// 1122 section 3.2.2.2 counts one only from "the current first-hop gateway
/// for the specified destination"; Linux ends it with its route). Here the
/// route it came by has ended and no default gateway is set: the Redirect is
/// not handed out, and the path has no next hop.
#[test]
fn a_redirect_for_a_path_left_without_a_router_goes() {
    let mut config = Config::new(1500);
    config.gateway4 = 0;
    let mut l = layer_with(config);
    assert!(l.host.add_route4(
        0,
        Route4 {
            gateway: G1,
            expires_at: 500,
            ..NO_ROUTE4
        }
    ));
    redirect_for(&mut l, G1, ME, FAR, G2);
    assert_eq!(l.host.next_hop4_for_at(ME, FAR, 0, 0), Some(G2));
    let taken = l.host.take_redirect4(1000);
    assert!(taken.is_none());
    l.host.clear_routes4();
    l.configured();
    l.set_gateway4(1000, 0, taken);
    assert_eq!(l.host.next_hop4_for_at(ME, FAR, 0, 1000), None);
}

/// The packet `p` in two fragments, the first with 16 octets of its data.
fn halves(p: &[u8]) -> [Vec<u8>; 2] {
    [(&p[20..36], 0x2000), (&p[36..], 2)].map(|(data, place): (_, u16)| {
        let mut f = v4(p[9], header4(p).unwrap().source, ME, data);
        f[4..8].copy_from_slice(&[0, 7, (place >> 8) as u8, place as u8]);
        f[10..12].fill(0);
        let sum = internet(&f[..20]);
        f[10..12].copy_from_slice(&sum.to_be_bytes());
        f
    })
}

/// Only a Redirect moves a path off its route (RFC 1122 section 3.2.2.2).
/// Once the one in force has gone with its gateway, no other message brings
/// one back, whole or in fragments, and neither does a send, a release or a
/// change of the configuration; the next Redirect does.
#[test]
fn only_a_redirect_brings_one_after_the_last_has_gone() {
    let messages = [
        (1, about(5, G2, ME, FAR), true),
        (1, echo_request(&[5; 24]), false),
        (1, about(0, G2, ME, FAR), false),
        (1, about(3, G2, ME, FAR), false),
        (1, about(11, G2, ME, FAR), false),
        (1, about(12, G2, ME, FAR), false),
        (17, about(5, G2, ME, FAR), false),
    ];
    for (protocol, message, redirects) in messages {
        for whole in [true, false] {
            let mut config = Config::new(1500);
            config.gateway4 = YOU;
            let mut l = layer_with(config);
            redirect_for(&mut l, YOU, ME, FAR, G2);
            assert_eq!(l.host.next_hop4_for_at(ME, FAR, 0, 0), Some(G2));
            l.set_gateway4(0, G1, None);
            assert_eq!(l.host.next_hop4_for_at(ME, FAR, 0, 0), Some(G1));

            let packet = v4(protocol, G1, ME, &message);
            let arrivals = if whole {
                vec![packet]
            } else {
                halves(&packet).to_vec()
            };
            for p in &arrivals {
                if matches!(arrive4(&mut l, p), Arrival::Held) {
                    l.release(0, None);
                }
            }
            while let Some(h) = l.prepare(0) {
                l.emit(0, &mut vec![0; h.len]);
            }
            let request = send(ME, FAR);
            let header = now(l.header(&request));
            l.wrap(0, &request, &mut vec![0; header.len + 20]);
            l.set_any_ip(0, true);
            l.set_any_ip(0, false);
            assert_eq!(
                l.host.next_hop4_for_at(ME, FAR, 0, 0),
                Some(if redirects { G2 } else { G1 }),
                "protocol {protocol}, type {}, whole: {whole}",
                message[0]
            );
        }
    }
}

// ---- what a held IPv4 Redirect stands on ----

/// A small random source for one seed, carried by value (no shared state).
struct Draw(u64);

impl Draw {
    fn next(&mut self) -> u64 {
        // xorshift64*
        let mut x = self.0;
        x ^= x >> 12;
        x ^= x << 25;
        x ^= x >> 27;
        self.0 = x;
        x.wrapping_mul(0x2545_f491_4f6c_dd1d)
    }

    fn below(&mut self, n: u64) -> u64 {
        self.next() % n
    }

    fn pick<T: Copy>(&mut self, of: &[T]) -> T {
        of[self.below(of.len() as u64) as usize]
    }
}

/// The mask of `prefix` bits, as `rfc/ip`'s `ipMask4` reads it.
fn plain_mask4(prefix: u8) -> u32 {
    if prefix == 0 {
        0
    } else if prefix >= 32 {
        u32::MAX
    } else {
        u32::MAX << (32 - prefix)
    }
}

/// `onNet4` of `hostOf` on `e4`: `a` is under some entry's own mask.
fn on_net4(e4: &[Cidr4], a: u32) -> bool {
    e4.iter()
        .any(|e| a & plain_mask4(e.prefix) == e.address & plain_mask4(e.prefix))
}

/// `direct4 (hostOf c e4 [] [] [])` on `(src, dst)`, transcribed.
fn direct4_of(e4: &[Cidr4], src: u32, dst: u32) -> bool {
    let link_local = |a: u32| a >> 16 == 0xa9fe;
    let limited = dst == u32::MAX;
    let multicast = dst >> 28 == 0xe;
    let local4 = |a: u32| e4.iter().any(|e| e.address == a);
    // `mask4`: the mask of the first entry holding `a`, else all ones.
    let mask_of = |a: u32| {
        e4.iter()
            .find(|e| e.address == a)
            .map_or(u32::MAX, |e| plain_mask4(e.prefix))
    };
    let same_net = dst & mask_of(src) == src & mask_of(src);
    let broadcast4 = e4
        .iter()
        .any(|e| e.prefix < 31 && dst == (e.address | !plain_mask4(e.prefix)));
    let broadcast_to = limited || dst == 0 || broadcast4;
    let connected = (local4(src) && same_net) || broadcast_to;
    link_local(src) || link_local(dst) || limited || multicast || connected
}

/// The call kinds the run makes, for the counts.
const KINDS: [&str; 7] = [
    "redirect",
    "set_gateway4 none",
    "set_gateway4 own taken",
    "set_gateway4 other's taken",
    "set_any_ip",
    "add_route4",
    "time",
];

/// Counts of one run.
#[derive(Default)]
struct StandsCounts {
    checks: u64,
    held: u64,
    calls: [u64; 7],
    left_held: [u64; 7],
    on_net: u64,
    not_own: u64,
    remote: u64,
}

/// Every state with a Redirect held stands on three facts, read as
/// `rfc/ip`'s host reads its configuration: its gateway is on a connected
/// network, it is none of the host's addresses, and its path is not direct.
/// Random sequences of Redirects, gateway changes (with nothing, the host's
/// own taken Redirect, or another host's), `any_ip`, static routes and time.
#[test]
fn a_held_redirect_stands_on_a_connected_gateway_and_a_remote_path() {
    let limits = Limits::new(1504);
    let mut counts = StandsCounts::default();
    let mut violations: Vec<String> = Vec::new();
    let seeds = 6000u64;
    for seed in 1..=seeds {
        let mut d = Draw(seed.wrapping_mul(0x9e37_79b9_7f4a_7c15) | 1);
        // Two hosts on 10.0.0.0/8-ish nets with random masks.
        let mut hosts: Vec<(Ip<Heap>, Vec<Cidr4>)> = Vec::new();
        for _ in 0..2 {
            let mut e4 = Vec::new();
            let n = 1 + d.below(2) as usize;
            for i in 0..n {
                let net = [0x0a00_0000u32, 0x0a00_0100, 0xc0a8_0500][(d.below(3)) as usize];
                let prefix = d.pick(&[8u8, 16, 23, 24, 25, 28, 30, 31, 32]);
                let address = net | (1 + i as u32 + 4 * d.below(3) as u32);
                if !e4.iter().any(|e: &Cidr4| e.address == address) {
                    e4.push(Cidr4 { address, prefix });
                }
            }
            let mut config = Config::new(1500);
            config.gateway4 = d.pick(&[0, 0x0a00_00fe, 0x0a00_00fd, 0x0a00_01fe, 0xc0a8_05fe]);
            let mut l = Ip::new(config, &limits, heap(&limits)).expect("the arenas fit");
            let mut kept = Vec::new();
            for e in &e4 {
                if l.host.add4(*e) {
                    kept.push(*e);
                }
            }
            hosts.push((l, kept));
        }
        let mut now = 0u64;
        let steps = 40 + d.below(40);
        for _ in 0..steps {
            let x = d.below(2) as usize;
            let kind = d.below(100);
            let e4 = hosts[x].1.clone();
            let own = e4[d.below(e4.len() as u64) as usize];
            let bcast = own.address | !plain_mask4(own.prefix);
            let pool = [
                own.address,
                own.address + 1,
                own.address ^ 0x80,
                bcast,
                u32::MAX,
                0,
                0x0a00_00fe,
                0x0a00_00fd,
                0x0a00_01fe,
                0xc0a8_05fe,
                0xc0a8_0505,
                0xc633_6405,
                0xc633_6406,
                0xa9fe_0101,
                0xe000_0005,
                0x0a00_0009,
                0x0a00_0007,
            ];
            let k = if kind < 50 {
                // A Redirect, often from the current first hop.
                let src = if d.below(8) == 0 {
                    d.pick(&pool)
                } else {
                    own.address
                };
                let dst = d.pick(&pool);
                let named = d.pick(&pool);
                let current = hosts[x].0.host.next_hop4_for_at(src, dst, 0, now);
                let by = match current {
                    Some(hop) if d.below(4) != 0 => hop,
                    _ => d.pick(&pool),
                };
                let to = if d.below(10) == 0 {
                    d.pick(&pool)
                } else {
                    own.address
                };
                let mut m = vec![5, d.below(4) as u8, 0, 0];
                m.extend(named.to_be_bytes());
                m.extend(v4(17, src, dst, &[0; 8]));
                let sum = internet(&m);
                m[2..4].copy_from_slice(&sum.to_be_bytes());
                let p = v4(1, by, to, &m);
                let _ = hosts[x].0.arrive(
                    now,
                    ToIp::Packet(IpInput::Ipv4 {
                        bytes: &p,
                        link: LinkCast::Unicast,
                    }),
                );
                0
            } else if kind < 80 {
                let g = d.pick(&pool);
                match d.below(3) {
                    0 => {
                        hosts[x].0.set_gateway4(now, g, None);
                        1
                    }
                    1 => {
                        let taken = hosts[x].0.host.take_redirect4(now);
                        hosts[x].0.set_gateway4(now, g, taken);
                        2
                    }
                    _ => {
                        let taken = hosts[1 - x].0.host.take_redirect4(now);
                        hosts[x].0.set_gateway4(now, g, taken);
                        3
                    }
                }
            } else if kind < 88 {
                let on = d.below(2) == 0;
                hosts[x].0.set_any_ip(now, on);
                4
            } else if kind < 92 {
                let gateway = if d.below(2) == 0 {
                    own.address
                } else {
                    d.pick(&pool)
                };
                let prefix_len = d.pick(&[0u8, 8, 16, 24, 32]);
                let _ = hosts[x].0.host.add_route4(
                    0,
                    Route4 {
                        prefix: d.pick(&pool) & plain_mask4(prefix_len),
                        prefix_len,
                        gateway,
                        expires_at: now + d.below(5000),
                    },
                );
                5
            } else {
                now += d.below(3000);
                let _ = hosts[x].0.host.tick(now);
                6
            };
            counts.calls[k] += 1;
            for (y, (l, e4)) in hosts.iter().enumerate() {
                counts.checks += 1;
                let h = &l.host;
                if !h.redirect4_set {
                    continue;
                }
                counts.held += 1;
                if y == x {
                    counts.left_held[k] += 1;
                }
                let gw = h.redirect4_gw;
                let on_net = on_net4(e4, gw);
                let not_own = !e4.iter().any(|e| e.address == gw);
                let remote = !direct4_of(e4, h.redirect4_src, h.redirect4_dst);
                counts.on_net += u64::from(on_net);
                counts.not_own += u64::from(not_own);
                counts.remote += u64::from(remote);
                if !(on_net && not_own && remote) && violations.len() < 5 {
                    violations.push(format!(
                        "seed {seed} after {} on host {y}: e4 {:?} gateway4 {:#x} \
                         redirect src {:#x} dst {:#x} tos {} gw {:#x}: on_net {on_net} \
                         not_own {not_own} remote {remote}",
                        KINDS[k],
                        e4.iter().map(|e| (e.address, e.prefix)).collect::<Vec<_>>(),
                        h.config.gateway4,
                        h.redirect4_src,
                        h.redirect4_dst,
                        h.redirect4_tos,
                        gw
                    ));
                }
            }
        }
    }
    println!(
        "seeds {seeds}, states checked {}, with a Redirect held {}",
        counts.checks, counts.held
    );
    for (k, name) in KINDS.iter().enumerate() {
        println!(
            "  {name}: calls {}, left a Redirect held on its host {}",
            counts.calls[k], counts.left_held[k]
        );
    }
    println!(
        "  held: gateway on a connected net {}, gateway none of e4 {}, path not direct {}",
        counts.on_net, counts.not_own, counts.remote
    );
    for v in &violations {
        println!("VIOLATION {v}");
    }
    assert!(counts.held > 0, "no state held a Redirect");
    assert!(violations.is_empty(), "first violations: {violations:#?}");
}

/// Traffic to a peer does not stop after 65,536 datagrams without DF. RFC
/// 6864 section 4.3 asks for unique Identifications within the maximum
/// datagram lifetime and Linux sends on (`__ip_select_ident`); a layer that
/// holds the next datagram back stops every connection to that peer for two
/// minutes (long seed 300005483701: a path of 296 octets, TCP silent from
/// 56 s on).
#[test]
fn the_65537th_datagram_without_df_goes_at_once() {
    let mut ip = layer();
    let mut request = send(ME, YOU);
    request.df_mode = DfMode::Dont;
    let mut packet = [0; 40];
    for n in 0..=65_536u32 {
        assert!(
            matches!(ip.header(&request), Sending::Now(_)),
            "datagram {n} is held back"
        );
        ip.wrap(100, &request, &mut packet);
    }
}

/// A datagram without DF to a new protocol goes at once, however many other
/// tuples sent within the maximum datagram lifetime: Linux keeps no table of
/// tuples that can fill (`__ip_select_ident` hashes into counters).
#[test]
fn the_65th_tuple_without_df_goes_at_once() {
    let mut ip = layer();
    let mut request = send(ME, YOU);
    request.df_mode = DfMode::Dont;
    let mut packet = [0; 40];
    for protocol in 0..=64 {
        request.protocol = protocol;
        assert!(
            matches!(ip.header(&request), Sending::Now(_)),
            "protocol {protocol} is held back"
        );
        ip.wrap(100, &request, &mut packet);
        assert_eq!(packet[0], 0x45, "protocol {protocol} has no header");
    }
}

/// The counter rule, checked on random sends: datagrams without DF over
/// few protocols and many (so counters are shared), clock steps short and
/// past the lifetime, the reassembly timeout raised and lowered, DF set
/// now and then. Each Identification is the counter's keyed start when
/// every Identification it gave has outlived its lifetime, else the
/// counter's last plus one; and two datagrams of one tuple with one
/// Identification, the second sent while the first is alive, have at least
/// 65,535 datagrams from their counter between them. Prints how often each
/// arm was reached.
#[test]
fn identifications_follow_the_counter_rule_on_random_sends() {
    let key = [9; 32];
    let folded = fictionet_core::siphash::fold_key(&key);
    let mut config = Config::new(1500);
    config.ipv4_id_key = key;
    let mut ip = layer_with(config);
    let mut rng = Rng(0x1d4_5eed);
    let counter = |p: u8| ipv4_id_bucket(folded, ME, YOU, p) as usize % ID4_BUCKETS;
    // (time, lifetime, protocol, id, atomic) of each datagram sent.
    let mut sent: Vec<(u64, u64, u8, u16, bool)> = Vec::new();
    let mut model: std::collections::HashMap<usize, (u16, u64)> = Default::default();
    let (mut started, mut stepped, mut kept_end, mut moved_end, mut atomic, mut wrapped) =
        (0, 0, 0, 0, 0, 0);
    let mut now = 0u64;
    let mut timeout = 60_000u64;
    let mut packet = [0; 40];
    for step in 0..600_000u32 {
        match rng.below(200_000) {
            0 => now += 300_000 + rng.below(100_000),
            1..=100 => now += rng.below(2_000),
            101..=300 => {
                timeout = rng.of(&[30_000, 60_000, 150_000, 300_000]);
                assert!(ip.set_reassembly_timeout_ms(timeout));
            }
            _ => {}
        }
        let lifetime = timeout.max(120_000);
        let protocol = if step % 2 == 0 {
            6
        } else {
            rng.below(256) as u8
        };
        let mut request = send(ME, YOU);
        request.protocol = protocol;
        request.df_mode = if rng.below(50) == 0 {
            DfMode::Do
        } else {
            DfMode::Dont
        };
        assert!(matches!(ip.header(&request), Sending::Now(_)), "held back");
        ip.wrap(now, &request, &mut packet);
        let header = header4(&packet).unwrap();
        if request.df_mode == DfMode::Do {
            assert!(header.dont_fragment);
            assert_eq!(header.identification, 0);
            atomic += 1;
            sent.push((now, lifetime, protocol, 0, true));
            continue;
        }
        assert!(!header.dont_fragment);
        let c = counter(protocol);
        let (next, until) = model.get(&c).copied().unwrap_or((0, 0));
        let expected = if now >= until {
            started += 1;
            ipv4_id_start(folded, c as u32, now)
        } else {
            stepped += 1;
            if next == 0 {
                wrapped += 1;
            }
            next
        };
        assert_eq!(header.identification, expected, "datagram {step}");
        let end = now + lifetime;
        if end > until {
            moved_end += 1;
        } else {
            kept_end += 1;
        }
        model.insert(c, (expected.wrapping_add(1), end.max(until)));
        sent.push((now, lifetime, protocol, expected, false));
    }
    // The pairs: for each tuple, each datagram against the next one with
    // the same Identification.
    let mut last: std::collections::HashMap<(u8, u16), usize> = Default::default();
    let mut drawn_before = vec![0u32; ID4_BUCKETS];
    let mut drawn_at: Vec<u32> = Vec::with_capacity(sent.len());
    let mut repeats_alive = 0;
    for (j, &(t2, _, p, id, at)) in sent.iter().enumerate() {
        drawn_at.push(drawn_before[counter(p)]);
        if at {
            continue;
        }
        if let Some(&i) = last.get(&(p, id)) {
            let (t1, l1, ..) = sent[i];
            if t2 < t1 + l1 {
                repeats_alive += 1;
                let between = drawn_at[j] - drawn_at[i] - 1;
                assert!(between >= 65_535, "{i} and {j}: {between} between");
            }
        }
        last.insert((p, id), j);
        drawn_before[counter(p)] += 1;
    }
    eprintln!(
        "started {started}, stepped {stepped}, wrapped {wrapped}, end moved {moved_end}, \
         end kept {kept_end}, atomic {atomic}, repeats while alive {repeats_alive}"
    );
    for (arm, n) in [
        ("started", started),
        ("stepped", stepped),
        ("wrapped", wrapped),
        ("end moved", moved_end),
        ("end kept", kept_end),
        ("atomic", atomic),
        ("repeats while alive", repeats_alive),
    ] {
        assert!(n > 0, "arm {arm} not reached");
    }
}

/// Fragmentation Needed from a router for a datagram of 1,000 octets to `YOU`: the next link takes 300 octets, less than the
/// least estimate, so the estimate is locked and datagrams on that path go without DF.
fn a_narrow_link_on_the_way(ip: &mut Ip<Heap>) {
    const ROUTER: u32 = 0x0a00_0003;
    let sent = v4(6, ME, YOU, &[0; 1000]);
    let mut notice = vec![3, 4, 0, 0, 0, 0];
    notice.extend_from_slice(&300u16.to_be_bytes());
    notice.extend_from_slice(&sent[..28]);
    let checksum = internet(&notice);
    notice[2..4].copy_from_slice(&checksum.to_be_bytes());
    let error = v4(1, ROUTER, ME, &notice);
    let Arrival::Up(record) = arrive4(ip, &error) else {
        panic!("up to TCP");
    };
    ip.path_too_big(0, report(&record).unwrap());
}

/// Whether a datagram that the host sends to its own address `YOU` has DF set.
fn df_inside(ip: &mut Ip<Heap>) -> bool {
    let mut request = send(ME, YOU);
    request.payload = 1000;
    let admitted = now(ip.header_inside(&request));
    let mut packet = vec![0; admitted.requested.bytes as usize];
    ip.host.wrap_inside(0, &request, &mut packet);
    header4(&packet).unwrap().dont_fragment
}

/// Linux gives a local address a route of its own, which knows nothing of an estimate for the path that led there before.
#[test]
fn a_datagram_inside_the_host_keeps_df_after_a_narrow_path() {
    let mut ip = layer();
    a_narrow_link_on_the_way(&mut ip);
    let mut own = ip.host.addresses4()[0];
    own.address = YOU;
    assert!(ip.host.add4(own));
    assert!(df_inside(&mut ip));
}

/// A datagram inside the host crosses no link, so a router's word about its path changes nothing.
#[test]
fn a_datagram_inside_the_host_keeps_df_after_a_notice_about_it() {
    let mut ip = layer();
    let mut own = ip.host.addresses4()[0];
    own.address = YOU;
    assert!(ip.host.add4(own));
    a_narrow_link_on_the_way(&mut ip);
    assert!(df_inside(&mut ip));
}

/// IP takes the first octets of the unit into its header when the send says that they are
/// options. When no datagram may carry them, zeros stand there, the End of Option List: the
/// header is whole.
#[test]
fn options_in_front_of_the_unit_go_into_the_header_or_leave_it_whole() {
    let mut l = layer();
    let unit = |options: &[u8]| [options, &[7; 16]].concat();
    for (given, on_the_wire) in [
        ([148, 4, 0, 0], [148, 4, 0, 0]), // Router Alert (RFC 2113)
        ([148, 5, 0, 0], [0, 0, 0, 0]),   // one of five octets, past the header's end
        ([148, 1, 0, 0], [0, 0, 0, 0]),   // one shorter than its own length octet
    ] {
        let request = IpSend {
            options: Leading::new(4).unwrap(),
            ..send(ME, YOU)
        };
        let Sending::Now(head) = l.header(&request) else {
            panic!("the unit goes");
        };
        let mut packet = [vec![0; head.len], unit(&given)].concat();
        l.wrap(0, &request, &mut packet);
        let header = header4(&packet).expect("a whole header");
        assert_eq!((header.header_len, header.total_len), (24, 40));
        assert_eq!(packet[20..24], on_the_wire);
        assert_eq!(internet(&packet[..24]), 0, "the header checksum");
        assert_eq!(packet[24..], [7; 16]);
    }

    // A unit shorter than its options has none.
    let request = IpSend {
        options: Leading::new(4).unwrap(),
        payload: 2,
        ..send(ME, YOU)
    };
    let mut packet = [&[0; 20][..], &[148, 4]].concat();
    l.wrap(0, &request, &mut packet);
    let header = header4(&packet).expect("a whole header");
    assert_eq!((header.header_len, header.total_len), (20, 22));
    assert_eq!(packet[20..], [148, 4]);
}

/// The options of RFC 791 have no place in an IPv6 header.
#[test]
fn a_send_with_options_toward_ipv6_is_refused() {
    let mut l = layer();
    let mut request = IpSend {
        source: Address::v6(ME6),
        destination: Address::v6(YOU6),
        ..send(ME, YOU)
    };
    assert!(matches!(l.header(&request), Sending::Now(_)));
    request.options = Leading::new(4).unwrap();
    assert!(matches!(
        l.header(&request),
        Sending::Never(SendRefusal::Arguments)
    ));
}
