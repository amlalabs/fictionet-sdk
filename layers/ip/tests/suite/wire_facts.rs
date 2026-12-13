//! Every record IP hands a transport carries typed facts equal to its own
//! octets (RFC 1122 3.2.2, 3.4; RFC 4443 2.4): the endpoints, traffic
//! class, delivery and source class of a datagram, and of an ICMP error
//! also its quoted endpoints and lengths, its ICMP type, code and
//! type-specific octets, and where its quote and the quoted transport
//! octets lie. Each check reads the record's own packet, real packets a
//! peer sends, whole, reassembled, or taken while acquiring an address.
#![allow(missing_docs, clippy::pedantic, clippy::nursery)]

use fictionet_codec::checksum::internet;
use fictionet_core::layer::{Arrival, Holds, Takes};
use fictionet_interface_datagrams::{Datagram, DatagramEndpoints, Errored, Specific, Up, Upward};
use fictionet_interface_packets::{IpInput, LinkCast, Taken, ToIp};
use fictionet_layer_ip::{
    Above, Arenas, Cidr4, Cidr6, Config, FREE, Ip, Limits, Memory, Message, NO_CIDR4, NO_CIDR6,
    NO_MESSAGE, NO_ROUTE4, NO_ROUTE6, Route4, Route6, Slot, layout,
};

const ME: u32 = 0x0a00_0001;
const YOU: u32 = 0x0a00_0002;
const ME6: u128 = 0x2001_0db8_0000_0000_0000_0000_0000_0001;
const YOU6: u128 = 0x2001_0db8_0000_0000_0000_0000_0000_0002;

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

/// The layer a user of the crate builds: this host at `ME`/24 and
/// `ME6`/64, on a link of MTU 1500.
fn ip() -> Ip<Heap> {
    let limits = Limits::new(1500, 1504);
    Ip::build(
        Config::new(1500),
        &limits,
        heap(&limits),
        &[Cidr4 {
            address: ME,
            prefix: 24,
        }],
        &[Cidr6 {
            address: ME6,
            prefix: 64,
        }],
        &[0xe000_00fb],
        &[],
    )
    .expect("a valid configuration")
}

fn v4(
    tos: u8,
    protocol: u8,
    source: u32,
    destination: u32,
    options: &[u8],
    payload: &[u8],
) -> Vec<u8> {
    let header = 20 + options.len();
    let mut p = vec![0u8; header + payload.len()];
    p[0] = 0x40 | (header / 4) as u8;
    p[1] = tos;
    p[2..4].copy_from_slice(&((header + payload.len()) as u16).to_be_bytes());
    p[8] = 64;
    p[9] = protocol;
    p[12..16].copy_from_slice(&source.to_be_bytes());
    p[16..20].copy_from_slice(&destination.to_be_bytes());
    p[20..header].copy_from_slice(options);
    let sum = internet(&p[..header]);
    p[10..12].copy_from_slice(&sum.to_be_bytes());
    p[header..].copy_from_slice(payload);
    p
}

fn frag4(tos: u8, id: u16, offset: u16, more: bool, data: &[u8]) -> Vec<u8> {
    let mut p = v4(tos, 17, YOU, ME, &[], data);
    p[4..6].copy_from_slice(&id.to_be_bytes());
    let flags = offset | if more { 0x2000 } else { 0 };
    p[6..8].copy_from_slice(&flags.to_be_bytes());
    p[10] = 0;
    p[11] = 0;
    let sum = internet(&p[..20]);
    p[10..12].copy_from_slice(&sum.to_be_bytes());
    p
}

fn v6(class: u8, next: u8, source: u128, destination: u128, payload: &[u8]) -> Vec<u8> {
    let mut p = vec![0u8; 40 + payload.len()];
    p[0] = 0x60 | (class >> 4);
    p[1] = (class << 4) | 0x0a;
    p[2] = 0xbc;
    p[4..6].copy_from_slice(&(payload.len() as u16).to_be_bytes());
    p[6] = next;
    p[7] = 64;
    p[8..24].copy_from_slice(&source.to_be_bytes());
    p[24..40].copy_from_slice(&destination.to_be_bytes());
    p[40..].copy_from_slice(payload);
    p
}

fn frag6(class: u8, id: u32, offset: u16, more: bool, next: u8, data: &[u8]) -> Vec<u8> {
    let mut payload = vec![next, 0];
    let word = (offset << 3) | u16::from(more);
    payload.extend_from_slice(&word.to_be_bytes());
    payload.extend_from_slice(&id.to_be_bytes());
    payload.extend_from_slice(data);
    v6(class, 44, YOU6, ME6, &payload)
}

/// An ICMPv4 error of `kind`, `code` and `rest` quoting `quote`.
fn icmp4(kind: u8, code: u8, rest: [u8; 4], quote: &[u8]) -> Vec<u8> {
    let mut m = vec![kind, code, 0, 0];
    m.extend_from_slice(&rest);
    m.extend_from_slice(quote);
    let sum = internet(&m);
    m[2..4].copy_from_slice(&sum.to_be_bytes());
    v4(0, 1, YOU, ME, &[], &m)
}

/// An ICMPv6 error of `kind`, `code` and `rest` quoting `quote`, after the
/// extension headers `ext` (whose first Next Header is `first`).
fn icmp6(first: u8, ext: &[u8], kind: u8, code: u8, rest: [u8; 4], quote: &[u8]) -> Vec<u8> {
    let mut m = vec![kind, code, 0, 0];
    m.extend_from_slice(&rest);
    m.extend_from_slice(quote);
    let sum = fictionet_proto_ip::icmp::checksum6(YOU6, ME6, &m);
    m[2..4].copy_from_slice(&sum.to_be_bytes());
    let mut payload = ext.to_vec();
    payload.extend_from_slice(&m);
    v6(0x2e, first, YOU6, ME6, &payload)
}

fn arrive<'a>(l: &mut Ip<Heap>, input: ToIp<&'a [u8]>) -> Arrival<Above<'a>, Taken> {
    l.arrive(0, input)
}

fn as4(p: &[u8], link: LinkCast) -> ToIp<&[u8]> {
    ToIp::Packet(IpInput::Ipv4 { bytes: p, link })
}

fn as6(p: &[u8], multicast: bool) -> ToIp<&[u8]> {
    ToIp::Packet(IpInput::Ipv6 {
        bytes: p,
        multicast,
    })
}

fn be32(p: &[u8], at: usize) -> u32 {
    u32::from_be_bytes([p[at], p[at + 1], p[at + 2], p[at + 3]])
}

fn be128(p: &[u8], at: usize) -> u128 {
    let mut a = [0u8; 16];
    a.copy_from_slice(&p[at..at + 16]);
    u128::from_be_bytes(a)
}

/// The facts a datagram's octets fix: the version and addresses of its
/// header, its TOS or Traffic Class, and the classes `delivery` and
/// `source_class` give for those endpoints with IP's verdicts.
fn datagram_matches_wire(d: &Datagram<&[u8]>) {
    let p = d.packet;
    match d.endpoints {
        DatagramEndpoints::V4 {
            source,
            destination,
        } => {
            assert_eq!(p[0] >> 4, 4);
            assert_eq!(source, be32(p, 12));
            assert_eq!(destination, be32(p, 16));
            assert_eq!(d.traffic_class, p[1]);
        }
        DatagramEndpoints::V6 {
            source,
            destination,
        } => {
            assert_eq!(p[0] >> 4, 6);
            assert_eq!(source, be128(p, 8));
            assert_eq!(destination, be128(p, 24));
            assert_eq!(d.traffic_class, ((p[0] & 15) << 4) | (p[1] >> 4));
        }
    }
    assert_eq!(
        d.delivery,
        d.endpoints.delivery(d.link, d.directed_broadcast)
    );
    assert_eq!(
        d.source_class,
        d.endpoints
            .source_class(d.source_directed_broadcast, d.source_anycast)
    );
    if matches!(d.specific, Specific::Acquiring) {
        assert!(matches!(d.link, LinkCast::Unicast));
        assert_eq!(
            d.delivery,
            fictionet_interface_datagrams::DatagramDelivery::Unicast
        );
        assert!(!d.directed_broadcast && !d.reply_allowed);
    }
}

/// Where the upper-layer header of an IPv6 quote `q` lies past its fixed
/// header, by its Hop-by-Hop, Routing and Destination Options headers.
fn quoted_upper6(q: &[u8]) -> (u8, usize) {
    let mut next = q[6];
    let mut at = 40;
    while matches!(next, 0 | 43 | 60) {
        let step = (q[at + 1] as usize + 1) * 8;
        next = q[at];
        at += step;
    }
    (next, at)
}

/// The facts an ICMP error's octets fix.
fn error_matches_wire(protocol: u8, e: &Errored<&[u8]>) {
    let p = e.packet;
    let start = e.start as usize;
    assert_eq!(e.icmp.kind, p[start]);
    assert_eq!(e.icmp.code, p[start + 1]);
    assert_eq!(
        e.icmp.rest,
        [p[start + 4], p[start + 5], p[start + 6], p[start + 7]]
    );
    assert_eq!(e.end as usize, p.len());
    let q = &p[start + 8..];
    match (e.control_endpoints, e.quoted_endpoints) {
        (
            DatagramEndpoints::V4 {
                source,
                destination,
            },
            DatagramEndpoints::V4 {
                source: quoted_source,
                destination: quoted_destination,
            },
        ) => {
            assert_eq!(p[0] >> 4, 4);
            assert_eq!(start, (p[0] as usize & 15) * 4);
            assert_eq!((source, destination), (be32(p, 12), be32(p, 16)));
            assert_eq!(
                (quoted_source, quoted_destination),
                (be32(q, 12), be32(q, 16))
            );
            assert_eq!(e.quoted_ip_len, u16::from_be_bytes([q[2], q[3]]));
            let header = (q[0] as usize & 15) * 4;
            assert_eq!(e.quoted_header_len as usize, header);
            assert_eq!(e.upper as usize, start + 8 + header.min(q.len()));
            assert_eq!(protocol, q[9]);
        }
        (
            DatagramEndpoints::V6 {
                source,
                destination,
            },
            DatagramEndpoints::V6 {
                source: quoted_source,
                destination: quoted_destination,
            },
        ) => {
            assert_eq!(p[0] >> 4, 6);
            assert_eq!((source, destination), (be128(p, 8), be128(p, 24)));
            assert_eq!(
                (quoted_source, quoted_destination),
                (be128(q, 8), be128(q, 24))
            );
            assert_eq!(e.quoted_ip_len, 0);
            let (next, upper) = quoted_upper6(q);
            assert_eq!((protocol, e.quoted_header_len as usize), (next, upper));
            assert_eq!(e.upper as usize, start + 8 + upper);
        }
        _ => panic!("the error and its quote are of one family"),
    }
}

fn datagram_of(r: Above<'_>) -> Datagram<&[u8]> {
    match r {
        Up::Upward(Upward::Transport { d, .. }) => d,
        _ => panic!("a datagram for a transport"),
    }
}

fn up<'a>(a: Arrival<Above<'a>, Taken>) -> Above<'a> {
    match a {
        Arrival::Up(r) => r,
        other => panic!("handed up, not {other:?}"),
    }
}

#[test]
fn whole_ipv4_datagrams_carry_their_own_facts() {
    let mut l = ip();
    let options = [7, 7, 4, 0, 0, 0, 0, 1];
    for (tos, source, destination, link, options) in [
        (0x00, YOU, ME, LinkCast::Unicast, &[][..]),
        (0xb9, YOU, ME, LinkCast::Unicast, &options[..]),
        (0x02, YOU, ME, LinkCast::Multicast, &[][..]),
        (0x10, 0x0000_0005, ME, LinkCast::Unicast, &[][..]),
        (0x00, YOU, 0x0a00_00ff, LinkCast::Unicast, &[][..]),
        (0x00, YOU, 0x0a00_00ff, LinkCast::Broadcast, &[][..]),
        (0x00, YOU, u32::MAX, LinkCast::Broadcast, &[][..]),
        (0x00, YOU, 0, LinkCast::Unicast, &[][..]),
        (0x03, YOU, 0xe000_0001, LinkCast::Multicast, &[][..]),
        (0x03, YOU, 0xe000_00fb, LinkCast::Unicast, &[][..]),
        (0x00, 0xc000_0201, ME, LinkCast::Unicast, &[][..]),
    ] {
        let p = v4(tos, 17, source, destination, options, &[1; 12]);
        let d = datagram_of(up(arrive(&mut l, as4(&p, link))));
        datagram_matches_wire(&d);
    }
}

#[test]
fn reassembled_ipv4_datagrams_carry_their_own_facts() {
    let mut l = ip();
    let data: Vec<u8> = (0..24).collect();
    assert!(matches!(
        l.arrive(
            0,
            as4(&frag4(0xa1, 7, 0, true, &data[..16]), LinkCast::Unicast)
        ),
        Arrival::Done
    ));
    let last = frag4(0xa1, 7, 2, false, &data[16..]);
    assert!(matches!(
        l.arrive(1, as4(&last, LinkCast::Unicast)),
        Arrival::Held
    ));
    let d = datagram_of(l.held().expect("the reassembled datagram"));
    datagram_matches_wire(&d);
    l.release(1, None);
}

#[test]
fn an_ipv4_datagram_taken_while_acquiring_carries_its_own_facts() {
    let mut l = ip();
    l.set_acquiring4(true);
    let offered = 0xc0a8_0105;
    let p = v4(
        0x10,
        17,
        0xc0a8_0101,
        offered,
        &[],
        &[0, 67, 0, 68, 0, 8, 0, 0],
    );
    let d = datagram_of(up(arrive(&mut l, as4(&p, LinkCast::Unicast))));
    assert!(matches!(d.specific, Specific::Acquiring));
    datagram_matches_wire(&d);
}

#[test]
fn whole_ipv6_datagrams_carry_their_own_facts() {
    let mut l = ip();
    let mut hbh = vec![17, 0, 1, 4, 0, 0, 0, 0];
    hbh.extend_from_slice(&[0; 8]);
    let all_nodes = 0xff02_0000_0000_0000_0000_0000_0000_0001;
    for (class, next, destination, multicast, payload) in [
        (0x00, 17, ME6, false, vec![1; 12]),
        (0xb9, 17, ME6, false, vec![1; 12]),
        (0x47, 0, ME6, false, hbh.clone()),
        (0x01, 17, all_nodes, true, vec![1; 12]),
        (0x01, 17, all_nodes, false, vec![1; 12]),
        (0x02, 6, ME6, true, vec![0; 20]),
    ] {
        let p = v6(class, next, YOU6, destination, &payload);
        let d = datagram_of(up(arrive(&mut l, as6(&p, multicast))));
        datagram_matches_wire(&d);
    }
}

#[test]
fn reassembled_ipv6_datagrams_carry_their_own_facts() {
    let mut l = ip();
    let data: Vec<u8> = (0..24).collect();
    assert!(matches!(
        l.arrive(0, as6(&frag6(0x5c, 9, 0, true, 17, &data[..16]), false)),
        Arrival::Done
    ));
    let last = frag6(0x5c, 9, 2, false, 17, &data[16..]);
    assert!(matches!(l.arrive(1, as6(&last, false)), Arrival::Held));
    let d = datagram_of(l.held().expect("the reassembled datagram"));
    datagram_matches_wire(&d);
    l.release(1, None);
}

#[test]
fn ipv4_icmp_errors_carry_their_own_facts() {
    let mut l = ip();
    let sent = v4(
        0,
        17,
        ME,
        YOU,
        &[],
        &[0, 1, 0, 2, 0, 16, 0, 0, 9, 9, 9, 9, 9, 9, 9, 9],
    );
    let with_options = v4(0, 6, ME, 0x0808_0808, &[1, 1, 1, 0], &[0; 20]);
    for (kind, code, rest, quote) in [
        (3u8, 3u8, [0u8; 4], &sent[..28]),
        (3, 4, [0, 0, 2, 0x40], &sent[..]),
        (11, 0, [0; 4], &sent[..28]),
        (12, 0, [20, 0, 0, 0], &sent[..30]),
        (3, 1, [0; 4], &with_options[..32]),
        (3, 1, [0; 4], &with_options[..]),
    ] {
        let p = icmp4(kind, code, rest, quote);
        match up(arrive(&mut l, as4(&p, LinkCast::Unicast))) {
            Up::Upward(Upward::Error { protocol, e }) => error_matches_wire(protocol, &e),
            _ => panic!("an error for the quoted transport"),
        }
    }
}

#[test]
fn ipv6_icmp_errors_carry_their_own_facts() {
    let mut l = ip();
    let sent = v6(
        0,
        17,
        ME6,
        YOU6,
        &[0, 1, 0, 2, 0, 16, 0, 0, 9, 9, 9, 9, 9, 9, 9, 9],
    );
    let mut dst_opts = vec![6, 0, 1, 4, 0, 0, 0, 0];
    dst_opts.extend_from_slice(&[0; 20]);
    let with_ext = v6(0, 60, ME6, YOU6, &dst_opts);
    let outer_hbh = vec![58, 0, 1, 4, 0, 0, 0, 0];
    let no_ext: Vec<u8> = Vec::new();
    for (first, ext, kind, code, rest, quote) in [
        (58u8, &no_ext, 1u8, 4u8, [0u8; 4], &sent[..]),
        (58, &no_ext, 2, 0, [0, 0, 5, 0], &sent[..]),
        (58, &no_ext, 3, 1, [0; 4], &sent[..48]),
        (58, &no_ext, 4, 0, [0, 0, 0, 6], &with_ext[..]),
        (58, &no_ext, 100, 7, [1, 2, 3, 4], &sent[..]),
        (0, &outer_hbh, 1, 0, [0; 4], &with_ext[..]),
    ] {
        let p = icmp6(first, ext, kind, code, rest, quote);
        match up(arrive(&mut l, as6(&p, false))) {
            Up::Upward(Upward::Error { protocol, e }) => error_matches_wire(protocol, &e),
            _ => panic!("an error for the quoted transport"),
        }
    }
}
