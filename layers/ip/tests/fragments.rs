//! The IP layer's reassembly (RFC 791 section 3.2, RFC 1122 section
//! 3.3.2, RFC 8200 section 4.5, RFC 5722, RFC 3168 section 5.3), the ICMP
//! errors it hands to the transports (RFC 1122 section 3.2.2, RFC 4443
//! section 2.4), and the errors it sends, under their rate limit.
#![allow(missing_docs, clippy::pedantic, clippy::nursery)]

use fictionet_codec::checksum::{Internet, internet};
use fictionet_codec::parse::Bytewise;
use fictionet_core::Address;
use fictionet_core::layer::{Arrival, Holds, Layer, PairRefusal, Takes};
use fictionet_interface_datagrams::{Datagram, PortUnreachable, Up, Upward};
use fictionet_interface_packets::{IpInput, LinkCast, Taken, ToIp};
use fictionet_layer_ip::{
    Above, Arenas, BURST, Cidr4, Cidr6, Config, DATA_MAX, FREE, Ip, Limits, Memory, Message,
    NO_CIDR4, NO_CIDR6, NO_MESSAGE, NO_ROUTE4, NO_ROUTE6, Phase, Route4, Route6, Slot, layout,
};
use fictionet_proto_ip::ip::Direction;
use fictionet_proto_ip::{ipv4, ipv6};

/// What a transport that took `record` as about a packet it sent hands IP:
/// the path a Fragmentation Needed or Packet Too Big in it reports.
fn report(record: &Above<'_>) -> Option<fictionet_interface_datagrams::TooBig> {
    match record {
        Up::Upward(Upward::Error { e, .. }) => e.too_big(),
        _ => None,
    }
}

/// The header the IPv4 codec reads of `p`, as a host it is for reads it.
fn header4(p: &[u8]) -> Option<ipv4::Header> {
    ipv4::decode(p, Direction::Deliver).ok()
}

const ME: u32 = 0x0a00_0001;
const YOU: u32 = 0x0a00_0002;
const ME6: u128 = 0x2001_0db8_0000_0000_0000_0000_0000_0001;
const YOU6: u128 = 0x2001_0db8_0000_0000_0000_0000_0000_0002;
const ALL_NODES: u128 = 0xff02_0000_0000_0000_0000_0000_0000_0001;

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
    layer_with(Config::new(1500))
}

fn layer_with(config: Config) -> Ip<Heap> {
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

type Layer4 = Ip<Heap>;

fn ip() -> Layer4 {
    layer()
}

/// IPv4 in a frame to this host alone.
fn v4in(p: &[u8]) -> ToIp<&[u8]> {
    ToIp::Packet(IpInput::Ipv4 {
        bytes: p,
        link: LinkCast::Unicast,
    })
}

/// IPv6 in a frame to this host alone.
fn v6in(p: &[u8]) -> ToIp<&[u8]> {
    ToIp::Packet(IpInput::Ipv6 {
        bytes: p,
        multicast: false,
    })
}

/// An IPv4 fragment: offset in eight-octet units, More Fragments, TOS.
fn frag4(protocol: u8, id: u16, offset: u16, more: bool, tos: u8, data: &[u8]) -> Vec<u8> {
    let mut p = vec![0u8; 20 + data.len()];
    p[0] = 0x45;
    p[1] = tos;
    p[2..4].copy_from_slice(&((20 + data.len()) as u16).to_be_bytes());
    p[4..6].copy_from_slice(&id.to_be_bytes());
    let flags = offset | if more { 0x2000 } else { 0 };
    p[6..8].copy_from_slice(&flags.to_be_bytes());
    p[8] = 64;
    p[9] = protocol;
    p[12..16].copy_from_slice(&YOU.to_be_bytes());
    p[16..20].copy_from_slice(&ME.to_be_bytes());
    let sum = internet(&p[..20]);
    p[10..12].copy_from_slice(&sum.to_be_bytes());
    p[20..].copy_from_slice(data);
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

/// An IPv6 fragment packet from you to me: the Fragment header, then
/// `data`.
fn frag6(id: u32, offset: u16, more: bool, next: u8, data: &[u8]) -> Vec<u8> {
    let mut payload = vec![next, 0];
    let word = (offset << 3) | u16::from(more);
    payload.extend_from_slice(&word.to_be_bytes());
    payload.extend_from_slice(&id.to_be_bytes());
    payload.extend_from_slice(data);
    v6(44, YOU6, ME6, &payload)
}

fn checksum6(source: u128, destination: u128, next: u8, message: &[u8]) -> u16 {
    let mut pseudo = [0u8; 40];
    pseudo[..16].copy_from_slice(&source.to_be_bytes());
    pseudo[16..32].copy_from_slice(&destination.to_be_bytes());
    pseudo[32..36].copy_from_slice(&(message.len() as u32).to_be_bytes());
    pseudo[39] = next;
    let mut sum = Internet::new();
    let _ = sum.run(&pseudo);
    let _ = sum.run(message);
    sum.value()
}

/// Every message the layer owes now.
fn drain(l: &mut Layer4, now: u64) -> Vec<Vec<u8>> {
    let mut out = Vec::new();
    while let Some(h) = l.prepare(now) {
        let mut b = vec![0u8; h.len];
        l.emit(now, &mut b);
        out.push(b);
    }
    out
}

/// The arrival completed a unit the layer holds.
fn held(a: Arrival<Above<'_>, Taken>) {
    assert!(matches!(a, Arrival::Held), "held, not {a:?}");
}

/// The datagram and its protocol a record goes up with.
fn transport(r: Option<Above<'_>>) -> (u8, Datagram<&[u8]>) {
    match r {
        Some(Up::Upward(Upward::Transport { protocol, d })) => (protocol, d),
        _ => panic!("a datagram for a transport"),
    }
}

fn done(a: Arrival<Above<'_>, Taken>) -> bool {
    matches!(a, Arrival::Done)
}

/// Octets 0, 1, 2, ... of `n` octets.
fn counting(n: usize) -> Vec<u8> {
    (0..n).map(|i| i as u8).collect()
}

#[test]
fn ipv4_fragments_are_reassembled_and_handed_up_from_the_layer() {
    let mut l = ip();
    let data = counting(24);
    assert!(done(
        l.arrive(0, v4in(&frag4(17, 7, 0, true, 0, &data[..16])))
    ));
    held(l.arrive(5, v4in(&frag4(17, 7, 2, false, 0, &data[16..]))));
    let (protocol, d) = transport(l.held());
    assert_eq!((d.packet.len(), protocol, d.start, d.end), (44, 17, 20, 44));
    let d = l.reasm.held().to_vec();
    let h = header4(&d).expect("the whole datagram's header, its checksum right");
    assert_eq!(
        (h.total_len, h.more_fragments, h.fragment_offset, h.protocol),
        (44, false, 0, 17)
    );
    assert_eq!(&d[20..], &data[..]);
    l.release(5, None);
    assert!(l.held().is_none());
    assert!(l.reasm.slots.iter().all(|s| s.phase == Phase::Free));
}

#[test]
fn ipv4_fragments_with_reserved_flag_reassemble_and_deliver() {
    let mut l = ip();
    let data = counting(24);
    let mut first = frag4(17, 77, 0, true, 0, &data[..16]);
    first[6] |= 0x80;
    first[10] = 0;
    first[11] = 0;
    let sum = internet(&first[..20]);
    first[10..12].copy_from_slice(&sum.to_be_bytes());
    assert!(done(l.arrive(0, v4in(&first))));
    held(l.arrive(5, v4in(&frag4(17, 77, 2, false, 0, &data[16..]))));
    let (protocol, d) = transport(l.held());
    assert_eq!((d.packet.len(), protocol, d.start, d.end), (44, 17, 20, 44));
    assert_eq!(d.packet[6] & 0x80, 0x80, "reserved flag bit preserved");
    let h = header4(d.packet).expect("valid reassembled IPv4 header");
    assert_eq!(
        (h.reserved, h.more_fragments, h.fragment_offset, h.protocol),
        (true, false, 0, 17)
    );
    assert_eq!(&d.packet[20..], &data[..]);
    l.release(5, None);
    assert!(l.held().is_none());
}

/// A page is named by a `u16` below `u16::MAX`, so the reassembly memory
/// has no more pages than that, whatever the limits ask. With more, the
/// page after 65,535 was named 0, and another datagram's data went into
/// the page of the datagram holding page 0.
#[test]
fn reassembly_pages_are_no_more_than_a_u16_names() {
    let limits = Limits {
        slots: 600,
        pages: 65_537,
        ..Limits::new(1500, DATA_MAX)
    };
    let mut l = Ip::new(Config::new(1500), &limits, heap(&limits)).expect("the arenas fit");
    assert!(l.host.add4(Cidr4 {
        address: ME,
        prefix: 24,
    }));
    // The first half of datagram 1, in page 0.
    let head = vec![0xaa; 256];
    assert!(done(l.arrive(0, v4in(&frag4(17, 1, 0, true, 0, &head)))));
    // Datagrams 2 to 513 take every other page, 128 each, as far as they
    // can.
    let fill = vec![0x55; DATA_MAX];
    for id in 2..=513u16 {
        assert!(done(l.arrive(0, v4in(&frag4(17, id, 0, true, 0, &fill)))));
    }
    // The rest of datagram 1, in page 0 too: datagram 1 is what it sent.
    held(l.arrive(0, v4in(&frag4(17, 1, 32, false, 0, &[0xbb; 8]))));
    let d = l.reasm.held().to_vec();
    assert_eq!(d.len(), 20 + 264);
    assert!(d[20..276].iter().all(|&b| b == 0xaa));
    assert!(d[276..].iter().all(|&b| b == 0xbb));
    assert_eq!(layout(&limits).pages, 65_535);
}

#[test]
fn ipv4_overlapping_fragments_drop_the_datagram_and_duplicates_are_ignored() {
    // Linux since 4.19 (ip_frag_queue, IPFRAG_OVERLAP): a fragment that
    // overlaps held data drops the whole datagram (RFC 5722's rule for
    // IPv6, applied to IPv4); one that repeats held data is ignored.
    let mut l = ip();
    let data = counting(32);
    assert!(done(
        l.arrive(0, v4in(&frag4(17, 9, 3, false, 0, &data[24..])))
    ));
    assert!(done(
        l.arrive(0, v4in(&frag4(17, 9, 1, true, 0, &[0xaa; 16])))
    ));
    assert!(done(
        l.arrive(0, v4in(&frag4(17, 9, 0, true, 0, &data[..16])))
    ));
    assert!(
        l.reasm.slots.iter().all(|s| s.phase == Phase::Free),
        "the overlap dropped the datagram"
    );
    assert!(done(
        l.arrive(0, v4in(&frag4(17, 9, 2, true, 0, &data[16..24])))
    ));
    assert!(l.held().is_none());
    let mut l = ip();
    assert!(done(
        l.arrive(0, v4in(&frag4(17, 10, 0, true, 0, &data[..16])))
    ));
    assert!(done(
        l.arrive(0, v4in(&frag4(17, 10, 0, true, 0, &data[..16])))
    ));
    assert!(done(
        l.arrive(0, v4in(&frag4(17, 10, 1, true, 0, &data[8..16])))
    ));
    held(l.arrive(0, v4in(&frag4(17, 10, 2, false, 0, &data[16..]))));
    let (_, d) = transport(l.held());
    assert_eq!(&d.packet[20..], &data[..]);
    l.release(0, None);
}

#[test]
fn ipv4_fragments_that_break_the_rules_are_not_reassembled() {
    let mut l = ip();
    // More Fragments set on a length not a multiple of eight.
    assert!(done(l.arrive(0, v4in(&frag4(17, 1, 0, true, 0, &[1; 12])))));
    assert!(l.reasm.slots.iter().all(|s| s.phase == Phase::Free));
    // Two last fragments that end in different places.
    l.arrive(0, v4in(&frag4(17, 2, 0, true, 0, &[1; 8])));
    l.arrive(0, v4in(&frag4(17, 2, 1, false, 0, &[1; 8])));
    l.release(0, None);
    l.arrive(0, v4in(&frag4(17, 3, 1, false, 0, &[1; 8])));
    assert!(done(l.arrive(0, v4in(&frag4(17, 3, 2, false, 0, &[1; 8])))));
    assert!(l.reasm.slots.iter().all(|s| s.phase == Phase::Free));
    // CE with Not-ECT (RFC 3168 section 5.3).
    l.arrive(0, v4in(&frag4(17, 4, 0, true, 3, &[1; 8])));
    assert!(done(l.arrive(0, v4in(&frag4(17, 4, 1, false, 0, &[1; 8])))));
}

#[test]
fn ce_survives_ipv4_reassembly() {
    let mut l = ip();
    l.arrive(0, v4in(&frag4(17, 5, 0, true, 2, &[1; 8])));
    held(l.arrive(0, v4in(&frag4(17, 5, 1, false, 3, &[2; 8]))));
    assert_eq!(transport(l.held()).1.packet[1] & 3, 3);
    l.release(0, None);
}

#[test]
fn a_576_octet_datagram_in_fragments_is_reassembled() {
    let mut l = ip();
    let data = counting(556);
    let mut offset = 0;
    while offset + 64 < data.len() {
        let part = &data[offset..offset + 64];
        let f = frag4(17, 11, (offset / 8) as u16, true, 0, part);
        assert!(done(l.arrive(0, v4in(&f))));
        offset += 64;
    }
    let last = frag4(17, 11, (offset / 8) as u16, false, 0, &data[offset..]);
    held(l.arrive(0, v4in(&last)));
    let (_, d) = transport(l.held());
    assert_eq!(d.packet.len(), 576);
    assert_eq!(&d.packet[20..], &data[..]);
    l.release(0, None);
}

#[test]
fn a_reassembled_echo_is_answered() {
    let mut l = ip();
    let mut echo = vec![8, 0, 0, 0, 0x12, 0x34, 0, 1];
    echo.extend_from_slice(&counting(16));
    let sum = internet(&echo);
    echo[2..4].copy_from_slice(&sum.to_be_bytes());
    l.arrive(0, v4in(&frag4(1, 12, 0, true, 0, &echo[..16])));
    assert!(done(
        l.arrive(0, v4in(&frag4(1, 12, 2, false, 0, &echo[16..])))
    ));
    let out = drain(&mut l, 0);
    assert_eq!(out.len(), 1);
    assert_eq!(out[0][20], 0, "an Echo Reply");
    assert_eq!(&out[0][24..], &echo[4..]);
    assert!(l.reasm.slots.iter().all(|s| s.phase == Phase::Free));
}

fn fragmentation_needed_notice(protocol: u8) -> Vec<u8> {
    let mut original = [0u8; 1200];
    assert!(ipv4::write(
        &mut original,
        &ipv4::Outgoing {
            tos: 0,
            identification: 0,
            dont_fragment: true,
            ttl: 64,
            protocol,
            source: ME,
            destination: YOU,
        },
    ));
    let mut notice = vec![3, 4, 0, 0, 0, 0, 2, 88];
    notice.extend_from_slice(&original[..28]);
    let sum = internet(&notice);
    notice[2..4].copy_from_slice(&sum.to_be_bytes());
    notice
}

#[test]
fn a_reassembled_fragmentation_needed_no_transport_takes_changes_no_path() {
    let mut l = ip();
    let query = (ME, YOU, 0);
    let before = l.max_sizes4(0, query);
    assert_eq!(before.1, 1480);

    let notice = fragmentation_needed_notice(1);

    assert!(done(
        l.arrive(0, v4in(&frag4(1, 27, 0, true, 0, &notice[..16])))
    ));
    assert_eq!(l.max_sizes4(0, query), before);
    assert!(done(
        l.arrive(1, v4in(&frag4(1, 27, 2, false, 0, &notice[16..])))
    ));
    // It quotes an ICMP message, which no transport takes: as in Linux, no
    // path changes.
    assert_eq!(l.max_sizes4(1, query), before);
}

#[test]
fn a_held_fragmentation_needed_a_transport_took_updates_the_ipv4_path() {
    let query = (ME, YOU, 0);
    let notice = fragmentation_needed_notice(17);
    let mut l = ip();
    let before = l.max_sizes4(0, query);
    l.arrive(0, v4in(&frag4(1, 27, 0, true, 0, &notice[..16])));
    held(l.arrive(1, v4in(&frag4(1, 27, 2, false, 0, &notice[16..]))));
    l.release(1, None);
    assert_eq!(l.max_sizes4(1, query), before, "no transport took it");
    for read in [false, true] {
        let mut l = ip();
        let before = l.max_sizes4(0, query);
        assert!(done(
            l.arrive(0, v4in(&frag4(1, 27, 0, true, 0, &notice[..16])))
        ));
        held(l.arrive(1, v4in(&frag4(1, 27, 2, false, 0, &notice[16..]))));
        assert_eq!(l.max_sizes4(1, query), before);
        if read {
            assert!(matches!(
                l.held(),
                Some(Up::Upward(Upward::Error { protocol: 17, .. }))
            ));
        }
        let report = l.held().and_then(|r| report(&r)).unwrap();
        l.path_too_big(1, report);
        l.release(1, None);
        assert_eq!(l.max_sizes4(1, query), (before.0, 580));
    }
}

#[test]
fn an_ipv4_reassembly_that_times_out_sends_time_exceeded_if_fragment_zero_came() {
    let mut l = ip();
    let first = frag4(17, 13, 0, true, 0, &counting(16));
    l.arrive(1000, v4in(&first));
    l.arrive(1000, v4in(&frag4(17, 14, 2, false, 0, &[1; 8])));
    // Linux's ipfrag_time: thirty seconds.
    assert_eq!(l.wake(), 31_000);
    assert!(drain(&mut l, 30_999).is_empty());
    let out = drain(&mut l, 31_000);
    assert_eq!(out.len(), 1, "for the one whose fragment zero came");
    let m = &out[0];
    let h = header4(m).unwrap();
    assert_eq!((h.source, h.destination, h.protocol), (ME, YOU, 1));
    assert_eq!((m[20], m[21]), (11, 1));
    assert_eq!(&m[28..], &first[..28], "its header and eight octets");
    assert_eq!(internet(&m[20..]), 0);
    assert!(l.reasm.slots.iter().all(|s| s.phase == Phase::Free));
    assert_eq!(l.wake(), u64::MAX);
}

#[test]
fn a_refused_reassembled_datagram_is_answered_with_port_unreachable() {
    let mut l = ip();
    l.arrive(0, v4in(&frag4(17, 15, 0, true, 0, &counting(16))));
    held(l.arrive(0, v4in(&frag4(17, 15, 2, false, 0, &[7; 8]))));
    let quoted = l.reasm.held()[..28].to_vec();
    let (_, d) = transport(l.held());
    let kept = l.held_refused(PairRefusal::Refused(PortUnreachable { datagram: d }));
    l.release(0, Some(kept));
    let out = drain(&mut l, 0);
    assert_eq!(out.len(), 1);
    assert_eq!((out[0][20], out[0][21]), (3, 3));
    assert_eq!(&out[0][28..], &quoted[..], "the whole datagram's header");
}

#[test]
fn ipv6_fragments_are_reassembled_into_the_original_packet() {
    let mut l = ip();
    let mut udp = vec![0x10, 0x00, 0x00, 0x35, 0, 24, 0, 0];
    udp.extend_from_slice(&counting(16));
    assert!(done(l.arrive(0, v6in(&frag6(7, 0, true, 17, &udp[..16])))));
    held(l.arrive(0, v6in(&frag6(7, 2, false, 17, &udp[16..]))));
    let (protocol, d) = transport(l.held());
    assert_eq!((d.packet.len(), protocol, d.start), (64, 17, 40));
    let d = l.reasm.held().to_vec();
    assert_eq!(
        d,
        v6(17, YOU6, ME6, &udp),
        "RFC 8200 4.5: the original packet"
    );
    l.release(0, None);
}

#[test]
fn an_atomic_ipv6_fragment_goes_up_in_place() {
    let mut l = ip();
    let p = frag6(8, 0, false, 17, &[0; 8]);
    match l.arrive(0, v6in(&p)) {
        Arrival::Up(r) => {
            let (protocol, d) = transport(Some(r));
            assert_eq!((d.packet.len(), protocol, d.start, d.end), (56, 17, 48, 56));
        }
        other => panic!("up, not {other:?}"),
    }
}

#[test]
fn overlapping_ipv6_fragments_abandon_the_packet_silently() {
    let mut l = ip();
    l.arrive(0, v6in(&frag6(9, 0, true, 17, &[1; 16])));
    assert!(done(l.arrive(0, v6in(&frag6(9, 1, true, 17, &[2; 16])))));
    assert_eq!(l.reasm.slots[0].phase, Phase::Abandoned);
    assert!(
        done(l.arrive(0, v6in(&frag6(9, 2, false, 17, &[3; 8])))),
        "RFC 5722: later fragments of it are dropped too"
    );
    assert!(drain(&mut l, 1).is_empty(), "no ICMP error");
    assert!(drain(&mut l, 60_000).is_empty(), "nor at the timeout");
    assert!(l.reasm.slots.iter().all(|s| s.phase == Phase::Free));
}

#[test]
fn ipv6_fragments_that_break_the_rules_earn_parameter_problems() {
    let mut l = ip();
    l.arrive(0, v6in(&frag6(10, 1, true, 17, &[1; 12])));
    let out = drain(&mut l, 0);
    assert_eq!((out[0][40], out[0][41]), (4, 0));
    assert_eq!(&out[0][44..48], &4u32.to_be_bytes(), "the Payload Length");
    l.arrive(0, v6in(&frag6(11, 0, true, 6, &[1; 16])));
    let out = drain(&mut l, 0);
    assert_eq!((out[0][40], out[0][41]), (4, 3), "the TCP header is cut");
    assert_eq!(&out[0][44..48], &0u32.to_be_bytes());
    l.arrive(0, v6in(&frag6(12, 8190, false, 17, &[1; 16])));
    let out = drain(&mut l, 0);
    assert_eq!((out[0][40], out[0][41]), (4, 0));
    assert_eq!(&out[0][44..48], &42u32.to_be_bytes(), "the Fragment Offset");
    assert!(l.reasm.slots.iter().all(|s| s.phase == Phase::Free));
}

#[test]
fn an_ipv6_reassembly_that_times_out_sends_time_exceeded_quoting_the_first_fragment() {
    let mut l = ip();
    let first = frag6(13, 0, true, 17, &[5; 16]);
    l.arrive(0, v6in(&first));
    let out = drain(&mut l, 60_000);
    assert_eq!(out.len(), 1);
    let m = &out[0];
    assert_eq!((m[40], m[41]), (3, 1));
    assert_eq!(
        &m[48..],
        &first[..],
        "the first fragment, its Fragment header in"
    );
    assert_eq!(checksum6(ME6, YOU6, 58, &m[40..]), 0);
}

#[test]
fn ipv6_options_are_acted_on_by_their_action_bits() {
    let mut l = ip();
    let options = |kind: u8| {
        let mut h = vec![17, 0, kind, 4, 0, 0, 0, 0];
        h.extend_from_slice(&[0; 8]);
        h
    };
    l.arrive(0, v6in(&v6(60, YOU6, ME6, &options(0x40))));
    assert!(drain(&mut l, 0).is_empty(), "01: discarded silently");
    l.arrive(0, v6in(&v6(60, YOU6, ALL_NODES, &options(0xc0))));
    assert!(
        drain(&mut l, 0).is_empty(),
        "11: none for a multicast destination"
    );
    l.arrive(0, v6in(&v6(60, YOU6, ALL_NODES, &options(0x80))));
    let out = drain(&mut l, 0);
    assert_eq!(out.len(), 1, "10: even for a multicast destination");
    assert_eq!((out[0][40], out[0][41]), (4, 2));
    l.arrive(0, v6in(&v6(60, YOU6, ME6, &options(0x05))));
    assert!(drain(&mut l, 0).is_empty(), "00: skipped");
}

#[test]
fn an_icmp_error_goes_up_to_the_transport_it_quotes() {
    let mut l = ip();
    // The UDP datagram this host sent, from port 4096 to 53.
    let mut sent = vec![0u8; 28];
    sent[0] = 0x45;
    sent[2..4].copy_from_slice(&28u16.to_be_bytes());
    sent[8] = 64;
    sent[9] = 17;
    sent[12..16].copy_from_slice(&ME.to_be_bytes());
    sent[16..20].copy_from_slice(&YOU.to_be_bytes());
    sent[20..28].copy_from_slice(&[0x10, 0, 0, 0x35, 0, 8, 0, 0]);
    for (code, rest) in [(3u8, 0u32), (4, 1400)] {
        let mut icmp = vec![3, code, 0, 0];
        icmp.extend_from_slice(&rest.to_be_bytes());
        icmp.extend_from_slice(&sent);
        let sum = internet(&icmp);
        icmp[2..4].copy_from_slice(&sum.to_be_bytes());
        let p = frag4(1, 99, 0, false, 0, &icmp);
        match l.arrive(0, v4in(&p)) {
            Arrival::Up(r) => {
                let Up::Upward(Upward::Error { protocol, e }) = r else {
                    panic!("an error for a transport");
                };
                assert_eq!(protocol, 17);
                assert_eq!(e.quoted(), &sent[20..], "the quoted UDP header");
                assert_eq!(e.original_header(), &sent[..20]);
                assert_eq!((e.header(), e.bytes()), (&p[..20], &p[20..]));
                assert_eq!(
                    (e.source(), e.destination()),
                    (Address::v4(YOU), Address::v4(ME))
                );
                let m = e.message();
                assert_eq!((m.kind, m.code, m.rest), (3, code, rest.to_be_bytes()));
            }
            other => panic!("up, not {other:?}"),
        }
    }
}

#[test]
fn an_icmpv6_packet_too_big_goes_up_to_the_transport_it_quotes() {
    let mut l = ip();
    let sent = v6(6, ME6, YOU6, &[0x10, 0, 0, 80, 0, 0, 0, 1]);
    let mut icmp = vec![2, 0, 0, 0];
    icmp.extend_from_slice(&1280u32.to_be_bytes());
    icmp.extend_from_slice(&sent);
    let sum = checksum6(YOU6, ME6, 58, &icmp);
    icmp[2..4].copy_from_slice(&sum.to_be_bytes());
    let p = v6(58, YOU6, ME6, &icmp);
    let Arrival::Up(r) = l.arrive(0, v6in(&p)) else {
        panic!("up");
    };
    let Up::Upward(Upward::Error { protocol, e }) = r else {
        panic!("an error for a transport");
    };
    assert_eq!(protocol, 6);
    assert_eq!(e.quoted(), &sent[40..]);
    assert_eq!(e.original_header(), &sent[..40]);
    let m = e.message();
    assert_eq!((m.kind, m.rest), (2, 1280u32.to_be_bytes()));
    assert_eq!(e.source(), Address::v6(YOU6));
    // A refusal of it earns no error (RFC 4443 section 2.4 (e.1)).
    l.refused(0, PairRefusal::Neither(r));
    assert!(drain(&mut l, 0).is_empty());
}

#[test]
fn errors_are_rate_limited() {
    // The family budget alone: no per-host limit.
    let mut config = Config::new(1500);
    config.icmp_peer_interval_ms = 0;
    let mut l = layer_with(config);
    let p = frag4(17, 1, 0, false, 0, &[0, 1, 0, 2, 0, 8, 0, 0]);
    let mut sent = 0;
    // A datagram for protocol 17, which no transport takes here.
    let refuse = |l: &mut Layer4, now: u64| {
        let Arrival::Up(up) = l.arrive(now, v4in(&p)) else {
            panic!("up");
        };
        l.refused(now, PairRefusal::Neither(up));
    };
    for _ in 0..(BURST + 5) {
        refuse(&mut l, 0);
        sent += drain(&mut l, 0).len() as u64;
    }
    assert_eq!(sent, BURST);
    refuse(&mut l, 99);
    assert!(drain(&mut l, 99).is_empty(), "not a token yet");
    refuse(&mut l, 100);
    assert_eq!(
        drain(&mut l, 100).len(),
        1,
        "one more a tenth of a second on"
    );
}

#[test]
fn each_ip_family_uses_the_configured_error_burst_and_refill_rate() {
    let mut config = Config::new(1500);
    config.icmp_error_rate = fictionet_layer_ip::ErrorRate {
        burst: 2,
        per_second: 4,
    };
    let mut stack = layer_with(config);
    let data = [0, 1, 0, 2, 0, 8, 0, 0];
    let v4 = frag4(17, 1, 0, false, 0, &data);
    let v6 = v6(17, YOU6, ME6, &data);
    for (now, expected) in [(0, 2), (249, 0), (250, 1), (749, 1), (750, 1)] {
        for (make, packet) in [(v4in as fn(&[u8]) -> ToIp<&[u8]>, &v4), (v6in, &v6)] {
            let mut count = 0;
            for _ in 0..3 {
                let Arrival::Up(up) = stack.arrive(now, make(packet)) else {
                    panic!("a datagram reaches the transport");
                };
                stack.refused(now, PairRefusal::Neither(up));
                count += drain(&mut stack, now).len();
            }
            assert_eq!(count, expected, "the error budget at {now}");
        }
    }
}

#[test]
fn the_walk_names_the_next_header_field() {
    let mut hbh = vec![99, 0, 1, 4, 0, 0, 0, 0];
    hbh.extend_from_slice(&[0; 8]);
    let h = ipv6::decode::<ipv6::Receiver>(&v6(0, YOU6, ME6, &hbh)).expect("a packet");
    assert_eq!(
        (h.tail, h.field),
        (
            ipv6::Tail::Upper {
                protocol: 99,
                at: 48
            },
            40
        )
    );
}

#[test]
fn an_echo_from_the_unspecified_address_is_not_answered() {
    // RFC 4443 4.2: the reply goes to the request's source, and the
    // unspecified address is never a destination (RFC 4291 2.5.2).
    let mut l = ip();
    for source in [YOU6, 0] {
        let mut echo = vec![128, 0, 0, 0, 0, 7, 0, 1, b'h', b'i'];
        let sum = checksum6(source, ME6, 58, &echo);
        echo[2..4].copy_from_slice(&sum.to_be_bytes());
        let p = v6(58, source, ME6, &echo);
        assert!(done(l.arrive(0, v6in(&p))));
        assert_eq!(l.prepare(0).is_some(), source != 0);
        if source != 0 {
            let h = l.prepare(0).unwrap();
            let mut out = vec![0u8; h.len];
            l.emit(0, &mut out);
        }
    }
}

#[test]
fn a_fragment_after_the_deadline_never_completes_the_old_datagram() {
    // RFC 1122 3.3.2: the timeout ends the partial datagram; a fragment that
    // comes later starts a new one.
    let mut l = ip();
    let data = counting(24);
    assert!(done(
        l.arrive(0, v4in(&frag4(17, 21, 0, true, 0, &data[..16])))
    ));
    // Nobody polled at the deadline: the late last fragment ends the old
    // slot (Time Exceeded owed, fragment zero came) and opens its own.
    assert!(done(l.arrive(
        120_000,
        v4in(&frag4(17, 21, 2, false, 0, &data[16..]))
    )));
    assert!(l.held().is_none());
    let out = drain(&mut l, 120_000);
    assert_eq!(
        out.len(),
        1,
        "Time Exceeded for the datagram that timed out"
    );
    assert_eq!((out[0][20], out[0][21]), (11, 1));
    assert_eq!(l.wake(), 150_000, "the new slot's own deadline");
}

#[test]
fn a_full_reply_queue_never_holds_up_reassembly_timeouts() {
    // RFC 1122 3.3.2: the timeout ends the slot even when no Time Exceeded
    // can be queued.
    let mut l = ip();
    let mut echo = vec![8, 0, 0, 0, 0x12, 0x34, 0, 1];
    echo.extend_from_slice(&counting(8));
    let sum = internet(&echo);
    echo[2..4].copy_from_slice(&sum.to_be_bytes());
    for id in 0..u16::try_from(l.host.icmp.count).unwrap() {
        assert!(done(
            l.arrive(0, v4in(&frag4(1, 100 + id, 0, true, 0, &echo[..8])))
        ));
        assert!(done(
            l.arrive(0, v4in(&frag4(1, 100 + id, 1, false, 0, &echo[8..])))
        ));
    }
    assert!(!l.host.icmp.reply_room(), "replies fill their places");
    assert!(done(
        l.arrive(0, v4in(&frag4(17, 31, 0, true, 0, &counting(16))))
    ));
    assert!(l.prepare(60_000).is_some(), "the replies are still owed");
    assert!(
        l.reasm.slots.iter().all(|s| s.phase == Phase::Free),
        "the slot ended at its deadline"
    );
}

#[test]
fn ipv6_options_past_the_linux_limits_are_dropped_silently() {
    // Linux ip6_parse_tlv (RFC 8504 section 5.3): at most eight options
    // other than padding in one header (max_hbh_opts_number,
    // max_dst_opts_number), a run of at most seven octets of padding, and
    // PadN data zero; else the packet is dropped with no message.
    let udp = [0x10, 0x00, 0x00, 0x35, 0, 8, 0, 0];
    let with = |next: u8, area: &[u8]| {
        let mut payload = area.to_vec();
        payload.extend_from_slice(&udp);
        v6(next, YOU6, ME6, &payload)
    };
    for next in [0, 60] {
        let mut l = ip();
        let mut eight = vec![17, 2];
        for _ in 0..8 {
            eight.extend_from_slice(&[0x3e, 0]);
        }
        eight.extend_from_slice(&[1, 4, 0, 0, 0, 0]);
        assert!(matches!(
            l.arrive(0, v6in(&with(next, &eight))),
            Arrival::Up(_)
        ));
        let mut nine = vec![17, 2];
        for _ in 0..9 {
            nine.extend_from_slice(&[0x3e, 0]);
        }
        nine.extend_from_slice(&[1, 2, 0, 0]);
        let long_padding = [17, 1, 0x3e, 2, 0, 0, 1, 6, 0, 0, 0, 0, 0, 0, 0, 0];
        let pad_n_data = [17, 0, 1, 4, 0, 0, 1, 0];
        for area in [&nine[..], &long_padding, &pad_n_data] {
            assert!(done(l.arrive(0, v6in(&with(next, area)))));
        }
        assert!(drain(&mut l, 0).is_empty(), "no message");
    }
}

#[test]
fn tiny_first_fragments_and_tcp_fragments_at_offset_one_are_reassembled() {
    // RFC 791 3.2 and RFC 1122 3.3.2: a host reassembles every fragment
    // series, whatever the split. Linux's ip_defrag does, for a first
    // fragment shorter than the TCP header and for a TCP fragment at offset
    // one alike; the RFC 1858 checks are left to packet filters, and
    // overlapping fragments are refused on their own.
    let mut l = ip();
    let mut data = counting(40);
    data[12] = 0x50;
    // Eight octets of TCP header, then the rest from offset one.
    assert!(done(
        l.arrive(0, v4in(&frag4(6, 51, 0, true, 0, &data[..8])))
    ));
    held(l.arrive(0, v4in(&frag4(6, 51, 1, false, 0, &data[8..]))));
    let (protocol, d) = transport(l.held());
    assert_eq!((protocol, d.end - d.start), (6, 40));
    l.release(0, None);
    // Sixteen octets of a twenty-octet TCP header.
    assert!(done(
        l.arrive(0, v4in(&frag4(6, 52, 0, true, 0, &data[..16])))
    ));
    held(l.arrive(0, v4in(&frag4(6, 52, 2, false, 0, &data[16..]))));
    let (protocol, d) = transport(l.held());
    assert_eq!((protocol, d.end - d.start), (6, 40));
    l.release(0, None);
    // A Data Offset of eight words, split after twenty-four octets.
    let mut long = data.clone();
    long[12] = 0x80;
    assert!(done(
        l.arrive(0, v4in(&frag4(6, 53, 0, true, 0, &long[..24])))
    ));
    held(l.arrive(0, v4in(&frag4(6, 53, 3, false, 0, &long[24..]))));
    let (protocol, d) = transport(l.held());
    assert_eq!((protocol, d.end - d.start), (6, 40));
    l.release(0, None);
}

#[test]
fn a_fragment_with_no_data_is_reassembled() {
    // RFC 791 3.2: a fragment's data is a multiple of eight octets; none is
    // a multiple too.
    let mut l = ip();
    let data = counting(16);
    assert!(done(l.arrive(0, v4in(&frag4(17, 41, 0, true, 0, &data)))));
    held(l.arrive(0, v4in(&frag4(17, 41, 2, false, 0, &[]))));
    let (protocol, d) = transport(l.held());
    assert_eq!((protocol, d.end - d.start), (17, 16));
    l.release(0, None);
}

#[test]
fn a_layout_that_cannot_reassemble_emtu_r_is_refused() {
    // RFC 1122 3.3.2: reassembly MUST be implemented, EMTU_R at least 576.
    let none = Limits {
        slots: 0,
        ..Limits::new(1500, 1504)
    };
    assert!(Ip::build(Config::new(1500), &none, heap(&none), &[], &[], &[], &[]).is_none());
    let small = Limits::new(1500, 1024);
    assert!(Ip::build(Config::new(1500), &small, heap(&small), &[], &[], &[], &[]).is_none());
    let enough = Limits::new(1500, 1480);
    assert!(
        Ip::build(
            Config::new(1500),
            &enough,
            heap(&enough),
            &[],
            &[],
            &[],
            &[]
        )
        .is_some()
    );
}

/// An IPv4 fragment as `frag4` makes it, from `source` instead.
fn frag4_from(source: u32, id: u16, offset: u16, more: bool, data: &[u8]) -> Vec<u8> {
    let mut p = frag4(1, id, offset, more, 0, data);
    p[12..16].copy_from_slice(&source.to_be_bytes());
    p[10] = 0;
    p[11] = 0;
    let sum = internet(&p[..20]);
    p[10..12].copy_from_slice(&sum.to_be_bytes());
    p
}

#[test]
fn a_reassembled_redirect_moves_the_replies_already_owed_on_its_path() {
    // RFC 1122 3.2.2.2: "A host receiving a Redirect message MUST update its
    // routing information accordingly", replies queued on that path included.
    const GATEWAY: u32 = 0x0a00_00fe;
    const BETTER: u32 = 0x0a00_0005;
    const FAR: u32 = 0xc000_0207;
    let limits = Limits::new(1500, 1504);
    let mut config = Config::new(1500);
    config.gateway4 = GATEWAY;
    let mut l = Ip::new(config, &limits, heap(&limits)).expect("the arenas fit");
    assert!(l.host.add4(Cidr4 {
        address: ME,
        prefix: 24,
    }));
    let mut echo = vec![8, 0, 0, 0, 0x12, 0x34, 0, 1];
    echo.extend_from_slice(&counting(8));
    let sum = internet(&echo);
    echo[2..4].copy_from_slice(&sum.to_be_bytes());
    assert!(done(
        l.arrive(0, v4in(&frag4_from(FAR, 300, 0, true, &echo[..8])))
    ));
    assert!(done(
        l.arrive(0, v4in(&frag4_from(FAR, 300, 1, false, &echo[8..])))
    ));
    assert_eq!(l.host.icmp.len, 1, "the reply to the far host is owed");
    // A Redirect (host, code 1) from the gateway naming BETTER for FAR, in
    // two fragments, quoting a datagram from this host to FAR.
    let mut quoted = vec![0u8; 28];
    quoted[0] = 0x45;
    quoted[2..4].copy_from_slice(&28u16.to_be_bytes());
    quoted[8] = 64;
    quoted[9] = 17;
    quoted[12..16].copy_from_slice(&ME.to_be_bytes());
    quoted[16..20].copy_from_slice(&FAR.to_be_bytes());
    let mut redirect = vec![5, 1, 0, 0];
    redirect.extend_from_slice(&BETTER.to_be_bytes());
    redirect.extend_from_slice(&quoted);
    let sum = internet(&redirect);
    redirect[2..4].copy_from_slice(&sum.to_be_bytes());
    assert!(done(l.arrive(
        0,
        v4in(&frag4_from(GATEWAY, 301, 0, true, &redirect[..16]))
    )));
    assert!(done(l.arrive(
        0,
        v4in(&frag4_from(GATEWAY, 301, 2, false, &redirect[16..]))
    )));
    let h = l.prepare(0).expect("the reply is still owed");
    assert_eq!(h.requested.next_hop, Address::V4(BETTER.to_be_bytes()));
}

#[test]
fn messages_to_an_unresolvable_hop_are_dropped_and_the_others_kept() {
    // RFC 4861 7.2.2: resolution of the hop failed, so what waits for it
    // never leaves; the reply to another hop still does.
    const THIRD: u32 = 0x0a00_0003;
    let mut l = ip();
    let mut echo = vec![8, 0, 0, 0, 0x12, 0x34, 0, 1];
    echo.extend_from_slice(&counting(8));
    let sum = internet(&echo);
    echo[2..4].copy_from_slice(&sum.to_be_bytes());
    for (id, source) in [(200u16, YOU), (201u16, THIRD)] {
        assert!(done(
            l.arrive(0, v4in(&frag4_from(source, id, 0, true, &echo[..8])))
        ));
        assert!(done(
            l.arrive(0, v4in(&frag4_from(source, id, 1, false, &echo[8..])))
        ));
    }
    assert_eq!(l.host.icmp.len, 2);
    let gone = fictionet_interface_packets::AddressUnreachable {
        next_hop: Address::V4(YOU.to_be_bytes()),
        packet: &[][..],
    };
    assert!(done(l.arrive(1, ToIp::Unreachable(gone))));
    let out = drain(&mut l, 1);
    assert_eq!(out.len(), 1, "only the reply to the hop that resolves");
    let h = header4(&out[0]).unwrap();
    assert_eq!((h.destination, out[0][20]), (THIRD, 0));
}

/// Starts `n` datagrams of one eight-octet first fragment each, ids from
/// `first`, at `now`.
fn small_starts(l: &mut Layer4, first: u16, n: u16, now: u64) {
    for id in first..first + n {
        let _ = l.arrive(now, v4in(&frag4(17, id, 0, true, 0, &counting(8))));
    }
}

/// A two-fragment datagram with id `id` at `now`: whether it completed.
fn whole_datagram(l: &mut Layer4, id: u16, now: u64) -> bool {
    let data = counting(24);
    let _ = l.arrive(now, v4in(&frag4(17, id, 0, true, 0, &data[..16])));
    let last = frag4(17, id, 2, false, 0, &data[16..]);
    let completed = matches!(l.arrive(now, v4in(&last)), Arrival::Held);
    if completed {
        l.release(now, None);
    }
    completed
}

#[test]
fn reassembly_is_bounded_by_the_octets_held_not_by_the_datagrams() {
    // Linux bounds reassembly by the memory its fragments hold
    // (ipfrag_high_thresh): a few small partial datagrams leave room for
    // more.
    let mut l = ip();
    small_starts(&mut l, 1000, 4, 0);
    assert!(
        whole_datagram(&mut l, 7, 10),
        "room after four small starts"
    );
}

#[test]
fn over_the_memory_bound_new_fragments_are_dropped_and_nothing_is_evicted() {
    // Linux since 4.17: while over ipfrag_high_thresh a fragment is dropped;
    // no partial datagram is evicted for it. They end at their timeout.
    let mut l = ip();
    small_starts(&mut l, 1000, 1000, 0);
    let held = l
        .reasm
        .slots
        .iter()
        .filter(|s| s.phase == Phase::Gathering)
        .count();
    assert!(held > 0);
    assert!(
        !whole_datagram(&mut l, 7, 10),
        "dropped while over the bound"
    );
    assert_eq!(
        l.reasm
            .slots
            .iter()
            .filter(|s| s.phase == Phase::Gathering)
            .count(),
        held,
        "nothing evicted"
    );
    let _ = drain(&mut l, 30_000);
    assert!(whole_datagram(&mut l, 8, 30_001), "room after the timeout");
}

#[test]
fn a_datagram_shown_longer_than_the_reassembly_room_frees_what_it_holds() {
    // DST round 4 (seed 311348 and others): datagrams longer than the
    // 1504-octet room keep the pages their first fragments took until
    // their timeout, so a small datagram after them finds none. A
    // fragment past the room shows the datagram can never be reassembled;
    // Linux kills a queue that cannot be reassembled (ip_frag_queue /
    // ip_frag_reasm, inet_frag_kill), so it holds nothing to its timeout.
    let mut l = ip();
    let data = counting(1480);
    for id in 2000..2004 {
        let _ = l.arrive(0, v4in(&frag4(17, id, 0, true, 0, &data)));
        let _ = l.arrive(0, v4in(&frag4(17, id, 185, true, 0, &data)));
    }
    assert!(
        whole_datagram(&mut l, 7, 10),
        "the datagrams past the room hold no pages"
    );
}

#[test]
fn three_refused_datagrams_before_a_drain_are_each_answered() {
    // DST round 4 (seed 397130): three UDP datagrams to closed ports come
    // while the next hop is still being resolved; the third Port
    // Unreachable is lost because the ICMP outbox holds two messages
    // (layers/ip/src/icmp.rs QUEUE). Linux queues an error behind the
    // neighbour's resolution (unres_qlen_bytes) and sends all three; the
    // rate limit (burst 10 here) allows them.
    let mut l = ip();
    for id in 30..33 {
        l.arrive(0, v4in(&frag4(17, id, 0, true, 0, &counting(16))));
        held(l.arrive(0, v4in(&frag4(17, id, 2, false, 0, &[7; 8]))));
        let (_, d) = transport(l.held());
        let kept = l.held_refused(PairRefusal::Refused(PortUnreachable { datagram: d }));
        l.release(0, Some(kept));
    }
    let out = drain(&mut l, 0);
    assert_eq!(out.len(), 3, "a Port Unreachable for each datagram");
}

#[test]
fn a_fragmentation_needed_below_552_leaves_the_ipv4_path_at_552() {
    // DST round 4 (seeds 20109, 431960, 1009656): a Fragmentation Needed
    // of 296 or 68 sets the path MTU, and a UDP datagram that fits 552
    // but not the reported MTU is then refused at the IP layer and lost
    // (the socket took it). Linux floors the IPv4 path MTU at
    // net.ipv4.route.min_pmtu, 552 (ip_rt_update_pmtu / __ip_rt_update_pmtu:
    // "if (mtu < net->ipv4.ip_rt_min_pmtu) { lock = true; mtu = min(old_mtu,
    // ip_rt_min_pmtu); }"), and sends such datagrams.
    let mut l = ip();
    let query = (ME, YOU, 0);
    let mut notice = fragmentation_needed_notice(17);
    notice[6..8].copy_from_slice(&296u16.to_be_bytes());
    notice[2..4].copy_from_slice(&[0, 0]);
    let sum = internet(&notice);
    notice[2..4].copy_from_slice(&sum.to_be_bytes());
    assert!(done(
        l.arrive(0, v4in(&frag4(1, 41, 0, true, 0, &notice[..16])))
    ));
    held(l.arrive(0, v4in(&frag4(1, 41, 2, false, 0, &notice[16..]))));
    let report = l.held().and_then(|r| report(&r)).unwrap();
    l.path_too_big(0, report);
    l.release(0, None);
    assert!(
        l.max_sizes4(0, query).1 < 1480,
        "the notice lowered the path"
    );
    assert!(
        l.max_sizes4(0, query).1 >= 552 - 20,
        "path payload {} after a Fragmentation Needed of 296",
        l.max_sizes4(0, query).1
    );
}

#[test]
fn a_fragmentation_needed_honors_the_ipv4_path_mtu_floor() {
    let mut config = Config::new(1500);
    config.ipv4_path_mtu_floor = 400;
    let mut ip = layer_with(config);
    let mut notice = fragmentation_needed_notice(17);
    notice[6..8].copy_from_slice(&296u16.to_be_bytes());
    notice[2..4].fill(0);
    let checksum = internet(&notice);
    notice[2..4].copy_from_slice(&checksum.to_be_bytes());
    let error = frag4(1, 41, 0, false, 0, &notice);
    let Arrival::Up(record) = ip.arrive(0, v4in(&error)) else {
        panic!("up to UDP");
    };
    let report = report(&record).unwrap();
    ip.path_too_big(0, report);
    assert_eq!(
        ip.max_sizes4(0, (ME, YOU, 0)).1,
        400 - ipv4::HEADER_MIN as u32
    );
}
