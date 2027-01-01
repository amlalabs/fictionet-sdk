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
    Above, Arenas, BURST, Cidr4, Cidr6, Config, FREE, Ip, Limits, Memory, Message, NO_CIDR4,
    NO_CIDR6, NO_MESSAGE, NO_ROUTE4, NO_ROUTE6, Phase, QUEUE, Route4, Route6, Slot, layout,
};
use fictionet_proto_ip::ip::Direction;
use fictionet_proto_ip::{ipv4, ipv6};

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
    layer_with(Limits::new(1504))
}

fn layer_with(limits: Limits) -> Ip<Heap> {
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

/// The layer on a link of this MTU, reassembling 1504 data octets: this
/// host at `ME`/24.
fn layer_at(mtu: usize) -> Ip<Heap> {
    let limits = Limits::new(1504);
    let mut l = Ip::new(Config::new(mtu), &limits, heap(&limits)).expect("the arenas fit");
    assert!(l.host.add4(Cidr4 {
        address: ME,
        prefix: 24,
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

/// The IPv4 packet `p`, whose header has no options, with `options` octets
/// of No Operation options.
fn with_options(mut p: Vec<u8>, options: usize) -> Vec<u8> {
    p.splice(20..20, vec![1; options]);
    let header = 20 + options;
    p[0] = 0x40 | (header / 4) as u8;
    let total = p.len() as u16;
    p[2..4].copy_from_slice(&total.to_be_bytes());
    p[10..12].fill(0);
    let sum = internet(&p[..header]);
    p[10..12].copy_from_slice(&sum.to_be_bytes());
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

/// `frag6` to `destination`.
fn frag6_to(destination: u128, offset: u16, more: bool, data: &[u8]) -> Vec<u8> {
    let mut p = frag6(7, offset, more, 17, data);
    p[24..40].copy_from_slice(&destination.to_be_bytes());
    p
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

/// RFC 4291 section 2.7 with erratum 3480: a packet to an interface-local
/// group from another node is discarded in fragments too, and no fragment of
/// one is kept.
#[test]
fn fragments_to_an_interface_local_group_are_taken_only_on_a_loopback_link() {
    const ALL_NODES: u128 = 0xff01 << 112 | 1;
    for loopback in [false, true] {
        let mut l = ip();
        l.set_loopback(loopback);
        assert!(done(
            l.arrive(0, v6in(&frag6_to(ALL_NODES, 0, true, &[1; 16])))
        ));
        let last = frag6_to(ALL_NODES, 2, false, &[1; 8]);
        assert_eq!(
            matches!(l.arrive(0, v6in(&last)), Arrival::Held),
            loopback,
            "loopback {loopback}"
        );
        // No Time Exceeded: nothing was kept, or the packet was completed.
        l.release(0, None);
        assert!(drain(&mut l, 60_001).is_empty());
    }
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

#[test]
fn ipv4_partial_overlap_discards_the_datagram() {
    let mut l = ip();
    let data = counting(32);
    assert!(done(
        l.arrive(0, v4in(&frag4(6, 9, 3, false, 0, &data[24..])))
    ));
    assert!(done(
        l.arrive(0, v4in(&frag4(6, 9, 1, true, 0, &data[8..24])))
    ));
    assert!(done(
        l.arrive(0, v4in(&frag4(6, 9, 0, true, 0, &data[..16])))
    ));
    assert!(l.reasm.slots.iter().all(|slot| slot.phase == Phase::Free));

    assert!(done(
        l.arrive(0, v4in(&frag4(6, 9, 2, true, 0, &data[16..24])))
    ));
    assert!(l.held().is_none());
}

#[test]
fn ipv4_duplicate_fragment_preserves_the_first_copy() {
    let mut l = ip();
    let data = counting(32);
    assert!(done(
        l.arrive(0, v4in(&frag4(6, 10, 0, true, 0, &data[..16])))
    ));
    assert!(done(
        l.arrive(0, v4in(&frag4(6, 10, 0, true, 0, &[0xaa; 16])))
    ));
    assert!(done(
        l.arrive(0, v4in(&frag4(6, 10, 1, true, 0, &[0xbb; 8])))
    ));
    held(l.arrive(0, v4in(&frag4(6, 10, 2, false, 0, &data[16..]))));
    let (_, datagram) = transport(l.held());
    assert_eq!((datagram.packet.len(), datagram.start), (52, 20));
    assert_eq!(&datagram.packet[20..], &data);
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

/// The first or the last fragment of a datagram of two, 8 octets of `id` in each.
fn half(six: bool, id: u8, last: bool) -> Vec<u8> {
    if six {
        frag6(u32::from(id), u16::from(last), !last, 17, &[id; 8])
    } else {
        frag4(17, u16::from(id), u16::from(last), !last, 0, &[id; 8])
    }
}

/// The packet `p` as it comes from the link.
fn from_link(six: bool, p: &[u8]) -> ToIp<&[u8]> {
    if six { v6in(p) } else { v4in(p) }
}

/// Whether datagrams there and a new one are IPv6: each family beside each.
const FAMILIES: [(bool, bool); 4] = [(false, false), (false, true), (true, false), (true, true)];

/// Stray fragments never keep a datagram out that comes whole, however many of them there are.
#[test]
fn stray_fragments_do_not_keep_a_datagram_out() {
    for (stray, new) in FAMILIES {
        let mut l = ip();
        for id in 1..=20 {
            let now = u64::from(id);
            assert!(done(
                l.arrive(now, from_link(stray, &half(stray, id, false)))
            ));
            assert!(done(
                l.arrive(now, from_link(new, &half(new, 100 + id, false)))
            ));
            held(l.arrive(now, from_link(new, &half(new, 100 + id, true))));
            l.release(now, None);
        }
        assert!(drain(&mut l, 20).is_empty(), "no message about any of them");
    }
}

/// With every slot in use, a new datagram takes the slot of the incomplete one whose first
/// fragment came earliest. The others are kept and can still complete.
#[test]
fn a_full_table_gives_up_the_oldest_incomplete_datagram() {
    for (there, new) in FAMILIES {
        let mut l = ip();
        for id in 1..=4 {
            assert!(done(l.arrive(
                u64::from(id),
                from_link(there, &half(there, id, false))
            )));
        }
        assert!(done(l.arrive(5, from_link(new, &half(new, 5, false)))));
        for (six, id) in [(there, 2), (there, 3), (there, 4), (new, 5)] {
            held(l.arrive(6, from_link(six, &half(six, id, true))));
            l.release(6, None);
        }
        assert!(
            done(l.arrive(6, from_link(there, &half(there, 1, true)))),
            "its start is gone"
        );
        assert!(drain(&mut l, 6).is_empty(), "no message about any of them");
    }
}

/// A Time Exceeded that finds every place for a message taken keeps the slot of its datagram, and
/// for so long a full table gives nothing up. Once one message has gone, it does again.
#[test]
fn a_full_table_gives_up_the_oldest_again_once_the_time_exceeded_has_a_place() {
    for (there, new) in FAMILIES {
        let mut l = ip();
        for id in 1..=4 {
            assert!(done(l.arrive(
                u64::from(id),
                from_link(there, &half(there, id, false))
            )));
        }
        let mut echo = vec![8, 0, 0, 0, 0x12, 0x34, 0, 1];
        let sum = internet(&echo);
        echo[2..4].copy_from_slice(&sum.to_be_bytes());
        for _ in 0..QUEUE {
            assert!(done(l.arrive(5, v4in(&frag4(1, 9, 0, false, 0, &echo)))));
        }

        // The deadline of 1. Its message has no place yet, so 5 is dropped and not 2.
        assert!(done(l.arrive(60_001, from_link(new, &half(new, 5, false)))));
        let reply = l.prepare(60_001).expect("an Echo Reply");
        l.emit(60_001, &mut vec![0; reply.len]);

        // 6 comes into the slot of 1. Then 7 takes the place of 2.
        for id in [6, 7] {
            assert!(done(
                l.arrive(60_001, from_link(new, &half(new, id, false)))
            ));
        }
        for (six, id) in [(there, 3), (there, 4), (new, 6), (new, 7)] {
            held(l.arrive(60_001, from_link(six, &half(six, id, true))));
            l.release(60_001, None);
        }
        assert!(done(
            l.arrive(60_001, from_link(there, &half(there, 2, true)))
        ));
        let out = drain(&mut l, 60_001);
        assert_eq!(out.len(), QUEUE, "the other replies and the Time Exceeded");
        let last = &out[QUEUE - 1];
        assert_eq!(
            if there { last[40] } else { last[20] },
            if there { 3 } else { 11 },
            "the Time Exceeded, last"
        );
    }
}

/// Of datagrams begun in one millisecond, the one that came first is given up, whichever slot
/// it is in.
#[test]
fn of_one_millisecond_the_first_datagram_is_given_up() {
    for (there, new) in FAMILIES {
        let mut l = ip();
        for id in 1..=4 {
            assert!(done(l.arrive(1, from_link(there, &half(there, id, false)))));
        }
        held(l.arrive(1, from_link(there, &half(there, 1, true))));
        l.release(1, None);
        // 5 comes into the slot of 1. Then 6 takes the place of 2, and 7 that of 3.
        for id in 5..=7 {
            assert!(done(l.arrive(1, from_link(new, &half(new, id, false)))));
        }
        for (six, id) in [(there, 4), (new, 5), (new, 6), (new, 7)] {
            held(l.arrive(1, from_link(six, &half(six, id, true))));
            l.release(1, None);
        }
        for id in [2, 3] {
            assert!(done(l.arrive(1, from_link(there, &half(there, id, true)))));
        }
    }
}

/// The fragment a full table makes room for moves the clock to its time, so a reassembly that a
/// later call at an older time starts lasts its whole time from there.
#[test]
fn a_fragment_that_comes_to_a_full_table_moves_the_clock() {
    for six in [false, true] {
        let mut l = ip();
        for id in 1..=4 {
            assert!(done(
                l.arrive(u64::from(id), from_link(six, &half(six, id, false)))
            ));
        }
        assert!(done(l.arrive(1_000, from_link(six, &half(six, 5, false)))));
        held(l.arrive(10, from_link(six, &half(six, 2, true))));
        l.release(10, None);
        assert!(done(l.arrive(10, from_link(six, &half(six, 6, false)))));
        held(l.arrive(60_999, from_link(six, &half(six, 6, true))));
    }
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

fn fragmentation_needed_notice(protocol: u8, destination: u32) -> Vec<u8> {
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
            destination,
        },
    ));
    let mut notice = vec![3, 4, 0, 0, 0, 0, 2, 88];
    notice.extend_from_slice(&original[..28]);
    let sum = internet(&notice);
    notice[2..4].copy_from_slice(&sum.to_be_bytes());
    notice
}

/// On a link IPv6 runs on, an MTU of 1280 or more, a packet of 1500
/// octets is reassembled (RFC 8200 section 5): 1460 data octets after the
/// fixed header. Below 1280 IPv6 is off and IPv4's floor of 576 holds.
#[test]
fn an_ipv6_link_reassembles_1500_octets() {
    use fictionet_layer_ip::{reassembles, reassembly_data};
    assert!(reassembly_data(1280) + 40 >= 1500);
    assert!(!reassembles(&Limits::new(1264), 1280));
    assert!(reassembles(&Limits::new(1464), 1280));
    assert_eq!(reassembly_data(1000), 984);
}

/// MMS_R is what IP reassembles: EMTU_R less the shortest header, with
/// EMTU_R at least 576 and the link MTU (RFC 1122 section 3.3.2). A slot of
/// `reassembly_data(mtu)` octets reassembles a datagram of the link's MTU,
/// and the layer reports the data a slot holds as MMS_R, for IPv4 as for
/// IPv6.
#[test]
fn mms_r_is_what_a_slot_reassembles() {
    use fictionet_layer_ip::{data_in, emtu_r, reassembles, reassembly_data, slot_bytes};
    // The data a reassembly arena's slots hold: the inverse of slot_bytes.
    assert_eq!(
        [
            (9100, 4),
            (8965, 4),
            (51175, 4),
            (51174, 4),
            (128, 4),
            (1000, 0)
        ]
        .map(|(b, n)| data_in(b, n)),
        [1504, 1480, 8984, 8976, 0, 0]
    );
    for data in [0, 8, 552, 1480, 8984, 65_472, 65_536] {
        assert_eq!(data_in(5 * slot_bytes(data), 4), data, "{data}");
    }
    assert_eq!([100, 576, 1500, 9000].map(emtu_r), [576, 576, 1500, 9000]);
    assert_eq!(
        [100, 576, 1500, 9000].map(reassembly_data),
        [560, 560, 1480, 8984]
    );
    for mtu in [576, 1280, 1500, 9000] {
        let fits = Limits::new(reassembly_data(mtu));
        assert!(reassembles(&fits, mtu), "{mtu}");
        assert!(
            !reassembles(&Limits::new(reassembly_data(mtu) - 8), mtu),
            "{mtu}"
        );
        assert!(!reassembles(&Limits { slots: 0, ..fits }, mtu), "{mtu}");
    }
    // 1504 data octets on a 1500-octet link: 1504 is received.
    assert_eq!(layer().max_sizes4(0, (ME, YOU, 0)).0, 1504);
    assert_eq!(layer().max_sizes6(YOU6).0, 1504);
    // 8984 on a 9000-octet link.
    let limits = Limits::new(reassembly_data(9000));
    let l = Ip::new(Config::new(9000), &limits, heap(&limits)).expect("the arenas fit");
    assert_eq!(l.max_sizes4(0, (ME, YOU, 0)).0, 8984);
    assert_eq!(l.max_sizes6(YOU6).0, 8984);
    // A slot smaller than the link does not reassemble a datagram of it:
    // the layer is not made.
    let limits = Limits::new(1504);
    assert!(Ip::new(Config::new(9000), &limits, heap(&limits)).is_none());
}

/// The sizes of a reassembly arena are `usize::MAX` where they do not fit a
/// `usize`, and exact below that.
#[test]
fn reassembly_sizes_past_a_usize_are_usize_max() {
    use fictionet_layer_ip::{reassembly_bytes, reassembly_data, slot_bytes};
    // 128 octets of headers, the data, and an octet for each eight of it.
    assert_eq!(slot_bytes(65_472), 73_784);
    assert_eq!(reassembly_bytes(65_472), 368_920);
    assert_eq!(slot_bytes(usize::MAX), usize::MAX);
    assert_eq!(slot_bytes(usize::MAX - 128), usize::MAX);
    assert_eq!(
        slot_bytes(usize::MAX / 2),
        129 + usize::MAX / 2 + usize::MAX / 16
    );
    assert_eq!(reassembly_bytes(usize::MAX / 2), usize::MAX);
    assert_eq!(reassembly_bytes(usize::MAX), usize::MAX);
    // The largest MTU less the shortest header, in whole blocks of eight.
    assert_eq!(reassembly_data(usize::MAX), usize::MAX - 15);
}

#[test]
fn ipv4_path_mtu_cache_replaces_a_colliding_destination() {
    let mut limits = Limits::new(1504);
    limits.path_mtu_entries.0 = 1;
    let other = YOU + 1;
    let mut l = layer_with(limits);
    for (index, destination) in [YOU, other].into_iter().enumerate() {
        let notice = fragmentation_needed_notice(17, destination);
        let packet = frag4(1, 27, 0, false, 0, &notice);
        let Arrival::Up(record) = l.arrive(index as u64, v4in(&packet)) else {
            panic!("an error for UDP");
        };
        let t = report(&record).expect("a Fragmentation Needed report");
        l.path_too_big(index as u64, t);
        assert_eq!(l.max_sizes4(index as u64, (ME, destination, 0)).1, 580);
    }
    assert_eq!(l.max_sizes4(1, (ME, YOU, 0)).1, 1480);

    limits.path_mtu_entries.0 = 0;
    let mut without_cache = layer_with(limits);
    let notice = fragmentation_needed_notice(17, YOU);
    let packet = frag4(1, 27, 0, false, 0, &notice);
    let Arrival::Up(record) = without_cache.arrive(0, v4in(&packet)) else {
        panic!("an error for UDP");
    };
    let t = report(&record).expect("a Fragmentation Needed report");
    without_cache.path_too_big(0, t);
    assert_eq!(without_cache.max_sizes4(0, (ME, YOU, 0)).1, 1480);
}

#[test]
fn a_reassembled_fragmentation_needed_no_transport_takes_changes_no_path() {
    let mut l = ip();
    let query = (ME, YOU, 0);
    let before = l.max_sizes4(0, query);
    assert_eq!(before.1, 1480);

    let notice = fragmentation_needed_notice(1, YOU);

    assert!(done(
        l.arrive(0, v4in(&frag4(1, 27, 0, true, 0, &notice[..16])))
    ));
    assert_eq!(l.max_sizes4(0, query), before);
    assert!(done(
        l.arrive(1, v4in(&frag4(1, 27, 2, false, 0, &notice[16..])))
    ));
    assert_eq!(l.max_sizes4(1, query), before);
}

#[test]
fn a_held_fragmentation_needed_a_transport_took_updates_the_ipv4_path() {
    let query = (ME, YOU, 0);
    let notice = fragmentation_needed_notice(17, YOU);
    let mut l = ip();
    let before = l.max_sizes4(0, query);
    assert!(done(
        l.arrive(0, v4in(&frag4(1, 27, 0, true, 0, &notice[..16])))
    ));
    held(l.arrive(1, v4in(&frag4(1, 27, 2, false, 0, &notice[16..]))));
    assert_eq!(l.max_sizes4(1, query), before);
    l.release(1, None);
    assert_eq!(l.max_sizes4(1, query), before);

    let mut l = ip();
    assert!(done(
        l.arrive(0, v4in(&frag4(1, 27, 0, true, 0, &notice[..16])))
    ));
    held(l.arrive(1, v4in(&frag4(1, 27, 2, false, 0, &notice[16..]))));
    assert_eq!(l.max_sizes4(1, query), before);
    let report = l.held().and_then(|r| report(&r)).unwrap();
    l.path_too_big(1, report);
    l.release(1, None);
    assert_eq!(l.max_sizes4(1, query), (before.0, 580));
}

#[test]
fn an_ipv4_reassembly_that_times_out_sends_time_exceeded_if_fragment_zero_came() {
    let mut l = ip();
    let first = frag4(17, 13, 0, true, 0, &counting(16));
    l.arrive(1000, v4in(&first));
    l.arrive(1000, v4in(&frag4(17, 14, 2, false, 0, &[1; 8])));
    assert_eq!(l.wake(), 61_000);
    assert!(drain(&mut l, 60_999).is_empty());
    let out = drain(&mut l, 61_000);
    assert_eq!(out.len(), 1, "for the one whose fragment zero came");
    let m = &out[0];
    let h = header4(m).unwrap();
    assert_eq!((h.source, h.destination, h.protocol), (ME, YOU, 1));
    assert_eq!((m[20], m[21]), (11, 1));
    assert_eq!(&m[28..], &first[..], "the whole fragment");
    assert_eq!(internet(&m[20..]), 0);
    assert!(l.reasm.slots.iter().all(|s| s.phase == Phase::Free));
    assert_eq!(l.wake(), u64::MAX);
}

#[test]
fn a_refused_reassembled_datagram_is_answered_with_port_unreachable() {
    let mut l = ip();
    l.arrive(0, v4in(&frag4(17, 15, 0, true, 0, &counting(16))));
    held(l.arrive(0, v4in(&frag4(17, 15, 2, false, 0, &[7; 8]))));
    let quoted = l.reasm.held().to_vec();
    let (_, d) = transport(l.held());
    let kept = l.held_refused(PairRefusal::Refused(PortUnreachable { datagram: d }));
    l.release(0, Some(kept));
    let out = drain(&mut l, 0);
    assert_eq!(out.len(), 1);
    assert_eq!((out[0][20], out[0][21]), (3, 3));
    assert_eq!(&out[0][28..], &quoted[..], "the whole datagram");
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

/// RFC 4291 section 2.7, erratum 3480: "Packets with interface-local scope received from
/// another node must be discarded."
#[test]
fn a_packet_from_the_link_to_an_interface_local_group_is_dropped_silently() {
    const HERE: u128 = 0xff01_0000_0000_0000_0000_0000_0000_0001;
    let mut l = ip();
    let mut echo = vec![128, 0, 0, 0, 0, 7, 0, 1, b'h', b'i'];
    let sum = checksum6(YOU6, HERE, 58, &echo);
    echo[2..4].copy_from_slice(&sum.to_be_bytes());
    for (next, body) in [(17, &[0x10, 0, 0, 0x35, 0, 8, 0, 0][..]), (58, &echo[..])] {
        let p = v6(next, YOU6, HERE, body);
        let input = ToIp::Packet(IpInput::Ipv6 {
            bytes: &p[..],
            multicast: true,
        });
        assert!(done(l.arrive(0, input)), "{next} to ff01::1 went up");
        assert!(drain(&mut l, 0).is_empty(), "{next} to ff01::1");
    }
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

/// RFC 8504 section 5.3 lets a host limit the padding of an options header; Linux
/// `ip6_parse_tlv` drops a packet with more than seven octets of it in a row, `Pad1` and
/// `PadN` together, or with a `PadN` whose data is not zero.
#[test]
fn ipv6_options_with_too_much_padding_are_dropped_silently() {
    // Option 0x3e is unknown and skipped: it ends a run of padding.
    let seven: [[u8; 14]; 3] = [
        [1, 5, 0, 0, 0, 0, 0, 0x3e, 5, 0, 0, 0, 0, 0],
        [0, 0, 0, 0, 0, 0, 0, 0x3e, 5, 0, 0, 0, 0, 0],
        [0, 1, 4, 0, 0, 0, 0, 0x3e, 5, 0, 0, 0, 0, 0],
    ];
    let dropped: [[u8; 14]; 4] = [
        [1, 6, 0, 0, 0, 0, 0, 0, 0x3e, 4, 0, 0, 0, 0],
        [0, 0, 0, 0, 0, 0, 0, 0, 0x3e, 4, 0, 0, 0, 0],
        [0, 0, 1, 4, 0, 0, 0, 0, 0x3e, 4, 0, 0, 0, 0],
        [1, 4, 0, 0, 7, 0, 0x3e, 6, 0, 0, 0, 0, 0, 0],
    ];
    let taken = |header: u8, options: &[u8; 14]| {
        let mut l = ip();
        let mut body = vec![17, 1];
        body.extend_from_slice(options);
        body.extend_from_slice(&[0x10, 0, 0, 0x35, 0, 8, 0, 0]);
        let up = matches!(
            l.arrive(0, v6in(&v6(header, YOU6, ME6, &body))),
            Arrival::Up(_)
        );
        assert!(drain(&mut l, 0).is_empty(), "no message");
        up
    };
    // Hop-by-Hop Options and Destination Options.
    for header in [0, 60] {
        for options in &seven {
            assert!(taken(header, options), "{header}: {options:?}");
        }
        for options in &dropped {
            assert!(!taken(header, options), "{header}: {options:?} went up");
        }
    }
}

/// RFC 8504 section 5.3: a host may limit the options that are no padding, with a default of
/// eight, in each Hop-by-Hop and each Destination Options header, and a packet over the limit
/// "SHOULD be silently discarded". Linux has the same default (`IP6_DEFAULT_MAX_HBH_OPTS_CNT`,
/// `IP6_DEFAULT_MAX_DST_OPTS_CNT`).
#[test]
fn an_ipv6_options_header_with_nine_options_is_dropped_silently() {
    // Option 0x3e is unknown and skipped. `next` is the header after this one.
    let header = |next: u8, count: usize| {
        let mut h = vec![next, 2];
        for _ in 0..count {
            h.extend_from_slice(&[0x3e, 0]);
        }
        let rest = 24 - h.len() - 2;
        h.extend_from_slice(&[1, rest as u8]);
        h.resize(24, 0);
        h
    };
    let taken = |first: u8, headers: &[Vec<u8>]| {
        let mut l = ip();
        let mut body = headers.concat();
        body.extend_from_slice(&[0x10, 0, 0, 0x35, 0, 8, 0, 0]);
        let up = matches!(
            l.arrive(0, v6in(&v6(first, YOU6, ME6, &body))),
            Arrival::Up(_)
        );
        assert!(drain(&mut l, 0).is_empty(), "no message");
        up
    };
    for first in [0, 60] {
        assert!(
            taken(first, &[header(17, 8)]),
            "{first}: eight, and padding"
        );
        assert!(!taken(first, &[header(17, 9)]), "{first}: nine went up");
        // Each header has a count of its own.
        assert!(
            taken(first, &[header(60, 8), header(17, 8)]),
            "{first}: eight each"
        );
        assert!(
            !taken(first, &[header(60, 8), header(17, 9)]),
            "{first}: nine in the second went up"
        );
    }
}

/// Whether the layer hands up nothing of the packet and sends nothing about
/// it, now and when a reassembly would have timed out: `body` comes whole
/// after an IPv6 header with `next`, or as two fragments of `cut` and the
/// rest.
fn dropped_in_silence(next: u8, body: &[u8], cut: Option<usize>) -> bool {
    let mut l = ip();
    let quiet = match cut {
        None => done(l.arrive(0, v6in(&v6(next, YOU6, ME6, body)))),
        Some(cut) => {
            let last = frag6(14, (cut / 8) as u16, false, next, &body[cut..]);
            done(l.arrive(0, v6in(&frag6(14, 0, true, next, &body[..cut]))))
                && drain(&mut l, 0).is_empty()
                && done(l.arrive(0, v6in(&last)))
        }
    };
    quiet && l.held().is_none() && drain(&mut l, 0).is_empty() && drain(&mut l, 60_000).is_empty()
}

/// A Destination Options header longer than the packet, an option longer
/// than its header, and an unknown option of action 01 end the packet with
/// no message. RFC 8200 section 4.2: "01 - discard the packet"; Linux's
/// `ipv6_destopt_rcv` and `ip6_parse_tlv` free the other two and send
/// nothing.
#[test]
fn ipv6_options_that_end_the_packet_in_silence() {
    let datagram = |header: [u8; 8]| [&header[..], &[0; 16]].concat();
    let past_the_packet = [17, 5, 1, 4, 0, 0, 0, 0];
    let past_the_header = datagram([17, 0, 1, 20, 0, 0, 0, 0]);
    let discard = datagram([17, 0, 0x5e, 4, 0, 0, 0, 0]);
    assert!(dropped_in_silence(60, &past_the_packet, None));
    for body in [&past_the_header, &discard] {
        assert!(dropped_in_silence(60, body, None), "whole {body:?}");
        assert!(
            dropped_in_silence(60, body, Some(16)),
            "in fragments {body:?}"
        );
    }
    let answered = datagram([17, 0, 0x80, 4, 0, 0, 0, 0]);
    let skipped = datagram([17, 0, 0x1e, 4, 0, 0, 0, 0]);
    for cut in [None, Some(16)] {
        assert!(!dropped_in_silence(60, &answered, cut), "10 is answered");
        assert!(!dropped_in_silence(60, &skipped, cut), "00 goes up");
    }
}

/// The Fragment header and the data of a fragment of a UDP datagram.
fn piece6(id: u32, offset: u16, more: bool, data: &[u8]) -> Vec<u8> {
    frag6(id, offset, more, 17, data)[40..].to_vec()
}

/// Sends the packet whose payload, a fragment, is `payload`: whole at depth
/// zero, else in two fragments, each of them sent so one level less deep.
/// The first holds the headers up to the UDP header, when `payload` is
/// long enough. The identifications are 20 and the depth. Answers whether the last arrival
/// made the layer hold a unit.
fn send_nested(l: &mut Layer4, now: u64, depth: u32, payload: &[u8]) -> bool {
    if depth == 0 {
        let p = v6(44, YOU6, ME6, payload);
        return match l.arrive(now, v6in(&p)) {
            Arrival::Held => true,
            Arrival::Done => false,
            other => panic!("held or done, not {other:?}"),
        };
    }
    let cut = (payload.len() / 16) * 8;
    let first = frag6(20 + depth, 0, true, 44, &payload[..cut]);
    let last = frag6(20 + depth, (cut / 8) as u16, false, 44, &payload[cut..]);
    assert!(!send_nested(l, now, depth - 1, &first[40..]));
    send_nested(l, now, depth - 1, &last[40..])
}

/// A UDP datagram of 1024 octets, from port 4096 to 53.
fn udp1024() -> Vec<u8> {
    let mut udp = vec![0x10, 0x00, 0x00, 0x35, 4, 0, 0, 0];
    udp.extend_from_slice(&counting(1016));
    udp
}

/// RFC 8200 section 4.1: "IPv6 nodes must accept and attempt to process
/// extension headers in any order and occurring any number of times in the
/// same packet". A packet put together from fragments that is a fragment
/// itself is kept as one, in either order and at any depth.
#[test]
fn a_completed_ipv6_packet_that_is_a_fragment_is_kept_as_one() {
    let udp = udp1024();
    for depth in 0..=3 {
        for cut in [200, 512, 824] {
            let first = piece6(9, 0, true, &udp[..cut]);
            let last = piece6(9, (cut / 8) as u16, false, &udp[cut..]);
            for [one, other] in [[&first, &last], [&last, &first]] {
                let mut l = ip();
                assert!(!send_nested(&mut l, 0, depth, one));
                let used = l.reasm.slots.iter().filter(|s| s.phase != Phase::Free);
                assert_eq!(used.count(), 1, "one reassembly is open");
                assert!(
                    send_nested(&mut l, 0, depth, other),
                    "depth {depth}, cut at {cut}"
                );
                assert_eq!(l.reasm.held(), v6(17, YOU6, ME6, &udp));
                l.release(0, None);
                assert!(l.reasm.slots.iter().all(|s| s.phase == Phase::Free));
                assert!(drain(&mut l, 60_000).is_empty());
            }
        }
    }
}

/// A transport that refuses a packet put together from fragments leaves the
/// layer as if it had refused the same packet come whole: the same message is
/// owed, and the slot is free.
#[test]
fn refusing_a_packet_from_fragments_is_refusing_a_whole_one() {
    let udp = udp1024();
    let layer = |payload: &[u8]| {
        let mut l = ip();
        assert!(send_nested(&mut l, 0, 1, payload));
        l
    };
    let payload = piece6(9, 0, false, &udp);
    let kept = layer(&payload);
    let (protocol, d) = transport(kept.held());
    let refusal = |port: bool| {
        if port {
            PairRefusal::Refused(PortUnreachable { datagram: d })
        } else {
            PairRefusal::Neither(Up::Upward(Upward::Transport { protocol, d }))
        }
    };
    for (port, message) in [(false, (4, 1)), (true, (1, 4))] {
        for now in [0, 5_000] {
            let mut fragments = layer(&payload);
            let answer = fragments.held_refused(refusal(port));
            fragments.release(now, Some(answer));
            let mut whole = layer(&payload);
            whole.release(now, None);
            whole.refused(now, refusal(port));
            let out = drain(&mut fragments, now);
            assert_eq!(out.len(), 1);
            assert_eq!((out[0][40], out[0][41]), message);
            assert_eq!(out, drain(&mut whole, now));
            for l in [&fragments, &whole] {
                assert!(l.reasm.slots.iter().all(|s| s.phase == Phase::Free));
            }
        }
    }
}

/// The reassembly that made the fragment is over, so the fragment may have
/// its identification.
#[test]
fn a_fragment_made_from_fragments_may_have_their_identification() {
    let udp = udp1024();
    let mut l = ip();
    assert!(!send_nested(&mut l, 0, 1, &piece6(21, 0, true, &udp[..40])));
    assert!(send_nested(&mut l, 0, 0, &piece6(21, 5, false, &udp[40..])));
    assert_eq!(l.reasm.held(), v6(17, YOU6, ME6, &udp));
}

/// A fragment made from fragments starts a new datagram: the reassemblies
/// whose deadline has come end first, as for one that comes whole.
#[test]
fn a_fragment_made_from_fragments_ends_the_expired_reassemblies() {
    for id in [9, 21] {
        let mut l = ip();
        let old = frag6(7, 0, true, 17, &[5; 16]);
        assert!(done(l.arrive(0, v6in(&old))));
        let payload = piece6(id, 0, true, &[6; 64]);
        let first = frag6(21, 0, true, 44, &payload[..32]);
        let last = frag6(21, 4, false, 44, &payload[32..]);
        assert!(done(l.arrive(1_000, v6in(&first))));
        assert!(done(l.arrive(60_500, v6in(&last))));
        let open = l.reasm.slots.iter().filter(|s| s.phase == Phase::Gathering);
        assert_eq!(open.count(), 1, "identification {id}");
        let out = drain(&mut l, 60_500);
        assert_eq!(out.len(), 1);
        assert_eq!(&out[0][48..], &old[..]);
    }
}

/// The 60 seconds of the inner datagram run from when its fragment was put
/// together, and the Time Exceeded quotes that fragment (RFC 8200 section 4.5).
#[test]
fn a_fragment_made_from_fragments_times_out_with_its_message() {
    let mut l = ip();
    let data = [5; 16];
    let payload = piece6(9, 0, true, &data);
    assert!(done(
        l.arrive(0, v6in(&frag6(14, 0, true, 44, &payload[..16])))
    ));
    let last = frag6(14, 2, false, 44, &payload[16..]);
    assert!(done(l.arrive(1_000, v6in(&last))));
    assert!(drain(&mut l, 60_999).is_empty());
    let out = drain(&mut l, 61_000);
    assert_eq!(out.len(), 1);
    assert_eq!((out[0][40], out[0][41]), (3, 1));
    assert_eq!(&out[0][48..], frag6(9, 0, true, 17, &data));
    assert!(l.reasm.slots.iter().all(|s| s.phase == Phase::Free));
}

/// The reassembly that makes the fragment is over when the fragment is kept,
/// so its place in a full table is free for it, and no other datagram is given up.
#[test]
fn a_fragment_made_from_fragments_has_a_place_in_a_full_table() {
    let part = |id: u8, last: bool| frag6(u32::from(id), u16::from(last), !last, 17, &[id; 8]);
    let udp = udp1024();
    let first = piece6(9, 0, true, &udp[..40]);
    let last = piece6(9, 5, false, &udp[40..]);
    for [one, other] in [[&first, &last], [&last, &first]] {
        let mut l = ip();
        for id in 1..=3 {
            assert!(done(l.arrive(0, v6in(&part(id, false)))));
        }
        assert!(!send_nested(&mut l, 0, 1, one));
        assert!(send_nested(&mut l, 0, 0, other));
        assert_eq!(l.reasm.held(), v6(17, YOU6, ME6, &udp));
        l.release(0, None);
        for id in 1..=3 {
            held(l.arrive(0, v6in(&part(id, true))));
            assert_eq!(l.reasm.held()[40..], [id; 16]);
            l.release(0, None);
        }
    }
}

/// A fragment made from fragments is dropped for the reasons of one that
/// comes whole: its Fragment header past the 128 octets of headers a slot
/// holds, or an overlap (RFC 5722).
#[test]
fn a_fragment_made_from_fragments_is_dropped_for_the_reasons_of_a_whole_one() {
    // Option 0x1e is unknown and skipped.
    let behind_options = |units: u8| {
        let mut body = vec![0; usize::from(units) * 8 + 8];
        body[..4].copy_from_slice(&[44, units, 0x1e, units * 8 + 4]);
        body.extend_from_slice(&piece6(9, 0, true, &[0; 16]));
        body
    };
    for cut in [None, Some(112)] {
        assert!(!dropped_in_silence(60, &behind_options(10), cut), "at 128");
        assert!(dropped_in_silence(60, &behind_options(11), cut), "at 136");
    }
    for depth in [0, 1] {
        let mut l = ip();
        for (offset, more) in [(0, true), (1, true), (9, false)] {
            let overlapping = piece6(9, offset, more, &[1; 64]);
            assert!(!send_nested(&mut l, 0, depth, &overlapping));
        }
        assert!(drain(&mut l, 60_000).is_empty(), "no message");
        assert!(l.reasm.slots.iter().all(|s| s.phase == Phase::Free));
    }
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

/// An ICMPv6 error "MUST be passed to the upper-layer process that
/// originated the packet that caused the error" (RFC 4443 section 2.4 (b)):
/// also while every place for a message of the host's own is taken.
#[test]
fn an_icmpv6_error_goes_up_while_every_reply_s_place_is_taken() {
    let mut l = ip();
    let message = |start: &[u8], data: &[u8]| {
        let mut icmp = [start, data].concat();
        let sum = checksum6(YOU6, ME6, 58, &icmp);
        icmp[2..4].copy_from_slice(&sum.to_be_bytes());
        v6(58, YOU6, ME6, &icmp)
    };
    let echo = message(&[128, 0, 0, 0, 0, 1, 0, 1], b"hi");
    for _ in 0..4 {
        assert!(matches!(l.arrive(0, v6in(&echo)), Arrival::Done));
    }
    let sent = v6(6, ME6, YOU6, &[0x10, 0, 0, 80, 0, 0, 0, 1]);
    let error = message(&[2, 0, 0, 0, 0, 0, 5, 0], &sent);
    assert!(matches!(l.arrive(0, v6in(&error)), Arrival::Up(_)));
    assert_eq!(drain(&mut l, 0).len(), 4);
}

#[test]
fn errors_are_rate_limited() {
    let mut l = ip();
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

/// RFC 8200 section 4: a node that does not recognize a Next Header value "should discard
/// the packet and send an ICMP Parameter Problem message to the source of the packet, with
/// an ICMP Code value of 1". This host has no `IPsec`, so 50 and 51 are such values, whatever
/// octets follow.
#[test]
fn an_esp_or_ah_header_earns_a_parameter_problem_however_it_reads() {
    let cases: [(u8, &[u8], &str); 8] = [
        (50, &[0, 0, 1, 0, 0, 0, 0, 1, 9, 9, 9, 9, 9, 9, 9, 9], "ESP"),
        (
            50,
            &[0, 0, 0, 0, 0, 0, 0, 1, 9, 9, 9, 9, 9, 9, 9, 9],
            "ESP, SPI 0",
        ),
        (50, &[0, 0, 1], "ESP cut short"),
        (51, &[59, 2, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0], "AH"),
        (
            51,
            &[59, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
            "AH, SPI 0",
        ),
        (
            51,
            &[59, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0],
            "AH of 12 octets",
        ),
        (
            51,
            &[59, 174, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0],
            "AH past the end",
        ),
        (51, &[59, 2, 0], "AH cut short"),
    ];
    for (next, body, name) in cases {
        // After the IPv6 header, and after a Fragment header of a whole packet.
        let plain = (v6(next, YOU6, ME6, body), 6u32);
        let atomic = (frag6(7, 0, false, next, body), 40);
        for (packet, field) in [plain, atomic] {
            let mut l = ip();
            if let Arrival::Up(up) = l.arrive(0, v6in(&packet)) {
                l.refused(0, PairRefusal::Neither(up));
            }
            let out = drain(&mut l, 0);
            assert_eq!(out.len(), 1, "{name}, its number at {field}: one message");
            assert_eq!((out[0][40], out[0][41]), (4, 1), "{name}");
            assert_eq!(&out[0][44..48], &field.to_be_bytes(), "{name}: the pointer");
        }
    }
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

/// RFC 4443 section 4.2: "An Echo Reply SHOULD be sent in response to an Echo Request message
/// sent to an IPv6 multicast or anycast address. In this case, the source address of the
/// reply MUST be a unicast address belonging to the interface on which the Echo Request
/// message was received."
#[test]
fn an_echo_request_to_an_ipv6_group_is_answered_from_the_host_s_address() {
    const JOINED: u128 = 0xff02_0000_0000_0000_0000_0000_0001_0003;
    // All nodes, the solicited-node group of `ME6`, and a group a program joined.
    for group in [ALL_NODES, 0xff02_0000_0000_0000_0000_0001_ff00_0001, JOINED] {
        let mut l = ip();
        assert!(l.host.join_group6(JOINED));
        drain(&mut l, 0);
        let mut echo = vec![128, 0, 0, 0, 0, 7, 0, 1, b'h', b'i'];
        let sum = checksum6(YOU6, group, 58, &echo);
        echo[2..4].copy_from_slice(&sum.to_be_bytes());
        let p = v6(58, YOU6, group, &echo);
        let input = ToIp::Packet(IpInput::Ipv6 {
            bytes: &p[..],
            multicast: true,
        });
        assert!(done(l.arrive(0, input)));
        let out = drain(&mut l, 0);
        assert_eq!(out.len(), 1, "one Echo Reply to a request to {group:x}");
        assert_eq!(
            &out[0][8..24],
            &ME6.to_be_bytes(),
            "from the host's address"
        );
        assert_eq!(&out[0][24..40], &YOU6.to_be_bytes());
        assert_eq!((out[0][40], out[0][41]), (129, 0));
        assert_eq!(&out[0][44..], &echo[4..], "identifier, number and data");
        assert_eq!(checksum6(ME6, YOU6, 58, &out[0][40..]), 0);
    }
}

/// An Echo Request in a jumbogram (RFC 2675) whose message has `length`
/// octets, and the fragments of the reply a host with the largest places owes.
fn reply_to_jumbogram(length: usize) -> Vec<Vec<u8>> {
    let mut l = layer_with(Limits::new(65_536));
    let mut echo = vec![0u8; length];
    echo[..8].copy_from_slice(&[128, 0, 0, 0, 0, 7, 0, 1]);
    let sum = checksum6(YOU6, ME6, 58, &echo);
    echo[2..4].copy_from_slice(&sum.to_be_bytes());
    let mut payload = vec![58, 0, 194, 4];
    payload.extend_from_slice(&(8 + length as u32).to_be_bytes());
    payload.extend_from_slice(&echo);
    let mut p = v6(0, YOU6, ME6, &payload);
    p[4..6].fill(0);
    assert!(done(l.arrive(0, v6in(&p))));
    drain(&mut l, 0)
}

/// The longest Echo Reply has 65,535 octets after its IPv6 header, what Payload
/// Length can say. A reply one octet longer would need a jumbogram, and the
/// host sends none (RFC 2675 section 1).
#[test]
fn an_echo_reply_is_no_longer_than_payload_length_can_say() {
    let out = reply_to_jumbogram(65_535);
    let data: usize = out.iter().map(|packet| packet.len() - 48).sum();
    assert_eq!(data, 65_535);
    assert!(reply_to_jumbogram(65_536).is_empty());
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
    assert_eq!(l.wake(), 180_000, "the new slot's own deadline");
}

#[test]
fn a_full_reply_queue_never_holds_up_reassembly_timeouts() {
    // RFC 1122 3.3.2: the timeout ends the slot also when the replies have
    // taken all of their places, and the Time Exceeded goes after them.
    let mut l = ip();
    let mut echo = vec![8, 0, 0, 0, 0x12, 0x34, 0, 1];
    echo.extend_from_slice(&counting(8));
    let sum = internet(&echo);
    echo[2..4].copy_from_slice(&sum.to_be_bytes());
    for id in 0..u16::try_from(l.host.icmp.most).unwrap() {
        assert!(done(
            l.arrive(0, v4in(&frag4(1, 100 + id, 0, true, 0, &echo[..8])))
        ));
        assert!(done(
            l.arrive(0, v4in(&frag4(1, 100 + id, 1, false, 0, &echo[8..])))
        ));
    }
    assert_eq!(
        l.host.icmp.len, l.host.icmp.most,
        "the echo replies fill the queue"
    );
    assert!(done(
        l.arrive(0, v4in(&frag4(17, 31, 0, true, 0, &counting(16))))
    ));
    assert!(l.prepare(60_000).is_some(), "the replies are still owed");
    assert!(
        l.reasm.slots.iter().all(|s| s.phase == Phase::Free),
        "the slot ended at its deadline"
    );
}

/// An IPv4 fragment with no data is dropped, as Linux drops one
/// (`ip_frag_queue`, `end == offset`), so it never becomes the head a Time
/// Exceeded quotes: RFC 1122 section 3.2.2 has the error quote the header
/// and at least the first eight data octets.
#[test]
fn an_ipv4_fragment_with_no_data_is_dropped() {
    let mut l = ip();
    assert!(done(l.arrive(1000, v4in(&frag4(17, 13, 0, true, 0, &[])))));
    assert!(l.reasm.slots.iter().all(|s| s.phase == Phase::Free));
    let first = frag4(17, 13, 0, true, 0, &counting(16));
    l.arrive(1000, v4in(&first));
    let out = drain(&mut l, 61_000);
    assert_eq!(out.len(), 1);
    assert_eq!((out[0][20], out[0][21]), (11, 1));
    assert_eq!(out[0][28..], first, "the first fragment that has data");
}

/// One that comes while fragments of its datagram are on hand ends that
/// reassembly, with no message, as Linux ends the queue.
#[test]
fn an_ipv4_fragment_with_no_data_ends_its_reassembly() {
    let mut l = ip();
    let data = counting(16);
    assert!(done(l.arrive(0, v4in(&frag4(17, 41, 0, true, 0, &data)))));
    assert!(done(l.arrive(0, v4in(&frag4(17, 41, 2, false, 0, &[])))));
    assert!(l.reasm.slots.iter().all(|s| s.phase == Phase::Free));
    assert!(drain(&mut l, 61_000).is_empty());
}

/// With every slot in use, one of a datagram that has none gives up no
/// other datagram: each of the four still completes.
#[test]
fn an_ipv4_fragment_with_no_data_takes_no_slot_from_a_full_table() {
    let mut l = ip();
    for id in 1..=4 {
        assert!(done(
            l.arrive(0, v4in(&frag4(17, id, 0, true, 0, &counting(8))))
        ));
    }
    assert!(done(l.arrive(1, v4in(&frag4(17, 5, 0, true, 0, &[])))));
    for id in 1..=4 {
        held(l.arrive(2, v4in(&frag4(17, id, 1, false, 0, &counting(8)))));
        l.release(2, None);
    }
}

#[test]
fn a_layout_that_cannot_reassemble_emtu_r_is_refused() {
    // RFC 1122 3.3.2: reassembly MUST be implemented, EMTU_R at least 576.
    let none = Limits {
        slots: 0,
        ..Limits::new(1504)
    };
    assert!(Ip::build(Config::new(1500), &none, heap(&none), &[], &[], &[], &[]).is_none());
    let small = Limits::new(1024);
    assert!(Ip::build(Config::new(1500), &small, heap(&small), &[], &[], &[], &[]).is_none());
    let enough = Limits::new(1480);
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
    let limits = Limits::new(1504);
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
        reason: fictionet_interface_packets::UnreachableReason::NoAnswer,
        packet: &[][..],
    };
    assert!(done(l.arrive(1, ToIp::Unreachable(gone))));
    let out = drain(&mut l, 1);
    assert_eq!(out.len(), 1, "only the reply to the hop that resolves");
    let h = header4(&out[0]).unwrap();
    assert_eq!((h.destination, out[0][20]), (THIRD, 0));
}

#[test]
fn a_fragmentation_needed_no_transport_took_changes_no_path() {
    // Linux tcp_v4_err checks the quoted sequence number before
    // tcp_v4_mtu_reduced, and __udp4_lib_err finds the socket before
    // ipv4_sk_update_pmtu: IP's arrival alone lowers no path.
    let mut l = ip();
    let notice = fragmentation_needed_notice(6, YOU);
    let p = frag4(1, 27, 0, false, 0, &notice);
    assert!(matches!(l.arrive(0, v4in(&p)), Arrival::Up(_)));
    assert_eq!(l.host.payload_max4(YOU), 1480);
}

/// DST seed 300000005790: a 1449-octet datagram in 16-octet fragments,
/// last first, then fragment zero again. RFC 791 section 3.2: the
/// datagram completes when fragment zero first arrives; the second copy
/// starts another reassembly.
#[test]
fn ipv4_reversed_fragments_with_fragment_zero_twice_are_reassembled() {
    let mut l = ip();
    let data = counting(1449);
    for offset in (0..data.len()).step_by(16).rev() {
        let end = (offset + 16).min(data.len());
        let more = end < data.len();
        let f = frag4(17, 0x50a9, (offset / 8) as u16, more, 0, &data[offset..end]);
        let a = l.arrive(100_000 + (1440 - offset) as u64, v4in(&f));
        if offset == 0 {
            held(a);
        } else {
            assert!(done(a), "fragment at {offset}");
        }
    }
    let (protocol, d) = transport(l.held());
    assert_eq!((protocol, d.packet.len()), (17, 20 + 1449));
    assert_eq!(&d.packet[20..], &data[..]);
    l.release(110_000, None);
    let again = frag4(17, 0x50a9, 0, true, 0, &data[..16]);
    assert!(done(l.arrive(110_050, v4in(&again))));
    assert!(l.held().is_none());
}

/// DST seed 300000005790, shrunk: before the UDP datagram, four TCP
/// segments of 1480 octets come as 128-octet fragments with an extra
/// fragment at 1400..1416 (the same octets) before the last one (the
/// difftest's `Carry::Overlap(128, true)`). RFC 791 section 3.2 ("this
/// procedure will use the more recently arrived copy") reassembles each;
/// the reversed UDP datagram after them is reassembled too.
#[test]
fn ipv4_same_octet_overlaps_leave_room_for_the_next_datagram() {
    let mut l = ip();
    let tcp = counting(1480);
    for id in 1..=4u16 {
        for offset in (0..1408).step_by(128) {
            let f = frag4(
                6,
                id,
                (offset / 8) as u16,
                true,
                0,
                &tcp[offset..offset + 128],
            );
            assert!(done(l.arrive(195, v4in(&f))));
        }
        let x = frag4(6, id, 1400 / 8, true, 0, &tcp[1400..1416]);
        let _ = l.arrive(195, v4in(&x));
        let last = frag4(6, id, 1408 / 8, false, 0, &tcp[1408..]);
        if matches!(l.arrive(195, v4in(&last)), Arrival::Held) {
            l.release(195, None);
        }
    }
    let data = counting(1449);
    for offset in (0..data.len()).step_by(16).rev() {
        let end = (offset + 16).min(data.len());
        let more = end < data.len();
        let f = frag4(17, 0x50a9, (offset / 8) as u16, more, 0, &data[offset..end]);
        let a = l.arrive(101_284 + (1440 - offset) as u64, v4in(&f));
        if offset == 0 {
            held(a);
        } else {
            assert!(done(a), "fragment at {offset}");
        }
    }
    let (_, d) = transport(l.held());
    assert_eq!(&d.packet[20..], &data[..]);
    l.release(110_000, None);
}

/// RFC 4862 5.4.5: a duplicate address is no longer assigned, and IP holds
/// it no more; a reassembly its first fragment opened while it was held
/// stays in its slot until it completes or times out (RFC 8200 4.5), so
/// what the slot kept of that fragment was addressed to an address IP no
/// longer holds.
#[test]
fn a_reassembly_outlives_the_address_its_first_fragment_was_for() {
    let limits = Limits::new(1504);
    let mine = Cidr6 {
        address: ME6,
        prefix: 64,
    };
    let other = Cidr6 {
        address: ME6 + 0x10,
        prefix: 64,
    };
    let mut l = Ip::build(
        Config::new(1500),
        &limits,
        heap(&limits),
        &[],
        &[mine, other],
        &[],
        &[],
    )
    .expect("a valid configuration");
    assert!(done(l.arrive(0, v6in(&frag6(21, 0, true, 17, &[5; 16])))));
    assert_eq!(l.reasm.slots[0].phase, Phase::Gathering);
    let _ = l.arrive(
        1,
        ToIp::Address(fictionet_interface_packets::AddressReport::Duplicate {
            address: ME6,
            ipv6_disabled: false,
        }),
    );
    assert_eq!(l.host.addresses6(), &[other], "ME6 is held no more");
    assert_eq!(
        l.reasm.slots[0].phase,
        Phase::Gathering,
        "the reassembly to ME6 is still in its slot"
    );
    let out = drain(&mut l, 60_000);
    assert_eq!(out.len(), 1, "it times out with Time Exceeded");
    assert_eq!((out[0][40], out[0][41]), (3, 1));
    assert_eq!(
        &out[0][8..24],
        &(ME6 + 0x10).to_be_bytes(),
        "from the address IP still holds"
    );
}

/// Three incomplete IPv4 datagrams that all received fragment zero and expire
/// at the same reassembly deadline must each elicit an ICMPv4 Time Exceeded
/// (type 11, code 1) message (RFC 1122 section 3.3.2).
#[test]
fn four_ipv4_reassemblies_expiring_together_all_send_time_exceeded() {
    let mut l = ip();
    let payload = counting(64);
    for id in [11u16, 12, 13, 14] {
        assert!(done(
            l.arrive(0, v4in(&frag4(17, id, 0, true, 0, &payload)))
        ));
    }
    let out = drain(&mut l, 60_000);
    let time_exceeded: Vec<&Vec<u8>> = out
        .iter()
        .filter(|p| p.len() >= 28 && p[9] == 1 && p[20] == 11 && p[21] == 1)
        .collect();
    assert_eq!(
        time_exceeded.len(),
        4,
        "all four timed-out IPv4 reassemblies must emit ICMP Time Exceeded code 1"
    );
}

/// A Time Exceeded that is longer than the link's MTU with the whole header
/// and eight octets of data still goes, its quote cut to the longest that
/// fits, as Linux does (`__icmp_send`, `net/ipv4/icmp.c`); one that fits
/// quotes all of them (RFC 1122 sections 3.2.2 and 3.3.2).
#[test]
fn a_time_exceeded_over_the_mtu_goes_with_its_quote_cut_to_fit() {
    let mut wrong = Vec::new();
    for mtu in 68..=97 {
        for options in (0..=40).step_by(4) {
            let mut l = layer_at(mtu);
            let first = with_options(frag4(17, 16, 0, true, 0, &counting(8)), options);
            assert!(done(l.arrive(0, v4in(&first))));
            let quoted = (20 + options + 8).min(mtu - 28);
            let out = drain(&mut l, 60_000);
            let [m] = &out[..] else {
                wrong.push((mtu, options, out.len()));
                continue;
            };
            let h = header4(m).unwrap();
            assert_eq!((h.source, h.destination, h.protocol), (ME, YOU, 1));
            assert_eq!((h.total_len, m.len()), (28 + quoted, 28 + quoted));
            assert_eq!(internet(&m[..20]), 0);
            assert_eq!((m[20], m[21]), (11, 1));
            assert_eq!(
                &m[28..],
                &first[..quoted],
                "MTU {mtu}, {options} octets of options"
            );
            assert_eq!(internet(&m[20..]), 0);
        }
    }
    assert!(
        wrong.is_empty(),
        "not one message, (MTU, octets of options, messages): {wrong:?}"
    );
}

/// A Destination Unreachable, code 2 (protocol) or 3 (port), that is longer
/// than the link's MTU with the whole header and eight octets of data still
/// goes, its quote cut to the longest that fits, as Linux does
/// (`__icmp_send`, `net/ipv4/icmp.c`); one that fits quotes all of them
/// (RFC 1122 sections 3.2.2 and 3.2.2.1).
#[test]
fn a_destination_unreachable_over_the_mtu_goes_with_its_quote_cut_to_fit() {
    let mut wrong = Vec::new();
    for (code, protocol) in [(2, 200), (3, 17)] {
        for mtu in 68..=97 {
            for options in (0..=40).step_by(4) {
                let mut l = layer_at(mtu);
                let datagram =
                    with_options(frag4(protocol, 16, 0, false, 0, &counting(8)), options);
                let Arrival::Up(up) = l.arrive(0, v4in(&datagram)) else {
                    panic!("a datagram to this host goes up");
                };
                let refusal = if code == 2 {
                    PairRefusal::Neither(up)
                } else {
                    let (_, datagram) = transport(Some(up));
                    PairRefusal::Refused(PortUnreachable { datagram })
                };
                l.refused(0, refusal);
                let quoted = (20 + options + 8).min(mtu - 28);
                let out = drain(&mut l, 0);
                let [m] = &out[..] else {
                    wrong.push((code, mtu, options, out.len()));
                    continue;
                };
                let h = header4(m).unwrap();
                assert_eq!((h.source, h.destination, h.protocol), (ME, YOU, 1));
                assert_eq!((h.total_len, m.len()), (28 + quoted, 28 + quoted));
                assert_eq!(internet(&m[..20]), 0);
                assert_eq!((m[20], m[21]), (3, code));
                assert_eq!(
                    &m[28..],
                    &datagram[..quoted],
                    "code {code}, MTU {mtu}, {options} octets of options"
                );
                assert_eq!(internet(&m[20..]), 0);
            }
        }
    }
    assert!(
        wrong.is_empty(),
        "not one message, (code, MTU, octets of options, messages): {wrong:?}"
    );
}

/// A Destination Unreachable quotes as much of the refused datagram as fits in 576 octets, or in the
/// link's MTU when that is less, as Linux does (`__icmp_send`, `net/ipv4/icmp.c`). RFC 1122 section
/// 3.2.2 allows more than eight octets of data; RFC 1812 section 4.3.2.3 asks routers for as many as
/// 576 octets hold.
#[test]
fn a_destination_unreachable_quotes_as_much_as_576_octets_hold() {
    for mtu in [68, 300, 575, 576, 577, 1500] {
        for data in [0, 7, 8, 9, 40, 227, 528, 529, 1000] {
            for options in [0, 40] {
                let length = 20 + options + data;
                if length > mtu {
                    continue;
                }
                let mut l = layer_at(mtu);
                let datagram = with_options(frag4(200, 16, 0, false, 0, &counting(data)), options);
                let Arrival::Up(up) = l.arrive(0, v4in(&datagram)) else {
                    panic!("a datagram to this host goes up");
                };
                l.refused(0, PairRefusal::Neither(up));
                let out = drain(&mut l, 0);
                assert_eq!(out.len(), 1, "MTU {mtu}, {data} octets of data");
                let quoted = length.min(mtu.min(576) - 28);
                assert_eq!(
                    &out[0][28..],
                    &datagram[..quoted],
                    "MTU {mtu}, {data} octets of data, {options} of options"
                );
                assert_eq!(header4(&out[0]).unwrap().total_len, 28 + quoted);
                assert_eq!(internet(&out[0][..20]), 0);
                assert_eq!(internet(&out[0][20..]), 0);
            }
        }
    }
}

/// A Time Exceeded quotes as much of the first fragment, as it came, as 576 octets and the path's
/// MTU hold, like a Destination Unreachable, whatever other fragments came.
#[test]
fn a_time_exceeded_quotes_as_much_as_576_octets_hold() {
    for path in [560, 576, 1500] {
        for data in [8, 16, 512, 528, 1000] {
            let mut l = ip();
            l.path_too_big(
                0,
                fictionet_interface_datagrams::TooBig {
                    destination: Address::v4(YOU),
                    mtu: path,
                    quoted: (1501, 20),
                },
            );
            let first = frag4(17, 16, 0, true, 0, &counting(data));
            let later = frag4(17, 16, (data / 8 + 1) as u16, true, 0, &[0xee; 16]);
            assert!(done(l.arrive(0, v4in(&later))));
            assert!(done(l.arrive(1, v4in(&first))));
            assert!(done(l.arrive(2, v4in(&first))));
            let out = drain(&mut l, 60_000);
            assert_eq!(out.len(), 1, "path MTU {path}, {data} octets of data");
            assert_eq!((out[0][20], out[0][21]), (11, 1));
            let quoted = first.len().min((path as usize).min(576) - 28);
            assert_eq!(
                &out[0][28..],
                &first[..quoted],
                "path MTU {path}, {data} octets of data"
            );
            assert_eq!(internet(&out[0][20..]), 0);
        }
    }
}

/// The quote of a Destination Unreachable is cut to the path's MTU when a Fragmentation Needed
/// lowered it below 576, as Linux's `__icmp_send` cuts it to `dst_mtu`.
#[test]
fn a_destination_unreachable_fits_the_mtu_of_its_path() {
    let mut l = ip();
    let lowered = fictionet_interface_datagrams::TooBig {
        destination: Address::v4(YOU),
        mtu: 560,
        quoted: (1500, 20),
    };
    l.path_too_big(0, lowered);
    let datagram = frag4(200, 16, 0, false, 0, &counting(1000));
    let Arrival::Up(up) = l.arrive(0, v4in(&datagram)) else {
        panic!("a datagram to this host goes up");
    };
    l.refused(0, PairRefusal::Neither(up));
    let out = drain(&mut l, 0);
    assert_eq!(out.len(), 1);
    assert_eq!(out[0].len(), 560);
    assert_eq!(&out[0][28..], &datagram[..532]);
}

/// A report from `YOU`'s path that its next link carries `mtu` octets.
fn narrow_path(mtu: u16) -> fictionet_interface_datagrams::TooBig {
    fictionet_interface_datagrams::TooBig {
        destination: Address::v4(YOU),
        mtu: mtu.into(),
        quoted: (1500, 20),
    }
}

/// An ICMP error leaves with Don't Fragment clear, so a router whose next link is narrower than the
/// error cuts it into fragments and does not drop it. Linux's ICMP socket does the same
/// (`IP_PMTUDISC_DONT`, `icmp_init` in `net/ipv4/icmp.c`). On a path of 296 octets the host keeps
/// 552, so an error can be longer than its path carries. Two such errors have different
/// Identifications (RFC 6864 section 4.3).
#[test]
fn an_icmp_error_may_be_fragmented_on_its_path() {
    for narrow in [false, true] {
        let mut l = ip();
        if narrow {
            l.path_too_big(0, narrow_path(296));
        }
        let mut identifications = Vec::new();
        for _ in 0..2 {
            let datagram = frag4(200, 16, 0, false, 0, &counting(1000));
            let Arrival::Up(up) = l.arrive(0, v4in(&datagram)) else {
                panic!("a datagram to this host goes up");
            };
            l.refused(0, PairRefusal::Neither(up));
            let out = drain(&mut l, 0);
            assert_eq!(out.len(), 1);
            assert_eq!(out[0][20], 3, "a Destination Unreachable");
            assert!(out[0].len() > 296);
            assert_eq!(out[0][6..8], [0, 0], "Don't Fragment is clear");
            identifications.push([out[0][4], out[0][5]]);
        }
        assert_ne!(identifications[0], identifications[1]);
    }
}

/// The Identification of an ICMP message counts from when the message leaves, however long it waited:
/// while it waits, and for its lifetime after, the messages to the same host take the numbers that
/// follow it, so no two alive together share one (RFC 6864 section 4.3). It is so on the link and
/// inside the host.
#[test]
fn an_icmp_error_that_waited_keeps_its_identification_to_itself() {
    let owe = |l: &mut Layer4, now| {
        let datagram = frag4(200, 16, 0, false, 0, &counting(8));
        let Arrival::Up(up) = l.arrive(now, v4in(&datagram)) else {
            panic!("a datagram to this host goes up");
        };
        l.refused(now, PairRefusal::Neither(up));
    };
    for inside in [false, true] {
        let mut l = ip();
        let leave = |l: &mut Layer4, now| -> Vec<u16> {
            let out = if inside {
                let mut out = Vec::new();
                while l.host.icmp.len > 0 {
                    let mut message = vec![0; l.host.icmp.bytes_at(0).len()];
                    l.host.emit_icmp_at(now, 0, &mut message);
                    out.push(message);
                }
                out
            } else {
                drain(l, now)
            };
            out.iter()
                .map(|m| u16::from_be_bytes([m[4], m[5]]))
                .collect()
        };
        owe(&mut l, 1);
        owe(&mut l, 200_000);
        let ids = leave(&mut l, 400_000);
        assert_eq!(ids, [ids[0], ids[0].wrapping_add(1)], "inside={inside}");
        owe(&mut l, 500_000);
        let later = leave(&mut l, 500_000);
        assert_eq!(later, [ids[0].wrapping_add(2)], "inside={inside}");
    }
}

/// An Echo Reply longer than its path carries leaves in fragments that fit it, as Linux's does
/// (`ip_append_data` cuts to `dst_mtu`), with Don't Fragment clear, so a router whose next link is
/// narrower still passes them on.
#[test]
fn an_echo_reply_leaves_in_fragments_that_fit_its_path() {
    let mut echo = vec![8, 0, 0, 0, 0x12, 0x34, 0, 1];
    echo.extend_from_slice(&counting(1000));
    let sum = internet(&echo);
    echo[2..4].copy_from_slice(&sum.to_be_bytes());
    let mut l = ip();
    l.path_too_big(0, narrow_path(700));
    assert!(done(l.arrive(0, v4in(&frag4(1, 12, 0, false, 0, &echo)))));
    let out = drain(&mut l, 0);
    let lengths: Vec<usize> = out.iter().map(Vec::len).collect();
    assert_eq!(lengths, [700, 348]);
    assert_eq!(out[0][6..8], [0x20, 0], "More Fragments alone");
    assert_eq!(out[1][6..8], [0, 85], "the last, 680 octets in");
    assert_eq!(out[0][4..6], out[1][4..6], "one Identification");
    assert_eq!(out[0][20], 0, "an Echo Reply");
    assert_eq!([&out[0][28..], &out[1][20..]].concat(), counting(1000));
}

/// The Destination Unreachable about a refused datagram comes from the address the datagram was sent
/// to, held or only taken in under `any_ip`, and has at most the 576 octets that every host takes
/// (RFC 791 section 3.1), whatever the datagram's options and length.
#[test]
fn a_destination_unreachable_comes_from_the_address_the_datagram_was_sent_to() {
    const TAKEN: u32 = 0x0a01_0009;
    let mut l = layer();
    assert!(l.host.add_route4(
        0,
        Route4 {
            prefix: TAKEN - 9,
            prefix_len: 24,
            gateway: ME,
            expires_at: u64::MAX,
        }
    ));
    l.set_any_ip(0, true);
    let mut now = 0;
    for to in [ME, TAKEN] {
        for options in (0..=40).step_by(4) {
            for data in [8, 1400] {
                let mut plain = frag4(17, 16, 0, false, 0, &counting(data));
                plain[16..20].copy_from_slice(&to.to_be_bytes());
                let datagram = with_options(plain, options);
                let (_, d) = transport(match l.arrive(now, v4in(&datagram)) {
                    Arrival::Up(up) => Some(up),
                    other => panic!("a datagram to {to:x} goes up, not {other:?}"),
                });
                l.refused(now, PairRefusal::Refused(PortUnreachable { datagram: d }));
                let out = drain(&mut l, now);
                let [m] = &out[..] else {
                    panic!("one message, not {}", out.len());
                };
                let h = header4(m).unwrap();
                assert_eq!((h.source, h.destination, h.protocol), (to, YOU, 1));
                assert_eq!((m[20], m[21]), (3, 3));
                assert_eq!(m.len(), (28 + datagram.len()).min(576));
                now += 1_000;
            }
        }
    }
}

/// No Time Exceeded goes about an ICMP message Linux counts as an error:
/// types 3, 4, 5, 11 and 12 (RFC 1122 section 3.2.2), and also 1, 2, 6, 7,
/// 9, 10 and every type above 18, or a message too short to hold its type
/// (Linux `__icmp_send`: `icmp_pointers[].error`, and "Assume any unknown
/// ICMP type is an error"). An Echo Request, a Timestamp and the like still
/// get one. Here the error is the Time Exceeded a reassembly that times out
/// with fragment zero in hand draws (RFC 1122 section 3.3.2).
#[test]
fn no_time_exceeded_goes_about_a_message_linux_counts_as_an_error() {
    let mut cases: Vec<(Vec<u8>, bool)> = Vec::new();
    for kind in [1u8, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 19, 40, 255] {
        cases.push((vec![kind, 0, 0, 0, 0, 0, 0, 0], false));
    }
    cases.push((Vec::new(), false));
    for kind in [0u8, 8, 13, 14, 15, 16, 17, 18] {
        cases.push((vec![kind, 0, 0, 0, 0, 0, 0, 0], true));
    }
    for (message, answered) in cases {
        let mut l = ip();
        assert!(done(l.arrive(0, v4in(&frag4(1, 51, 0, true, 0, &message)))));
        let out = drain(&mut l, 60_000);
        let time_exceeded = out
            .iter()
            .filter(|p| p.len() >= 28 && p[9] == 1 && p[20] == 11 && p[21] == 1)
            .count();
        assert_eq!(time_exceeded, usize::from(answered), "{message:?}");
        assert!(
            l.reasm.slots.iter().all(|s| s.phase == Phase::Free),
            "{message:?}"
        );
    }
}

/// A reassembled Echo Request to this host is answered whatever its code, as
/// a whole one is and as Linux's icmp_echo does: it reads no code. One to a
/// broadcast or multicast address is discarded.
#[test]
fn a_reassembled_echo_of_any_code_is_answered() {
    for (to, answered) in [(ME, 1), (0x0a00_00ff, 0), (0xe000_0001, 0)] {
        for code in 0..=255u8 {
            let mut l = ip();
            let mut echo = vec![8, code, 0, 0, 0x12, 0x34, 0, 1];
            echo.extend_from_slice(&counting(16));
            let sum = internet(&echo);
            echo[2..4].copy_from_slice(&sum.to_be_bytes());
            for (offset, more, data) in [(0, true, &echo[..16]), (2, false, &echo[16..])] {
                let mut p = frag4(1, 12, offset, more, 0, data);
                p[16..20].copy_from_slice(&to.to_be_bytes());
                p[10..12].fill(0);
                let sum = internet(&p[..20]);
                p[10..12].copy_from_slice(&sum.to_be_bytes());
                assert!(done(l.arrive(0, v4in(&p))));
            }
            let out = drain(&mut l, 0);
            assert_eq!(out.len(), answered, "code {code} to {to:x}");
            for reply in out {
                assert_eq!(reply[20..22], [0, 0], "an Echo Reply of code 0");
                assert_eq!(reply[24..], echo[4..]);
            }
        }
    }
}

/// A new reassembly timeout applies to reassemblies that start after it:
/// one under way keeps the deadline it got when its first fragment came,
/// and one started after the change gets the new timeout.
#[test]
fn a_new_reassembly_timeout_leaves_a_reassembly_under_way_its_deadline() {
    let mut l = ip();
    let data = counting(24);
    assert!(done(
        l.arrive(0, v4in(&frag4(17, 7, 0, true, 0, &data[..16])))
    ));
    assert!(l.set_reassembly_timeout_ms(10_000));
    assert_eq!(l.reassembly_timeout_ms(), 10_000);
    // Past 0 + 10 s, inside 0 + 60 s: the first reassembly still completes.
    held(l.arrive(20_000, v4in(&frag4(17, 7, 2, false, 0, &data[16..]))));
    l.release(20_000, None);
    // A reassembly started after the change ends at its start + 10 s.
    assert!(done(
        l.arrive(30_000, v4in(&frag4(17, 8, 0, true, 0, &data[..16])))
    ));
    assert!(done(
        l.arrive(41_000, v4in(&frag4(17, 8, 2, false, 0, &data[16..])))
    ));
    assert!(l.held().is_none(), "the second reassembly timed out");
}

/// A full table and a new datagram's fragment after the others' deadline:
/// the reassemblies past their deadline end as at a pull, each with its
/// Time Exceeded (RFC 1122 section 3.3.2, Linux `ip_expire`), so the new
/// datagram gets a slot.
#[test]
fn an_arrival_at_a_full_table_ends_the_expired_reassemblies_with_time_exceeded() {
    let mut l = ip();
    let payload = counting(64);
    for id in [11u16, 12, 13, 14] {
        assert!(done(
            l.arrive(0, v4in(&frag4(17, id, 0, true, 0, &payload)))
        ));
    }
    assert!(done(
        l.arrive(60_000, v4in(&frag4(17, 15, 0, true, 0, &payload)))
    ));
    let out = drain(&mut l, 60_000);
    let time_exceeded = out
        .iter()
        .filter(|p| p.len() >= 28 && p[9] == 1 && p[20] == 11 && p[21] == 1)
        .count();
    assert_eq!(
        time_exceeded, 4,
        "one for each reassembly past its deadline"
    );
    let last = frag4(17, 15, 8, false, 0, &payload);
    assert!(
        matches!(l.arrive(60_000, v4in(&last)), Arrival::Held),
        "the new datagram got a slot"
    );
}

/// The same for IPv6 (RFC 8200 section 4.5, Linux `ip6_frag_expire`).
#[test]
fn an_ipv6_arrival_at_a_full_table_ends_the_expired_reassemblies_with_time_exceeded() {
    let mut l = ip();
    let data = counting(16);
    for id in [21u32, 22, 23, 24] {
        assert!(done(l.arrive(0, v6in(&frag6(id, 0, true, 17, &data)))));
    }
    assert!(done(l.arrive(60_000, v6in(&frag6(25, 0, true, 17, &data)))));
    let out = drain(&mut l, 60_000);
    let time_exceeded = out
        .iter()
        .filter(|p| p.len() >= 48 && p[6] == 58 && p[40] == 3 && p[41] == 1)
        .count();
    assert_eq!(
        time_exceeded, 4,
        "one for each reassembly past its deadline"
    );
}

/// Four reassemblies: IPv4 31 and IPv6 33 with their first fragment, IPv4 32
/// and IPv6 34 without. Each came at its time in `at`.
fn four_reassemblies(at: [u64; 4]) -> Layer4 {
    let data = counting(16);
    let mut l = ip();
    assert!(done(
        l.arrive(at[0], v4in(&frag4(17, 31, 0, true, 0, &data)))
    ));
    assert!(done(
        l.arrive(at[1], v4in(&frag4(17, 32, 2, true, 0, &data)))
    ));
    assert!(done(l.arrive(at[2], v6in(&frag6(33, 0, true, 17, &data)))));
    assert!(done(l.arrive(at[3], v6in(&frag6(34, 2, true, 17, &data)))));
    l
}

/// The version and identification of the datagram each owed Time Exceeded
/// (fragment reassembly) quotes, in the order they are sent.
fn exceeded(l: &mut Layer4, now: u64) -> Vec<(u8, u32)> {
    drain(l, now)
        .iter()
        .filter_map(|p| match (p[0] >> 4, p[6], p[9]) {
            (4, _, 1) if p[20..22] == [11, 1] => {
                Some((4, u32::from(u16::from_be_bytes([p[32], p[33]]))))
            }
            (6, 58, _) if p[40..42] == [3, 1] => {
                Some((6, u32::from_be_bytes([p[92], p[93], p[94], p[95]])))
            }
            _ => None,
        })
        .collect()
}

/// Reassemblies of both families past their deadline end at one arrival, of
/// either family, so the new datagram has a slot. One whose first fragment
/// came owes its Time Exceeded, one whose first fragment did not owes none
/// (RFC 792, RFC 8200 section 4.5).
#[test]
fn an_arrival_ends_the_expired_reassemblies_of_both_families() {
    let data = counting(16);
    for (first, last) in [
        (
            v4in(&frag4(17, 35, 0, true, 0, &data)),
            v4in(&frag4(17, 35, 2, false, 0, &data)),
        ),
        (
            v6in(&frag6(35, 0, true, 17, &data)),
            v6in(&frag6(35, 2, false, 17, &data)),
        ),
    ] {
        let mut l = four_reassemblies([0; 4]);
        assert!(done(l.arrive(60_000, first)));
        held(l.arrive(60_000, last));
        l.release(60_000, None);
        assert_eq!(exceeded(&mut l, 60_000), [(4, 31), (6, 33)]);
    }
}

/// The same with slots to spare: the Time Exceeded is owed from that arrival on, so it goes
/// out before the reply to an Echo Request that comes next.
#[test]
fn an_arrival_ends_an_expired_reassembly_when_slots_are_free() {
    let data = counting(16);
    let mut ping = vec![8, 0, 0, 0, 0x12, 0x34, 0, 1];
    let sum = internet(&ping);
    ping[2..4].copy_from_slice(&sum.to_be_bytes());

    let mut l = ip();
    assert!(done(l.arrive(0, v4in(&frag4(17, 31, 0, true, 0, &data)))));
    assert!(done(
        l.arrive(60_000, v4in(&frag4(17, 32, 0, true, 0, &data)))
    ));
    assert!(done(
        l.arrive(60_000, v4in(&frag4(1, 40, 0, false, 0, &ping)))
    ));
    let out = drain(&mut l, 60_000);
    assert_eq!(out.len(), 2);
    assert_eq!(out[0][20..22], [11, 1], "Time Exceeded");
    assert_eq!(out[1][20], 0, "Echo Reply");
}

/// The same for IPv6.
#[test]
fn an_ipv6_arrival_ends_an_expired_reassembly_when_slots_are_free() {
    let data = counting(16);
    let mut l = ip();
    assert!(done(l.arrive(0, v6in(&frag6(33, 0, true, 17, &data)))));
    assert!(done(l.arrive(60_000, v6in(&frag6(34, 0, true, 17, &data)))));
    let mut ping = vec![128, 0, 0, 0, 0, 1, 0, 1, b'h', b'i'];
    let sum = checksum6(YOU6, ME6, 58, &ping);
    ping[2..4].copy_from_slice(&sum.to_be_bytes());
    assert!(done(l.arrive(60_000, v6in(&v6(58, YOU6, ME6, &ping)))));
    let out = drain(&mut l, 60_000);
    assert_eq!(out.len(), 2);
    assert_eq!(out[0][40..42], [3, 1], "Time Exceeded");
    assert_eq!(out[1][40], 129, "Echo Reply");
}

/// A reassembly whose deadline has not come stays when others end, and
/// still completes.
#[test]
fn an_arrival_leaves_a_reassembly_that_is_not_yet_due() {
    let data = counting(16);
    let mut l = four_reassemblies([0, 0, 0, 1]);
    assert!(done(
        l.arrive(60_000, v4in(&frag4(17, 35, 0, true, 0, &data)))
    ));
    assert_eq!(exceeded(&mut l, 60_000), [(4, 31), (6, 33)]);
    assert!(done(l.arrive(60_000, v6in(&frag6(34, 0, true, 17, &data)))));
    held(l.arrive(60_000, v6in(&frag6(34, 4, false, 17, &data))));
}

/// With room for one more reply, each expired reassembly ends, and its
/// error waits behind the replies.
#[test]
fn an_arrival_ends_the_expired_reassemblies_when_the_queue_is_full() {
    let data = counting(16);
    let mut echo = vec![8, 0, 0, 0, 0x12, 0x34, 0, 1];
    let sum = internet(&echo);
    echo[2..4].copy_from_slice(&sum.to_be_bytes());
    let mut l = four_reassemblies([0; 4]);
    for _ in 1..l.host.icmp.most {
        assert!(done(
            l.arrive(59_999, v4in(&frag4(1, 40, 0, false, 0, &echo)))
        ));
    }
    assert!(done(
        l.arrive(60_000, v4in(&frag4(17, 35, 0, true, 0, &data)))
    ));
    assert_eq!(exceeded(&mut l, 60_000), [(4, 31), (6, 33)]);
}

/// A fragment with the key of an expired reassembly ends that one alone and
/// opens a new one. The others end at the next pull, so their Time Exceeded
/// comes after its own, though their slots come first.
#[test]
fn a_fragment_of_an_expired_reassembly_ends_that_one() {
    let data = counting(16);
    let mut l = four_reassemblies([0; 4]);
    assert!(done(l.arrive(60_000, v6in(&frag6(33, 0, true, 17, &data)))));
    assert_eq!(exceeded(&mut l, 60_000), [(6, 33), (4, 31)]);
    held(l.arrive(60_000, v6in(&frag6(33, 2, false, 17, &data))));
}

/// An `ICMPv6` Echo Request from you to me with `n` octets of data.
fn echo6(n: usize) -> Vec<u8> {
    let mut m = vec![128, 0, 0, 0, 0x12, 0x34, 0, 1];
    m.extend_from_slice(&counting(n));
    let sum = checksum6(YOU6, ME6, 58, &m);
    m[2..4].copy_from_slice(&sum.to_be_bytes());
    m
}

/// A host with one place for a message, which holds an Echo Reply that is
/// too long for its path since a Packet Too Big.
fn ring_of_an_unsendable_reply() -> Layer4 {
    let mut limits = Limits::new(1504);
    limits.messages = 1 + limits.slots;
    let mut l = layer_with(limits);
    assert!(done(l.arrive(0, v6in(&v6(58, YOU6, ME6, &echo6(1400))))));
    l.path_too_big(
        1,
        fictionet_interface_datagrams::TooBig {
            destination: Address::V6(YOU6.to_be_bytes()),
            mtu: 1280,
            quoted: (0, 0),
        },
    );
    l
}

/// RFC 4443 section 4.2: "Every node MUST implement an `ICMPv6` Echo
/// responder function that receives Echo Requests and originates
/// corresponding Echo Replies." A reply that can never leave (RFC 8201
/// section 4) keeps no other from its place, however the request came.
#[test]
fn an_ipv6_echo_request_in_fragments_takes_the_place_of_an_unsendable_reply() {
    let request = echo6(16);
    let whole = vec![v6(58, YOU6, ME6, &request)];
    let fragments = vec![
        frag6(9, 0, true, 58, &request[..16]),
        frag6(9, 2, false, 58, &request[16..]),
    ];
    for packets in [whole, fragments] {
        let mut l = ring_of_an_unsendable_reply();
        for p in &packets {
            assert!(done(l.arrive(2, v6in(p))));
        }
        let out = drain(&mut l, 2);
        assert_eq!(out.len(), 1, "a reply to {} packets", packets.len());
        assert_eq!(out[0][40], 129, "an Echo Reply");
        assert_eq!(&out[0][44..], &request[4..]);
    }
}

/// The same for IPv4, whose messages share the places (RFC 1122 section
/// 3.2.2.6: "Every host MUST implement an ICMP Echo server function").
#[test]
fn an_ipv4_echo_in_fragments_takes_the_place_of_an_unsendable_reply() {
    let mut request = vec![8, 0, 0, 0, 0x12, 0x34, 0, 1];
    request.extend_from_slice(&counting(16));
    let sum = internet(&request);
    request[2..4].copy_from_slice(&sum.to_be_bytes());
    let whole = vec![frag4(1, 12, 0, false, 0, &request)];
    let fragments = vec![
        frag4(1, 12, 0, true, 0, &request[..16]),
        frag4(1, 12, 2, false, 0, &request[16..]),
    ];
    for packets in [whole, fragments] {
        let mut l = ring_of_an_unsendable_reply();
        for p in &packets {
            assert!(done(l.arrive(2, v4in(p))));
        }
        let out = drain(&mut l, 2);
        assert_eq!(out.len(), 1, "a reply to {} packets", packets.len());
        assert_eq!(out[0][20], 0, "an Echo Reply");
        assert_eq!(&out[0][24..], &request[4..]);
    }
}

/// Only a message that can never leave gives up its place: replies that
/// fit their path stay, and a request that finds every place taken gets
/// none, however it came.
#[test]
fn an_echo_request_never_takes_the_place_of_a_reply_that_fits() {
    let mut limits = Limits::new(1504);
    limits.messages = 1 + limits.slots;
    let first = echo6(24);
    let request = echo6(16);
    let whole = vec![v6(58, YOU6, ME6, &request)];
    let fragments = vec![
        frag6(9, 0, true, 58, &request[..16]),
        frag6(9, 2, false, 58, &request[16..]),
    ];
    for packets in [whole, fragments] {
        let mut l = layer_with(limits);
        assert!(done(l.arrive(0, v6in(&v6(58, YOU6, ME6, &first)))));
        l.host.too_big6(1, YOU6, 1280);
        for p in &packets {
            assert!(done(l.arrive(2, v6in(p))));
        }
        let out = drain(&mut l, 2);
        assert_eq!(out.len(), 1);
        assert_eq!(&out[0][44..], &first[4..], "the reply owed before");
    }
}

#[test]
fn time_exceeded_takes_the_place_of_an_unsendable_reply() {
    let mut seen = Vec::new();
    for first in [
        frag4(17, 31, 0, true, 0, &[0; 16]),
        frag6(31, 0, true, 17, &[0; 16]),
    ] {
        let mut ip = ring_of_an_unsendable_reply();
        let six = first[0] >> 4 == 6;
        let input = if six { v6in(&first) } else { v4in(&first) };
        assert!(done(ip.arrive(2, input)));
        ip.expire(60_002);
        seen.push(exceeded(&mut ip, 60_002));
    }

    let mut ip = ring_of_an_unsendable_reply();
    assert!(done(ip.arrive(2, v6in(&frag6(31, 0, true, 17, &[0; 16])))));
    assert!(done(
        ip.arrive(60_002, v6in(&frag6(31, 2, false, 17, &[0; 8])))
    ));
    seen.push(exceeded(&mut ip, 60_002));

    assert_eq!(seen, [vec![(4, 31)], vec![(6, 31)], vec![(6, 31)]]);
}

/// IP's clock does not go back: a reassembly ended at an earlier time than
/// IP has seen owes its Time Exceeded at IP's clock, where the rate of
/// errors leaves place for it.
#[test]
fn an_earlier_time_does_not_hold_back_a_time_exceeded() {
    let refuse = |l: &mut Layer4, now: u64, input| {
        let Arrival::Up(up) = l.arrive(now, input) else {
            panic!("up");
        };
        l.refused(now, PairRefusal::Neither(up));
    };
    let mut l = ip();
    let first = frag6(31, 0, true, 17, &[0; 16]);
    assert!(done(l.arrive(10, v6in(&first))));
    let packet = v6(17, YOU6, ME6, &[0; 8]);
    for _ in 0..BURST {
        refuse(&mut l, 60_005, v6in(&packet));
        assert_eq!(drain(&mut l, 60_005).len(), 1);
    }
    let datagram = frag4(17, 1, 0, false, 0, &[0; 8]);
    refuse(&mut l, 60_100, v4in(&datagram));
    l.expire(60_010);
    assert_eq!(exceeded(&mut l, 60_100), [(6, 31)]);
}

#[test]
fn parameter_problem_takes_the_place_of_an_unsendable_reply() {
    // Destination Options with an unknown option requiring an ICMP error.
    let mut data = vec![17, 0, 0x80, 4, 0, 0, 0, 0];
    data.resize(24, 0);
    let mut ip = ring_of_an_unsendable_reply();
    assert!(done(
        ip.arrive(2, v6in(&frag6(5, 0, true, 60, &data[..16])))
    ));
    assert!(done(
        ip.arrive(2, v6in(&frag6(5, 2, false, 60, &data[16..])))
    ));
    let sent = drain(&mut ip, 2);
    assert_eq!(sent.len(), 1);
    assert_eq!(sent[0][40..42], [4, 2]);
}

#[test]
fn an_error_for_a_refusal_takes_the_place_of_an_unsendable_reply() {
    let udp = [0, 1, 0, 2, 0, 8, 0, 0];
    let mut seen = Vec::new();
    for packet in [frag4(17, 31, 0, false, 0, &udp), v6(17, YOU6, ME6, &udp)] {
        let mut ip = ring_of_an_unsendable_reply();
        let six = packet[0] >> 4 == 6;
        let input = if six { v6in(&packet) } else { v4in(&packet) };
        let Arrival::Up(Up::Upward(Upward::Transport { d, .. })) = ip.arrive(2, input) else {
            panic!("expected a datagram");
        };
        ip.refused(2, PairRefusal::Refused(PortUnreachable { datagram: d }));
        let at = if six { 40 } else { 20 };
        seen.push(
            drain(&mut ip, 2)
                .iter()
                .map(|p| [p[at], p[at + 1]])
                .collect::<Vec<_>>(),
        );
    }
    assert_eq!(seen, [vec![[3, 3]], vec![[1, 4]]]);
}
