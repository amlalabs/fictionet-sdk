//! Scenarios on the link's four sides. Frames and messages are made and
//! read with the workspace's codecs, never with the link's own code, and
//! every expectation is a rule of RFC 826, RFC 894, RFC 1122, RFC 2464,
//! RFC 4861 or RFC 4862, named beside it.

use std::boxed::Box;
use std::vec;
use std::vec::Vec;

use fictionet_codec::Emit;
use fictionet_core::net::Address;
use fictionet_core::pool::{Id, Slot};
use fictionet_core::{Down, FromIter, Holds, Room, SM, Source, Time, Up, Wake};
use fictionet_interface_frames::{self as frames, Payload};
use fictionet_interface_packets::{
    self as packets, AddressReport, AddressRequest, Confirm, DeliveryProblem, IpInput, LinkCast,
    Membership,
};
use fictionet_packets::{Handle, Pool};
use fictionet_proto_link::{arp, ndp};

use crate::{
    ALL_NODES, ALL_ROUTERS, ArpAging, Config, Frame, FromIp, Link, Row, Timer, ToIp,
    interface_identifier, link_local_address, multicast_mac, solicited_node,
};

type Pkt = Handle<'static, 'static>;
type Packets = &'static Pool<'static, &'static [fictionet_packets::Slot<'static>]>;
/// The tests' memory: vectors sized when each link is made.
struct Heap;

impl crate::Memory for Heap {
    type Packet = Pkt;
    type Packets = Packets;
    type Rows = Vec<Slot<Row<Pkt>>>;
    type Buckets = Vec<Option<Id>>;
    type Timers = Vec<Option<Timer>>;
    type Down = Vec<Option<Frame<Self>>>;
    type Up = Vec<Option<ToIp<Self>>>;
}

type TestLink = Link<Heap>;

const MAC: [u8; 6] = [2, 0, 0, 0, 0, 1];
const PEER_MAC: [u8; 6] = [2, 0, 0, 0, 0, 2];
const OTHER_MAC: [u8; 6] = [2, 0, 0, 0, 0, 3];
const LOCAL4: u32 = 0xc000_0201;
const PEER4: u32 = 0xc000_0202;
const PEER6: u128 = 0xfe80_0000_0000_0000_0000_0000_0000_0002;
const ROUTER6: u128 = 0xfe80_0000_0000_0000_0000_0000_0000_0009;
const PREFIX: u128 = 0x2001_0db8_0000_0000_0000_0000_0000_0000;

/// A packet pool of its own for each test, for the life of the test.
fn pool(slots: usize) -> Packets {
    let memory: &'static mut [u8] = Box::leak(vec![0u8; slots * 1600].into_boxed_slice());
    let cells: &'static [fictionet_packets::Slot<'static>] = Box::leak(
        (0..slots)
            .map(|_| fictionet_packets::Slot::empty())
            .collect::<Vec<_>>()
            .into_boxed_slice(),
    );
    Box::leak(Box::new(Pool::new(cells, memory, 1600)))
}

fn config() -> Config {
    Config {
        mac: MAC,
        interface_id: interface_identifier(MAC),
        ..Config::default()
    }
}

fn link_with(config: Config, rows: usize, packets: Packets) -> TestLink {
    let pools = crate::Pools::<Heap> {
        rows: (0..rows).map(|_| Row::slot()).collect(),
        buckets: vec![None; rows.next_power_of_two()],
        timers: vec![None; 2 * rows],
        down: (0..rows).map(|_| None).collect(),
        up: (0..rows).map(|_| None).collect(),
        packets,
    };
    let mut link = Link::new(config, pools).expect("valid configuration and memory");
    assert!(link.add_ipv4(LOCAL4));
    link
}

/// A host whose link-local address is assigned at once (no DAD) and whose
/// start-up items have been taken.
fn quiet(packets: Packets) -> TestLink {
    let mut link = link_with(
        Config {
            dad_transmits: 0,
            router_solicitations_max: 1,
            ..config()
        },
        256,
        packets,
    );
    let _ = ups(&mut link);
    run(&mut link, 2000);
    let _ = downs(&mut link);
    link
}

fn bytes(packets: Packets, octets: &[u8]) -> Pkt {
    let mut packet = packets.take(octets.len()).expect("a free packet");
    packet.as_mut().copy_from_slice(octets);
    packet
}

fn frame(
    packets: Packets,
    dst: [u8; 6],
    src: [u8; 6],
    ether_type: u16,
    data: &[u8],
) -> Frame<Heap> {
    frames::Frame {
        dst,
        src,
        tag: None,
        payload: Payload::Typed {
            ether_type,
            data: bytes(packets, data),
        },
    }
}

fn arp_packet(operation: u16, sha: [u8; 6], spa: u32, tha: [u8; 6], tpa: u32) -> Vec<u8> {
    let request = arp::Request {
        hardware: 1,
        protocol: 0x0800,
        operation,
        sender_hardware: &sha,
        sender_protocol: &spa.to_be_bytes(),
        target_hardware: &tha,
        target_protocol: &tpa.to_be_bytes(),
    };
    let mut out = vec![0; 28];
    assert_eq!(
        arp::encode(&request).expect("ARP").emit(&mut out),
        (28, true)
    );
    out
}

/// An IPv4 datagram of `len` octets, `source` to `destination`.
fn ipv4(source: u32, destination: u32, len: usize, tag: u8) -> Vec<u8> {
    let mut d = vec![tag; len];
    d[0] = 0x45;
    d[2..4].copy_from_slice(&(len as u16).to_be_bytes());
    d[12..16].copy_from_slice(&source.to_be_bytes());
    d[16..20].copy_from_slice(&destination.to_be_bytes());
    d
}

/// An IPv6 packet carrying `payload_len` octets of UDP, marked `tag`.
fn ipv6(source: u128, destination: u128, payload_len: usize, tag: u8) -> Vec<u8> {
    let mut d = vec![tag; 40 + payload_len];
    d[..8].copy_from_slice(&[0x60, 0, 0, 0, 0, payload_len as u8, 17, 64]);
    d[8..24].copy_from_slice(&source.to_be_bytes());
    d[24..40].copy_from_slice(&destination.to_be_bytes());
    d
}

/// An IPv6 packet holding the ND message `header` with `options`, as the
/// codec writes it (RFC 4861 4).
fn nd(source: u128, destination: u128, header: ndp::Header, options: &[u8]) -> Vec<u8> {
    let envelope = ndp::Envelope {
        source,
        destination,
        hop_limit: 255,
        extension_length: 0,
        security_overhead: 0,
        checksum_destination: None,
    };
    let mut out = vec![0; 2000];
    let (len, done) = ndp::PutMessage::new(envelope, header, options)
        .expect("a valid message")
        .emit(&mut out[40..]);
    assert!(done);
    out.truncate(40 + len);
    out[..8].copy_from_slice(&[0x60, 0, 0, 0, (len >> 8) as u8, len as u8, 58, 255]);
    out[8..24].copy_from_slice(&source.to_be_bytes());
    out[24..40].copy_from_slice(&destination.to_be_bytes());
    out
}

fn link_option(kind: u8, mac: [u8; 6]) -> Vec<u8> {
    let mut o = vec![kind, 1];
    o.extend_from_slice(&mac);
    o
}

fn prefix_option(prefix: u128, valid: u32, preferred: u32) -> Vec<u8> {
    let mut o = vec![3, 4, 64, 0xc0];
    o.extend_from_slice(&valid.to_be_bytes());
    o.extend_from_slice(&preferred.to_be_bytes());
    o.extend_from_slice(&[0; 4]);
    o.extend_from_slice(&prefix.to_be_bytes());
    o
}

fn receive(link: &mut TestLink, now: u64, frames: Vec<Frame<Heap>>) {
    let mut input = FromIter(frames.into_iter().map(Up));
    let _ = SM::<Up<Frame<Heap>>>::step(link, Time(now), &mut input);
    assert!(input.next().is_none(), "every frame was taken");
}

fn request(link: &mut TestLink, now: u64, items: Vec<FromIp<Heap>>) {
    let mut input = FromIter(items.into_iter().map(Down));
    let _ = SM::<Down<FromIp<Heap>>>::step(link, Time(now), &mut input);
    assert!(input.next().is_none(), "every request was taken");
}

fn send(next_hop: Address, datagram: Pkt) -> FromIp<Heap> {
    packets::FromIp::Send(fictionet_interface_packets::Frame {
        next_hop,
        bytes: datagram,
        tos: 0,
    })
}

/// Steps the link at every wake up to `until`.
fn run(link: &mut TestLink, until: u64) {
    let mut none = FromIter(core::iter::empty::<Up<Frame<Heap>>>());
    let _ = SM::step(link, Time(link.now()), &mut none);
    while let Some(Time(at)) = Wake::wake(link) {
        if at > until {
            break;
        }
        let _ = SM::step(link, Time(at), &mut none);
    }
    let _ = SM::step(link, Time(until), &mut none);
}

fn downs(link: &mut TestLink) -> Vec<Frame<Heap>> {
    let mut out = Vec::new();
    while let Some(Down(frame)) = Source::<Down<Frame<Heap>>>::next(link) {
        out.push(frame);
    }
    out
}

fn ups(link: &mut TestLink) -> Vec<ToIp<Heap>> {
    let mut out = Vec::new();
    while let Some(Up(item)) = Source::<Up<ToIp<Heap>>>::next(link) {
        out.push(item);
    }
    out
}

fn data(frame: &Frame<Heap>) -> (u16, &[u8]) {
    match &frame.payload {
        Payload::Typed { ether_type, data } => (*ether_type, data.as_ref()),
        Payload::Llc { data } => (0, data.as_ref()),
    }
}

fn arp_fields(frame: &Frame<Heap>) -> (u16, [u8; 6], u32, [u8; 6], u32) {
    let (kind, octets) = data(frame);
    assert_eq!(kind, 0x0806);
    let d = arp::decode(octets).expect("an ARP packet");
    let mac = |s: &fictionet_codec::parse::Span| {
        let mut m = [0; 6];
        m.copy_from_slice(&octets[s.start..s.end]);
        m
    };
    let ip = |s: &fictionet_codec::parse::Span| {
        u32::from_be_bytes(octets[s.start..s.end].try_into().expect("four octets"))
    };
    (
        d.header.operation.get(),
        mac(&d.sender_hardware),
        ip(&d.sender_protocol),
        mac(&d.target_hardware),
        ip(&d.target_protocol),
    )
}

/// The `ICMPv6` type, source, destination and target of an ND frame.
fn nd_fields(frame: &Frame<Heap>) -> (u8, u128, u128, u128) {
    let (kind, octets) = data(frame);
    assert_eq!(kind, 0x86dd);
    assert_eq!(octets[6], 58);
    assert_eq!(octets[7], 255, "RFC 4861 4: Hop Limit 255");
    let at = |i: usize| u128::from_be_bytes(octets[i..i + 16].try_into().expect("16 octets"));
    let target = if octets.len() >= 64 { at(48) } else { 0 };
    (octets[40], at(8), at(24), target)
}

fn reports(items: &[ToIp<Heap>]) -> Vec<AddressReport> {
    items
        .iter()
        .filter_map(|item| match item {
            packets::ToIp::Address(report) => Some(*report),
            _ => None,
        })
        .collect()
}

#[test]
fn an_arp_request_for_the_station_is_learned_and_answered() {
    let packets = pool(32);
    let mut link = quiet(packets);
    let ask = arp_packet(1, PEER_MAC, PEER4, [0; 6], LOCAL4);
    receive(
        &mut link,
        2000,
        vec![frame(packets, [0xff; 6], PEER_MAC, 0x0806, &ask)],
    );
    let out = downs(&mut link);
    assert_eq!(out.len(), 1);
    // RFC 826 Packet Reception: swap fields, put the local addresses in
    // the sender fields, set the opcode to reply, send to the requester.
    assert_eq!(out[0].dst, PEER_MAC);
    assert_eq!(out[0].src, MAC);
    assert_eq!(arp_fields(&out[0]), (2, MAC, LOCAL4, PEER_MAC, PEER4));
    // The sender's pair was added: a datagram to it goes out at once.
    let datagram = bytes(packets, &ipv4(LOCAL4, PEER4, 100, 7));
    request(&mut link, 2001, vec![send(Address::V4(PEER4), datagram)]);
    let out = downs(&mut link);
    assert_eq!(out.len(), 1);
    assert_eq!(out[0].dst, PEER_MAC);
    assert_eq!(data(&out[0]), (0x0800, &ipv4(LOCAL4, PEER4, 100, 7)[..]));
    assert!(ups(&mut link).is_empty());
}

#[test]
fn an_arp_packet_for_another_station_adds_nothing_but_merges_a_known_sender() {
    let packets = pool(32);
    let mut link = quiet(packets);
    let other = arp_packet(1, PEER_MAC, PEER4, [0; 6], 0xc000_0263);
    receive(
        &mut link,
        2000,
        vec![frame(packets, [0xff; 6], PEER_MAC, 0x0806, &other)],
    );
    assert!(
        downs(&mut link).is_empty(),
        "not for this station: no reply"
    );
    // RFC 826: the pair is not added, so a datagram to it needs a request.
    let datagram = bytes(packets, &ipv4(LOCAL4, PEER4, 60, 1));
    request(&mut link, 2001, vec![send(Address::V4(PEER4), datagram)]);
    let out = downs(&mut link);
    assert_eq!(out.len(), 1);
    assert_eq!(arp_fields(&out[0]).0, 1);
    // Now known (resolving), a packet about another station merges it.
    receive(
        &mut link,
        2002,
        vec![frame(
            packets,
            [0xff; 6],
            OTHER_MAC,
            0x0806,
            &arp_packet(1, OTHER_MAC, PEER4, [0; 6], 0xc000_0263),
        )],
    );
    let out = downs(&mut link);
    assert_eq!(
        out.len(),
        1,
        "the waiting datagram goes to the merged address"
    );
    assert_eq!(out[0].dst, OTHER_MAC);
}

#[test]
fn an_unresolved_next_hop_is_requested_once_per_interval_and_keeps_the_latest_packets() {
    let packets = pool(64);
    let mut link = quiet(packets);
    let sends = (0..5)
        .map(|i| {
            send(
                Address::V4(PEER4),
                bytes(packets, &ipv4(LOCAL4, PEER4, 40, i)),
            )
        })
        .collect();
    request(&mut link, 2000, sends);
    let out = downs(&mut link);
    // RFC 826 Packet Generation: one broadcast request for the next hop.
    assert_eq!(out.len(), 1);
    assert_eq!(out[0].dst, [0xff; 6]);
    assert_eq!(arp_fields(&out[0]), (1, MAC, LOCAL4, [0; 6], PEER4));
    // RFC 1122 2.4: no report to IP for want of an entry.
    assert!(ups(&mut link).is_empty());
    // RFC 1122 2.3.2.1: at most one request a second per destination.
    run(&mut link, 2999);
    assert!(downs(&mut link).is_empty());
    run(&mut link, 3000);
    let out = downs(&mut link);
    assert_eq!(out.len(), 1);
    assert_eq!(arp_fields(&out[0]).0, 1);
    // The answer releases the three latest packets (RFC 1122 2.3.2.2), in
    // order.
    let answer = arp_packet(2, PEER_MAC, PEER4, MAC, LOCAL4);
    receive(
        &mut link,
        3001,
        vec![frame(packets, MAC, PEER_MAC, 0x0806, &answer)],
    );
    let out = downs(&mut link);
    let tags: Vec<u8> = out.iter().map(|f| data(f).1[20]).collect();
    assert_eq!(tags, vec![2, 3, 4]);
    assert!(out.iter().all(|f| f.dst == PEER_MAC));
}

#[test]
fn arp_entries_time_out_and_advice_flushes_them() {
    let packets = pool(32);
    let mut link = quiet(packets);
    let answer = arp_packet(1, PEER_MAC, PEER4, [0; 6], LOCAL4);
    receive(
        &mut link,
        2000,
        vec![frame(packets, [0xff; 6], PEER_MAC, 0x0806, &answer)],
    );
    let _ = downs(&mut link);
    // RFC 1122 2.3.2.1 (1): the entry times out after arp_timeout_ms.
    run(&mut link, 2000 + 60_000);
    request(
        &mut link,
        62_000,
        vec![send(
            Address::V4(PEER4),
            bytes(packets, &ipv4(LOCAL4, PEER4, 40, 0)),
        )],
    );
    let out = downs(&mut link);
    assert_eq!(out.len(), 1);
    assert_eq!(arp_fields(&out[0]).0, 1, "timed out: requested again");
    // (4) Higher-layer advice invalidates the entry.
    receive(
        &mut link,
        62_001,
        vec![frame(
            packets,
            MAC,
            PEER_MAC,
            0x0806,
            &arp_packet(2, PEER_MAC, PEER4, MAC, LOCAL4),
        )],
    );
    let _ = downs(&mut link);
    request(
        &mut link,
        64_000,
        vec![packets::FromIp::Problem(DeliveryProblem {
            neighbor: Address::V4(PEER4),
        })],
    );
    request(
        &mut link,
        64_001,
        vec![send(
            Address::V4(PEER4),
            bytes(packets, &ipv4(LOCAL4, PEER4, 40, 0)),
        )],
    );
    let out = downs(&mut link);
    assert_eq!(out.len(), 1);
    assert_eq!(arp_fields(&out[0]).0, 1, "flushed: requested again");
}

#[test]
fn polled_entries_are_deleted_when_no_poll_is_answered() {
    let packets = pool(32);
    let mut link = link_with(
        Config {
            arp_aging: ArpAging::Poll(2),
            dad_transmits: 0,
            ..config()
        },
        128,
        packets,
    );
    receive(
        &mut link,
        0,
        vec![frame(
            packets,
            [0xff; 6],
            PEER_MAC,
            0x0806,
            &arp_packet(1, PEER_MAC, PEER4, [0; 6], LOCAL4),
        )],
    );
    let _ = downs(&mut link);
    run(&mut link, 60_000);
    let polls: Vec<_> = downs(&mut link)
        .into_iter()
        .filter(|f| data(f).0 == 0x0806)
        .collect();
    // RFC 1122 2.3.2.1 (3): a point-to-point request to the cached address.
    assert_eq!(polls.len(), 1);
    assert_eq!(polls[0].dst, PEER_MAC);
    run(&mut link, 62_000);
    let polls = downs(&mut link)
        .into_iter()
        .filter(|f| data(f).0 == 0x0806)
        .count();
    assert_eq!(polls, 1, "the second poll");
    run(&mut link, 63_000);
    request(
        &mut link,
        63_000,
        vec![send(
            Address::V4(PEER4),
            bytes(packets, &ipv4(LOCAL4, PEER4, 40, 0)),
        )],
    );
    let out = downs(&mut link);
    assert_eq!(out.len(), 1);
    assert_eq!(out[0].dst, [0xff; 6], "deleted after N unanswered polls");
}

#[test]
fn received_ip_goes_up_with_how_its_frame_was_addressed() {
    let packets = pool(32);
    let mut link = quiet(packets);
    let datagram = ipv4(PEER4, LOCAL4, 46, 3);
    receive(
        &mut link,
        2000,
        vec![
            frame(packets, MAC, PEER_MAC, 0x0800, &datagram),
            frame(packets, [0xff; 6], PEER_MAC, 0x0800, &datagram),
            frame(packets, OTHER_MAC, PEER_MAC, 0x0800, &datagram),
            frame(
                packets,
                MAC,
                PEER_MAC,
                0x86dd,
                &ipv6(PEER6, link_local_address(interface_identifier(MAC)), 8, 1),
            ),
        ],
    );
    let items = ups(&mut link);
    assert_eq!(
        items.len(),
        3,
        "a frame to another station is not this one's"
    );
    // RFC 1122 2.4: the flag says whether the frame was a broadcast.
    match &items[0] {
        packets::ToIp::Packet(IpInput::Ipv4 { bytes, link }) => {
            assert!(matches!(link, LinkCast::Unicast));
            assert_eq!(bytes.as_ref(), &datagram[..]);
        }
        _ => panic!("IPv4"),
    }
    assert!(matches!(
        &items[1],
        packets::ToIp::Packet(IpInput::Ipv4 {
            link: LinkCast::Broadcast,
            ..
        })
    ));
    assert!(matches!(
        &items[2],
        packets::ToIp::Packet(IpInput::Ipv6 {
            multicast: false,
            ..
        })
    ));
}

#[test]
fn an_rfc_1042_ipv4_packet_goes_up() {
    let packets = pool(16);
    let mut link = quiet(packets);
    let mut llc = vec![170, 170, 3, 0, 0, 0, 8, 0];
    llc.extend_from_slice(&ipv4(PEER4, LOCAL4, 40, 9));
    let f = frames::Frame {
        dst: MAC,
        src: PEER_MAC,
        tag: None,
        payload: Payload::Llc {
            data: bytes(packets, &llc),
        },
    };
    receive(&mut link, 2000, vec![f]);
    match &ups(&mut link)[..] {
        [packets::ToIp::Packet(IpInput::Ipv4 { bytes, .. })] => {
            assert_eq!(bytes.as_ref(), &llc[8..]);
        }
        _ => panic!("RFC 1122 2.3.3: an RFC 1042 packet holding IPv4 goes to IP"),
    }
}

#[test]
fn the_tos_changes_nothing_on_ethernet() {
    let packets = pool(32);
    let mut link = quiet(packets);
    receive(
        &mut link,
        2000,
        vec![frame(
            packets,
            [0xff; 6],
            PEER_MAC,
            0x0806,
            &arp_packet(1, PEER_MAC, PEER4, [0; 6], LOCAL4),
        )],
    );
    let _ = downs(&mut link);
    let mut seen = Vec::new();
    for tos in [0u8, 0xb8] {
        let bytes = bytes(packets, &ipv4(LOCAL4, PEER4, 64, 5));
        request(
            &mut link,
            2001,
            vec![packets::FromIp::Send(fictionet_interface_packets::Frame {
                next_hop: Address::V4(PEER4),
                bytes,
                tos,
            })],
        );
        let out = downs(&mut link);
        assert_eq!(out.len(), 1);
        seen.push((out[0].dst, data(&out[0]).0, data(&out[0]).1.to_vec()));
    }
    assert_eq!(
        seen[0], seen[1],
        "RFC 1122 3.2.1.6: no link-layer TOS mapping"
    );
}

#[test]
fn the_link_local_address_is_tested_then_assigned_and_solicits_routers() {
    let packets = pool(32);
    let mut link = link_with(config(), 128, packets);
    let local = link_local_address(interface_identifier(MAC));
    assert!(
        ups(&mut link).is_empty(),
        "tentative: not yet assigned (RFC 4862 5.4)"
    );
    run(&mut link, 1001);
    let out = downs(&mut link);
    // RFC 4862 5.4.2: an NS from the unspecified address to the
    // solicited-node group, target the tentative address; RFC 4861 6.3.7: an
    // RS within MAX_RTR_SOLICITATION_DELAY.
    let nd: Vec<_> = out.iter().map(nd_fields).collect();
    assert!(nd.contains(&(135, 0, solicited_node(local), local)));
    assert!(nd.iter().any(|m| m.0 == 133 && m.2 == ALL_ROUTERS));
    for f in &out {
        let (_, _, dst, _) = nd_fields(f);
        assert_eq!(f.dst, multicast_mac(dst), "RFC 2464 7");
    }
    run(&mut link, 3000);
    assert_eq!(
        reports(&ups(&mut link)),
        vec![AddressReport::Assigned(local)]
    );
    // The next solicitation comes from the assigned address (RFC 4861
    // 6.3.7), RTR_SOLICITATION_INTERVAL after the first.
    run(&mut link, 6000);
    let rs: Vec<_> = downs(&mut link)
        .iter()
        .map(nd_fields)
        .filter(|m| m.0 == 133)
        .collect();
    assert_eq!(rs.len(), 1);
    assert_eq!(rs[0].1, local);
}

#[test]
fn a_duplicate_hardware_derived_link_local_disables_ipv6() {
    let packets = pool(32);
    let mut link = link_with(config(), 128, packets);
    let local = link_local_address(interface_identifier(MAC));
    run(&mut link, 1001);
    let _ = downs(&mut link);
    // RFC 4862 5.4.4: an NA for the tentative address.
    let header = ndp::Header::NeighborAdvertisement {
        router: false,
        solicited: false,
        overrides: true,
        target: local,
    };
    let na = nd(PEER6, ALL_NODES, header, &link_option(2, PEER_MAC));
    receive(
        &mut link,
        1002,
        vec![frame(
            packets,
            multicast_mac(ALL_NODES),
            PEER_MAC,
            0x86dd,
            &na,
        )],
    );
    assert_eq!(
        reports(&ups(&mut link)),
        vec![AddressReport::Duplicate {
            address: local,
            ipv6_disabled: true
        }]
    );
    // RFC 4862 5.4.5: IP operation disabled; nothing received goes up.
    assert!(!link.ipv6_enabled());
    receive(
        &mut link,
        1003,
        vec![frame(
            packets,
            MAC,
            PEER_MAC,
            0x86dd,
            &ipv6(PEER6, local, 8, 0),
        )],
    );
    assert!(ups(&mut link).is_empty());
}

#[test]
fn installed_addresses_are_tested_except_anycast_and_withdrawn_ones_are_invalid() {
    let packets = pool(32);
    let mut link = quiet(packets);
    let unicast = PREFIX | 5;
    let anycast = PREFIX | 6;
    request(
        &mut link,
        3000,
        vec![install(unicast, false), install(anycast, true)],
    );
    assert_eq!(
        reports(&ups(&mut link)),
        vec![
            AddressReport::Assigned(unicast),
            AddressReport::Assigned(anycast)
        ],
        "DupAddrDetectTransmits zero: no test (RFC 4862 5.4)"
    );
    let mut link = {
        // With DAD on, the unicast address is tested first.
        let mut tested = link_with(config(), 128, packets);
        run(&mut tested, 3000);
        let _ = (ups(&mut tested), downs(&mut tested));
        request(&mut tested, 3000, vec![install(unicast, false)]);
        run(&mut tested, 3999);
        assert_eq!(reports(&ups(&mut tested)), Vec::new());
        let ns: Vec<_> = downs(&mut tested).iter().map(nd_fields).collect();
        assert_eq!(ns, vec![(135, 0, solicited_node(unicast), unicast)]);
        run(&mut tested, 5000);
        assert_eq!(
            reports(&ups(&mut tested)),
            vec![AddressReport::Assigned(unicast)]
        );
        tested
    };
    request(
        &mut link,
        5001,
        vec![packets::FromIp::Address(AddressRequest::Withdraw(unicast))],
    );
    assert_eq!(
        reports(&ups(&mut link)),
        vec![AddressReport::Invalid(unicast)]
    );
}

fn install(address: u128, anycast: bool) -> FromIp<Heap> {
    packets::FromIp::Address(AddressRequest::Install {
        address,
        anycast,
        preferred_lifetime: None,
        valid_lifetime: None,
    })
}

#[test]
fn an_installed_address_keeps_the_lifetimes_ip_gave() {
    let packets = pool(32);
    let mut link = quiet(packets);
    let address = PREFIX | 7;
    request(
        &mut link,
        3000,
        vec![packets::FromIp::Address(AddressRequest::Install {
            address,
            anycast: false,
            preferred_lifetime: Some(10),
            valid_lifetime: Some(20),
        })],
    );
    assert_eq!(
        reports(&ups(&mut link)),
        vec![AddressReport::Assigned(address)]
    );
    // RFC 4862 5.5.4: deprecated when the preferred lifetime ends, invalid
    // when the valid lifetime does (RFC 4862 2).
    run(&mut link, 12_999);
    assert_eq!(reports(&ups(&mut link)), Vec::new());
    run(&mut link, 13_000);
    assert_eq!(
        reports(&ups(&mut link)),
        vec![AddressReport::Deprecated(address)]
    );
    run(&mut link, 23_000);
    assert_eq!(
        reports(&ups(&mut link)),
        vec![AddressReport::Invalid(address)]
    );
}

#[test]
fn the_groups_ip_joins_are_delivered_until_it_leaves_them() {
    let packets = pool(32);
    let mut link = quiet(packets);
    let group = 0xe000_00fb_u32;
    // RFC 1112 6.4: 01-00-5E and the group's low 23 bits.
    let mac = [0x01, 0x00, 0x5e, 0x00, 0x00, 0xfb];
    let datagram = ipv4(PEER4, group, 40, 1);
    receive(
        &mut link,
        3000,
        vec![frame(packets, mac, PEER_MAC, 0x0800, &datagram)],
    );
    assert!(ups(&mut link).is_empty(), "not joined: not delivered");
    let join = packets::FromIp::Membership(Membership::Join(Address::V4(group)));
    request(&mut link, 3001, vec![join]);
    receive(
        &mut link,
        3002,
        vec![frame(packets, mac, PEER_MAC, 0x0800, &datagram)],
    );
    assert!(matches!(
        &ups(&mut link)[..],
        [packets::ToIp::Packet(IpInput::Ipv4 {
            link: LinkCast::Multicast,
            ..
        })]
    ));
    let leave = packets::FromIp::Membership(Membership::Leave(Address::V4(group)));
    request(&mut link, 3003, vec![leave]);
    receive(
        &mut link,
        3004,
        vec![frame(packets, mac, PEER_MAC, 0x0800, &datagram)],
    );
    assert!(ups(&mut link).is_empty(), "left: no longer delivered");
}

fn solicitations(out: &[Frame<Heap>]) -> Vec<(u8, u128, u128, u128)> {
    out.iter()
        .filter(|f| data(f).0 == 0x86dd && data(f).1.get(40) == Some(&135))
        .map(nd_fields)
        .collect()
}

#[test]
fn failed_resolution_returns_every_waiting_packet_as_unreachable() {
    let packets = pool(64);
    let mut link = quiet(packets);
    let local = link_local_address(interface_identifier(MAC));
    let sends = (0..4)
        .map(|i| {
            send(
                Address::V6(PEER6),
                bytes(packets, &ipv6(local, PEER6, 8, i)),
            )
        })
        .collect();
    request(&mut link, 3000, sends);
    // RFC 4861 7.2.2: a multicast NS to the target's solicited-node group,
    // with the Source Link-Layer Address option.
    let out = downs(&mut link);
    assert_eq!(
        solicitations(&out),
        vec![(135, local, solicited_node(PEER6), PEER6)]
    );
    assert_eq!(&data(&out[0]).1[64..72], &link_option(1, MAC)[..]);
    // Retransmitted every RetransTimer, MAX_MULTICAST_SOLICIT in all.
    run(&mut link, 3999);
    assert!(downs(&mut link).is_empty());
    run(&mut link, 5000);
    assert_eq!(solicitations(&downs(&mut link)).len(), 2);
    assert!(ups(&mut link).is_empty());
    run(&mut link, 6000);
    // "MUST return ICMP destination unreachable indications with code 3
    // ... for each packet queued": the three kept (the latest).
    let items = ups(&mut link);
    let tags: Vec<u8> = items
        .iter()
        .map(|item| match item {
            packets::ToIp::Unreachable(u) => {
                assert_eq!(u.next_hop, Address::V6(PEER6));
                u.packet.as_ref()[40]
            }
            _ => panic!("only unreachable reports"),
        })
        .collect();
    assert_eq!(tags, vec![1, 2, 3]);
}

fn advertise(link: &mut TestLink, packets: Packets, now: u64, solicited: bool) {
    let header = ndp::Header::NeighborAdvertisement {
        router: false,
        solicited,
        overrides: true,
        target: PEER6,
    };
    let local = link_local_address(interface_identifier(MAC));
    let na = nd(PEER6, local, header, &link_option(2, PEER_MAC));
    receive(link, now, vec![frame(packets, MAC, PEER_MAC, 0x86dd, &na)]);
}

#[test]
fn reachability_lapses_to_delay_then_probes_then_deletion() {
    let packets = pool(64);
    let mut link = quiet(packets);
    let local = link_local_address(interface_identifier(MAC));
    request(
        &mut link,
        3000,
        vec![send(
            Address::V6(PEER6),
            bytes(packets, &ipv6(local, PEER6, 8, 1)),
        )],
    );
    let _ = downs(&mut link);
    // A solicited NA: REACHABLE, and the waiting packet goes (7.2.5).
    advertise(&mut link, packets, 3001, true);
    let out = downs(&mut link);
    assert_eq!(out.len(), 1);
    assert_eq!(out[0].dst, PEER_MAC);
    // Within ReachableTime, sends trigger nothing.
    let (reachable, _) = link.neighbor_timers();
    request(
        &mut link,
        3002,
        vec![send(
            Address::V6(PEER6),
            bytes(packets, &ipv6(local, PEER6, 8, 2)),
        )],
    );
    assert_eq!(downs(&mut link).len(), 1);
    // After it, the first send moves the entry to DELAY; DELAY_FIRST_PROBE_TIME
    // later a unicast probe goes (7.3.3).
    let late = 3001 + reachable;
    request(
        &mut link,
        late,
        vec![send(
            Address::V6(PEER6),
            bytes(packets, &ipv6(local, PEER6, 8, 3)),
        )],
    );
    assert_eq!(downs(&mut link).len(), 1);
    run(&mut link, late + 4999);
    assert!(downs(&mut link).is_empty());
    run(&mut link, late + 5000);
    let out = downs(&mut link);
    assert_eq!(solicitations(&out), vec![(135, local, PEER6, PEER6)]);
    assert_eq!(out[0].dst, PEER_MAC, "unicast to the cached address");
    // MAX_UNICAST_SOLICIT probes, then the entry is deleted: the next
    // packet resolves again, by multicast.
    run(&mut link, late + 8000);
    assert_eq!(solicitations(&downs(&mut link)).len(), 2);
    request(
        &mut link,
        late + 8001,
        vec![send(
            Address::V6(PEER6),
            bytes(packets, &ipv6(local, PEER6, 8, 4)),
        )],
    );
    assert_eq!(
        solicitations(&downs(&mut link)),
        vec![(135, local, solicited_node(PEER6), PEER6)]
    );
}

#[test]
fn upper_layer_advice_keeps_a_neighbor_reachable() {
    let packets = pool(64);
    let mut link = quiet(packets);
    let local = link_local_address(interface_identifier(MAC));
    request(
        &mut link,
        3000,
        vec![send(
            Address::V6(PEER6),
            bytes(packets, &ipv6(local, PEER6, 8, 1)),
        )],
    );
    advertise(&mut link, packets, 3001, true);
    let _ = downs(&mut link);
    let (reachable, _) = link.neighbor_timers();
    // RFC 4861 7.3.1: forward progress confirms reachability.
    request(
        &mut link,
        3000 + reachable,
        vec![packets::FromIp::Confirm(Confirm { neighbor: PEER6 })],
    );
    request(
        &mut link,
        3001 + reachable,
        vec![send(
            Address::V6(PEER6),
            bytes(packets, &ipv6(local, PEER6, 8, 2)),
        )],
    );
    run(&mut link, 3001 + reachable + 6000);
    let out = downs(&mut link);
    assert_eq!(out.len(), 1, "no probe while reachable");
}

#[test]
fn a_solicitation_for_the_station_is_answered_and_its_source_learned() {
    let packets = pool(32);
    let mut link = quiet(packets);
    let local = link_local_address(interface_identifier(MAC));
    let header = ndp::Header::NeighborSolicitation { target: local };
    let ns = nd(
        PEER6,
        solicited_node(local),
        header,
        &link_option(1, PEER_MAC),
    );
    receive(
        &mut link,
        3000,
        vec![frame(
            packets,
            multicast_mac(solicited_node(local)),
            PEER_MAC,
            0x86dd,
            &ns,
        )],
    );
    let out = downs(&mut link);
    assert_eq!(out.len(), 1);
    // RFC 4861 7.2.4: a solicited NA to the solicitation's source, override
    // set, with the Target Link-Layer Address option.
    assert_eq!(out[0].dst, PEER_MAC);
    let (kind, octets) = data(&out[0]);
    assert_eq!(kind, 0x86dd);
    assert_eq!(nd_fields(&out[0]), (136, local, PEER6, local));
    assert_eq!(octets[44] & 0x60, 0x60, "S and O flags");
    assert_eq!(&octets[64..72], &link_option(2, MAC)[..]);
    // RFC 4861 7.2.3: the source was learned, so no resolution is needed.
    request(
        &mut link,
        3001,
        vec![send(
            Address::V6(PEER6),
            bytes(packets, &ipv6(local, PEER6, 8, 1)),
        )],
    );
    let out = downs(&mut link);
    assert_eq!(out.len(), 1);
    assert_eq!(out[0].dst, PEER_MAC);
}

fn router_advertisement(packets: Packets, options: &[u8], lifetime: u16) -> Frame<Heap> {
    let header = ndp::Header::RouterAdvertisement {
        cur_hop_limit: 32,
        managed: false,
        other: true,
        router_lifetime: lifetime,
        reachable_time: 20_000,
        retrans_timer: 500,
    };
    let ra = nd(ROUTER6, ALL_NODES, header, options);
    frame(packets, multicast_mac(ALL_NODES), OTHER_MAC, 0x86dd, &ra)
}

#[test]
fn a_router_advertisement_sets_the_host_variables_and_forms_an_address() {
    let packets = pool(32);
    let mut link = link_with(
        Config {
            router_solicitations_max: 1,
            ..config()
        },
        128,
        packets,
    );
    run(&mut link, 3000);
    let _ = (ups(&mut link), downs(&mut link));
    let mut options = link_option(1, OTHER_MAC);
    options.extend_from_slice(&prefix_option(PREFIX, 10_000, 60));
    options.extend_from_slice(&[5, 1, 0, 0, 0, 0, 0x05, 0x14]);
    receive(
        &mut link,
        3000,
        vec![router_advertisement(packets, &options, 1800)],
    );
    // RFC 4861 6.3.4; both changed, so they go up to IP.
    let parameters: Vec<_> = ups(&mut link)
        .into_iter()
        .filter_map(|item| match item {
            packets::ToIp::Parameters(p) => Some((p.link_mtu, p.cur_hop_limit)),
            _ => None,
        })
        .collect();
    assert_eq!(parameters, vec![(1300, 32)]);
    assert_eq!(link.hop_limit(), 32);
    assert_eq!(link.mtu(), 1300);
    let (reachable, retrans) = link.neighbor_timers();
    assert!((10_000..=30_000).contains(&reachable));
    assert_eq!(retrans, 500);
    assert_eq!(link.configuration_flags(), (false, true));
    // RFC 4862 5.5.3: an address from the prefix and the identifier, tested
    // first.
    let formed = PREFIX | u128::from(u64::from_be_bytes(interface_identifier(MAC)));
    // The router's link-layer address was learned: a packet to it needs no
    // resolution.
    let local = link_local_address(interface_identifier(MAC));
    let _ = downs(&mut link);
    request(
        &mut link,
        3001,
        vec![send(
            Address::V6(ROUTER6),
            bytes(packets, &ipv6(local, ROUTER6, 8, 0)),
        )],
    );
    let out = downs(&mut link);
    assert_eq!(
        out.iter().map(|f| f.dst).collect::<Vec<_>>(),
        vec![OTHER_MAC]
    );
    run(&mut link, 5000);
    assert_eq!(
        reports(&ups(&mut link)),
        vec![AddressReport::Assigned(formed)]
    );
    // RFC 4862 5.5.4: deprecated when its preferred lifetime ends, invalid
    // when its valid lifetime does.
    run(&mut link, 3000 + 60_000);
    assert_eq!(
        reports(&ups(&mut link)),
        vec![AddressReport::Deprecated(formed)]
    );
    run(&mut link, 3000 + 10_000_000);
    assert_eq!(
        reports(&ups(&mut link)),
        vec![AddressReport::Invalid(formed)]
    );
}

#[test]
fn a_redirect_from_the_first_hop_teaches_the_better_hop() {
    let packets = pool(64);
    let mut link = redirected(packets);
    let local = link_local_address(interface_identifier(MAC));
    let remote = PREFIX | 0x99;
    request(
        &mut link,
        3003,
        vec![send(
            Address::V6(PEER6),
            bytes(packets, &ipv6(local, remote, 8, 1)),
        )],
    );
    let out = downs(&mut link);
    assert_eq!(out.len(), 1);
    assert_eq!(
        out[0].dst, PEER_MAC,
        "the target was learned from the redirect"
    );
}

#[test]
fn a_redirect_from_another_node_is_not_taken() {
    let packets = pool(64);
    let mut link = redirected(packets);
    let local = link_local_address(interface_identifier(MAC));
    let remote = PREFIX | 0x99;
    // A Redirect from a node that is not the first hop is not taken (RFC
    // 4861 8.1).
    let stranger = nd(
        0xfe80_0000_0000_0000_0000_0000_0000_0055,
        local,
        ndp::Header::Redirect {
            target: 0xfe80_0000_0000_0000_0000_0000_0000_0077,
            destination: remote,
        },
        &link_option(2, [2, 0, 0, 0, 0, 0x77]),
    );
    receive(
        &mut link,
        3004,
        vec![frame(packets, MAC, PEER_MAC, 0x86dd, &stranger)],
    );
    request(
        &mut link,
        3005,
        vec![send(
            Address::V6(0xfe80_0000_0000_0000_0000_0000_0000_0077),
            bytes(packets, &ipv6(local, remote, 8, 2)),
        )],
    );
    assert_eq!(
        solicitations(&downs(&mut link)).len(),
        1,
        "not learned: resolved by NS"
    );
}

/// A host that sent `remote` through the router, which then redirected it
/// to `PEER6` with the peer's link-layer address (RFC 4861 8.3).
fn redirected(packets: Packets) -> TestLink {
    let mut link = quiet(packets);
    let local = link_local_address(interface_identifier(MAC));
    let remote = PREFIX | 0x99;
    // IP sends `remote` through the router; the router is resolved.
    let header = ndp::Header::NeighborAdvertisement {
        router: true,
        solicited: true,
        overrides: true,
        target: ROUTER6,
    };
    request(
        &mut link,
        3000,
        vec![send(
            Address::V6(ROUTER6),
            bytes(packets, &ipv6(local, remote, 8, 0)),
        )],
    );
    receive(
        &mut link,
        3001,
        vec![frame(
            packets,
            MAC,
            OTHER_MAC,
            0x86dd,
            &nd(ROUTER6, local, header, &link_option(2, OTHER_MAC)),
        )],
    );
    let _ = downs(&mut link);
    // RFC 4861 8.3: a Redirect from the current first hop, with the
    // target's link-layer address.
    let redirect = ndp::Header::Redirect {
        target: PEER6,
        destination: remote,
    };
    let message = nd(ROUTER6, local, redirect, &link_option(2, PEER_MAC));
    receive(
        &mut link,
        3002,
        vec![frame(packets, MAC, OTHER_MAC, 0x86dd, &message)],
    );
    link
}

#[test]
fn a_full_link_says_so_and_leaves_its_inputs_with_the_feeder() {
    let packets = pool(64);
    let mut link = link_with(
        Config {
            dad_transmits: 0,
            ..config()
        },
        16,
        packets,
    );
    let _ = ups(&mut link);
    let datagram = ipv4(PEER4, LOCAL4, 40, 0);
    let frames: Vec<_> = (0..20)
        .map(|_| Up(frame(packets, MAC, PEER_MAC, 0x0800, &datagram)))
        .collect();
    let mut input = FromIter(frames.into_iter());
    let _ = SM::<Up<Frame<Heap>>>::step(&mut link, Time(0), &mut input);
    assert!(!Room::<Up<Frame<Heap>>>::room(&link));
    assert!(Holds::<Up<ToIp<Heap>>>::holds(&link));
    let left = input.0.count();
    assert!(
        left > 0,
        "the frames it had no room for stay with the feeder"
    );
    let taken = ups(&mut link).len();
    assert_eq!(taken + left, 20);
    assert!(Room::<Up<Frame<Heap>>>::room(&link));
}

#[test]
fn packets_go_back_to_the_pool() {
    let packets = pool(32);
    let before = packets.free();
    {
        let mut link = quiet(packets);
        for i in 0..10_u8 {
            receive(
                &mut link,
                3000,
                vec![frame(
                    packets,
                    [0xff; 6],
                    PEER_MAC,
                    0x0806,
                    &arp_packet(1, PEER_MAC, PEER4, [0; 6], LOCAL4),
                )],
            );
            request(
                &mut link,
                3000,
                vec![send(
                    Address::V4(PEER4),
                    bytes(packets, &ipv4(LOCAL4, PEER4, 40, i)),
                )],
            );
            drop(downs(&mut link));
        }
    }
    assert_eq!(packets.free(), before);
}

#[test]
fn many_neighbors_each_have_their_entry() {
    let packets = pool(64);
    let mut link = link_with(
        Config {
            dad_transmits: 0,
            ..config()
        },
        4096,
        packets,
    );
    let _ = ups(&mut link);
    for i in 0..1000_u32 {
        let address = LOCAL4 & 0xffff_0000 | (i + 10);
        let mac = [2, 0, 0, (i >> 8) as u8, i as u8, 9];
        receive(
            &mut link,
            1,
            vec![frame(
                packets,
                [0xff; 6],
                mac,
                0x0806,
                &arp_packet(1, mac, address, [0; 6], LOCAL4),
            )],
        );
        drop(downs(&mut link));
    }
    for i in (0..1000_u32).rev() {
        let address = LOCAL4 & 0xffff_0000 | (i + 10);
        request(
            &mut link,
            2,
            vec![send(
                Address::V4(address),
                bytes(packets, &ipv4(LOCAL4, address, 40, 0)),
            )],
        );
        let out = downs(&mut link);
        assert_eq!(out.len(), 1);
        assert_eq!(out[0].dst, [2, 0, 0, (i >> 8) as u8, i as u8, 9]);
    }
}

#[test]
fn the_wake_is_the_next_timer() {
    let packets = pool(16);
    let mut link = quiet(packets);
    request(
        &mut link,
        3000,
        vec![send(
            Address::V4(PEER4),
            bytes(packets, &ipv4(LOCAL4, PEER4, 40, 0)),
        )],
    );
    let _ = downs(&mut link);
    assert_eq!(Wake::wake(&link), Some(Time(4000)), "the request's retry");
}

#[test]
fn the_link_runs_on_fixed_memory() {
    type Small = crate::Fixed<Packets, 64, 64, 128, 8, 16>;
    let packets = pool(16);
    let config = Config {
        dad_transmits: 0,
        ..config()
    };
    let mut link = Link::<Small>::new(config, Small::pools(packets)).expect("valid");
    assert!(link.add_ipv4(LOCAL4));
    let ask = arp_packet(1, PEER_MAC, PEER4, [0; 6], LOCAL4);
    let mut input = FromIter(core::iter::once(Up(frame(
        packets, [0xff; 6], PEER_MAC, 0x0806, &ask,
    ))));
    let _ = SM::<Up<Frame<Heap>>>::step(&mut link, Time(2000), &mut input);
    let mut replies = Vec::new();
    while let Some(Down(f)) = Source::<Down<Frame<Heap>>>::next(&mut link) {
        if data(&f).0 == 0x0806 {
            replies.push(f);
        }
    }
    assert_eq!(replies.len(), 1);
    assert_eq!(arp_fields(&replies[0]), (2, MAC, LOCAL4, PEER_MAC, PEER4));
}

/// A link with `down` and `up` ring places.
fn link_rings(config: Config, down: usize, up: usize, packets: Packets) -> TestLink {
    let rows = 256;
    let pools = crate::Pools::<Heap> {
        rows: (0..rows).map(|_| Row::slot()).collect(),
        buckets: vec![None; rows],
        timers: vec![None; 2 * rows],
        down: (0..down).map(|_| None).collect(),
        up: (0..up).map(|_| None).collect(),
        packets,
    };
    let mut link = Link::new(config, pools).expect("valid configuration and memory");
    assert!(link.add_ipv4(LOCAL4));
    link
}

/// `quiet`, with `down` and `up` ring places and `queue` packets kept for
/// an address being resolved.
fn quiet_rings(packets: Packets, queue: u16, down: usize, up: usize) -> TestLink {
    let config = Config {
        dad_transmits: 0,
        router_solicitations_max: 1,
        queue_packets_max: queue,
        ..config()
    };
    let mut link = link_rings(config, down, up, packets);
    let _ = ups(&mut link);
    run(&mut link, 2000);
    let _ = downs(&mut link);
    link
}

const PEER6B: u128 = 0xfe80_0000_0000_0000_0000_0000_0000_0003;

/// IPv6 packets from a neighbor to the station, which IP leaves unpulled.
fn arrivals(packets: Packets, count: u8) -> Vec<Frame<Heap>> {
    let local = link_local_address(interface_identifier(MAC));
    (0..count)
        .map(|i| {
            frame(
                packets,
                MAC,
                PEER_MAC,
                0x86dd,
                &ipv6(PEER6, local, 8, 100 + i),
            )
        })
        .collect()
}

#[test]
fn address_unreachable_reports_wait_for_room_in_the_up_ring() {
    let packets = pool(64);
    let mut link = quiet_rings(packets, 3, 8, 4);
    let local = link_local_address(interface_identifier(MAC));
    let sends = (1..=3)
        .map(|i| {
            send(
                Address::V6(PEER6),
                bytes(packets, &ipv6(local, PEER6, 8, i)),
            )
        })
        .collect();
    request(&mut link, 3000, sends);
    let mut sent = solicitations(&downs(&mut link)).len();
    // IP pulls nothing: four packets fill the up ring.
    receive(&mut link, 3000, arrivals(packets, 4));
    assert!(!Room::<Up<Frame<Heap>>>::room(&link));
    for until in [4000, 5000, 6000] {
        run(&mut link, until);
        sent += solicitations(&downs(&mut link)).len();
    }
    assert_eq!(sent, 3, "MAX_MULTICAST_SOLICIT (RFC 4861 7.2.2)");
    // Resolution failed at 6000, and its three reports have no room: the
    // failure stays due, the link waits at its moment and takes nothing.
    assert_eq!(link.now(), 6000);
    assert_eq!(Wake::wake(&link), None);
    assert!(Holds::<Up<ToIp<Heap>>>::holds(&link));
    assert!(!Room::<Down<FromIp<Heap>>>::room(&link));
    // One place free is not room for three.
    assert!(Source::<Up<ToIp<Heap>>>::next(&mut link).is_some());
    run(&mut link, 6500);
    assert_eq!(Wake::wake(&link), None);
    let waiting = ups(&mut link);
    assert_eq!(waiting.len(), 3);
    assert!(
        waiting
            .iter()
            .all(|item| matches!(item, packets::ToIp::Packet(_)))
    );
    assert_eq!(Wake::wake(&link), Some(Time(6000)), "room: due again");
    run(&mut link, 7000);
    // "MUST return ICMP destination unreachable indications with code 3
    // ... for each packet queued" (RFC 4861 7.2.2): every one.
    let tags: Vec<u8> = ups(&mut link)
        .iter()
        .map(|item| match item {
            packets::ToIp::Unreachable(u) => {
                assert_eq!(u.next_hop, Address::V6(PEER6));
                u.packet.as_ref()[40]
            }
            _ => panic!("only unreachable reports"),
        })
        .collect();
    assert_eq!(tags, vec![1, 2, 3]);
}

#[test]
fn neighbor_solicitations_wait_for_room_in_the_down_ring() {
    let packets = pool(64);
    let mut link = quiet_rings(packets, 1, 3, 16);
    let local = link_local_address(interface_identifier(MAC));
    let to = |hop: u128| send(Address::V6(hop), bytes(packets, &ipv6(local, hop, 8, 0)));
    // The wire pulls nothing: two solicitations, and a place left.
    request(&mut link, 3000, vec![to(PEER6), to(PEER6B)]);
    run(&mut link, 4000);
    // Both retransmissions are due at 4000, and the ring has room for one.
    assert_eq!(link.now(), 4000);
    assert_eq!(Wake::wake(&link), None);
    assert!(!Room::<Down<FromIp<Heap>>>::room(&link));
    let targets =
        |out: &[Frame<Heap>]| -> Vec<u128> { solicitations(out).iter().map(|m| m.3).collect() };
    assert_eq!(targets(&downs(&mut link)), vec![PEER6, PEER6B, PEER6]);
    // Pulled: the one that waited goes out at once.
    assert_eq!(Wake::wake(&link), Some(Time(4000)));
    run(&mut link, 4000);
    assert_eq!(targets(&downs(&mut link)), vec![PEER6B]);
    // MAX_MULTICAST_SOLICIT each, then each neighbor's packet comes back
    // (RFC 4861 7.2.2).
    let mut sent = Vec::new();
    for until in [5000, 6000, 7000] {
        run(&mut link, until);
        sent.extend(targets(&downs(&mut link)));
    }
    assert_eq!(sent, vec![PEER6, PEER6B]);
    let hops: Vec<Address> = ups(&mut link)
        .iter()
        .map(|item| match item {
            packets::ToIp::Unreachable(u) => u.next_hop,
            _ => panic!("only unreachable reports"),
        })
        .collect();
    assert_eq!(hops, vec![Address::V6(PEER6), Address::V6(PEER6B)]);
}

#[test]
fn router_solicitations_wait_for_room_in_the_down_ring() {
    let packets = pool(64);
    let config = Config {
        dad_transmits: 0,
        queue_packets_max: 1,
        ..config()
    };
    let mut link = link_rings(config, 3, 16, packets);
    let local = link_local_address(interface_identifier(MAC));
    let _ = ups(&mut link);
    run(&mut link, 1000);
    let rs = |out: &[Frame<Heap>]| out.iter().filter(|f| nd_fields(f).0 == 133).count();
    let mut sent = rs(&downs(&mut link));
    assert_eq!(
        sent, 1,
        "within MAX_RTR_SOLICITATION_DELAY (RFC 4861 6.3.7)"
    );
    let Some(Time(due)) = Wake::wake(&link) else {
        panic!("the next solicitation is due");
    };
    // Two solicitations to neighbors, retransmitted just before the Router
    // Solicitation is due, fill the ring.
    let to = |hop: u128| send(Address::V6(hop), bytes(packets, &ipv6(local, hop, 8, 0)));
    request(&mut link, due - 1001, vec![to(PEER6), to(PEER6B)]);
    run(&mut link, due);
    assert_eq!(Wake::wake(&link), None);
    assert_eq!(rs(&downs(&mut link)), 0, "no room yet");
    run(&mut link, due);
    sent += rs(&downs(&mut link));
    assert_eq!(sent, 2, "it waited, and went once there was room");
    for until in [due + 1000, due + 2000, due + 3000, due + 5000] {
        run(&mut link, until);
        sent += rs(&downs(&mut link));
    }
    assert_eq!(sent, 3, "MAX_RTR_SOLICITATIONS (RFC 4861 6.3.7, 10)");
}

#[test]
fn a_router_advertisement_reads_its_options_as_the_up_ring_has_room() {
    let packets = pool(64);
    let mut link = quiet_rings(packets, 3, 8, 4);
    let mut options = link_option(1, OTHER_MAC);
    let prefixes: Vec<u128> = (1..=6).map(|i| PREFIX | (i << 64)).collect();
    for prefix in &prefixes {
        // Preferred for no time: each formed address is assigned and
        // deprecated at once (RFC 4862 5.5.3 d), 5.5.4).
        options.extend_from_slice(&prefix_option(*prefix, 10_000, 0));
    }
    options.extend_from_slice(&[5, 1, 0, 0, 0, 0, 0x05, 0x14]);
    receive(
        &mut link,
        3000,
        vec![router_advertisement(packets, &options, 1800)],
    );
    assert!(!Room::<Up<Frame<Heap>>>::room(&link));
    // A frame offered while the options wait stays with the feeder.
    let mut input = FromIter(arrivals(packets, 1).into_iter().map(Up));
    let _ = SM::<Up<Frame<Heap>>>::step(&mut link, Time(3000), &mut input);
    assert_eq!(input.0.count(), 1);
    let mut items = Vec::new();
    loop {
        let pulled = ups(&mut link);
        if pulled.is_empty() {
            break;
        }
        items.extend(pulled);
        run(&mut link, 3000);
    }
    let identifier = u128::from(u64::from_be_bytes(interface_identifier(MAC)));
    let expected: Vec<AddressReport> = prefixes
        .iter()
        .flat_map(|p| {
            [
                AddressReport::Assigned(p | identifier),
                AddressReport::Deprecated(p | identifier),
            ]
        })
        .collect();
    assert_eq!(reports(&items), expected);
    // RFC 4861 6.3.4: the new link parameters, once, after the options.
    assert!(matches!(
        items.last(),
        Some(packets::ToIp::Parameters(p)) if p.link_mtu == 1300 && p.cur_hop_limit == 32
    ));
    assert_eq!(items.len(), 13);
}

#[test]
fn an_address_report_waits_for_room_in_the_up_ring() {
    let packets = pool(64);
    let config = Config {
        router_solicitations_max: 1,
        ..config()
    };
    let mut link = link_rings(config, 8, 4, packets);
    let local = link_local_address(interface_identifier(MAC));
    // Tentative, so nothing reported yet; IP leaves four packets unpulled.
    receive(&mut link, 0, arrivals(packets, 4));
    run(&mut link, 5000);
    let out = downs(&mut link);
    assert!(
        out.iter()
            .any(|f| nd_fields(f) == (135, 0, solicited_node(local), local)),
        "the DAD solicitation (RFC 4862 5.4.2)"
    );
    // DAD is over, and the assignment's reports have no room.
    assert_eq!(Wake::wake(&link), None);
    assert_eq!(ups(&mut link).len(), 4);
    run(&mut link, 5000);
    assert_eq!(
        reports(&ups(&mut link)),
        vec![AddressReport::Assigned(local)]
    );
}

#[test]
fn a_frame_is_taken_only_when_addressed_to_the_station() {
    let packets = pool(32);
    let mut link = quiet(packets);
    let local = link_local_address(interface_identifier(MAC));
    let datagram = ipv6(PEER6, local, 8, 1);
    let to = |dst: [u8; 6]| frame(packets, dst, PEER_MAC, 0x86dd, &datagram);
    // IEEE 802.3 4.2.4.1.1: the station's individual address, the
    // broadcast address, and the group addresses it activated: all-nodes
    // and its address's solicited-node group (RFC 4861 7.2.1; RFC 2464 7).
    let taken = [
        MAC,
        [0xff; 6],
        multicast_mac(ALL_NODES),
        multicast_mac(solicited_node(local)),
    ];
    // Not another station's address, nor a group it did not activate.
    let other = [
        OTHER_MAC,
        multicast_mac(solicited_node(PEER6B | 0x00ab_cdef)),
        [0x01, 0x00, 0x5e, 0, 0, 1],
    ];
    for dst in taken {
        receive(&mut link, 3000, vec![to(dst)]);
        assert_eq!(ups(&mut link).len(), 1, "{dst:x?} is recognized");
    }
    for dst in other {
        receive(&mut link, 3000, vec![to(dst)]);
        assert!(ups(&mut link).is_empty(), "{dst:x?} is not recognized");
    }
}
