//! The link layer's IPv6 Neighbor Discovery alone (RFC 4861, RFC 4862
//! section 5.4): duplicate address detection, solicitations answered,
//! address resolution, Neighbor Unreachability Detection, Router
//! Solicitation and Advertisement, and the messages the codec refuses.
#![allow(missing_docs, clippy::pedantic, clippy::nursery)]

use fictionet_block::{Block, Boxed};
use fictionet_core::Address;
use fictionet_core::layer::{Arrival, Layer, Pulled, Sending, Takes};
use fictionet_interface_datagrams::SendRefusal;
use fictionet_interface_frames::Wire;
use fictionet_interface_packets::{
    Address4Request, AddressReport, AddressRequest, Frame, IpInput, LinkAnswer, LinkCall, ToIp,
};
use fictionet_layer_link::nd::{
    ALL_NODES, ALL_ROUTERS, DELAY_FIRST_PROBE_TIME_MS, IsRouter, Reach, solicited_node,
};
use fictionet_layer_link::{
    Arenas, Config, HEADER, Link, Medium, Memory, Owed, OwedUp, OwnState, OwnedLink, RouterLink,
    SendTo,
};
use std::alloc::Global;

/// A link on arrays of the default sizes.
fn made(medium: Medium, address: [u8; 6], seed: u64) -> Link<OwnedLink<Global>> {
    Link::new(
        &Config::DEFAULT,
        super::arenas(),
        medium,
        address,
        super::link_sources(seed),
        fictionet_layer_link::MTU,
    )
    .expect("the default layout")
}

const OURS: [u8; 6] = [2, 0, 0, 0, 0, 1];
const PEER: [u8; 6] = [2, 0, 0, 0, 0, 2];
const OTHER: [u8; 6] = [2, 0, 0, 0, 0, 3];
const ME: u128 = 0xfe80_0000_0000_0000_0000_0000_0000_0001;
const YOU: u128 = 0xfe80_0000_0000_0000_0000_0000_0000_0002;
const ROUTER: u128 = 0xfe80_0000_0000_0000_0000_0000_0000_00fe;

/// How many neighbours are INCOMPLETE, DELAY or PROBE.
fn active<M: Memory>(link: &Link<M>) -> usize {
    let cache = link.nd.cache.as_ref().iter();
    cache
        .filter(|n| n.address != 0 && !n.failed)
        .filter(|n| {
            matches!(
                n.entry.reach,
                Reach::Incomplete | Reach::Delay | Reach::Probe
            )
        })
        .count()
}

fn checksum(source: u128, destination: u128, message: &[u8]) -> u16 {
    let mut bytes = Vec::new();
    bytes.extend_from_slice(&source.to_be_bytes());
    bytes.extend_from_slice(&destination.to_be_bytes());
    bytes.extend_from_slice(&(message.len() as u32).to_be_bytes());
    bytes.extend_from_slice(&[0, 0, 0, 58]);
    bytes.extend_from_slice(message);
    if bytes.len() % 2 == 1 {
        bytes.push(0);
    }
    let mut sum: u32 = 0;
    for pair in bytes.chunks(2) {
        sum += u32::from(u16::from_be_bytes([pair[0], pair[1]]));
    }
    while sum > 0xffff {
        sum = (sum & 0xffff) + (sum >> 16);
    }
    !(sum as u16)
}

/// An Ethernet frame holding an IPv6 packet with the `ICMPv6` message
/// `message`, its checksum set.
fn icmp6(
    to: [u8; 6],
    from: [u8; 6],
    source: u128,
    destination: u128,
    hops: u8,
    message: &[u8],
) -> Vec<u8> {
    let mut m = message.to_vec();
    m[2] = 0;
    m[3] = 0;
    let sum = checksum(source, destination, &m);
    m[2..4].copy_from_slice(&sum.to_be_bytes());
    let mut f = Vec::new();
    f.extend_from_slice(&to);
    f.extend_from_slice(&from);
    f.extend_from_slice(&0x86ddu16.to_be_bytes());
    f.extend_from_slice(&[0x60, 0, 0, 0]);
    f.extend_from_slice(&(m.len() as u16).to_be_bytes());
    f.extend_from_slice(&[58, hops]);
    f.extend_from_slice(&source.to_be_bytes());
    f.extend_from_slice(&destination.to_be_bytes());
    f.extend_from_slice(&m);
    f
}

fn link_option(kind: u8, link: [u8; 6]) -> Vec<u8> {
    let mut o = vec![kind, 1];
    o.extend_from_slice(&link);
    o
}

fn ns(target: u128, slla: Option<[u8; 6]>) -> Vec<u8> {
    let mut m = vec![135, 0, 0, 0, 0, 0, 0, 0];
    m.extend_from_slice(&target.to_be_bytes());
    if let Some(l) = slla {
        m.extend(link_option(1, l));
    }
    m
}

fn na(
    router: bool,
    solicited: bool,
    overrides: bool,
    target: u128,
    tlla: Option<[u8; 6]>,
) -> Vec<u8> {
    let flags = (u8::from(router) << 7) | (u8::from(solicited) << 6) | (u8::from(overrides) << 5);
    let mut m = vec![136, 0, 0, 0, flags, 0, 0, 0];
    m.extend_from_slice(&target.to_be_bytes());
    if let Some(l) = tlla {
        m.extend(link_option(2, l));
    }
    m
}

fn ra(
    hops: u8,
    lifetime: u16,
    reachable: u32,
    retrans: u32,
    slla: Option<[u8; 6]>,
    mtu: Option<u32>,
) -> Vec<u8> {
    let mut m = vec![134, 0, 0, 0, hops, 0];
    m.extend_from_slice(&lifetime.to_be_bytes());
    m.extend_from_slice(&reachable.to_be_bytes());
    m.extend_from_slice(&retrans.to_be_bytes());
    if let Some(l) = slla {
        m.extend(link_option(1, l));
    }
    if let Some(v) = mtu {
        m.extend_from_slice(&[5, 1, 0, 0]);
        m.extend_from_slice(&v.to_be_bytes());
    }
    m
}

/// What a frame the link sent says.
#[derive(Debug, PartialEq, Eq)]
struct Sent {
    to: [u8; 6],
    source: u128,
    destination: u128,
    kind: u8,
    flags: u8,
    target: Option<u128>,
    option: Option<(u8, [u8; 6])>,
}

fn read(f: &[u8]) -> Sent {
    assert_eq!(&f[6..12], &OURS, "from this interface");
    assert_eq!(&f[12..14], &[0x86, 0xdd]);
    let p = &f[HEADER..];
    assert_eq!(p[0] >> 4, 6);
    assert_eq!(p[6], 58);
    assert_eq!(p[7], 255, "RFC 4861: Hop Limit 255");
    let len = usize::from(u16::from_be_bytes([p[4], p[5]]));
    assert_eq!(p.len(), 40 + len, "no padding behind a long enough packet");
    let source = u128::from_be_bytes(p[8..24].try_into().unwrap());
    let destination = u128::from_be_bytes(p[24..40].try_into().unwrap());
    let m = &p[40..];
    assert_eq!(checksum(source, destination, m), 0, "a correct checksum");
    assert_eq!(m[1], 0, "code 0");
    let fixed = if m[0] == 133 { 8 } else { 24 };
    let target = if fixed == 24 {
        Some(u128::from_be_bytes(m[8..24].try_into().unwrap()))
    } else {
        None
    };
    let option = if m.len() > fixed {
        assert_eq!(m.len(), fixed + 8);
        Some((m[fixed], m[fixed + 2..fixed + 8].try_into().unwrap()))
    } else {
        None
    };
    Sent {
        to: f[0..6].try_into().unwrap(),
        source,
        destination,
        kind: m[0],
        flags: m[4],
        target,
        option,
    }
}

fn install<M: Memory>(l: &mut Link<M>, address: u128) {
    l.request(
        0,
        AddressRequest::Install {
            address,
            anycast: false,
            preferred_lifetime: None,
            valid_lifetime: None,
        },
    );
}

fn drain<M: Memory>(l: &mut Link<M>, now: u64) -> Vec<Vec<u8>> {
    let mut frames = Vec::new();
    while let Some(h) = l.prepare(now) {
        let mut out = vec![0xaa; h.len];
        l.emit(now, &mut out);
        frames.push(out);
    }
    frames
}

fn hop(address: u128) -> Frame<u32> {
    Frame {
        next_hop: Address::V6(address.to_be_bytes()),
        bytes: 40,
        tos: 0,
    }
}

fn group_mac(group: u128) -> [u8; 6] {
    let g = group.to_be_bytes();
    [0x33, 0x33, g[12], g[13], g[14], g[15]]
}

/// Every Neighbor Discovery frame other than Router Solicitations.
fn not_rs(frames: Vec<Vec<u8>>) -> Vec<Sent> {
    frames
        .iter()
        .map(|f| read(f))
        .filter(|s| s.kind != 133)
        .collect()
}

/// A link whose address `ME` passed its test, at time 2000.
fn assigned() -> Link<OwnedLink<Global>> {
    let mut l = made(Medium::Ethernet, OURS, 7);
    install(&mut l, ME);
    drain(&mut l, 0);
    drain(&mut l, 1000);
    drain(&mut l, 2000);
    assert!(l.nd.own_in(ME, OwnState::Assigned));
    l
}

#[test]
fn learning_a_new_link_retargets_an_already_queued_advertisement() {
    let destination = 0x2001_0db8_0000_0000_0000_0000_0000_0009;
    let solicitation = icmp6(OURS, PEER, YOU, ME, 255, &ns(ME, Some(PEER)));
    for (source, link, update) in [
        (YOU, OTHER, ns(ME, Some(OTHER))),
        (YOU, OTHER, na(false, true, true, YOU, Some(OTHER))),
        (YOU, OTHER, ra(64, 1800, 0, 0, Some(OTHER), None)),
        (ROUTER, PEER, redirect(YOU, destination, Some(OTHER))),
    ] {
        let mut l = assigned();
        send_through_router(&mut l, destination);
        l.arrive(
            2101,
            Wire {
                bytes: &solicitation,
            },
        );
        let Owed::Nd(before) = l.owed[l.owed_start] else {
            panic!("expected the queued neighbor advertisement");
        };
        assert_eq!((before.destination, before.to), (YOU, PEER));

        let frame = icmp6(OURS, link, source, ME, 255, &update);
        l.arrive(2102, Wire { bytes: &frame });
        assert_eq!(l.nd.resolved(YOU), Some(OTHER), "message {}", update[0]);
        let Owed::Nd(after) = l.owed[l.owed_start] else {
            panic!("expected the queued neighbor advertisement");
        };
        assert_eq!((after.destination, after.to), (YOU, OTHER));
    }
}

#[test]
fn a_new_address_is_tested_then_assigned() {
    let mut l = made(Medium::Ethernet, OURS, 7);
    let generation = l.nd.generation;
    install(&mut l, ME);
    assert!(l.nd.own_in(ME, OwnState::Tentative));
    let sent = not_rs(drain(&mut l, 0));
    assert_eq!(sent.len(), 1);
    let nonce = sent[0].option.map(|(kind, _)| kind);
    assert_eq!(
        sent,
        vec![Sent {
            to: group_mac(solicited_node(ME)),
            source: 0,
            destination: solicited_node(ME),
            kind: 135,
            flags: 0,
            target: Some(ME),
            option: sent[0].option,
        }],
        "RFC 4862 5.4.2: from the unspecified address to the solicited-node group, no SLLA"
    );
    assert_eq!(nonce, Some(14), "RFC 7527 4.1: with a nonce");
    assert!(not_rs(drain(&mut l, 999)).is_empty());
    assert!(l.nd.own_in(ME, OwnState::Tentative));
    drain(&mut l, 1000);
    assert!(
        l.nd.own_in(ME, OwnState::Assigned),
        "RFC 4862 5.4: unique RetransTimer after the last solicitation"
    );
    assert!(l.nd.generation > generation);
}

#[test]
fn a_refused_solicitation_is_not_counted_and_goes_again_a_retrans_timer_later() {
    let mut l = made(Medium::Ethernet, OURS, 7);
    install(&mut l, ME);
    assert!(l.prepare(0).is_some(), "the test's solicitation is ready");
    l.unsent(0, SendRefusal::LocalNetwork);
    assert!(
        l.nd.own_in(ME, OwnState::Tentative),
        "RFC 4862 5.4.2: an address is assigned only after its solicitations were sent"
    );
    assert!(
        not_rs(drain(&mut l, 999)).is_empty(),
        "not again before RetransTimer"
    );
    assert!(
        l.nd.own_in(ME, OwnState::Tentative),
        "the refused solicitation did not count as sent"
    );
    let sent = not_rs(drain(&mut l, 1000));
    assert_eq!(sent.len(), 1);
    assert_eq!(sent[0].target, Some(ME));
    assert_eq!(sent[0].source, 0);
    assert!(l.nd.own_in(ME, OwnState::Tentative));
    assert!(not_rs(drain(&mut l, 1999)).is_empty());
    assert!(l.nd.own_in(ME, OwnState::Tentative));
    drain(&mut l, 2000);
    assert!(
        l.nd.own_in(ME, OwnState::Assigned),
        "assigned RetransTimer after the solicitation actually sent"
    );
}

#[test]
fn an_advertisement_for_a_tentative_address_makes_it_a_duplicate() {
    let mut l = made(Medium::Ethernet, OURS, 7);
    install(&mut l, ME);
    drain(&mut l, 0);
    let f = icmp6(
        group_mac(ALL_NODES),
        PEER,
        YOU,
        ALL_NODES,
        255,
        &na(false, false, true, ME, Some(PEER)),
    );
    assert!(matches!(l.arrive(10, Wire { bytes: &f }), Arrival::Done));
    assert!(l.nd.own_in(ME, OwnState::Duplicate));
    drain(&mut l, 5000);
    assert!(
        l.nd.own_in(ME, OwnState::Duplicate),
        "RFC 4862 5.4.5: never assigned"
    );
}

fn testing<M: Memory>(mut link: Link<M>) -> Link<M> {
    install(&mut link, ME);
    drain(&mut link, 0);
    assert_eq!(link.report(ME), None);
    link
}

#[test]
fn duplicate_advertised_to_all_routers() {
    let mut link = testing(made_router());
    let frame = icmp6(
        group_mac(ALL_ROUTERS),
        PEER,
        ME,
        ALL_ROUTERS,
        255,
        &na(false, false, true, ME, Some(PEER)),
    );
    assert!(matches!(
        link.arrive(10, Wire { bytes: &frame }),
        Arrival::Done
    ));
    let duplicate = Some(AddressReport::Duplicate {
        address: ME,
        ipv6_disabled: false,
    });
    assert_eq!(link.report(ME), duplicate);
    assert!(not_rs(drain(&mut link, 5000)).is_empty());
    assert_eq!(link.report(ME), duplicate);
}

fn ignored_during_test<M: Memory>(mut link: Link<M>, frames: &[Vec<u8>]) {
    let before = link.parameters();
    for frame in frames {
        assert!(matches!(
            link.arrive(10, Wire { bytes: frame }),
            Arrival::Done
        ));
        assert_eq!(link.report(ME), None);
        assert_eq!(link.parameters(), before);
        assert!(drain(&mut link, 10).is_empty());
    }
    drain(&mut link, 1000);
    assert_eq!(link.report(ME), Some(AddressReport::Assigned(ME)));
}

/// RFC 4862 section 5.4 explicitly includes a solicitation or advertisement
/// with the tentative address as both destination and target in the discard.
#[test]
fn a_tentative_unicast_destination_does_not_receive_discovery() {
    let frames = [
        icmp6(
            OURS,
            PEER,
            ME,
            ME,
            255,
            &na(false, false, true, ME, Some(PEER)),
        ),
        icmp6(OURS, PEER, YOU, ME, 255, &ns(ME, Some(PEER))),
        icmp6(OURS, PEER, 0, ME, 255, &ns(ME, None)),
        icmp6(
            OURS,
            PEER,
            YOU,
            ME,
            255,
            &ra(42, 600, 0, 0, Some(PEER), None),
        ),
    ];
    ignored_during_test(testing(made(Medium::Ethernet, OURS, 7)), &frames);
    ignored_during_test(testing(made_router()), &frames);
}

#[test]
fn all_routers_does_not_bypass_neighbor_validation_or_reach_hosts() {
    let to = group_mac(ALL_ROUTERS);
    let advertised = na(false, false, true, ME, Some(PEER));
    let mut bad_sum = icmp6(to, PEER, ME, ALL_ROUTERS, 255, &advertised);
    bad_sum[HEADER + 40 + 2] ^= 1;
    ignored_during_test(
        testing(made_router()),
        &[
            bad_sum,
            icmp6(to, PEER, ME, ALL_ROUTERS, 254, &advertised),
            icmp6(
                to,
                PEER,
                ME,
                ALL_ROUTERS,
                255,
                &na(false, true, true, ME, Some(PEER)),
            ),
            icmp6(to, PEER, YOU, ALL_ROUTERS, 255, &ns(ME, Some(PEER))),
            icmp6(to, PEER, 0, ALL_ROUTERS, 255, &ns(ME, None)),
        ],
    );
    ignored_during_test(
        testing(made(Medium::Ethernet, OURS, 7)),
        &[icmp6(to, PEER, ME, ALL_ROUTERS, 255, &advertised)],
    );
}

#[test]
fn a_solicitation_from_the_unspecified_address_for_a_tentative_address_makes_it_a_duplicate() {
    let mut l = made(Medium::Ethernet, OURS, 7);
    install(&mut l, ME);
    drain(&mut l, 0);
    let g = solicited_node(ME);
    let f = icmp6(group_mac(g), PEER, 0, g, 255, &ns(ME, None));
    l.arrive(10, Wire { bytes: &f });
    assert!(l.nd.own_in(ME, OwnState::Duplicate));
    assert!(not_rs(drain(&mut l, 10)).is_empty(), "never answered");
}

/// A duplicate address detection probe for `target` carrying a Nonce option
/// with six-octet body `nonce` (RFC 7527 section 4.1).
fn probe(target: u128, nonce: [u8; 6]) -> Vec<u8> {
    let mut m = ns(target, None);
    m.extend_from_slice(&[14, 1]);
    m.extend_from_slice(&nonce);
    m
}

/// A duplicate address detection probe carries a six-octet Nonce option; a
/// looped-back probe carrying our nonce after a probe was sent is ignored,
/// while a probe with another nonce, a longer nonce body, no nonce, or a
/// match before any probe was sent marks the address duplicate.
#[test]
fn a_probe_with_our_nonce_is_our_own_and_another_is_a_duplicate() {
    let g = solicited_node(ME);
    let mut l = made(Medium::Ethernet, OURS, 7);
    l.nd.dad_transmits = 2;
    install(&mut l, ME);
    let sent = drain(&mut l, 0);
    let ours = sent
        .iter()
        .find(|f| read(f).kind == 135)
        .expect("the probe")
        .clone();
    let (kind, nonce) = read(&ours)
        .option
        .expect("RFC 7527 4.1: the probe carries a nonce");
    assert_eq!(kind, 14);
    assert_ne!(nonce, [0; 6]);
    l.arrive(10, Wire { bytes: &ours });
    assert!(
        l.nd.own_in(ME, OwnState::Tentative),
        "our own probe looped back"
    );
    let sent = not_rs(drain(&mut l, 1000));
    assert_eq!(sent.len(), 1);
    assert_eq!(sent[0].option, Some((kind, nonce)));
    assert!(l.nd.own_in(ME, OwnState::Tentative));
    assert!(not_rs(drain(&mut l, 2000)).is_empty());
    assert!(l.nd.own_in(ME, OwnState::Assigned));

    // Another node's nonce makes the address duplicate.
    let mut l = made(Medium::Ethernet, OURS, 7);
    install(&mut l, ME);
    drain(&mut l, 0);
    let mut other = nonce;
    other[5] ^= 1;
    let f = icmp6(group_mac(g), PEER, 0, g, 255, &probe(ME, other));
    l.arrive(10, Wire { bytes: &f });
    assert!(l.nd.own_in(ME, OwnState::Duplicate), "another node's probe");

    // A matching nonce arriving before we have sent any probe is not loopback.
    let mut l = made(Medium::Ethernet, OURS, 7);
    install(&mut l, ME);
    l.arrive(0, Wire { bytes: &ours });
    assert!(
        l.nd.own_in(ME, OwnState::Duplicate),
        "pre-send match is not loopback"
    );

    // A longer Nonce option (14 octets, length unit 2, RFC 3971 section 5.3.2)
    // is accepted by the parser and treated as non-matching for loopback.
    let mut l = made(Medium::Ethernet, OURS, 7);
    install(&mut l, ME);
    drain(&mut l, 0);
    let mut long_ns = ns(ME, None);
    long_ns.extend_from_slice(&[14, 2]);
    long_ns.extend_from_slice(&nonce);
    long_ns.extend_from_slice(&[0; 8]);
    let f = icmp6(group_mac(g), PEER, 0, g, 255, &long_ns);
    l.arrive(10, Wire { bytes: &f });
    assert!(
        l.nd.own_in(ME, OwnState::Duplicate),
        "longer Nonce option is not silently discarded as malformed"
    );
}

/// Without a nonce (as when the nonce stream is exhausted), the DAD probe
/// omits the Nonce option, any unspecified-source probe marks the address
/// duplicate (conservative DAD without nonce-based suppression), and an
/// uncontested address still finishes DAD and becomes assigned.
#[test]
fn absent_nonce_runs_conservative_dad_without_loopback_suppression() {
    let mut l = made(Medium::Ethernet, OURS, 7);
    install(&mut l, ME);
    let place = l.nd.own_place(ME);
    l.nd.own[place].nonce = 0;

    let sent = drain(&mut l, 0);
    let probe_frame = sent
        .iter()
        .find(|f| read(f).kind == 135)
        .expect("the probe")
        .clone();
    assert_eq!(
        read(&probe_frame).option,
        None,
        "absent nonce omits the Nonce option on the wire"
    );

    // Without interference, the conservative DAD test finishes and assigns.
    drain(&mut l, 1000);
    assert!(l.nd.own_in(ME, OwnState::Assigned));

    // Looping back an un-nonced probe marks the address duplicate (no
    // constant-nonce suppression).
    let mut l = made(Medium::Ethernet, OURS, 7);
    install(&mut l, ME);
    let place = l.nd.own_place(ME);
    l.nd.own[place].nonce = 0;
    let sent = drain(&mut l, 0);
    let probe_frame = sent
        .iter()
        .find(|f| read(f).kind == 135)
        .expect("the probe")
        .clone();
    l.arrive(
        10,
        Wire {
            bytes: &probe_frame,
        },
    );
    assert!(
        l.nd.own_in(ME, OwnState::Duplicate),
        "absent nonce never suppresses loopback"
    );
}

#[test]
fn a_solicitation_for_a_tentative_address_from_a_unicast_source_is_not_answered() {
    let mut l = made(Medium::Ethernet, OURS, 7);
    install(&mut l, ME);
    drain(&mut l, 0);
    let g = solicited_node(ME);
    let f = icmp6(group_mac(g), PEER, YOU, g, 255, &ns(ME, Some(PEER)));
    l.arrive(10, Wire { bytes: &f });
    assert!(
        l.nd.own_in(ME, OwnState::Tentative),
        "RFC 4862 5.4.3: address resolution, ignored"
    );
    assert!(not_rs(drain(&mut l, 10)).is_empty());
    assert_eq!(l.nd.entry(YOU), None, "and nothing learned");
}

#[test]
fn a_solicitation_is_answered_and_its_source_learned_stale() {
    let mut l = assigned();
    let g = solicited_node(ME);
    let f = icmp6(group_mac(g), PEER, YOU, g, 255, &ns(ME, Some(PEER)));
    assert!(
        matches!(l.arrive(3000, Wire { bytes: &f }), Arrival::Done),
        "not handed up"
    );
    let en =
        l.nd.entry(YOU)
            .expect("RFC 4861 7.2.3: an entry for the source");
    assert_eq!(
        (en.reach, en.link, en.router),
        (Reach::Stale, PEER, IsRouter::No)
    );
    let sent = not_rs(drain(&mut l, 3000));
    assert_eq!(
        sent,
        vec![Sent {
            to: PEER,
            source: ME,
            destination: YOU,
            kind: 136,
            flags: 0x60,
            target: Some(ME),
            option: Some((2, OURS)),
        }],
        "RFC 4861 7.2.4: solicited, override, with the target's link-layer address"
    );
}

#[test]
fn a_solicitation_from_the_unspecified_address_is_answered_to_all_nodes() {
    let mut l = assigned();
    let g = solicited_node(ME);
    let f = icmp6(group_mac(g), PEER, 0, g, 255, &ns(ME, None));
    l.arrive(3000, Wire { bytes: &f });
    let sent = not_rs(drain(&mut l, 3000));
    assert_eq!(sent.len(), 1);
    assert_eq!(
        (sent[0].to, sent[0].destination, sent[0].flags),
        (group_mac(ALL_NODES), ALL_NODES, 0x20),
        "RFC 4861 7.2.4: Solicited clear, multicast to all-nodes"
    );
    assert_eq!(l.nd.entry(0), None);
}

#[test]
fn messages_the_codec_refuses_change_nothing() {
    let mut l = assigned();
    let g = solicited_node(ME);
    let low = icmp6(group_mac(g), PEER, YOU, g, 254, &ns(ME, Some(PEER)));
    assert!(matches!(
        l.arrive(3000, Wire { bytes: &low }),
        Arrival::Done
    ));
    let mut bad = icmp6(group_mac(g), PEER, YOU, g, 255, &ns(ME, Some(PEER)));
    let at = HEADER + 40 + 2;
    bad[at] ^= 1;
    l.arrive(3000, Wire { bytes: &bad });
    let other = icmp6(group_mac(g), PEER, YOU, g, 255, &ns(YOU, Some(PEER)));
    l.arrive(3000, Wire { bytes: &other });
    assert_eq!(l.nd.entry(YOU), None, "RFC 4861 7.1.1: silently discarded");
    assert!(not_rs(drain(&mut l, 3000)).is_empty());
}

#[test]
fn other_ipv6_packets_go_up() {
    let mut l = assigned();
    let mut f = icmp6(OURS, PEER, YOU, ME, 64, &[128, 0, 0, 0, 0, 1, 0, 1]);
    match l.arrive(3000, Wire { bytes: &f }) {
        Arrival::Up(r) => {
            assert!(matches!(
                r,
                ToIp::Packet(IpInput::Ipv6 { bytes, .. }) if bytes == &f[HEADER..]
            ))
        }
        _ => panic!("an echo request goes up to IP"),
    }
    f[HEADER + 6] = 6;
    assert!(matches!(l.arrive(3000, Wire { bytes: &f }), Arrival::Up(_)));
}

/// `f`, an `icmp6` frame, with a Hop-by-Hop Options header holding the one
/// option `kind` with four octets of data put in front of its message.
fn behind_hop_by_hop(f: &[u8], kind: u8) -> Vec<u8> {
    let p = HEADER;
    let mut g = f[..p + 40].to_vec();
    let size = u16::from_be_bytes([g[p + 4], g[p + 5]]) + 8;
    g[p + 4..p + 6].copy_from_slice(&size.to_be_bytes());
    g[p + 6] = 0;
    g.extend_from_slice(&[58, 0, kind, 4, 0, 0, 0, 0]);
    g.extend_from_slice(&f[p + 40..]);
    g
}

#[test]
fn a_solicitation_behind_an_option_to_skip_is_answered() {
    let mut l = assigned();
    let g = solicited_node(ME);
    let f = icmp6(group_mac(g), PEER, YOU, g, 255, &ns(ME, Some(PEER)));
    let f = behind_hop_by_hop(&f, 0x1e);
    assert!(matches!(l.arrive(3000, Wire { bytes: &f }), Arrival::Done));
    assert_eq!(
        not_rs(drain(&mut l, 3000)).len(),
        1,
        "RFC 8200 4.2: 00 - skip over this option and continue processing the header"
    );
}

#[test]
fn a_solicitation_behind_an_option_to_discard_goes_to_ip() {
    for kind in [0x41, 0x81, 0xc1] {
        let mut l = assigned();
        let g = solicited_node(ME);
        let f = icmp6(group_mac(g), PEER, YOU, g, 255, &ns(ME, Some(PEER)));
        let f = behind_hop_by_hop(&f, kind);
        assert!(
            matches!(l.arrive(3000, Wire { bytes: &f }), Arrival::Up(_)),
            "IP discards it and sends the Parameter Problem RFC 8200 4.2 asks for"
        );
        assert_eq!(l.nd.entry(YOU), None, "RFC 8200 4.2: discard the packet");
        assert!(not_rs(drain(&mut l, 3000)).is_empty(), "and no answer");
    }
}

#[test]
fn an_unresolved_neighbour_is_solicited_then_reached() {
    let mut l = assigned();
    assert!(matches!(l.header(&hop(YOU)), Sending::Later));
    l.want(3000, &hop(YOU));
    let sent = not_rs(drain(&mut l, 3000));
    assert_eq!(
        sent,
        vec![Sent {
            to: group_mac(solicited_node(YOU)),
            source: ME,
            destination: solicited_node(YOU),
            kind: 135,
            flags: 0,
            target: Some(YOU),
            option: Some((1, OURS)),
        }],
        "RFC 4861 7.2.2: to the solicited-node group, with the source link-layer address"
    );
    assert_eq!(l.nd.entry(YOU).map(|e| e.reach), Some(Reach::Incomplete));
    l.want(3500, &hop(YOU));
    assert!(
        not_rs(drain(&mut l, 3500)).is_empty(),
        "at most one per RetransTimer"
    );
    let f = icmp6(
        OURS,
        PEER,
        YOU,
        ME,
        255,
        &na(false, true, true, YOU, Some(PEER)),
    );
    l.arrive(3600, Wire { bytes: &f });
    let en = l.nd.entry(YOU).expect("an entry");
    assert_eq!((en.reach, en.link), (Reach::Reachable, PEER));
    let Sending::Now(h) = l.header(&hop(YOU)) else {
        panic!("resolved")
    };
    assert_eq!(h.len, HEADER);
    let mut out = vec![0; HEADER + 40];
    l.wrap(3600, &hop(YOU), &mut out);
    assert_eq!(&out[..6], &PEER);
    assert_eq!(&out[12..14], &[0x86, 0xdd]);
}

/// A solicitation from a source the Neighbor Cache does not hold, without
/// its Source Link-Layer Address, starts no address resolution and is not
/// answered (Linux `ndisc_recv_ns` answers through a neighbour entry); one
/// with the option is answered at that address.
#[test]
fn a_solicitation_without_a_link_address_starts_no_resolution() {
    let mut l = assigned();
    for offset in 0..32u128 {
        let address = YOU + offset;
        let solicitation = icmp6(OURS, PEER, address, ME, 255, &ns(ME, None));
        assert!(matches!(
            l.arrive(
                3000,
                Wire {
                    bytes: &solicitation
                }
            ),
            Arrival::Done
        ));
        assert_eq!(l.nd.entry(address), None, "no entry for {address:x}");
    }
    assert_eq!(l.owed_len, 0, "no answer owed");
    assert!(not_rs(drain(&mut l, 3000)).is_empty(), "nothing sent");
    let solicitation = icmp6(OURS, OTHER, YOU, ME, 255, &ns(ME, Some(OTHER)));
    l.arrive(
        3100,
        Wire {
            bytes: &solicitation,
        },
    );
    let sent = not_rs(drain(&mut l, 3100));
    assert_eq!(sent.len(), 1);
    assert_eq!(
        (sent[0].kind, sent[0].to, sent[0].destination),
        (136, OTHER, YOU)
    );
}

/// Solicitations from ever new sources with their link addresses, as many
/// as the cache holds and more, take only empty or STALE places, never the
/// entry of a router on the Default Router List.
#[test]
fn spoofed_solicitations_keep_the_routers_entry() {
    let mut l = assigned();
    let f = icmp6(
        group_mac(ALL_NODES),
        PEER,
        ROUTER,
        ALL_NODES,
        255,
        &ra(64, 1800, 0, 0, Some(PEER), None),
    );
    l.arrive(2500, Wire { bytes: &f });
    assert_eq!(l.nd.entry(ROUTER).map(|e| e.reach), Some(Reach::Stale));
    for offset in 0..32u128 {
        let source = 0xfe80_0000_0000_0000_0000_0000_0001_0000 | offset;
        let f = icmp6(OURS, OTHER, source, ME, 255, &ns(ME, Some(OTHER)));
        l.arrive(3000 + offset as u64, Wire { bytes: &f });
        drain(&mut l, 3000 + offset as u64);
        assert_eq!(
            l.nd.entry(ROUTER).map(|e| (e.reach, e.link)),
            Some((Reach::Stale, PEER)),
            "the router's entry is kept"
        );
    }
}

/// Sends take every place. A router takes the place of a neighbour's lookup and
/// is asked for at once: RFC 4861 section 7.3.3 spaces the solicitations "on a
/// per-neighbor basis".
#[test]
fn a_router_is_looked_up_while_all_places_have_a_lookup() {
    let mut l = assigned();
    let f = icmp6(
        group_mac(ALL_NODES),
        PEER,
        ROUTER,
        ALL_NODES,
        255,
        &ra(64, 1800, 0, 0, None, None),
    );
    l.arrive(2500, Wire { bytes: &f });
    assert!(l.nd.is_router(ROUTER));
    for offset in 0..16u128 {
        l.want(3000, &hop(YOU + offset));
    }
    assert_eq!(active(&l), l.nd.cache_len());
    drain(&mut l, 3000);
    l.want(3010, &hop(ROUTER));
    assert_eq!(l.nd.entry(ROUTER).map(|e| e.reach), Some(Reach::Incomplete));
    assert_eq!(solicited(drain(&mut l, 3010)), vec![ROUTER]);
}

#[test]
fn a_router_in_a_full_cache_evicts_the_oldest_incomplete_neighbour() {
    let mut l = assigned();
    let advertisement = icmp6(
        group_mac(ALL_NODES),
        PEER,
        ROUTER,
        ALL_NODES,
        255,
        &ra(64, 1800, 0, 0, None, None),
    );
    l.arrive(
        2500,
        Wire {
            bytes: &advertisement,
        },
    );
    assert!(l.nd.is_router(ROUTER));
    pull_all(&mut l, 2500);

    for address in [YOU + 16, YOU + 17] {
        l.want(2700, &hop(address));
        drain(&mut l, 2700);
        let reply = icmp6(
            OURS,
            PEER,
            address,
            ME,
            255,
            &na(false, true, true, address, Some(PEER)),
        );
        l.arrive(2800, Wire { bytes: &reply });
        assert_eq!(l.nd.entry(address).map(|e| e.reach), Some(Reach::Reachable));
    }
    for offset in 0..6 {
        l.want(3000 + offset, &hop(YOU + u128::from(offset)));
    }
    assert_eq!(l.nd.first_empty(), l.nd.cache_len());
    assert_eq!(l.nd.entry(YOU).map(|e| e.reach), Some(Reach::Incomplete));

    l.owed_up.fill(OwedUp::Address(AddressReport::Assigned(ME)));
    l.owed_up_len = l.owed_up.len();
    let refresh = icmp6(
        group_mac(ALL_NODES),
        PEER,
        ROUTER,
        ALL_NODES,
        255,
        &ra(64, 1800, 0, 0, Some(PEER), None),
    );
    l.arrive(3009, Wire { bytes: &refresh });
    let router =
        l.nd.routers
            .iter()
            .find(|router| router.address == ROUTER)
            .unwrap();
    assert_eq!(router.since, 3009);
    assert_eq!(l.nd.entry(ROUTER), None);
    assert_eq!(l.nd.entry(YOU).map(|e| e.reach), Some(Reach::Incomplete));
    assert_eq!(
        pull_all(&mut l, 3009),
        vec![format!("assigned:{ME:x}"); l.owed_up.len()]
    );

    l.want(3010, &hop(ROUTER));
    assert_eq!(l.nd.entry(YOU), None);
    assert_eq!(
        l.nd.entry(YOU + 16).map(|e| e.reach),
        Some(Reach::Reachable)
    );
    assert_eq!(l.nd.entry(ROUTER).map(|e| e.reach), Some(Reach::Incomplete));
    assert!(matches!(
        l.pull(3010),
        Pulled::Up(ToIp::Unreachable(report))
            if report.next_hop == Address::v6(YOU)
                && matches!(
                    report.reason,
                    fictionet_interface_packets::UnreachableReason::PlaceNeeded
                )
    ));
    assert!(matches!(l.pull(3010), Pulled::Nothing));
    assert!(solicited(drain(&mut l, 3010)).contains(&ROUTER));
}

/// Every place is REACHABLE. A send to a new neighbour takes one of them (RFC
/// 4861 section 7.2.2), and only one.
#[test]
fn a_send_takes_one_reachable_place_when_the_cache_is_full() {
    let mut l = assigned();
    for offset in 0..l.nd.cache_len() {
        let address = YOU + offset as u128;
        l.want(3000, &hop(address));
        assert!(solicited(drain(&mut l, 3000)).contains(&address));
        let reply = icmp6(
            OURS,
            PEER,
            address,
            ME,
            255,
            &na(false, true, true, address, Some(PEER)),
        );
        l.arrive(3000, Wire { bytes: &reply });
        assert_eq!(l.nd.entry(address).map(|e| e.reach), Some(Reach::Reachable));
    }

    let next = YOU + l.nd.cache_len() as u128;
    l.want(3001, &hop(next));
    assert_eq!(l.nd.entry(next).map(|e| e.reach), Some(Reach::Incomplete));
    assert_eq!(l.nd.entry(YOU), None);
    assert_eq!(solicited(drain(&mut l, 3001)), vec![next]);
    for offset in 1..l.nd.cache_len() {
        assert_eq!(
            l.nd.entry(YOU + offset as u128).map(|e| e.reach),
            Some(Reach::Reachable)
        );
    }
}

/// Seven REACHABLE neighbours and one place left: two sends to two new
/// hops, wanted in turn, must not take that place from each other at every
/// call (neither would ever resolve). The second send takes a REACHABLE
/// place; the first one's resolution keeps its own and fails no one.
#[test]
fn a_send_does_not_take_another_sends_incomplete_place() {
    let mut l = assigned();
    let count = l.nd.cache_len();
    for offset in 0..count - 1 {
        let address = YOU + offset as u128;
        l.want(3000, &hop(address));
        assert!(solicited(drain(&mut l, 3000)).contains(&address));
        let reply = icmp6(
            OURS,
            PEER,
            address,
            ME,
            255,
            &na(false, true, true, address, Some(PEER)),
        );
        l.arrive(3000, Wire { bytes: &reply });
        assert_eq!(l.nd.entry(address).map(|e| e.reach), Some(Reach::Reachable));
    }
    pull_all(&mut l, 3000);

    let first = YOU + count as u128;
    let second = first + 1;
    l.want(3001, &hop(first));
    assert!(solicited(drain(&mut l, 3001)).contains(&first));
    assert_eq!(l.nd.entry(first).map(|e| e.reach), Some(Reach::Incomplete));
    for _ in 0..3 {
        l.want(3001, &hop(second));
        assert_eq!(
            l.nd.entry(second).map(|e| e.reach),
            Some(Reach::Incomplete),
            "the second send has a place of its own"
        );
        assert_eq!(
            l.nd.entry(first).map(|e| e.reach),
            Some(Reach::Incomplete),
            "the first send's resolution keeps its place"
        );
        assert!(
            pull_all(&mut l, 3001).is_empty(),
            "no resolution is given up"
        );
        l.want(3001, &hop(first));
    }
}

#[test]
fn a_solicitation_with_no_link_address_does_not_join_an_incomplete_resolution() {
    let mut l = assigned();
    l.want(3000, &hop(YOU));
    assert!(solicited(drain(&mut l, 3000)).contains(&YOU));

    let solicitation = icmp6(OURS, PEER, YOU, ME, 255, &ns(ME, None));
    l.arrive(
        3100,
        Wire {
            bytes: &solicitation,
        },
    );
    assert_eq!(l.nd.entry(YOU).map(|e| e.reach), Some(Reach::Incomplete));
    assert!(not_rs(drain(&mut l, 3100)).is_empty());

    let reply = icmp6(
        OURS,
        PEER,
        YOU,
        ME,
        255,
        &na(false, true, true, YOU, Some(PEER)),
    );
    l.arrive(3200, Wire { bytes: &reply });
    assert_eq!(l.nd.entry(YOU).map(|e| e.reach), Some(Reach::Reachable));
    assert!(not_rs(drain(&mut l, 3200)).is_empty());
}

#[test]
fn resolution_fails_after_three_solicitations() {
    let mut l = assigned();
    l.want(3000, &hop(YOU));
    let mut solicitations = not_rs(drain(&mut l, 3000)).len();
    for t in [4000, 5000, 6000] {
        solicitations += not_rs(drain(&mut l, t)).len();
    }
    assert_eq!(solicitations, 3, "MAX_MULTICAST_SOLICIT");
    assert_eq!(
        l.nd.entry(YOU),
        None,
        "RFC 4861 7.3.3: the entry is deleted"
    );
    assert!(not_rs(drain(&mut l, 9000)).is_empty());
}

#[test]
fn saturated_parameter_notices_do_not_postpone_resolution_completion() {
    let mut l = assigned();
    assert_eq!(pull_all(&mut l, 2000), vec![format!("assigned:{ME:x}")]);

    l.call(
        2000,
        LinkCall::Address4(Address4Request::Install(0xc000_0201)),
    );
    let request4 = Frame {
        next_hop: Address::v4(0xc000_0202),
        bytes: 40,
        tos: 0,
    };
    let request6 = hop(YOU);
    l.want(3000, &request4);
    l.want(3000, &request6);
    for now in [3000, 4000, 5000] {
        let (nd, arp): (Vec<_>, Vec<_>) = drain(&mut l, now)
            .into_iter()
            .partition(|packet| packet[12..14] == [0x86, 0xdd]);
        assert_eq!(solicited(nd), vec![YOU]);
        assert_eq!(arp.len(), 1);
        assert_eq!(arp[0][12..14], [0x08, 0x06]);
    }

    let mut expected = Vec::new();
    for hops in 80..96 {
        let advertisement = icmp6(
            group_mac(ALL_NODES),
            PEER,
            ROUTER,
            ALL_NODES,
            255,
            &ra(hops, 1800, 0, 0, None, None),
        );
        l.arrive(
            5001,
            Wire {
                bytes: &advertisement,
            },
        );
        expected.push(format!("params:{hops}:1500"));
    }

    assert!(l.prepare(7000).is_none());
    let completed4 = l.resolution_failed(request4.next_hop);
    let completed6 = l.resolution_failed(request6.next_hop);
    expected.push(format!("unreach:{:?}", request6.next_hop));
    expected.push(format!("unreach:{:?}", request4.next_hop));
    assert_eq!(pull_all(&mut l, 7000), expected);
    assert_eq!((completed4, completed6), (true, true));
}

/// Sixteen lookups are open, eight of each family, and IP has as many notices
/// to read as leave room for one more. A listed router's lookup takes the
/// place of an open one, and IP reads every notice and the end of every lookup.
/// With one notice more there is no room, until IP reads one.
#[test]
fn a_routers_lookup_takes_the_last_room_for_a_notice() {
    for notices in [15, 16] {
        let mut l = assigned();
        pull_all(&mut l, 2000);
        l.call(
            2000,
            LinkCall::Address4(Address4Request::Install(0xc000_0201)),
        );
        let mut ends = Vec::new();
        for n in 0..8 {
            let hop4 = Frame {
                next_hop: Address::v4(0xc000_0202 + n),
                bytes: 40,
                tos: 0,
            };
            for request in [hop4, hop(YOU + u128::from(n))] {
                l.want(3000, &request);
                ends.push(format!("unreach:{:?}", request.next_hop));
            }
        }
        assert_eq!(drain(&mut l, 3000).len(), 16, "control: one for each");

        let mut expected = Vec::new();
        for hops in 80..80 + notices {
            let advertisement = icmp6(
                group_mac(ALL_NODES),
                PEER,
                ROUTER,
                ALL_NODES,
                255,
                &ra(hops, 1800, 0, 0, None, None),
            );
            l.arrive(
                3001,
                Wire {
                    bytes: &advertisement,
                },
            );
            expected.push(format!("params:{hops}:1500"));
        }
        l.want(3001, &hop(ROUTER));
        let mut read = Vec::new();
        if notices == 16 {
            assert_eq!(l.nd.entry(ROUTER), None, "no room for the notice");
            assert_eq!(l.nd.entry(YOU).map(|e| e.reach), Some(Reach::Incomplete));
            assert!(matches!(l.pull(3001), Pulled::Up(ToIp::Parameters(_))));
            read.push(expected.remove(0));
            l.want(3001, &hop(ROUTER));
        }
        assert_eq!(l.nd.entry(ROUTER).map(|e| e.reach), Some(Reach::Incomplete));
        let evicted = format!("unreach:{:?}", hop(YOU).next_hop);
        expected.push(evicted.clone());
        assert_eq!(pull_all(&mut l, 3001), expected, "after {read:?}");

        for now in [3001, 4000, 4001, 5000, 5001] {
            drain(&mut l, now);
        }
        assert_eq!(pull_all(&mut l, 5001), Vec::<String>::new());
        ends.retain(|end| *end != evicted);
        ends.push(format!("unreach:{:?}", hop(ROUTER).next_hop));
        let mut told = Vec::new();
        for now in [6000, 6001] {
            drain(&mut l, now);
            told.extend(pull_all(&mut l, now));
        }
        ends.sort();
        told.sort();
        assert_eq!(told, ends, "each lookup's end, once");
    }
}

/// RFC 4861 section 7.2.5: with no entry for the target "the advertisement
/// SHOULD be silently discarded". Linux `ndisc_recv_na` leaves a failed entry
/// alone.
#[test]
fn a_message_with_no_link_address_to_keep_makes_no_entry_after_a_failed_lookup() {
    let from = |to: u128, m: &[u8]| icmp6(group_mac(to), PEER, YOU, to, 255, m);
    let messages = [
        icmp6(
            OURS,
            PEER,
            YOU,
            ME,
            255,
            &na(false, true, true, YOU, Some(PEER)),
        ),
        from(ALL_NODES, &na(false, false, true, YOU, Some(PEER))),
        from(solicited_node(ME), &ns(ME, None)),
        from(ALL_NODES, &ra(64, 0, 0, 0, None, None)),
    ];
    for (which, message) in messages.iter().enumerate() {
        let mut l = assigned();
        let request = hop(YOU);
        l.want(3000, &request);
        for now in [3000, 4000, 5000] {
            assert_eq!(solicited(drain(&mut l, now)), vec![YOU]);
        }
        assert!(solicited(drain(&mut l, 6000)).is_empty());
        assert!(l.resolution_failed(request.next_hop));
        l.arrive(6500, Wire { bytes: message });
        assert!(solicited(drain(&mut l, 6500)).is_empty(), "message {which}");
        assert_eq!(l.nd.entry(YOU), None, "message {which}");
        assert!(
            matches!(l.header(&request), Sending::Later),
            "message {which}"
        );
    }
}

/// A neighbour whose resolution failed is not looked up again before IP has
/// taken the failure, which is that of the packets that waited till then.
#[test]
fn no_lookup_starts_while_ip_is_owed_the_failure_of_the_last_one() {
    let mut l = assigned();
    let _ = pull_all(&mut l, 3000);
    let (again, other) = (hop(YOU), hop(ROUTER));
    l.want(3000, &again);
    for now in [3000, 4000, 5000] {
        assert_eq!(solicited(drain(&mut l, now)), vec![YOU]);
    }
    assert!(solicited(drain(&mut l, 6000)).is_empty());
    assert!(
        solicited(drain(&mut l, 9000)).is_empty(),
        "the hold is over"
    );
    l.want(9000, &again);
    l.want(9000, &other);
    assert_eq!(solicited(drain(&mut l, 9000)), vec![ROUTER]);
    assert_eq!(
        pull_all(&mut l, 9000),
        [format!("unreach:{:?}", again.next_hop)]
    );
    l.want(9000, &again);
    assert_eq!(solicited(drain(&mut l, 9000)), vec![YOU]);
}

/// The lookup after a failed one starts at once, and its first solicitation
/// goes RetransTimer after the last one sent, as advertised since then (RFC
/// 4861 section 7.3.3: "A node MUST NOT send Neighbor Solicitations to the
/// same neighbor more frequently than once every RetransTimer milliseconds").
#[test]
fn a_lookup_after_a_failed_one_keeps_the_time_between_solicitations() {
    // 100 ms is the least Retrans Timer an advertisement sets.
    for retrans in [100, 5000] {
        let mut l = assigned();
        let request = hop(YOU);
        l.want(3000, &request);
        for now in [3000, 4000, 5000] {
            assert_eq!(solicited(drain(&mut l, now)), vec![YOU]);
        }
        assert!(solicited(drain(&mut l, 6000)).is_empty());
        assert!(l.resolution_failed(request.next_hop));

        let advertisement = icmp6(
            group_mac(ALL_NODES),
            PEER,
            ROUTER,
            ALL_NODES,
            255,
            &ra(64, 1800, 0, retrans, None, None),
        );
        l.arrive(
            6001,
            Wire {
                bytes: &advertisement,
            },
        );
        assert_eq!(l.nd.retrans_ms, u64::from(retrans));
        assert!(!l.resolution_failed(request.next_hop));
        assert!(matches!(l.header(&request), Sending::Later));

        let _ = pull_all(&mut l, 6001);
        l.want(6001, &request);
        let next = 6001.max(5000 + u64::from(retrans));
        if next > 6001 {
            assert!(solicited(drain(&mut l, next - 1)).is_empty());
        }
        assert_eq!(solicited(drain(&mut l, next)), vec![YOU]);
    }
}

#[test]
fn an_advertisement_without_an_entry_is_discarded() {
    let mut l = assigned();
    let f = icmp6(
        OURS,
        PEER,
        YOU,
        ME,
        255,
        &na(false, true, true, YOU, Some(PEER)),
    );
    l.arrive(3000, Wire { bytes: &f });
    assert_eq!(l.nd.entry(YOU), None, "RFC 4861 7.2.5: no entry is created");
}

#[test]
fn unreachability_detection_goes_stale_delay_probe_and_deletes() {
    let mut l = assigned();
    l.want(3000, &hop(YOU));
    drain(&mut l, 3000);
    let f = icmp6(
        OURS,
        PEER,
        YOU,
        ME,
        255,
        &na(false, true, true, YOU, Some(PEER)),
    );
    l.arrive(3000, Wire { bytes: &f });
    let reachable = l.nd.reachable_ms;
    drain(&mut l, 3000 + reachable);
    assert_eq!(l.nd.entry(YOU).map(|e| e.reach), Some(Reach::Stale));
    assert!(
        matches!(l.header(&hop(YOU)), Sending::Now(_)),
        "STALE still sends"
    );
    let t = 3000 + reachable + 10;
    let mut out = vec![0; HEADER + 40];
    l.wrap(t, &hop(YOU), &mut out);
    assert_eq!(l.nd.entry(YOU).map(|e| e.reach), Some(Reach::Delay));
    let t = t + DELAY_FIRST_PROBE_TIME_MS;
    let probe = not_rs(drain(&mut l, t));
    assert_eq!(l.nd.entry(YOU).map(|e| e.reach), Some(Reach::Probe));
    assert_eq!(
        (
            probe.len(),
            probe[0].to,
            probe[0].destination,
            probe[0].kind
        ),
        (1, PEER, YOU, 135),
        "RFC 4861 7.3.3: a unicast probe to the cached address"
    );
    let mut probes = 1;
    for k in 1..=3 {
        probes += not_rs(drain(&mut l, t + 1000 * k)).len();
    }
    assert_eq!(probes, 3, "MAX_UNICAST_SOLICIT");
    assert_eq!(l.nd.entry(YOU), None);
}

#[test]
fn a_reachable_entry_past_reachable_time_ages_before_a_send() {
    let mut l = assigned();
    l.want(3000, &hop(YOU));
    drain(&mut l, 3000);
    let f = icmp6(
        OURS,
        PEER,
        YOU,
        ME,
        255,
        &na(false, true, true, YOU, Some(PEER)),
    );
    l.arrive(3000, Wire { bytes: &f });
    assert_eq!(l.nd.entry(YOU).map(|e| e.reach), Some(Reach::Reachable));
    let t = 3000 + l.nd.reachable_ms;
    // IP's datagram at the deadline: the link's prepare runs first, so the
    // entry is STALE (RFC 4861 7.3.3) when the datagram goes, and the send
    // moves it to DELAY.
    drain(&mut l, t);
    assert_eq!(l.nd.entry(YOU).map(|e| e.reach), Some(Reach::Stale));
    assert!(matches!(l.header(&hop(YOU)), Sending::Now(_)));
    let mut out = vec![0; HEADER + 40];
    l.wrap(t, &hop(YOU), &mut out);
    assert_eq!(l.nd.entry(YOU).map(|e| e.reach), Some(Reach::Delay));
}

/// A link with `YOU` confirmed REACHABLE at time 3000 by a solicited
/// Neighbor Advertisement.
fn reachable_you() -> Link<OwnedLink<Global>> {
    let mut l = assigned();
    l.want(3000, &hop(YOU));
    drain(&mut l, 3000);
    let f = icmp6(
        OURS,
        PEER,
        YOU,
        ME,
        255,
        &na(false, true, true, YOU, Some(PEER)),
    );
    l.arrive(3000, Wire { bytes: &f });
    assert_eq!(l.nd.entry(YOU).map(|e| e.reach), Some(Reach::Reachable));
    l
}

#[test]
fn a_reachable_entry_past_reachable_time_is_stale_to_a_send_without_a_prepare() {
    let mut l = reachable_you();
    // RFC 4861 7.3.3: the change from REACHABLE to STALE may wait for the
    // send. No prepare or drain runs between the confirmation and the wrap.
    let t = 3000 + l.nd.reachable_ms + 10;
    assert!(matches!(l.header(&hop(YOU)), Sending::Now(_)));
    let mut out = vec![0; HEADER + 40];
    l.wrap(t, &hop(YOU), &mut out);
    assert_eq!(l.nd.entry(YOU).map(|e| e.reach), Some(Reach::Delay));
}

#[test]
fn a_reachable_entry_within_reachable_time_stays_reachable_through_a_send() {
    let mut l = reachable_you();
    let t = 3000 + l.nd.reachable_ms - 1;
    assert!(matches!(l.header(&hop(YOU)), Sending::Now(_)));
    let mut out = vec![0; HEADER + 40];
    l.wrap(t, &hop(YOU), &mut out);
    assert_eq!(l.nd.entry(YOU).map(|e| e.reach), Some(Reach::Reachable));
}

#[test]
fn a_reachable_next_hop_is_sent_to_when_every_other_place_is_active() {
    let mut l = reachable_you();
    // Seven places active (INCOMPLETE) beside the REACHABLE one: a send that
    // finds the REACHABLE entry aged would make the eighth place active.
    for i in 10u128..17 {
        let addr = 0xfe80_0000_0000_0000_0000_0000_0000_0000 | i;
        l.want(3000, &hop(addr));
    }
    assert_eq!(l.nd.entry(YOU).map(|e| e.reach), Some(Reach::Reachable));
    assert_eq!(active(&l), 7);
    // RFC 4861 section 7.3.3: "a node continues sending packets to that
    // neighbor using the cached link-layer address".
    assert!(matches!(l.header(&hop(YOU)), Sending::Now(_)));
    assert_eq!(l.nd.entry(YOU).map(|e| e.reach), Some(Reach::Reachable));
}

#[test]
fn a_solicited_advertisement_in_probe_confirms() {
    let mut l = assigned();
    l.want(3000, &hop(YOU));
    drain(&mut l, 3000);
    let solicited = icmp6(
        OURS,
        PEER,
        YOU,
        ME,
        255,
        &na(false, true, false, YOU, Some(PEER)),
    );
    l.arrive(3000, Wire { bytes: &solicited });
    let unsolicited = icmp6(
        OURS,
        OTHER,
        YOU,
        ME,
        255,
        &na(false, false, true, YOU, Some(OTHER)),
    );
    l.arrive(
        3100,
        Wire {
            bytes: &unsolicited,
        },
    );
    let en = l.nd.entry(YOU).unwrap();
    assert_eq!(
        (en.reach, en.link),
        (Reach::Stale, OTHER),
        "RFC 4861 7.2.5 II: override, a new address, not solicited: STALE"
    );
    let stray = icmp6(
        OURS,
        PEER,
        YOU,
        ME,
        255,
        &na(false, true, false, YOU, Some(PEER)),
    );
    l.arrive(3200, Wire { bytes: &stray });
    let en = l.nd.entry(YOU).unwrap();
    assert_eq!(
        (en.reach, en.link),
        (Reach::Stale, OTHER),
        "RFC 4861 7.2.5 I b: no override and another address: ignored"
    );
    let confirm = icmp6(
        OURS,
        OTHER,
        YOU,
        ME,
        255,
        &na(false, true, false, YOU, None),
    );
    l.arrive(3300, Wire { bytes: &confirm });
    assert_eq!(l.nd.entry(YOU).unwrap().reach, Reach::Reachable);
}

#[test]
fn router_solicitations_go_until_an_advertisement_comes() {
    let mut l = made(Medium::Ethernet, OURS, 7);
    install(&mut l, ME);
    let mut times = Vec::new();
    for t in (0..20_000).step_by(100) {
        for f in drain(&mut l, t) {
            let s = read(&f);
            if s.kind == 133 {
                assert_eq!((s.to, s.destination), (group_mac(ALL_ROUTERS), ALL_ROUTERS));
                times.push(t);
            }
        }
    }
    assert_eq!(times.len(), 3, "MAX_RTR_SOLICITATIONS");
    assert!(times[0] <= 1000, "within MAX_RTR_SOLICITATION_DELAY");
    assert!(times[1] - times[0] >= 4000 && times[2] - times[1] >= 4000);
    let mut l = made(Medium::Ethernet, OURS, 7);
    install(&mut l, ME);
    drain(&mut l, 0);
    drain(&mut l, 1000);
    drain(&mut l, 2000);
    let f = icmp6(
        group_mac(ALL_NODES),
        PEER,
        ROUTER,
        ALL_NODES,
        255,
        &ra(64, 1800, 0, 0, Some(PEER), Some(1400)),
    );
    l.arrive(2100, Wire { bytes: &f });
    let mut later = 0;
    for t in (2100..20_000).step_by(100) {
        later += drain(&mut l, t)
            .iter()
            .filter(|f| read(f).kind == 133)
            .count();
    }
    assert_eq!(later, 0, "RFC 4861 6.3.7: none after an advertisement");
    let en =
        l.nd.entry(ROUTER)
            .expect("RFC 4861 6.3.4: the router's entry");
    assert_eq!(
        (en.reach, en.link, en.router),
        (Reach::Stale, PEER, IsRouter::Yes)
    );
    assert_eq!(l.nd.default_router(), ROUTER);
    assert_eq!((l.nd.cur_hop_limit, l.nd.link_mtu), (64, 1400));
}

#[test]
fn a_router_that_turns_host_leaves_the_router_list() {
    let mut l = assigned();
    let f = icmp6(
        group_mac(ALL_NODES),
        PEER,
        ROUTER,
        ALL_NODES,
        255,
        &ra(64, 1800, 0, 0, Some(PEER), None),
    );
    l.arrive(3000, Wire { bytes: &f });
    assert!(l.nd.is_router(ROUTER));
    let host = icmp6(
        OURS,
        PEER,
        ROUTER,
        ME,
        255,
        &na(false, false, false, ROUTER, None),
    );
    l.arrive(3100, Wire { bytes: &host });
    assert!(
        !l.nd.is_router(ROUTER),
        "RFC 4861 7.2.5: removed from the Default Router List"
    );
    assert_eq!(l.nd.entry(ROUTER).unwrap().router, IsRouter::No);
}

#[test]
fn a_router_lifetime_ends() {
    let mut l = assigned();
    let f = icmp6(
        group_mac(ALL_NODES),
        PEER,
        ROUTER,
        ALL_NODES,
        255,
        &ra(0, 10, 0, 0, Some(PEER), None),
    );
    l.arrive(3000, Wire { bytes: &f });
    assert!(l.nd.is_router(ROUTER));
    drain(&mut l, 12_999);
    assert!(l.nd.is_router(ROUTER));
    drain(&mut l, 13_000);
    assert!(!l.nd.is_router(ROUTER), "RFC 4861 6.3.5: timed out");
}

/// With the Default Router List full of routers whose lifetimes run, an
/// advertisement from a new router does not push one out (Linux
/// `ndisc_router_discovery` adds a router and removes none for it); a
/// router leaves by its own advertisement of zero or by expiry.
#[test]
fn a_new_router_does_not_push_out_a_live_one() {
    let mut l = assigned();
    let first = ROUTER;
    let second = ROUTER + 1;
    let rogue = ROUTER + 2;
    for (router, at) in [(first, 3000), (second, 3010)] {
        let f = icmp6(
            group_mac(ALL_NODES),
            PEER,
            router,
            ALL_NODES,
            255,
            &ra(64, 1800, 0, 0, None, None),
        );
        l.arrive(at, Wire { bytes: &f });
    }
    let f = icmp6(
        group_mac(ALL_NODES),
        OTHER,
        rogue,
        ALL_NODES,
        255,
        &ra(64, 9000, 0, 0, None, None),
    );
    l.arrive(3020, Wire { bytes: &f });
    assert!(l.nd.is_router(first), "kept");
    assert!(l.nd.is_router(second), "kept");
    assert!(!l.nd.is_router(rogue), "no place with lifetime left");
    let bye = icmp6(
        group_mac(ALL_NODES),
        PEER,
        second,
        ALL_NODES,
        255,
        &ra(64, 0, 0, 0, None, None),
    );
    l.arrive(3030, Wire { bytes: &bye });
    assert!(!l.nd.is_router(second), "its own lifetime of zero");
    l.arrive(3040, Wire { bytes: &f });
    assert!(l.nd.is_router(rogue), "the freed place is taken");
    assert!(l.nd.is_router(first));
}

#[test]
fn an_ip_link_assigns_at_once() {
    let mut l = made(Medium::Ip, [0; 6], 7);
    install(&mut l, ME);
    assert!(l.nd.own_in(ME, OwnState::Assigned));
    assert!(l.prepare(0).is_none());
}

#[test]
fn an_address_on_an_ip_link_asks_for_no_poll() {
    for upward_notices in [0, Config::DEFAULT.upward_notices] {
        let config = Config {
            upward_notices,
            ..Config::DEFAULT
        };
        let mut l = Link::new(
            &config,
            super::arenas(),
            Medium::Ip,
            [0; 6],
            super::link_sources(7),
            fictionet_layer_link::MTU,
        )
        .expect("the default layout");
        install(&mut l, ME);
        if upward_notices > 0 {
            assert!(matches!(
                l.pull(0),
                Pulled::Up(ToIp::Address(AddressReport::Assigned(ME)))
            ));
        }
        assert_eq!(l.wake(), u64::MAX, "nothing waits for the address");
        assert!(l.prepare(0).is_none());
        assert_eq!(l.wake(), u64::MAX);
    }
}

#[test]
fn the_link_reports_what_became_of_an_address() {
    let mut l = made(Medium::Ethernet, OURS, 7);
    install(&mut l, ME);
    assert_eq!(l.report(ME), None, "tentative: nothing yet");
    drain(&mut l, 0);
    drain(&mut l, 1000);
    assert_eq!(l.report(ME), Some(AddressReport::Assigned(ME)));
    install(&mut l, YOU);
    drain(&mut l, 1000);
    let f = icmp6(
        group_mac(ALL_NODES),
        PEER,
        YOU,
        ALL_NODES,
        255,
        &na(false, false, true, YOU, Some(PEER)),
    );
    l.arrive(1010, Wire { bytes: &f });
    assert_eq!(
        l.report(YOU),
        Some(AddressReport::Duplicate {
            address: YOU,
            ipv6_disabled: false
        })
    );
    l.request(2000, AddressRequest::Withdraw(YOU));
    assert_eq!(l.report(YOU), None);
    assert_eq!(l.report(ME), Some(AddressReport::Assigned(ME)));
}

#[test]
fn an_anycast_address_is_not_tested() {
    let mut l = made(Medium::Ethernet, OURS, 7);
    l.request(
        0,
        AddressRequest::Install {
            address: ME,
            anycast: true,
            preferred_lifetime: None,
            valid_lifetime: None,
        },
    );
    assert_eq!(l.report(ME), Some(AddressReport::Assigned(ME)));
    assert!(
        not_rs(drain(&mut l, 0)).is_empty(),
        "RFC 4862 5.4: no test of an anycast address"
    );
}

fn redirect(target: u128, destination: u128, tlla: Option<[u8; 6]>) -> Vec<u8> {
    let mut m = vec![137, 0, 0, 0, 0, 0, 0, 0];
    m.extend_from_slice(&target.to_be_bytes());
    m.extend_from_slice(&destination.to_be_bytes());
    if let Some(l) = tlla {
        m.extend(link_option(2, l));
    }
    m
}

/// A packet from `ME` to `destination` through the router: wrapped by the
/// link, which keeps the destination's first hop.
fn send_through_router<M: Memory>(l: &mut Link<M>, destination: u128) {
    let ra = icmp6(
        OURS,
        PEER,
        ROUTER,
        ALL_NODES,
        255,
        &ra(64, 1800, 0, 0, Some(PEER), None),
    );
    l.arrive(2100, Wire { bytes: &ra });
    let mut out = vec![0u8; HEADER + 40];
    out[HEADER] = 0x60;
    out[HEADER + 8..HEADER + 24].copy_from_slice(&ME.to_be_bytes());
    out[HEADER + 24..HEADER + 40].copy_from_slice(&destination.to_be_bytes());
    assert!(
        matches!(l.header(&hop(ROUTER)), Sending::Now(_)),
        "the router's address is known"
    );
    l.wrap(2100, &hop(ROUTER), &mut out);
}

#[test]
fn a_redirect_from_the_first_hop_is_followed() {
    let mut l = assigned();
    let far: u128 = 0x2001_0db8_0000_0000_0000_0000_0000_0009;
    send_through_router(&mut l, far);
    assert_eq!(l.nd.first_hop(far), Some(ROUTER));
    let m = redirect(YOU, far, Some(OTHER));
    let f = icmp6(OURS, PEER, ROUTER, ME, 255, &m);
    assert!(matches!(l.arrive(2200, Wire { bytes: &f }), Arrival::Done));
    assert_eq!(
        l.nd.first_hop(far),
        Some(YOU),
        "RFC 4861 8.3: subsequent traffic goes to the target"
    );
    let en = l.nd.entry(YOU).expect("RFC 4861 8.3: an entry is created");
    assert!(matches!(en.reach, Reach::Stale));
    assert_eq!(en.link, OTHER);
    assert!(
        matches!(en.router, IsRouter::Yes),
        "target differs from destination: a router"
    );
}

#[test]
fn a_redirect_from_a_failed_cache_only_router_is_discarded() {
    let mut link = assigned();
    let far = 0x2001_0db8_0000_0000_0000_0000_0000_0009;
    let replacement = YOU + 1;
    send_through_router(&mut link, far);

    link.want(2200, &hop(YOU));
    let via_you = icmp6(OURS, PEER, ROUTER, ME, 255, &redirect(YOU, far, None));
    assert!(matches!(
        link.arrive(2200, Wire { bytes: &via_you }),
        Arrival::Done
    ));
    assert_eq!(link.nd.first_hop(far), Some(YOU));
    let entry = link
        .nd
        .entry(YOU)
        .expect("the pending neighbor was named as a router");
    assert!(matches!(entry.reach, Reach::Incomplete));
    assert!(matches!(entry.router, IsRouter::Yes));
    assert!(!fictionet_layer_link::nd::router_in(&link.nd.routers, YOU));

    for now in [2200, 3200, 4200] {
        assert_eq!(solicited(drain(&mut link, now)), vec![YOU]);
    }
    assert!(solicited(drain(&mut link, 5200)).is_empty());
    assert!(link.resolution_failed(hop(YOU).next_hop));
    assert_eq!(link.nd.entry(YOU), None);

    let message = icmp6(
        OURS,
        OTHER,
        YOU,
        ME,
        255,
        &redirect(replacement, far, Some(OTHER)),
    );
    assert!(matches!(
        link.arrive(5201, Wire { bytes: &message }),
        Arrival::Done
    ));
    assert_eq!(link.nd.first_hop(far), Some(YOU));
    assert_eq!(link.nd.entry(replacement), None);
}

#[test]
fn a_redirect_from_the_listed_first_hop_is_followed_during_cooldown() {
    let mut link = assigned();
    let far = 0x2001_0db8_0000_0000_0000_0000_0000_0009;
    send_through_router(&mut link, far);
    for now in [7100, 8100, 9100] {
        let probes = not_rs(drain(&mut link, now));
        assert_eq!(probes.len(), 1);
        assert_eq!((probes[0].kind, probes[0].destination), (135, ROUTER));
    }
    assert!(not_rs(drain(&mut link, 10100)).is_empty());
    assert_eq!(link.nd.entry(ROUTER), None);
    assert!(fictionet_layer_link::nd::router_in(
        &link.nd.routers,
        ROUTER
    ));

    link.want(10100, &hop(ROUTER));
    for now in [10100, 11100, 12100] {
        assert_eq!(solicited(drain(&mut link, now)), vec![ROUTER]);
    }
    assert!(solicited(drain(&mut link, 13100)).is_empty());
    assert!(link.resolution_failed(hop(ROUTER).next_hop));
    assert_eq!(link.nd.entry(ROUTER), None);
    assert!(fictionet_layer_link::nd::router_in(
        &link.nd.routers,
        ROUTER
    ));

    let message = icmp6(
        OURS,
        PEER,
        ROUTER,
        ME,
        255,
        &redirect(YOU, far, Some(OTHER)),
    );
    assert!(matches!(
        link.arrive(13101, Wire { bytes: &message }),
        Arrival::Done
    ));
    assert_eq!(link.nd.first_hop(far), Some(YOU));
    assert_eq!(
        link.nd.entry(YOU).expect("the new target is learned").link,
        OTHER
    );
}

#[test]
fn a_redirect_from_another_router_is_discarded() {
    let mut l = assigned();
    let far: u128 = 0x2001_0db8_0000_0000_0000_0000_0000_0009;
    send_through_router(&mut l, far);
    let m = redirect(YOU, far, Some(OTHER));
    let f = icmp6(OURS, OTHER, YOU, ME, 255, &m);
    l.arrive(2200, Wire { bytes: &f });
    assert_eq!(
        l.nd.first_hop(far),
        Some(ROUTER),
        "RFC 4861 8.1: not from the first hop"
    );
    assert_eq!(l.nd.entry(YOU), None);
}

#[test]
fn an_address_installed_again_is_tested_again() {
    let mut l = assigned();
    install(&mut l, ME);
    assert!(
        l.nd.own_in(ME, OwnState::Tentative),
        "rfc/link: installed again, it replaces the one held and is tested"
    );
    let solicitations = l.nd.solicitations;
    drain(&mut l, 3000);
    drain(&mut l, 4000);
    assert!(l.nd.own_in(ME, OwnState::Assigned));
    assert!(
        l.nd.solicitations >= solicitations,
        "Router Solicitations do not start over"
    );
}

fn pull_all(l: &mut Link<OwnedLink<Global>>, now: u64) -> Vec<String> {
    let mut got = Vec::new();
    while let Pulled::Up(item) = l.pull(now) {
        got.push(match item {
            ToIp::Address(AddressReport::Assigned(a)) => format!("assigned:{a:x}"),
            ToIp::Address(AddressReport::Duplicate {
                address,
                ipv6_disabled,
            }) => format!("dup:{address:x}:{ipv6_disabled}"),
            ToIp::Address(other) => format!("other:{other:?}"),
            ToIp::Parameters(p) => format!("params:{}:{}", p.cur_hop_limit, p.link_mtu),
            ToIp::Unreachable(u) => format!("unreach:{:?}", u.next_hop),
            ToIp::Packet(_) => "packet".to_string(),
        });
    }
    got
}

#[test]
fn upward_reports_are_pulled_for_dad_parameters_and_unreachability() {
    let mut l = made(Medium::Ethernet, OURS, 7);
    assert!(matches!(l.pull(0), Pulled::Nothing));
    install(&mut l, ME);
    drain(&mut l, 0);
    assert!(pull_all(&mut l, 999).is_empty());
    let up = pull_all(&mut l, 1000);
    assert_eq!(up, vec![format!("assigned:{ME:x}")]);
    assert!(matches!(l.pull(1000), Pulled::Nothing));
    // Duplicate address pushes Duplicate on pull.
    install(&mut l, YOU);
    drain(&mut l, 1000);
    let dup = icmp6(
        group_mac(ALL_NODES),
        PEER,
        YOU,
        ALL_NODES,
        255,
        &na(false, false, true, YOU, Some(PEER)),
    );
    l.arrive(1010, Wire { bytes: &dup });
    assert_eq!(pull_all(&mut l, 1010), vec![format!("dup:{YOU:x}:false")]);
    // RA changing hop limit and MTU pushes Parameters on pull.
    let adv = icmp6(
        group_mac(ALL_NODES),
        PEER,
        ROUTER,
        ALL_NODES,
        255,
        &ra(128, 1800, 0, 0, Some(PEER), Some(1400)),
    );
    l.arrive(2000, Wire { bytes: &adv });
    assert_eq!(pull_all(&mut l, 2000), vec!["params:128:1400".to_string()]);
    // Unreachable neighbor after 3 multicast NSs pushes Unreachable on pull.
    let missing: u128 = 0xfe80_0000_0000_0000_0000_0000_0000_0099;
    l.want(3000, &hop(missing));
    drain(&mut l, 3000);
    drain(&mut l, 4000);
    drain(&mut l, 5000);
    let up = pull_all(&mut l, 6000);
    assert_eq!(
        up,
        vec![format!("unreach:{:?}", Address::V6(missing.to_be_bytes()))]
    );
    assert!(matches!(l.pull(6000), Pulled::Nothing));
}

#[test]
fn removing_a_router_clears_its_destination_cache_entries() {
    let mut l = assigned();
    let far: u128 = 0x2001_0db8_0000_0000_0000_0000_0000_0009;
    send_through_router(&mut l, far);
    assert_eq!(l.nd.first_hop(far), Some(ROUTER));
    // RA with lifetime 0 removes the router and its Destination Cache entries.
    let zero = icmp6(
        group_mac(ALL_NODES),
        PEER,
        ROUTER,
        ALL_NODES,
        255,
        &ra(0, 0, 0, 0, None, None),
    );
    l.arrive(2200, Wire { bytes: &zero });
    assert!(!l.nd.is_router(ROUTER));
    assert_eq!(
        l.nd.first_hop(far),
        None,
        "RFC 4861 6.3.5: entries through the removed router are cleared"
    );
}

#[test]
fn an_anycast_target_solicitation_is_answered_without_override() {
    let mut l = made(Medium::Ethernet, OURS, 7);
    l.request(
        0,
        AddressRequest::Install {
            address: ME,
            anycast: true,
            preferred_lifetime: None,
            valid_lifetime: None,
        },
    );
    assert_eq!(pull_all(&mut l, 0), vec![format!("assigned:{ME:x}")]);
    let g = solicited_node(ME);
    let f = icmp6(group_mac(g), PEER, YOU, g, 255, &ns(ME, Some(PEER)));
    l.arrive(100, Wire { bytes: &f });
    let sent = not_rs(drain(&mut l, 100));
    assert_eq!(sent.len(), 1);
    assert_eq!(
        sent[0].flags, 0x40,
        "RFC 4861 7.2.4: Override MUST be 0 for an anycast target"
    );
}

#[test]
fn a_trailing_invalid_mtu_option_does_not_overwrite_a_valid_one() {
    let mut l = assigned();
    let mut msg = ra(64, 1800, 0, 0, Some(PEER), Some(1400));
    // Append an invalid MTU option (1000 < 1280).
    msg.extend_from_slice(&[5, 1, 0, 0]);
    msg.extend_from_slice(&1000u32.to_be_bytes());
    let f = icmp6(group_mac(ALL_NODES), PEER, ROUTER, ALL_NODES, 255, &msg);
    l.arrive(2200, Wire { bytes: &f });
    assert_eq!(l.nd.link_mtu, 1400);
}

#[test]
fn ipv6_advertised_mtu_is_bounded_by_the_device() {
    let mut link = Link::new(
        &Config::DEFAULT,
        super::arenas(),
        Medium::Ethernet,
        OURS,
        super::link_sources(7),
        9000,
    )
    .expect("the default layout");
    assert_eq!(link.nd.link_mtu, 9000);

    let mut message = ra(64, 1800, 0, 0, Some(PEER), Some(8000));
    message.extend_from_slice(&[5, 1, 0, 0]);
    message.extend_from_slice(&9001u32.to_be_bytes());
    let frame = icmp6(group_mac(ALL_NODES), PEER, ROUTER, ALL_NODES, 255, &message);
    link.arrive(0, Wire { bytes: &frame });
    assert_eq!(link.nd.link_mtu, 8000);

    let mut request = hop(ALL_NODES);
    request.bytes = 8000;
    assert!(matches!(link.header(&request), Sending::Now(_)));
    request.bytes += 1;
    assert!(matches!(
        link.header(&request),
        Sending::Never(SendRefusal::TooLarge(_))
    ));
}

#[test]
fn ra_mtu_above_smaller_device_is_ignored_without_clamping() {
    let mut link = Link::new(
        &Config::DEFAULT,
        super::arenas(),
        Medium::Ethernet,
        OURS,
        super::link_sources(7),
        1400,
    )
    .expect("1400-octet Ethernet link");
    assert_eq!(link.nd.link_mtu, 1400);

    let lower = icmp6(
        group_mac(ALL_NODES),
        PEER,
        ROUTER,
        ALL_NODES,
        255,
        &ra(64, 1800, 0, 0, Some(PEER), Some(1300)),
    );
    link.arrive(100, Wire { bytes: &lower });
    assert_eq!(link.nd.link_mtu, 1300);

    // An RA advertising 1500 exceeds the 1400-octet device MTU and must be
    // ignored, leaving the active LinkMTU at 1300 instead of clamping to 1400.
    let over_device = icmp6(
        group_mac(ALL_NODES),
        PEER,
        ROUTER,
        ALL_NODES,
        255,
        &ra(64, 1800, 0, 0, Some(PEER), Some(1500)),
    );
    link.arrive(
        200,
        Wire {
            bytes: &over_device,
        },
    );
    assert_eq!(link.nd.link_mtu, 1300);
}

#[test]
fn device_mtu_below_1280_disables_ipv6_and_preserves_ipv4() {
    // Witness 1279: IPv4 works up to 1279, while IPv6 is disabled across
    // ingress, egress, address installation, and ND scheduling.
    let mut link = Link::new(
        &Config::DEFAULT,
        super::arenas(),
        Medium::Ethernet,
        OURS,
        super::link_sources(7),
        1279,
    )
    .expect("1279-octet IPv4 link succeeds");

    // IPv4 still installs, resolves, and sends up to 1279 octets.
    link.call(0, LinkCall::Address4(Address4Request::Install(0xc000_0201)));
    let v4_bcast = Frame {
        next_hop: Address::v4(0xffff_ffff),
        bytes: 1279,
        tos: 0,
    };
    assert!(matches!(link.header(&v4_bcast), Sending::Now(_)));
    let v4_over = Frame {
        bytes: 1280,
        ..v4_bcast
    };
    assert!(matches!(
        link.header(&v4_over),
        Sending::Never(SendRefusal::TooLarge(_))
    ));

    // IPv6 address installation is a no-op and schedules no DAD or RS timers.
    install(&mut link, ME);
    assert_eq!(link.nd.own_len, 0);
    assert_eq!(link.due, u64::MAX);
    assert_eq!(link.wake(), u64::MAX);
    assert!(link.prepare(0).is_none());
    assert!(matches!(link.pull(0), Pulled::Nothing));

    // IPv6 egress (both unicast and multicast) is refused as LocalNetwork.
    let mut v6_mc = hop(ALL_NODES);
    v6_mc.bytes = 64;
    assert!(matches!(
        link.header(&v6_mc),
        Sending::Never(SendRefusal::LocalNetwork)
    ));
    let mut v6_uc = hop(YOU);
    v6_uc.bytes = 64;
    assert!(matches!(
        link.header(&v6_uc),
        Sending::Never(SendRefusal::LocalNetwork)
    ));

    // ND resolution does not populate the cache or schedule solicitations.
    link.want(100, &v6_uc);
    assert!(link.nd.entry(YOU).is_none());
    assert_eq!(link.due, u64::MAX);
    assert!(link.prepare(100).is_none());

    // IPv6 ingress (both ND and ordinary IPv6 packets) is silently dropped.
    let adv = icmp6(
        group_mac(ALL_NODES),
        PEER,
        ROUTER,
        ALL_NODES,
        255,
        &ra(64, 1800, 0, 0, Some(PEER), Some(1280)),
    );
    assert!(matches!(
        link.arrive(200, Wire { bytes: &adv }),
        Arrival::Done
    ));
    assert!(link.nd.entry(ROUTER).is_none());
    assert_eq!(link.nd.cur_hop_limit, 0);

    let mut plain_v6 = vec![0u8; 60];
    plain_v6[0..6].copy_from_slice(&OURS);
    plain_v6[6..12].copy_from_slice(&PEER);
    plain_v6[12..14].copy_from_slice(&0x86ddu16.to_be_bytes());
    plain_v6[14] = 0x60;
    assert!(matches!(
        link.arrive(300, Wire { bytes: &plain_v6 }),
        Arrival::Done
    ));

    // Bare IP medium at 1279 also drops IPv6 ingress and refuses IPv6 egress
    // while preserving IPv4.
    let mut bare = Link::new(
        &Config::DEFAULT,
        super::arenas(),
        Medium::Ip,
        [0; 6],
        super::link_sources(7),
        1279,
    )
    .expect("1279-octet bare IP link succeeds");
    assert!(matches!(bare.header(&v4_bcast), Sending::Now(_)));
    assert!(matches!(
        bare.header(&v6_uc),
        Sending::Never(SendRefusal::LocalNetwork)
    ));
    let mut bare_v6 = vec![0u8; 40];
    bare_v6[0] = 0x60;
    assert!(matches!(
        bare.arrive(0, Wire { bytes: &bare_v6 }),
        Arrival::Done
    ));
    let mut bare_v4 = vec![0u8; 20];
    bare_v4[0] = 0x45;
    assert!(matches!(
        bare.arrive(0, Wire { bytes: &bare_v4 }),
        Arrival::Up(ToIp::Packet(IpInput::Ipv4 { .. }))
    ));

    // Witness 1280: IPv6 is enabled, address installs, DAD/RS schedule,
    // egress fits 1280 and refuses 1281.
    let mut min_v6 = Link::new(
        &Config::DEFAULT,
        super::arenas(),
        Medium::Ethernet,
        OURS,
        super::link_sources(7),
        1280,
    )
    .expect("1280-octet Ethernet link succeeds");
    install(&mut min_v6, ME);
    assert_eq!(min_v6.nd.own_len, 1);
    assert!(min_v6.due < u64::MAX);
    let mut req1280 = hop(ALL_NODES);
    req1280.bytes = 1280;
    assert!(matches!(min_v6.header(&req1280), Sending::Now(_)));
    req1280.bytes = 1281;
    assert!(matches!(
        min_v6.header(&req1280),
        Sending::Never(SendRefusal::TooLarge(_))
    ));
}

#[test]
fn device_mtu_floor_applies_to_ethernet_and_bare_ip() {
    for medium in [Medium::Ethernet, Medium::Ip] {
        for (mtu, accepted) in [(52, false), (67, false), (68, true), (575, true)] {
            let link = Link::new(
                &Config::DEFAULT,
                super::arenas(),
                medium,
                OURS,
                super::link_sources(7),
                mtu,
            );
            assert_eq!(link.is_some(), accepted, "device IP MTU {mtu}");
        }
    }
}

#[test]
fn device_mtu_ceiling_accepts_65535_and_rejects_65536() {
    let mut max_link = Link::new(
        &Config::DEFAULT,
        super::arenas(),
        Medium::Ethernet,
        OURS,
        super::link_sources(7),
        65_535,
    )
    .expect("65535-octet device MTU is accepted");
    assert_eq!(max_link.nd.link_mtu, 65_535);
    let mut req = hop(ALL_NODES);
    req.bytes = 65_535;
    assert!(matches!(max_link.header(&req), Sending::Now(_)));
    req.bytes = 65_536;
    assert!(matches!(
        max_link.header(&req),
        Sending::Never(SendRefusal::TooLarge(_))
    ));

    assert!(
        Link::new(
            &Config::DEFAULT,
            super::arenas(),
            Medium::Ethernet,
            OURS,
            super::link_sources(7),
            65_536,
        )
        .is_none(),
        "65536-octet device MTU must be rejected"
    );
}

#[test]
fn ipv6_header_refuses_above_link_mtu_and_unspecified_next_hop() {
    let mut l = assigned();
    let adv = icmp6(
        group_mac(ALL_NODES),
        PEER,
        ROUTER,
        ALL_NODES,
        255,
        &ra(64, 1800, 0, 0, Some(PEER), Some(1400)),
    );
    l.arrive(2100, Wire { bytes: &adv });
    let mut big = hop(ROUTER);
    big.bytes = 1401;
    assert!(matches!(
        l.header(&big),
        Sending::Never(SendRefusal::TooLarge(_))
    ));
    big.bytes = 1400;
    assert!(matches!(l.header(&big), Sending::Now(_)));
    assert!(matches!(
        l.header(&hop(0)),
        Sending::Never(SendRefusal::LocalNetwork)
    ));
    let mut bare = made(Medium::Ethernet, OURS, 7);
    assert!(matches!(
        bare.header(&hop(YOU)),
        Sending::Never(SendRefusal::LocalNetwork)
    ));
}

#[test]
fn conflicting_na_without_override_does_not_demote_router() {
    // RFC 4861 7.2.5 — an ignored conflicting NA (O=0, different
    // TLLA) MUST NOT clear IsRouter or remove the router from the Default
    // Router List.
    let mut l = assigned();
    let adv = icmp6(
        group_mac(ALL_NODES),
        PEER,
        ROUTER,
        ALL_NODES,
        255,
        &ra(64, 1800, 0, 0, Some(PEER), None),
    );
    l.arrive(2100, Wire { bytes: &adv });
    assert!(l.nd.is_router(ROUTER));
    let conflicting = icmp6(
        OURS,
        OTHER,
        ROUTER,
        ME,
        255,
        &na(false, true, false, ROUTER, Some(OTHER)),
    );
    l.arrive(
        2200,
        Wire {
            bytes: &conflicting,
        },
    );
    assert!(
        l.nd.is_router(ROUTER),
        "RFC 4861 7.2.5: ignored NA must not demote router"
    );
    let en = l.nd.entry(ROUTER).unwrap();
    assert_eq!(en.router, IsRouter::Yes);
    assert_eq!(en.link, PEER);
}

#[test]
fn redirect_from_non_router_neighbor_is_discarded() {
    // RFC 4861 8.1 — a Redirect MUST be from the current first-hop
    // router for the destination; a direct on-link host neighbor is not a
    // router even if it is cached as next hop for itself.
    let mut l = assigned();
    let adv = icmp6(OURS, PEER, YOU, ME, 255, &ns(ME, Some(PEER)));
    l.arrive(2100, Wire { bytes: &adv });
    assert!(!l.nd.is_router(YOU));
    let mut out = vec![0u8; HEADER + 40];
    out[HEADER] = 0x60;
    out[HEADER + 8..HEADER + 24].copy_from_slice(&ME.to_be_bytes());
    out[HEADER + 24..HEADER + 40].copy_from_slice(&YOU.to_be_bytes());
    l.wrap(2100, &hop(YOU), &mut out);
    let m = redirect(ROUTER, YOU, Some(OTHER));
    let f = icmp6(OURS, PEER, YOU, ME, 255, &m);
    l.arrive(2200, Wire { bytes: &f });
    assert_eq!(
        l.nd.entry(ROUTER),
        None,
        "RFC 4861 8.1: Redirect from non-router host must be discarded"
    );
}

#[test]
fn install_rejects_unspecified_loopback_and_multicast() {
    // Unspecified, loopback, and multicast addresses are not valid
    // unicast/anycast interface addresses.
    let mut l = made(Medium::Ethernet, OURS, 7);
    install(&mut l, 0);
    install(&mut l, 1);
    install(&mut l, ALL_NODES);
    assert_eq!(l.report(0), None);
    assert_eq!(l.report(1), None);
    assert_eq!(l.report(ALL_NODES), None);
    assert!(l.prepare(0).is_none());
}

#[test]
fn a_stale_neighbour_turns_delay_when_every_other_place_is_active() {
    // RFC 4861 section 7.3.3: "The first time a node sends a packet to a
    // neighbor whose entry is STALE, the sender changes the state to DELAY".
    let mut l = assigned();
    // Fill 7 INCOMPLETE slots.
    for i in 10u128..17 {
        let addr = 0xfe80_0000_0000_0000_0000_0000_0000_0000 | i;
        l.want(3000, &hop(addr));
    }
    // Learn an 8th neighbor via NS -> STALE.
    let eighth = 0xfe80_0000_0000_0000_0000_0000_0000_0020;
    let f = icmp6(OURS, PEER, eighth, ME, 255, &ns(ME, Some(PEER)));
    l.arrive(3000, Wire { bytes: &f });
    assert_eq!(l.nd.entry(eighth).map(|e| e.reach), Some(Reach::Stale));
    assert!(matches!(l.header(&hop(eighth)), Sending::Now(_)));
    let mut out = vec![0; HEADER + 40];
    l.wrap(3000, &hop(eighth), &mut out);
    assert_eq!(l.nd.entry(eighth).map(|e| e.reach), Some(Reach::Delay));
    assert_eq!(active(&l), l.nd.cache_len());
}

/// A neighbour solicited at 3100 and then made STALE by an unsolicited
/// advertisement.
const GONE: u128 = 0xfe80_0000_0000_0000_0000_0000_0000_000b;
/// A neighbour first wanted at 3300.
const LATER: u128 = 0xfe80_0000_0000_0000_0000_0000_0000_000c;

/// The targets of the Neighbor Solicitations among `frames`.
fn solicited(frames: Vec<Vec<u8>>) -> Vec<u128> {
    not_rs(frames)
        .iter()
        .filter(|s| s.kind == 135)
        .filter_map(|s| s.target)
        .collect()
}

/// `YOU` solicited at 3000, `GONE` solicited at 3100 and STALE at 3150,
/// six more STALE neighbours filling the cache at 3200, and `LATER`
/// wanted at 3300, which takes `GONE`'s place: `GONE`'s entry, whose
/// last solicitation went at 3100, is evicted after `YOU`'s went.
fn gone_evicted() -> Link<OwnedLink<Global>> {
    let mut l = assigned();
    l.want(3000, &hop(YOU));
    assert_eq!(solicited(drain(&mut l, 3000)), vec![YOU]);
    l.want(3100, &hop(GONE));
    assert_eq!(solicited(drain(&mut l, 3100)), vec![GONE]);
    let f = icmp6(
        OURS,
        OTHER,
        GONE,
        ME,
        255,
        &na(false, false, true, GONE, Some(OTHER)),
    );
    l.arrive(3150, Wire { bytes: &f });
    assert_eq!(l.nd.entry(GONE).map(|e| e.reach), Some(Reach::Stale));
    for i in 0x10u128..0x16 {
        let source = 0xfe80_0000_0000_0000_0000_0000_0000_0000 | i;
        let f = icmp6(OURS, PEER, source, ME, 255, &ns(ME, Some(PEER)));
        l.arrive(3200, Wire { bytes: &f });
        assert_eq!(l.nd.entry(source).map(|e| e.reach), Some(Reach::Stale));
    }
    drain(&mut l, 3200);
    l.want(3300, &hop(LATER));
    assert_eq!(l.nd.entry(GONE), None, "the STALE entry made room");
    assert_eq!(l.nd.entry(LATER).map(|e| e.reach), Some(Reach::Incomplete));
    l
}

#[test]
fn a_retransmission_is_not_put_off_by_another_neighbours_eviction() {
    // RFC 4861 7.2.2: retransmit "approximately every RetransTimer
    // milliseconds". `YOU`'s last went at 3000; the eviction of `GONE`,
    // whose last went at 3100, does not move `YOU`'s next to 4100.
    let mut l = gone_evicted();
    assert_eq!(solicited(drain(&mut l, 3999)), vec![LATER]);
    assert_eq!(solicited(drain(&mut l, 4000)), vec![YOU]);
}

#[test]
fn a_recreated_entry_waits_retrans_timer_after_its_addresss_last_solicitation() {
    // RFC 4861 7.3.3: "A node MUST NOT send Neighbor Solicitations to the
    // same neighbor more frequently than once every RetransTimer
    // milliseconds." `GONE`'s last went at 3100, before its entry was
    // evicted; a new entry for it solicits no sooner than 4100.
    let mut l = gone_evicted();
    l.want(3400, &hop(GONE));
    assert_eq!(l.nd.entry(GONE).map(|e| e.reach), Some(Reach::Incomplete));
    for t in [3400, 3500, 4000] {
        assert!(!solicited(drain(&mut l, t)).contains(&GONE), "at {t}");
    }
    assert!(solicited(drain(&mut l, 4100)).contains(&GONE));
}

#[test]
fn a_recreated_entry_waits_for_a_retrans_timer_raised_after_the_eviction() {
    // RFC 4861 7.3.3, with RetransTimer raised to 5000 after `GONE`'s
    // entry was evicted: `GONE`'s next solicitation waits until 8100.
    let mut l = gone_evicted();
    let f = icmp6(
        OURS,
        PEER,
        ROUTER,
        ALL_NODES,
        255,
        &ra(64, 0, 0, 5000, None, None),
    );
    l.arrive(3350, Wire { bytes: &f });
    l.want(3400, &hop(GONE));
    assert_eq!(l.nd.entry(GONE).map(|e| e.reach), Some(Reach::Incomplete));
    for t in [3400, 4100, 8099] {
        assert!(!solicited(drain(&mut l, t)).contains(&GONE), "at {t}");
    }
    assert!(solicited(drain(&mut l, 8100)).contains(&GONE));
}

/// RFC 4861 section 4.6: "Nodes MUST silently discard an ND packet that
/// contains an option with length zero"; and section 7.1.1/7.1.2: every
/// included option has a length greater than zero. Wherever the bad
/// option sits, and whatever message carries it, nothing is learned and
/// nothing is answered.
#[test]
fn a_message_with_a_zero_length_option_changes_nothing() {
    let g = solicited_node(ME);
    let mut zero_first = ns(ME, None);
    zero_first.extend_from_slice(&[1, 0, 0, 0, 0, 0, 0, 0]);
    zero_first.extend(link_option(1, PEER));
    let mut zero_after = ns(ME, Some(PEER));
    zero_after.extend_from_slice(&[14, 0, 0, 0, 0, 0, 0, 0]);
    let mut overrun = ns(ME, Some(PEER));
    overrun.extend_from_slice(&[14, 2, 0, 0, 0, 0, 0, 0]);
    let mut short = ns(ME, Some(PEER));
    short.extend_from_slice(&[14, 1, 0, 0]);
    for (name, message) in [
        ("zero-length option first", zero_first),
        ("zero-length option after SLLA", zero_after),
        ("option past the message", overrun),
        ("option header cut short", short),
    ] {
        let mut l = assigned();
        let f = icmp6(group_mac(g), PEER, YOU, g, 255, &message);
        l.arrive(3000, Wire { bytes: &f });
        assert_eq!(l.nd.entry(YOU), None, "{name}: an entry");
        assert!(not_rs(drain(&mut l, 3000)).is_empty(), "{name}: a reply");
    }
    let ra_good = ra(64, 1800, 0, 0, Some(PEER), Some(1400));
    let mut l = assigned();
    let f = icmp6(group_mac(ALL_NODES), PEER, ROUTER, ALL_NODES, 255, &ra_good);
    l.arrive(3000, Wire { bytes: &f });
    assert!(l.nd.entry(ROUTER).is_some(), "the control RA is taken");
    let mut ra_zero = ra_good.clone();
    ra_zero.extend_from_slice(&[3, 0, 0, 0, 0, 0, 0, 0]);
    let mut l = assigned();
    let f = icmp6(group_mac(ALL_NODES), PEER, ROUTER, ALL_NODES, 255, &ra_zero);
    l.arrive(3000, Wire { bytes: &f });
    assert_eq!(l.nd.entry(ROUTER), None, "RA: an entry");
}

fn assigned_with_neighbours(neighbours: usize, neighbours6: usize) -> Link<OwnedLink<Global>> {
    let config = Config {
        neighbours,
        neighbours6,
        ..Config::DEFAULT
    };
    let need = fictionet_layer_link::layout(&config);
    let mut link = Link::new(
        &config,
        Arenas::on(
            Block::repeat(fictionet_layer_link::NO_NEIGHBOUR, need.neighbours, Global).unwrap(),
            Block::repeat(
                fictionet_layer_link::nd::NO_NEIGHBOUR6,
                need.neighbours6,
                Global,
            )
            .unwrap(),
            Block::repeat(fictionet_layer_link::NOTHING_UP, need.owed_up, Global).unwrap(),
            Boxed::new(
                [fictionet_layer_link::nd::NO_OWN; fictionet_layer_link::nd::ADDRESSES6],
                Global,
            )
            .unwrap(),
            Boxed::new(
                [fictionet_layer_link::nd::NO_DEST6; fictionet_layer_link::nd::DESTS6],
                Global,
            )
            .unwrap(),
            Boxed::new(
                [fictionet_layer_link::NOTHING_OWED; fictionet_layer_link::OWED],
                Global,
            )
            .unwrap(),
        ),
        Medium::Ethernet,
        OURS,
        super::link_sources(7),
        fictionet_layer_link::MTU,
    )
    .expect("the configured layout");
    install(&mut link, ME);
    for now in [0, 1000, 2000] {
        drain(&mut link, now);
    }
    assert!(matches!(
        link.pull(2000),
        Pulled::Up(ToIp::Address(AddressReport::Assigned(ME)))
    ));
    link
}

/// Fills the Default Router List at `at`, each router with its link address.
fn two_routers(link: &mut Link<OwnedLink<Global>>, at: u64) {
    for router in [ROUTER, ROUTER + 1] {
        let options = ra(64, 1800, 0, 0, Some(PEER), None);
        let bytes = icmp6(group_mac(ALL_NODES), PEER, router, ALL_NODES, 255, &options);
        link.arrive(at, Wire { bytes: &bytes });
        assert!(link.nd.is_router(router));
        assert!(link.nd.entry(router).is_some());
    }
}

/// The smallest cache has one place beside those of the routers on the Default
/// Router List, whose entries are kept. It resolves the neighbour that takes it.
#[test]
fn the_place_beside_the_routers_looks_its_neighbour_up() {
    let mut link = assigned_with_neighbours(1, 1);
    two_routers(&mut link, 2500);
    link.want(3000, &hop(YOU));
    assert_eq!(solicited(drain(&mut link, 3000)), [YOU]);
    let reply = icmp6(
        OURS,
        PEER,
        YOU,
        ME,
        255,
        &na(false, true, true, YOU, Some(PEER)),
    );
    link.arrive(3010, Wire { bytes: &reply });
    assert!(matches!(link.header(&hop(YOU)), Sending::Now(_)));
}

/// RFC 4861 section 7.3.3 spaces the solicitations of a neighbor by
/// `RetransTimer`. The routers keep their places. `YOU` lost the only other one
/// to `LATER` and is looked up anew
/// 400 ms after its last, so the next is due only past the end of the clock:
/// with no address left, the lookup does not end before it.
#[test]
fn near_the_clock_end_a_lookup_without_an_address_waits_for_its_next_solicitation() {
    let end = u64::MAX - 1;
    let mut link = assigned_with_neighbours(1, 1);
    two_routers(&mut link, end - 800);
    for (at, neighbour) in [(end - 700, YOU), (end - 500, LATER)] {
        link.want(at, &hop(neighbour));
        assert_eq!(solicited(drain(&mut link, at)), [neighbour]);
        let answer = na(false, true, true, neighbour, Some(PEER));
        let bytes = icmp6(OURS, PEER, neighbour, ME, 255, &answer);
        link.arrive(at + 100, Wire { bytes: &bytes });
    }
    link.want(end - 300, &hop(YOU));
    link.call(end - 200, LinkCall::Address(AddressRequest::Withdraw(ME)));
    for at in [end - 200, end] {
        assert_eq!(solicited(drain(&mut link, at)), []);
        let row = link.nd.entry(YOU).map(|e| e.reach);
        assert_eq!(row, Some(Reach::Incomplete), "at the end less {}", end - at);
    }
}

#[test]
fn a_large_neighbour_cache_can_report_each_failed_resolution() {
    let mut link = assigned_with_neighbours(1, 21);
    for offset in 0..20 {
        link.want(3000, &hop(YOU + offset));
    }
    assert_eq!(active(&link), 20);

    for now in [3000, 4000, 5000, 6000] {
        drain(&mut link, now);
    }
    let mut failures = Vec::new();
    while let Pulled::Up(record) = link.pull(6000) {
        if let ToIp::Unreachable(report) = record {
            failures.push(report.next_hop);
        }
    }
    assert_eq!(
        failures,
        (0..20)
            .map(|offset| Address::v6(YOU + offset))
            .collect::<Vec<_>>()
    );
}

#[test]
fn withdrawing_ipv4_does_not_block_ipv6_discovery_with_a_large_arp_table() {
    let mut link = assigned_with_neighbours(16, 8);

    link.call(
        2000,
        LinkCall::Address4(Address4Request::Install(0xc000_0201)),
    );
    for offset in 0..16 {
        link.want(
            3000,
            &Frame {
                next_hop: Address::v4(0xc000_0202 + offset),
                bytes: 40,
                tos: 0,
            },
        );
    }
    link.call(
        3000,
        LinkCall::Address4(Address4Request::Withdraw(0xc000_0201)),
    );
    assert_eq!(link.arp_due, u64::MAX);

    for now in [3000, 4000, 5000] {
        let request = hop(YOU);
        assert!(matches!(link.header(&request), Sending::Later));
        link.want(now, &request);
        assert_eq!(solicited(drain(&mut link, now)), vec![YOU]);
    }
}

#[test]
fn ipv6_resolutions_release_credits_after_the_last_ipv6_address_is_withdrawn() {
    let mut link = assigned_with_neighbours(8, 17);

    for offset in 0..16 {
        link.want(3000, &hop(YOU + offset));
    }
    assert_eq!(active(&link), 16);
    link.call(3000, LinkCall::Address(AddressRequest::Withdraw(ME)));
    link.call(
        3000,
        LinkCall::Address4(Address4Request::Install(0xc000_0201)),
    );

    let request4 = Frame {
        next_hop: Address::v4(0xc000_0202),
        bytes: 40,
        tos: 0,
    };
    assert!(matches!(link.header(&request4), Sending::Later));
    link.want(3000, &request4);
    let requests = drain(&mut link, 3000);
    assert_eq!(requests.len(), 1);
    assert_eq!(requests[0][12..14], [0x08, 0x06]);

    for now in [4000, 5000, 6000] {
        drain(&mut link, now);
    }
    assert_eq!(active(&link), 0);
    let mut failed6 = Vec::new();
    while let Pulled::Up(record) = link.pull(6000) {
        if let ToIp::Unreachable(report) = record
            && matches!(report.next_hop, Address::V6(_))
        {
            failed6.push(report.next_hop);
        }
    }
    assert_eq!(
        failed6,
        (0..16)
            .map(|offset| Address::v6(YOU + offset))
            .collect::<Vec<_>>()
    );

    let next_arp = Frame {
        next_hop: Address::v4(0xc000_0203),
        ..request4
    };
    link.want(6000, &next_arp);
    let requests = drain(&mut link, 6000);
    assert_eq!(requests.len(), 1);
    assert_eq!(requests[0][12..14], [0x08, 0x06]);
}

#[test]
fn zero_upward_notices_suppresses_ordinary_reports_but_keeps_resolution_failures() {
    let config = Config {
        upward_notices: 0,
        ..Config::DEFAULT
    };
    let mut link = Link::new(
        &config,
        super::arenas(),
        Medium::Ethernet,
        OURS,
        super::link_sources(7),
        fictionet_layer_link::MTU,
    )
    .expect("zero upward_notices fits the default array layout");

    install(&mut link, ME);
    for now in [0, 1000, 2000] {
        drain(&mut link, now);
    }
    assert_eq!(link.nd.own[0].state, OwnState::Assigned);
    assert_eq!(link.owed_up_len, 0);
    assert!(matches!(link.pull(2000), Pulled::Nothing));
    assert!(matches!(
        link.call(2000, LinkCall::Parameters),
        LinkAnswer::Parameters(_)
    ));

    link.want(3000, &hop(YOU));
    for now in [3000, 4000, 5000, 6000] {
        drain(&mut link, now);
    }
    assert!(matches!(
        link.pull(6000),
        Pulled::Up(ToIp::Unreachable(report)) if report.next_hop == Address::v6(YOU)
    ));
    assert_eq!(link.owed_up_len, 0);
    assert!(matches!(link.pull(6000), Pulled::Nothing));
}

fn arp_request_frame(sender_link: [u8; 6], sender: u32, target: u32) -> Vec<u8> {
    let mut frame = Vec::with_capacity(60);
    frame.extend_from_slice(&[0xff; 6]);
    frame.extend_from_slice(&sender_link);
    frame.extend_from_slice(&0x0806u16.to_be_bytes());
    frame.extend_from_slice(&[0, 1, 8, 0, 6, 4, 0, 1]);
    frame.extend_from_slice(&sender_link);
    frame.extend_from_slice(&sender.to_be_bytes());
    frame.extend_from_slice(&[0; 6]);
    frame.extend_from_slice(&target.to_be_bytes());
    frame.resize(60, 0);
    frame
}

/// Solicitations without a link address from sources the cache does not
/// hold queue no answers, so the link still reads and answers an ARP
/// request.
#[test]
fn unanswered_solicitations_leave_room_for_arp() {
    let mut l = assigned();
    l.call(
        2000,
        LinkCall::Address4(Address4Request::Install(0xc000_0201)),
    );
    for i in 0x10u128..0x18 {
        let source = 0xfe80_0000_0000_0000_0000_0000_0000_0000 | i;
        let f = icmp6(OURS, PEER, source, ME, 255, &ns(ME, None));
        l.arrive(3000, Wire { bytes: &f });
    }
    assert_eq!(l.owed_len, 0);
    assert!(not_rs(drain(&mut l, 3000)).is_empty());
    let req = arp_request_frame(PEER, 0xc000_0202, 0xc000_0201);
    l.arrive(3100, Wire { bytes: &req });
    let replies = drain(&mut l, 3100);
    assert!(
        replies.iter().any(|f| f[12..14] == [0x08, 0x06]),
        "expected an ARP reply, got {replies:?}"
    );
}

/// After solicitations without a link address from sources the cache does
/// not hold, one with its address is learned and answered.
#[test]
fn unanswered_solicitations_leave_room_for_an_assigned_ns() {
    let mut l = assigned();
    for i in 0x10u128..0x18 {
        let source = 0xfe80_0000_0000_0000_0000_0000_0000_0000 | i;
        let f = icmp6(OURS, PEER, source, ME, 255, &ns(ME, None));
        l.arrive(3000, Wire { bytes: &f });
    }
    let _ = drain(&mut l, 3000);
    assert_eq!(l.owed_len, 0);
    let ninth = 0xfe80_0000_0000_0000_0000_0000_0000_0018u128;
    let f = icmp6(OURS, OTHER, ninth, ME, 255, &ns(ME, Some(OTHER)));
    l.arrive(3100, Wire { bytes: &f });
    assert!(l.nd.entry(ninth).is_some(), "learned");
    let replies = drain(&mut l, 3100);
    assert!(not_rs(replies).iter().any(|s| s.kind == 136), "answered");
}

#[test]
fn a_solicitation_cannot_teach_a_link_address_when_the_reply_queue_is_full() {
    let mut l = assigned();
    for offset in 0..l.owed.len() {
        let source = YOU + offset as u128;
        let solicitation = icmp6(OURS, PEER, source, ME, 255, &ns(ME, Some(PEER)));
        l.arrive(
            3000,
            Wire {
                bytes: &solicitation,
            },
        );
    }
    assert_eq!(l.owed_len, l.owed.len());

    let source = YOU + l.owed.len() as u128;
    let solicitation = icmp6(OURS, OTHER, source, ME, 255, &ns(ME, Some(OTHER)));
    l.arrive(
        3000,
        Wire {
            bytes: &solicitation,
        },
    );
    assert_eq!(l.nd.entry(source), None);
    let replies = not_rs(drain(&mut l, 3000));
    assert_eq!(replies.len(), l.owed.len());
    assert!(
        replies
            .iter()
            .all(|reply| reply.kind == 136 && reply.to == PEER)
    );
}

/// A Router Advertisement's Retrans Timer and Reachable Time are floored at
/// 100 ms, as Linux floors them (ndisc_router_discovery: HZ/10), so an
/// advertisement cannot have the host solicit every millisecond; Reachable
/// Time is capped at RFC 4861 section 6.2.1's MAX_REACHABLE_TIME,
/// 3,600,000 ms.
#[test]
fn advertised_neighbour_timers_are_kept_within_bounds() {
    let mut l = assigned();
    let advertisement = icmp6(
        group_mac(ALL_NODES),
        PEER,
        ROUTER,
        ALL_NODES,
        255,
        &ra(64, 1800, 1, 1, None, None),
    );
    l.arrive(
        10,
        Wire {
            bytes: &advertisement,
        },
    );
    assert_eq!(l.nd.retrans_ms, 100);
    assert_eq!(l.nd.base_reachable_ms, 100);
    let advertisement = icmp6(
        group_mac(ALL_NODES),
        PEER,
        ROUTER,
        ALL_NODES,
        255,
        &ra(64, 1800, u32::MAX, 2000, None, None),
    );
    l.arrive(
        20,
        Wire {
            bytes: &advertisement,
        },
    );
    assert_eq!(l.nd.base_reachable_ms, 3_600_000);
}

fn assigned_with_destinations(capacity: usize) -> Link<super::link::Heap> {
    let config = Config {
        destinations6: capacity,
        ..Config::DEFAULT
    };
    let mut l = Link::new(
        &config,
        super::link::heap(&config, None),
        Medium::Ethernet,
        OURS,
        super::link_sources(7),
        fictionet_layer_link::MTU,
    )
    .expect("configured arenas");
    install(&mut l, ME);
    drain(&mut l, 0);
    drain(&mut l, 1000);
    drain(&mut l, 2000);
    assert!(l.nd.own_in(ME, OwnState::Assigned));
    l
}

fn send_ipv6<M: Memory>(l: &mut Link<M>, now: u64, next_hop: u128, destination: u128) {
    let mut out = vec![0u8; HEADER + 40];
    out[HEADER] = 0x60;
    out[HEADER + 8..HEADER + 24].copy_from_slice(&ME.to_be_bytes());
    out[HEADER + 24..HEADER + 40].copy_from_slice(&destination.to_be_bytes());
    assert!(matches!(l.header(&hop(next_hop)), Sending::Now(_)));
    l.wrap(now, &hop(next_hop), &mut out);
}

#[test]
fn destination_arena_capacities_work_through_redirect_and_send() {
    let far = |n: u128| 0x2001_0db8_0000_0000_0000_0000_0000_0100 + n;

    // Zero capacity: sends succeed without caching, Redirect is ignored, and
    // router collection runs cleanly.
    let mut zero = assigned_with_destinations(0);
    send_through_router(&mut zero, far(0));
    assert_eq!(zero.nd.first_hop(far(0)), None);
    let redir0 = icmp6(
        OURS,
        PEER,
        ROUTER,
        ME,
        255,
        &redirect(YOU, far(0), Some(OTHER)),
    );
    assert!(matches!(
        zero.arrive(2200, Wire { bytes: &redir0 }),
        Arrival::Done
    ));
    assert_eq!(zero.nd.first_hop(far(0)), None);
    assert_eq!(zero.nd.entry(YOU), None);
    assert_eq!(zero.destination(&Address::v6(YOU)), None);
    zero.nd.drop_router(ROUTER);
    assert_eq!(zero.nd.first_hop(far(0)), None);

    // Nondefault small capacity (2): caches up to 2 entries, follows a Redirect
    // from the cached first hop, updates send lookup, evicts on overflow, and
    // drops collected router entries when the router expires.
    let mut two = assigned_with_destinations(2);
    send_through_router(&mut two, far(0));
    send_through_router(&mut two, far(1));
    assert_eq!(two.nd.first_hop(far(0)), Some(ROUTER));
    assert_eq!(two.nd.first_hop(far(1)), Some(ROUTER));

    let redir = icmp6(
        OURS,
        PEER,
        ROUTER,
        ME,
        255,
        &redirect(YOU, far(0), Some(OTHER)),
    );
    assert!(matches!(
        two.arrive(2200, Wire { bytes: &redir }),
        Arrival::Done
    ));
    assert_eq!(two.nd.first_hop(far(0)), Some(YOU));
    assert_eq!(two.destination(&Address::v6(YOU)), Some(OTHER));
    send_ipv6(&mut two, 2250, YOU, far(0));
    assert_eq!(two.nd.first_hop(far(0)), Some(YOU));

    // Adding a 3rd destination evicts the oldest (far(0)); a subsequent Redirect
    // for far(0) is no longer from a cached first hop and is ignored.
    send_through_router(&mut two, far(2));
    assert_eq!(two.nd.first_hop(far(0)), None);
    assert_eq!(two.nd.first_hop(far(1)), Some(ROUTER));
    assert_eq!(two.nd.first_hop(far(2)), Some(ROUTER));
    let other_target = YOU + 1;
    let stale_redir = icmp6(
        OURS,
        PEER,
        ROUTER,
        ME,
        255,
        &redirect(other_target, far(0), Some(OTHER)),
    );
    assert!(matches!(
        two.arrive(
            2300,
            Wire {
                bytes: &stale_redir
            }
        ),
        Arrival::Done
    ));
    assert_eq!(two.nd.first_hop(far(0)), None);
    assert_eq!(two.nd.entry(other_target), None);

    // Router withdrawal collects remaining entries routed via ROUTER.
    let expired = icmp6(
        group_mac(ALL_NODES),
        PEER,
        ROUTER,
        ALL_NODES,
        255,
        &ra(64, 0, 0, 0, Some(PEER), None),
    );
    two.arrive(2350, Wire { bytes: &expired });
    assert_eq!(two.nd.first_hop(far(1)), None);
    assert_eq!(two.nd.first_hop(far(2)), None);

    // Nondefault larger capacity (12): holds more than the default 8 entries,
    // updates via Redirect, evicts only after the 12th slot fills, and leaves
    // redirected entries intact on router collection.
    let mut twelve = assigned_with_destinations(12);
    for i in 0..10u128 {
        send_through_router(&mut twelve, far(i));
    }
    let redir9 = icmp6(
        OURS,
        PEER,
        ROUTER,
        ME,
        255,
        &redirect(YOU, far(9), Some(OTHER)),
    );
    assert!(matches!(
        twelve.arrive(2200, Wire { bytes: &redir9 }),
        Arrival::Done
    ));
    assert_eq!(twelve.nd.first_hop(far(9)), Some(YOU));
    assert_eq!(twelve.destination(&Address::v6(YOU)), Some(OTHER));

    send_through_router(&mut twelve, far(10));
    send_through_router(&mut twelve, far(11));
    assert_eq!(twelve.nd.first_hop(far(0)), Some(ROUTER));
    assert_eq!(twelve.nd.first_hop(far(9)), Some(YOU));

    send_through_router(&mut twelve, far(12));
    assert_eq!(twelve.nd.first_hop(far(0)), None);
    assert_eq!(twelve.nd.first_hop(far(9)), Some(YOU));
    assert_eq!(twelve.nd.first_hop(far(12)), Some(ROUTER));

    twelve.nd.drop_router(ROUTER);
    assert_eq!(twelve.nd.first_hop(far(9)), Some(YOU));
    assert_eq!(twelve.nd.first_hop(far(12)), None);
}

/// An address test's solicitation the layer below answers "later" for at
/// the time it is offered is not offered again at that time; the link asks
/// to be polled at the next time, and offers it then.
#[test]
fn a_deferred_address_test_is_offered_again_at_the_next_time() {
    let mut l = made(Medium::Ethernet, OURS, 7);
    install(&mut l, ME);
    let mut at = None;
    let mut now = 0;
    'time: while now < 10_000 {
        while let Some(h) = l.prepare(now) {
            let mut out = vec![0xaa; h.len];
            // Ethernet header 14, IPv6 40, solicitation 24, nonce option 8.
            if h.len == 86 {
                l.deferred(now);
                at = Some(now);
                break 'time;
            }
            l.emit(now, &mut out);
        }
        now = l.wake().max(now + 1);
    }
    let at = at.expect("the solicitation is offered");
    assert!(l.prepare(at).is_none(), "not offered again at {at}");
    assert_eq!(l.wake(), at + 1, "polled again at the next time");
    assert!(l.nd.own_in(ME, OwnState::Tentative));
    let sent = not_rs(drain(&mut l, at + 1));
    assert_eq!(sent.len(), 1, "offered again at {}", at + 1);
    assert_eq!(sent[0].kind, 135);
    assert_eq!(sent[0].target, Some(ME));
}

/// An anycast advertisement the layer below answers "later" for up to the
/// end of its delay window (`MAX_ANYCAST_DELAY_TIME` after the solicitation)
/// is offered at the next time, not dropped as expired: the deferral moves
/// its deadline to the next time, as for every other frame.
#[test]
fn an_anycast_advertisement_deferred_at_the_end_of_its_delay_is_sent_at_the_next_time() {
    let mut l = made(Medium::Ethernet, OURS, 7);
    l.request(
        0,
        AddressRequest::Install {
            address: ME,
            anycast: true,
            preferred_lifetime: None,
            valid_lifetime: None,
        },
    );
    let _ = pull_all(&mut l, 0);
    let g = solicited_node(ME);
    let f = icmp6(group_mac(g), PEER, YOU, g, 255, &ns(ME, Some(PEER)));
    l.arrive(100, Wire { bytes: &f });
    for now in 100..=1100u64 {
        while l.prepare(now).is_some() {
            l.deferred(now);
        }
    }
    let sent = not_rs(drain(&mut l, 1101));
    assert_eq!(sent.len(), 1, "offered at 1101, after the deferral at 1100");
    assert_eq!(sent[0].kind, 136);
    assert_eq!(sent[0].target, Some(ME));
    assert!(not_rs(drain(&mut l, 1102)).is_empty(), "sent once");
}

/// Deferred to the end of its window and not deferred at the next time,
/// the advertisement is not kept past that time.
#[test]
fn an_anycast_advertisement_not_deferred_at_the_end_of_its_delay_expires() {
    let mut l = made(Medium::Ethernet, OURS, 7);
    l.request(
        0,
        AddressRequest::Install {
            address: ME,
            anycast: true,
            preferred_lifetime: None,
            valid_lifetime: None,
        },
    );
    let _ = pull_all(&mut l, 0);
    let g = solicited_node(ME);
    let f = icmp6(group_mac(g), PEER, YOU, g, 255, &ns(ME, Some(PEER)));
    l.arrive(100, Wire { bytes: &f });
    for now in 100..=1099u64 {
        while l.prepare(now).is_some() {
            l.deferred(now);
        }
    }
    assert!(
        not_rs(drain(&mut l, 1101)).is_empty(),
        "expired at 1101: no deferral at 1100"
    );
}

/// The same when the layer below says it is unblocked after the deferral:
/// the deadline was still moved to the next time.
#[test]
fn an_anycast_advertisement_deferred_at_the_end_of_its_delay_is_sent_after_unblocked() {
    let mut l = made(Medium::Ethernet, OURS, 7);
    l.request(
        0,
        AddressRequest::Install {
            address: ME,
            anycast: true,
            preferred_lifetime: None,
            valid_lifetime: None,
        },
    );
    let _ = pull_all(&mut l, 0);
    let g = solicited_node(ME);
    let f = icmp6(group_mac(g), PEER, YOU, g, 255, &ns(ME, Some(PEER)));
    l.arrive(100, Wire { bytes: &f });
    for now in 100..=1100u64 {
        while l.prepare(now).is_some() {
            l.deferred(now);
        }
    }
    l.unblocked();
    let sent = not_rs(drain(&mut l, 1101));
    assert_eq!(sent.len(), 1, "offered at 1101, after the deferral at 1100");
    assert_eq!(sent[0].kind, 136);
}

/// Deferred at the end of its window and again at the next time, the
/// advertisement is still owed after a further poll at that time, and is
/// offered at the time after: each deferral moves its deadline one time.
#[test]
fn an_anycast_advertisement_deferred_twice_past_its_window_is_sent_after() {
    let mut l = made(Medium::Ethernet, OURS, 7);
    l.request(
        0,
        AddressRequest::Install {
            address: ME,
            anycast: true,
            preferred_lifetime: None,
            valid_lifetime: None,
        },
    );
    let _ = pull_all(&mut l, 0);
    let g = solicited_node(ME);
    let f = icmp6(group_mac(g), PEER, YOU, g, 255, &ns(ME, Some(PEER)));
    l.arrive(100, Wire { bytes: &f });
    for now in 100..=1101u64 {
        while l.prepare(now).is_some() {
            l.deferred(now);
        }
    }
    assert!(l.prepare(1101).is_none(), "held at 1101");
    let sent = not_rs(drain(&mut l, 1102));
    assert_eq!(
        sent.len(),
        1,
        "offered at 1102, after the deferrals at 1100 and 1101"
    );
    assert_eq!(sent[0].kind, 136);
}

/// The same when, at the next time, a message from the neighbour gives a new
/// link address before the advertisement is offered: learning the address
/// retargets the advertisement and does not drop it as expired, since the
/// deferral at the end of its window moved its deadline to that time.
#[test]
fn an_anycast_advertisement_deferred_at_the_end_of_its_delay_survives_a_new_link_address() {
    let mut l = made(Medium::Ethernet, OURS, 7);
    l.request(
        0,
        AddressRequest::Install {
            address: ME,
            anycast: true,
            preferred_lifetime: None,
            valid_lifetime: None,
        },
    );
    let _ = pull_all(&mut l, 0);
    let g = solicited_node(ME);
    let f = icmp6(group_mac(g), PEER, YOU, g, 255, &ns(ME, Some(PEER)));
    l.arrive(100, Wire { bytes: &f });
    for now in 100..=1100u64 {
        while l.prepare(now).is_some() {
            l.deferred(now);
        }
    }
    let update = icmp6(
        OURS,
        OTHER,
        YOU,
        ME,
        255,
        &na(false, false, true, YOU, Some(OTHER)),
    );
    l.arrive(1101, Wire { bytes: &update });
    assert_eq!(l.nd.resolved(YOU), Some(OTHER));
    let sent = not_rs(drain(&mut l, 1101));
    assert_eq!(sent.len(), 1, "offered at 1101, after the deferral at 1100");
    assert_eq!(sent[0].kind, 136);
    assert_eq!(sent[0].target, Some(ME));
}

/// The parameters pulled up at `now`, in order.
fn parameters_pulled(
    l: &mut Link<OwnedLink<Global>>,
    now: u64,
) -> Vec<fictionet_interface_packets::LinkParameters> {
    let mut got = Vec::new();
    while let Pulled::Up(item) = l.pull(now) {
        if let ToIp::Parameters(p) = item {
            got.push(p);
        }
    }
    got
}

/// RFC 4861 6.3.6 and 5.2: the default router the link selects is handed up
/// whenever it changes, even when LinkMTU and CurHopLimit stay as they were:
/// the first advertisement from a router with a nonzero Router Lifetime, with
/// no Cur Hop Limit and no MTU option, names it, and the end of its lifetime
/// names none.
#[test]
fn a_new_default_router_is_handed_up_with_unchanged_parameters() {
    let mut l = assigned();
    let _ = pull_all(&mut l, 2000);
    let before = l.parameters();
    assert_eq!(before.router, 0, "no default router yet");
    let f = icmp6(
        group_mac(ALL_NODES),
        PEER,
        ROUTER,
        ALL_NODES,
        255,
        &ra(0, 10, 0, 0, Some(PEER), None),
    );
    l.arrive(3000, Wire { bytes: &f });
    assert_eq!(
        parameters_pulled(&mut l, 3000),
        vec![fictionet_interface_packets::LinkParameters {
            router: ROUTER,
            ..before
        }],
        "LinkMTU and CurHopLimit unchanged, the new default router handed up"
    );
    drain(&mut l, 13_000);
    assert!(!l.nd.is_router(ROUTER), "RFC 4861 6.3.5: timed out");
    assert_eq!(
        parameters_pulled(&mut l, 13_000),
        vec![before],
        "the router's expiry leaves no default router, handed up"
    );
}

/// A queued advertisement report must not hide the expiry of its router.
#[test]
fn a_full_notice_queue_does_not_hide_router_expiry() {
    let config = Config {
        upward_notices: 1,
        ..Config::DEFAULT
    };
    let mut link = Link::new(
        &config,
        super::arenas(),
        Medium::Ethernet,
        OURS,
        super::link_sources(7),
        fictionet_layer_link::MTU,
    )
    .expect("one upward notice fits the default array layout");
    install(&mut link, ME);
    for now in [0, 1000, 2000] {
        drain(&mut link, now);
    }
    let _ = pull_all(&mut link, 2000);

    let frame = icmp6(
        group_mac(ALL_NODES),
        PEER,
        ROUTER,
        ALL_NODES,
        255,
        &ra(0, 1, 0, 0, Some(PEER), None),
    );
    link.arrive(3000, Wire { bytes: &frame });
    assert_eq!(link.owed_up_len, 1);
    assert_eq!(link.parameters().router, ROUTER);

    let reports = parameters_pulled(&mut link, 4000);
    assert!(!link.nd.is_router(ROUTER));
    assert_eq!(reports.last().map(|report| report.router), Some(0));
}

/// Fails the address resolution of `router` from `now`: it is wanted, and
/// none of its solicitations is answered. Returns the routers named by the
/// parameters handed up meanwhile.
fn fail_resolution_of(l: &mut Link<OwnedLink<Global>>, router: u128, now: u64) -> Vec<u128> {
    l.want(now, &hop(router));
    let mut tried = 0;
    let mut named = Vec::new();
    for t in (now..now + 5000).step_by(100) {
        tried += solicited(drain(l, t))
            .iter()
            .filter(|s| **s == router)
            .count();
        named.extend(parameters_pulled(l, t).iter().map(|p| p.router));
    }
    assert!(tried > 0, "{router:x} is solicited");
    named
}

/// RFC 4861 6.3.6: with no router known reachable, "routers SHOULD be
/// selected in a round-robin fashion". The routers advertise no link
/// address, so neither has a Neighbor Cache entry; the first listed is the
/// default router. Each failed resolution passes over the router that
/// failed: the default router becomes the next listed after it, wrapping,
/// and IP is handed the parameters naming it.
#[test]
fn a_router_whose_resolution_failed_passes_the_default_to_the_next() {
    let mut l = assigned();
    let _ = pull_all(&mut l, 2000);
    let first = ROUTER;
    let second = ROUTER + 1;
    for (router, mac) in [(first, PEER), (second, OTHER)] {
        let f = icmp6(
            group_mac(ALL_NODES),
            mac,
            router,
            ALL_NODES,
            255,
            &ra(0, 1800, 0, 0, None, None),
        );
        l.arrive(3000, Wire { bytes: &f });
    }
    assert_eq!(l.nd.entry(first), None);
    assert_eq!(l.nd.entry(second), None);
    let named: Vec<u128> = parameters_pulled(&mut l, 3000)
        .iter()
        .map(|p| p.router)
        .collect();
    assert_eq!(named, vec![first], "the first listed router is the default");
    assert_eq!(
        fail_resolution_of(&mut l, first, 3001),
        vec![second],
        "the first failed: the second is the default"
    );
    assert_eq!(l.nd.default_router(), second);
    assert_eq!(
        fail_resolution_of(&mut l, second, 9001),
        vec![first],
        "the second failed: wrapping, the first is the default again"
    );
    assert_eq!(l.nd.default_router(), first);
}

/// Fails the address resolution of `router` from `now`, as
/// `fail_resolution_of` does, and returns, for the step at which its
/// unreachable notice is queued, how much the upward queue grew in that step
/// and what is then handed up (`unreach:<router>`, `params:<router>`).
fn upward_at_failure(
    l: &mut Link<OwnedLink<Global>>,
    router: u128,
    now: u64,
) -> (usize, Vec<String>) {
    l.want(now, &hop(router));
    for t in (now..now + 5000).step_by(100) {
        let before = l.owed_up_len;
        drain(l, t);
        let grown = l.owed_up_len - before;
        let mut items = Vec::new();
        while let Pulled::Up(item) = l.pull(t) {
            items.push(match item {
                ToIp::Unreachable(u) if u.next_hop == Address::v6(router) => {
                    format!("unreach:{router:x}")
                }
                ToIp::Parameters(p) => format!("params:{:x}", p.router),
                other => format!("other:{other:?}"),
            });
        }
        if items.iter().any(|i| *i == format!("unreach:{router:x}")) {
            return (grown, items);
        }
    }
    panic!("the resolution of {router:x} did not fail");
}

/// RFC 4861 6.3.6 and 7.3.3: a failed address resolution queues one
/// unreachable notice, and passing the router over queues the parameters as
/// well exactly when the default router IP was told of changes. The second
/// listed router failing leaves the first the default: the queue grows by
/// one. The first failing makes the second the default: it grows by two.
#[test]
fn a_failed_router_resolution_queues_parameters_only_when_the_default_changes() {
    let mut l = assigned();
    let _ = pull_all(&mut l, 2000);
    let first = ROUTER;
    let second = ROUTER + 1;
    for (router, mac) in [(first, PEER), (second, OTHER)] {
        let f = icmp6(
            group_mac(ALL_NODES),
            mac,
            router,
            ALL_NODES,
            255,
            &ra(0, 1800, 0, 0, None, None),
        );
        l.arrive(3000, Wire { bytes: &f });
    }
    let named: Vec<u128> = parameters_pulled(&mut l, 3000)
        .iter()
        .map(|p| p.router)
        .collect();
    assert_eq!(named, vec![first], "the first listed router is the default");
    assert_eq!(
        upward_at_failure(&mut l, second, 3001),
        (1, vec![format!("unreach:{second:x}")]),
        "the second failed: the first stays the default, only the unreachable notice"
    );
    assert_eq!(l.nd.default_router(), first);
    assert_eq!(
        upward_at_failure(&mut l, first, 9001),
        (
            2,
            vec![format!("unreach:{first:x}"), format!("params:{second:x}")]
        ),
        "the first failed: the second is the default, handed up after the unreachable notice"
    );
    assert_eq!(l.nd.default_router(), second);
}

/// Takes every frame and every report the link owes at `now`, as the stack
/// does, and answers the frames.
fn settle<M: Memory>(l: &mut Link<M>, now: u64) -> Vec<Vec<u8>> {
    let mut frames = drain(l, now);
    while !matches!(l.pull(now), Pulled::Nothing) {
        frames.extend(drain(l, now));
    }
    frames
}

/// A link of the default sizes sends to X every 100 ms from 3.1 s to 120 s.
/// X was learned STALE at `PEER` and has moved to `OTHER`, from where it
/// answers a multicast solicitation. The host also wants, every `dead`
/// milliseconds, one more address that never answers. How many sends went to
/// X's new link address.
fn sends_to_a_moved_neighbour(dead: Option<u64>) -> usize {
    let x = 0xfe80_0000_0000_0000_0000_0000_0000_0500;
    let mut l = Link::new(
        &Config::DEFAULT,
        super::arenas(),
        Medium::Ethernet,
        OURS,
        super::link_sources(7),
        fictionet_layer_link::MTU,
    )
    .expect("the default layout");
    install(&mut l, ME);
    for t in [0, 1000, 2000] {
        settle(&mut l, t);
    }
    let f = icmp6(OURS, PEER, x, ME, 255, &ns(ME, Some(PEER)));
    l.arrive(3000, Wire { bytes: &f });
    settle(&mut l, 3000);
    let mut arrived = 0;
    for t in (3100..120_000).step_by(10) {
        if dead.is_some_and(|every| t % every == 0) {
            l.want(t, &hop(x + u128::from(t)));
        }
        if t % 100 == 0 {
            match l.send_to(&hop(x)) {
                SendTo::Now(to) => {
                    l.wrap(t, &hop(x), &mut [0; HEADER + 40]);
                    arrived += usize::from(to == OTHER);
                }
                SendTo::Later => l.want(t, &hop(x)),
                SendTo::Never(why) => panic!("refused: {why:?}"),
            }
        }
        for f in settle(&mut l, t) {
            let sent = read(&f);
            if (sent.kind == 135) & (sent.target == Some(x)) & (f[0] == 0x33) {
                let answer = na(false, true, true, x, Some(OTHER));
                let f = icmp6(OURS, OTHER, x, ME, 255, &answer);
                l.arrive(t, Wire { bytes: &f });
            }
        }
    }
    arrived
}

/// Sends to addresses that never answer do not keep a neighbour that moved
/// from being resolved again (RFC 4861 section 7.3.3): an address whose
/// resolution failed gives up its place at once.
#[test]
fn sends_to_dead_addresses_do_not_starve_a_moved_neighbour() {
    let alone = sends_to_a_moved_neighbour(None);
    assert!(alone > 1000, "control: {alone} sends of 1169 arrived");
    let beside = sends_to_a_moved_neighbour(Some(500));
    assert!(
        beside >= alone,
        "a dead address each 500 ms: {beside} sends arrived, {alone} without"
    );
}

fn made_router() -> Link<RouterLink> {
    Link::new(
        &Config::DEFAULT,
        Arenas::router(),
        Medium::Ethernet,
        OURS,
        super::link_sources(7),
        fictionet_layer_link::MTU,
    )
    .expect("the default layout")
}

/// A router's link with `ME` on it, its test over.
fn assigned_router() -> Link<RouterLink> {
    let mut l = made_router();
    install(&mut l, ME);
    drain(&mut l, 0);
    drain(&mut l, 1000);
    drain(&mut l, 2000);
    assert!(l.nd.own_in(ME, OwnState::Assigned));
    l
}

#[test]
fn a_router_solicits_no_routers() {
    let mut l = made_router();
    install(&mut l, ME);
    for now in (0..60_000).step_by(100) {
        for f in drain(&mut l, now) {
            assert_ne!(read(&f).kind, 133, "RFC 4861 6.3.7: a host does");
        }
    }
}

#[test]
fn a_router_says_so_when_it_answers_a_solicitation() {
    let mut l = assigned_router();
    let g = solicited_node(ME);
    let f = icmp6(group_mac(g), PEER, YOU, g, 255, &ns(ME, Some(PEER)));
    l.arrive(3000, Wire { bytes: &f });
    let sent = not_rs(drain(&mut l, 3000));
    assert_eq!(sent.len(), 1);
    assert_eq!(
        (sent[0].kind, sent[0].flags),
        (136, 0xe0),
        "RFC 4861 4.4: router, solicited, override"
    );
}

#[test]
fn a_router_does_not_learn_from_an_advertisement_or_a_redirect() {
    let mut l = assigned_router();
    let f = icmp6(
        group_mac(ALL_NODES),
        PEER,
        ROUTER,
        ALL_NODES,
        255,
        &ra(64, 1800, 0, 0, Some(PEER), Some(1400)),
    );
    l.arrive(3000, Wire { bytes: &f });
    assert_eq!((l.nd.default_router(), l.nd.entry(ROUTER)), (0, None));
    assert_ne!(l.nd.link_mtu, 1400);

    // The neighbour `ROUTER` is the first hop of a packet it passes on.
    let g = solicited_node(ME);
    let f = icmp6(group_mac(g), PEER, ROUTER, g, 255, &ns(ME, Some(PEER)));
    l.arrive(3000, Wire { bytes: &f });
    drain(&mut l, 3000);
    let far: u128 = 0x2001_0db8_0000_0000_0000_0000_0000_0009;
    let mut out = vec![0u8; HEADER + 40];
    out[HEADER + 24..].copy_from_slice(&far.to_be_bytes());
    assert!(matches!(l.header(&hop(ROUTER)), Sending::Now(_)));
    l.wrap(3000, &hop(ROUTER), &mut out);
    assert_eq!(l.nd.first_hop(far), Some(ROUTER));
    let m = redirect(YOU, far, Some(OTHER));
    let f = icmp6(OURS, PEER, ROUTER, ME, 255, &m);
    l.arrive(3000, Wire { bytes: &f });
    assert_eq!(
        l.nd.first_hop(far),
        Some(ROUTER),
        "RFC 4861 8.2: a router must not update its tables for a Redirect"
    );
    assert_eq!(l.nd.entry(YOU), None);
}

/// RFC 4861 section 6.3.4: the host takes the advertised MTU and hop limit, so
/// IP hears of the last ones, however many notices wait.
#[test]
fn a_change_of_the_parameters_with_the_notices_full_is_handed_up_later() {
    for lifetime in [1800, 0] {
        let config = Config {
            upward_notices: 1,
            ..Config::DEFAULT
        };
        let mut l = Link::new(
            &config,
            super::arenas(),
            Medium::Ethernet,
            OURS,
            super::link_sources(7),
            fictionet_layer_link::MTU,
        )
        .expect("one upward notice fits the default array layout");
        install(&mut l, ME);
        for now in [0, 1000, 2000] {
            drain(&mut l, now);
        }
        let _ = pull_all(&mut l, 2000);
        for (hops, mtu) in [(10, 1500), (20, 1500), (20, 1400)] {
            let m = ra(hops, lifetime, 0, 0, Some(PEER), Some(mtu));
            let f = icmp6(group_mac(ALL_NODES), PEER, ROUTER, ALL_NODES, 255, &m);
            l.arrive(3000, Wire { bytes: &f });
        }
        let now = l.parameters();
        assert_eq!((now.cur_hop_limit, now.link_mtu), (20, 1400));
        assert_eq!(parameters_pulled(&mut l, 3000).last(), Some(&now));
    }
}

/// A neighbor learned from a solicitation after its lookup ended for lack of a
/// source keeps the queued failure's reason as `NoSource` rather than reporting
/// `PlaceNeeded` when no cache place was needed.
#[test]
fn a_solicitation_does_not_rewrite_a_no_source_notice_as_place_needed() {
    let mut l = assigned();

    // Start a lookup for YOU, send its first solicitation, then withdraw ME
    // so no usable or tentative IPv6 source remains.
    l.want(3000, &hop(YOU));
    assert!(solicited(drain(&mut l, 3000)).contains(&YOU));
    l.request(3000, AddressRequest::Withdraw(ME));

    // At 4000 timers run unsendable6, queuing OwedUp::NoSource(YOU) without
    // pulling upward notices yet.
    let _ = drain(&mut l, 4000);

    // Reinstall ME and emit its duplicate-detection probe without pulling
    // upward notices.
    l.request(
        4000,
        AddressRequest::Install {
            address: ME,
            anycast: false,
            preferred_lifetime: None,
            valid_lifetime: None,
        },
    );
    let _ = drain(&mut l, 4000);

    // At 5000 an incoming solicitation from YOU targeting ME finishes DAD on
    // ME and learns YOU while the queued NoSource notice is still pending.
    let f = icmp6(OURS, PEER, YOU, ME, 255, &ns(ME, Some(PEER)));
    l.arrive(5000, Wire { bytes: &f });
    assert_eq!(l.nd.resolved(YOU), Some(PEER));

    let mut saw_no_source = false;
    while let Pulled::Up(report) = l.pull(5000) {
        if let ToIp::Unreachable(lost) = report
            && lost.next_hop == Address::v6(YOU)
        {
            assert!(matches!(
                lost.reason,
                fictionet_interface_packets::UnreachableReason::NoSource
            ));
            saw_no_source = true;
        }
    }
    assert!(saw_no_source);
}

#[test]
fn a_lookup_ends_after_three_retrans_timers_while_addresses_are_replaced() {
    let mut l = assigned();
    l.want(3000, &hop(YOU));
    assert_eq!(solicited(drain(&mut l, 3000)), vec![YOU]);

    // Withdraw the assigned unicast address and keep replacing tentative
    // addresses before duplicate address detection finishes.
    let mut current = ME + 1;
    l.request(3100, AddressRequest::Withdraw(ME));
    install(&mut l, current);
    drain(&mut l, 3100);

    for (at, next) in [(3900, ME + 2), (4700, ME + 3), (5500, ME + 4)] {
        drain(&mut l, at);
        assert!(
            l.resolving(Address::v6(YOU)),
            "lookup should still wait under test before three RetransTimers (at {at})"
        );
        l.request(at, AddressRequest::Withdraw(current));
        current = next;
        install(&mut l, current);
        drain(&mut l, at);
    }

    assert!(
        l.wake() <= 6000,
        "link must schedule a wake by three RetransTimers after the last solicitation, got {}",
        l.wake()
    );
    let _ = drain(&mut l, 6000);
    assert!(
        !l.resolving(Address::v6(YOU)),
        "lookup must end after three RetransTimers without a usable source"
    );
    assert!(
        !l.resolution_failed(Address::v6(YOU)),
        "ending without a source must not remember a failure cooldown"
    );
    let mut saw_no_source = false;
    while let Pulled::Up(item) = l.pull(6000) {
        if let ToIp::Unreachable(report) = item
            && report.next_hop == Address::v6(YOU)
            && matches!(
                report.reason,
                fictionet_interface_packets::UnreachableReason::NoSource
            )
        {
            saw_no_source = true;
        }
    }
    assert!(
        saw_no_source,
        "IP must be told the lookup ended without a source"
    );

    // Once the latest tentative address finishes testing, a fresh lookup sends
    // all three solicitations.
    let _ = drain(&mut l, 6600);
    let _ = pull_all(&mut l, 6600);
    l.want(6600, &hop(YOU));
    let mut sent = 0;
    for at in [6600, 7600, 8600] {
        sent += solicited(drain(&mut l, at))
            .into_iter()
            .filter(|&a| a == YOU)
            .count();
    }
    assert_eq!(sent, 3, "next lookup must send all three solicitations");
}

#[test]
fn a_lookup_with_no_solicitation_sent_ends_after_three_retrans_timers_under_test() {
    let mut l = assigned();
    // Start a lookup while ME is assigned, then replace ME with tentative
    // addresses before its first solicitation is emitted.
    l.want(3000, &hop(YOU));
    let mut current = ME + 1;
    l.request(3000, AddressRequest::Withdraw(ME));
    install(&mut l, current);
    drain(&mut l, 3000);

    for (at, next) in [(3800, ME + 2), (4600, ME + 3), (5400, ME + 4)] {
        drain(&mut l, at);
        assert!(
            l.resolving(Address::v6(YOU)),
            "lookup should still wait under test before three RetransTimers (at {at})"
        );
        l.request(at, AddressRequest::Withdraw(current));
        current = next;
        install(&mut l, current);
        drain(&mut l, at);
    }

    assert!(
        l.wake() <= 6000,
        "link must schedule a wake by three RetransTimers after lookup start, got {}",
        l.wake()
    );
    let _ = drain(&mut l, 6000);
    assert!(
        !l.resolving(Address::v6(YOU)),
        "unsent lookup must end after three RetransTimers without a usable source"
    );
    assert!(
        !l.resolution_failed(Address::v6(YOU)),
        "ending without a source must not remember a failure cooldown"
    );
    let mut saw_no_source = false;
    while let Pulled::Up(item) = l.pull(6000) {
        if let ToIp::Unreachable(report) = item
            && report.next_hop == Address::v6(YOU)
            && matches!(
                report.reason,
                fictionet_interface_packets::UnreachableReason::NoSource
            )
        {
            saw_no_source = true;
        }
    }
    assert!(
        saw_no_source,
        "IP must be told the lookup ended without a source"
    );
}
