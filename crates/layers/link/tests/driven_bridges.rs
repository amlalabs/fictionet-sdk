//! Native checks of the link bridges the driven stack theorem reads.
//! Each test checks one statement proved in
//! `verification/proofs/LinkLayer/Step/Driven/`, or shows a statement false as
//! first typed.
#![allow(missing_docs, clippy::pedantic, clippy::nursery)]

use fictionet_block::{Block, Boxed};
use fictionet_core::Address;
use fictionet_core::layer::{Arrival, Header, Layer, Sending, Takes};
use fictionet_interface_datagrams::SendRefusal;
use fictionet_interface_frames::{Device, Wire};
use fictionet_interface_packets::{
    Address4Request, AddressRequest, Frame, IpInput, LinkAnswer, LinkCall, LinkCast, ToIp,
};
use fictionet_layer_link::{Announced, BROADCAST, Config, Insert, Link, Medium, OwnedLink};
use std::alloc::Global;

/// The arenas of a host's link with places for eight IPv4 and eight IPv6
/// neighbours and 32 notices.
fn arenas() -> fictionet_layer_link::Arenas<OwnedLink<Global>> {
    fictionet_layer_link::Arenas::on(
        Block::repeat(fictionet_layer_link::NO_NEIGHBOUR, 8, Global).unwrap(),
        Block::repeat(fictionet_layer_link::nd::NO_NEIGHBOUR6, 8, Global).unwrap(),
        Block::repeat(fictionet_layer_link::NOTHING_UP, 32, Global).unwrap(),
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
    )
}

fn sources(seed: u64) -> fictionet_layer_link::Sources {
    let mut nd = [3; 32];
    nd[..8].copy_from_slice(&seed.to_le_bytes());
    let mut dad = [6; 32];
    dad[..8].copy_from_slice(&seed.to_le_bytes());
    fictionet_layer_link::Sources {
        nd: fictionet_core::NdSource::new(nd),
        dad: fictionet_core::DadSource::new(dad),
    }
}

fn made(medium: Medium, mtu: u32) -> Link<OwnedLink<Global>> {
    Link::new(&Config::DEFAULT, arenas(), medium, OURS, sources(1), mtu)
        .expect("the default layout")
}

const OURS: [u8; 6] = [2, 0, 0, 0, 0, 1];
const PEER: [u8; 6] = [2, 0, 0, 0, 0, 2];
const ME: u32 = 0x0a00_0001;
const YOU: u32 = 0x0a00_0002;
const DIRECTED: u32 = 0x0a00_00ff;
const V6: u128 = 0x2001_0db8_0000_0000_0000_0000_0000_0001;

fn hop4(to: u32, bytes: u32) -> Frame<u32> {
    Frame {
        next_hop: Address::v4(to),
        bytes,
        tos: 0,
    }
}

fn hop6(to: u128, bytes: u32) -> Frame<u32> {
    Frame {
        next_hop: Address::v6(to),
        bytes,
        tos: 0,
    }
}

/// Everything a caller of the link can see of it.
fn seen(l: &mut Link<OwnedLink<Global>>) -> String {
    let headers: Vec<String> = [
        hop4(YOU, 40),
        hop4(DIRECTED, 40),
        hop4(u32::MAX, 40),
        hop4(YOU, 9000),
        hop6(V6, 40),
        hop6(0xfe80 << 112 | 2, 40),
    ]
    .iter()
    .map(|rq| format!("{:?}", l.header(rq)))
    .collect();
    format!(
        "medium={:?} addresses={:?}/{} owed={}+{} up={}+{} now={} due={} arp_due={} \
         own_len={} own={:?} gen={} reachable={} retrans={} link_mtu={} hop={} \
         solicit_at={} wake={} limit={} headers={:?} report={:?} params={:?}",
        matches!(l.medium, Medium::Ip),
        l.addresses,
        l.addresses_len,
        l.owed_start,
        l.owed_len,
        l.owed_up_start,
        l.owed_up_len,
        l.now,
        l.due,
        l.arp_due,
        l.nd.own_len,
        l.nd.own
            .iter()
            .map(|o| (o.address, format!("{:?}", o.state)))
            .collect::<Vec<_>>(),
        l.nd.generation,
        l.nd.reachable_ms,
        l.nd.retrans_ms,
        l.nd.link_mtu,
        l.nd.cur_hop_limit,
        l.nd.solicit_at,
        l.wake(),
        l.receive_limit(),
        headers,
        l.report(V6),
        l.parameters(),
    )
}

fn configured(medium: Medium, mtu: u32, at: u64) -> Link<OwnedLink<Global>> {
    let mut l = made(medium, mtu);
    l.advance(at);
    l.address4(Address4Request::Install(ME));
    l
}

/// `advance` moves the clock forward to `call_time(now)` and changes
/// nothing else a caller can see.
#[test]
fn advance_moves_only_the_clock() {
    for (medium, mtu) in [
        (Medium::Ethernet, 1500),
        (Medium::Ethernet, 1000),
        (Medium::Ip, 1500),
    ] {
        let mut l = configured(medium, mtu, 100);
        l.request(
            l.now,
            AddressRequest::Install {
                address: V6,
                anycast: false,
                preferred_lifetime: None,
                valid_lifetime: None,
            },
        );
        for to in [50, 100, 5_000, u64::MAX] {
            let before = seen(&mut l);
            let was = l.now;
            l.advance(to);
            let expected = was.max(fictionet_core::layer::call_time(to));
            assert_eq!(l.now, expected);
            let mut after = seen(&mut l);
            after = after.replace(&format!("now={expected} "), &format!("now={was} "));
            assert_eq!(before, after, "advance({to}) on {mtu}");
        }
    }
}

/// On a bare IP medium `arrive` is `arrive_ip` and changes nothing,
/// `header` is `Now` with an empty header exactly when the family is
/// supported and the datagram fits, and `wrap` writes nothing.
#[test]
fn a_bare_ip_link_changes_nothing() {
    for mtu in [1500, 1000] {
        let mut l = configured(Medium::Ip, mtu, 100);
        let before = seen(&mut l);
        let v4 = [
            0x45u8, 0, 0, 20, 0, 0, 0, 0, 64, 17, 0, 0, 10, 0, 0, 2, 10, 0, 0, 1,
        ];
        let v6 = [0x60u8; 40];
        let other = [0x50u8; 20];
        let empty: [u8; 0] = [];
        for (now, frame) in [
            (7, &v4[..]),
            (u64::MAX, &v6[..]),
            (200, &other[..]),
            (300, &empty[..]),
        ] {
            let got = l.arrive(now, Wire { bytes: frame });
            let version = frame.first().map(|b| b >> 4);
            match (version, got) {
                (Some(4), Arrival::Up(ToIp::Packet(IpInput::Ipv4 { bytes, link }))) => {
                    assert_eq!(bytes, frame);
                    assert!(matches!(link, LinkCast::Unicast));
                }
                (Some(6), Arrival::Up(ToIp::Packet(IpInput::Ipv6 { bytes, multicast })))
                    if mtu >= 1280 =>
                {
                    assert_eq!(bytes, frame);
                    assert!(!multicast);
                }
                (Some(6), Arrival::Done) if mtu < 1280 => {}
                (Some(5) | None, Arrival::Done) => {}
                (v, _) => panic!("version {v:?} on {mtu}"),
            }
            assert_eq!(before, seen(&mut l));
        }
        l.set_receive_limit(10);
        assert!(matches!(l.arrive(9, Wire { bytes: &v4 }), Arrival::Done));
        l.set_receive_limit(usize::MAX);
        assert_eq!(before, seen(&mut l));
        for rq in [
            hop4(YOU, 40),
            hop4(YOU, mtu),
            hop4(YOU, mtu + 1),
            hop6(V6, 40),
            hop6(V6, 1280),
            hop6(V6, 1281),
            hop6(0, 40),
            hop6(1, 40),
        ] {
            let now = matches!(
                l.header(&rq),
                Sending::Now(Header {
                    len: 0,
                    requested: Device,
                    least: 0
                })
            );
            assert_eq!(
                now,
                l.supports_family(&rq.next_hop) && l.fits_mtu(&rq),
                "{rq:?} on {mtu}"
            );
            let mut out = [0x5au8; 64];
            l.wrap(1_000, &rq, &mut out);
            assert_eq!(out, [0x5au8; 64]);
            assert_eq!(before, seen(&mut l));
        }
    }
}

/// `address4`, `request` at the link's own time and `report` are what
/// `call` does with the matching `LinkCall`, when the call's time does not
/// move the clock.
#[test]
fn the_configuration_calls_are_link_calls() {
    for (medium, mtu) in [
        (Medium::Ethernet, 1500),
        (Medium::Ethernet, 1000),
        (Medium::Ip, 1500),
    ] {
        for at in [0, 100, u64::MAX] {
            let mut direct = made(medium, mtu);
            let mut called = made(medium, mtu);
            direct.advance(at);
            called.advance(at);
            for now in [0, at / 2, direct.now] {
                for rq in [
                    Address4Request::Install(ME),
                    Address4Request::Install(YOU),
                    Address4Request::Withdraw(ME),
                    Address4Request::Install(ME),
                ] {
                    direct.address4(rq);
                    assert!(matches!(
                        called.call(now, LinkCall::Address4(rq)),
                        LinkAnswer::Done
                    ));
                    assert_eq!(seen(&mut direct), seen(&mut called));
                }
                for rq in [
                    AddressRequest::Install {
                        address: V6,
                        anycast: false,
                        preferred_lifetime: None,
                        valid_lifetime: None,
                    },
                    AddressRequest::Withdraw(V6),
                    AddressRequest::Install {
                        address: V6,
                        anycast: false,
                        preferred_lifetime: None,
                        valid_lifetime: None,
                    },
                ] {
                    let t = direct.now;
                    direct.request(t, rq);
                    assert!(matches!(
                        called.call(now, LinkCall::Address(rq)),
                        LinkAnswer::Done
                    ));
                    assert_eq!(seen(&mut direct), seen(&mut called));
                }
                for address in [V6, V6 + 1] {
                    let report = direct.report(address);
                    let answer = called.call(now, LinkCall::Report(address));
                    match (report, answer) {
                        (Some(r), LinkAnswer::Reported(a)) => assert_eq!(r, a),
                        (None, LinkAnswer::Unreported) => {}
                        (r, a) => panic!("{r:?} {a:?}"),
                    }
                    assert_eq!(seen(&mut direct), seen(&mut called));
                }
            }
        }
    }
}

/// The original claim is false for `learn`: it makes the link answer `Now`
/// for a hop no ARP packet ever resolved, so no log that took nothing from
/// below (`learn` crosses no side) relates to the state after it.
#[test]
fn learn_resolves_a_hop_with_nothing_crossed() {
    let mut l = configured(Medium::Ethernet, 1500, 100);
    assert!(matches!(l.header(&hop4(YOU, 40)), Sending::Later));
    let _ = l.learn(YOU, PEER, l.now, Insert::Yes, Announced::No);
    assert!(matches!(l.header(&hop4(YOU, 40)), Sending::Now(_)));
    let mut out = [0u8; 60];
    l.wrap(l.now, &hop4(YOU, 40), &mut out);
    assert_eq!(out[..6], PEER);
}

/// The original claim is false for `set_ipv4_broadcasts`: the link spec
/// reads the directed broadcasts from its configuration
/// (`Station.Config.ipv4Broadcasts`), and after the call the link sends to
/// a directed broadcast at the broadcast address with no ARP, which the
/// spec under the configuration it had before (no directed broadcasts)
/// does not allow.
#[test]
fn set_ipv4_broadcasts_changes_what_the_link_sends() {
    let mut l = configured(Medium::Ethernet, 1500, 100);
    assert!(matches!(l.header(&hop4(DIRECTED, 40)), Sending::Later));
    l.set_ipv4_broadcasts(&[DIRECTED]);
    assert!(matches!(l.header(&hop4(DIRECTED, 40)), Sending::Now(_)));
    let mut out = [0u8; 60];
    l.wrap(l.now, &hop4(DIRECTED, 40), &mut out);
    assert_eq!(out[..6], BROADCAST);
    assert!(matches!(
        l.header(&hop4(YOU, 40)),
        Sending::Later | Sending::Never(SendRefusal::LocalNetwork)
    ));
}

/// On a link only configured so far (address calls, the
/// clock moved, no IPv4 neighbour row in use), `set_ipv4_broadcasts` leaves
/// it as a link given the broadcasts before any other call: the link at
/// the spec configuration that carries them, from its start.
#[test]
fn set_ipv4_broadcasts_on_a_configured_link_is_its_configuration() {
    for (medium, mtu) in [
        (Medium::Ethernet, 1500),
        (Medium::Ethernet, 1000),
        (Medium::Ip, 1500),
    ] {
        let install = AddressRequest::Install {
            address: V6,
            anycast: false,
            preferred_lifetime: None,
            valid_lifetime: None,
        };
        let mut late = made(medium, mtu);
        late.advance(100);
        late.address4(Address4Request::Install(ME));
        late.request(late.now, install);
        late.set_ipv4_broadcasts(&[DIRECTED]);
        let mut early = made(medium, mtu);
        early.set_ipv4_broadcasts(&[DIRECTED]);
        early.advance(100);
        early.address4(Address4Request::Install(ME));
        early.request(early.now, install);
        assert_eq!(seen(&mut late), seen(&mut early), "{mtu}");
        if matches!(medium, Medium::Ethernet) {
            assert!(matches!(late.header(&hop4(DIRECTED, 40)), Sending::Now(_)));
        }
    }
}

/// What a caller can see of the link, its IPv4 neighbour table included.
fn seen_all(l: &mut Link<OwnedLink<Global>>) -> String {
    format!("{} neighbours={:?}", seen(l), l.neighbours())
}

/// One of the link states the send bridges are checked in, built the same
/// way each time it is asked for.
fn state(k: u8) -> Link<OwnedLink<Global>> {
    let install = AddressRequest::Install {
        address: V6,
        anycast: false,
        preferred_lifetime: None,
        valid_lifetime: None,
    };
    match k {
        // An address, no neighbour known.
        0 => configured(Medium::Ethernet, 1500, 100),
        // The peer learned.
        1 => {
            let mut l = configured(Medium::Ethernet, 1500, 100);
            let _ = l.learn(YOU, PEER, l.now, Insert::Yes, Announced::No);
            l
        }
        // The peer's resolution asked for and failed.
        2 => {
            let mut l = configured(Medium::Ethernet, 1500, 100);
            l.want(100, &hop4(YOU, 40));
            for i in 0..20u64 {
                let t = 100 + i * 1000;
                l.advance(t);
                while let Some(h) = l.prepare(t) {
                    let mut o = vec![0; h.len.max(h.least)];
                    l.emit(t, &mut o[..h.len]);
                }
                while let fictionet_core::layer::Pulled::Up(_) = l.pull(t) {}
            }
            l
        }
        // No IPv4 address.
        3 => {
            let mut l = made(Medium::Ethernet, 1500);
            l.advance(100);
            l
        }
        // An IPv6 address, the directed broadcast and the peer learned.
        4 => {
            let mut l = configured(Medium::Ethernet, 1500, 100);
            l.request(l.now, install);
            l.set_ipv4_broadcasts(&[DIRECTED]);
            let _ = l.learn(YOU, PEER, l.now, Insert::Yes, Announced::No);
            l.advance(5_000);
            l
        }
        // IPv6 off (device MTU below 1280).
        5 => configured(Medium::Ethernet, 1000, 100),
        // A bare IP link.
        _ => configured(Medium::Ip, 1500, 100),
    }
}

const STATES: u8 = 7;

fn requests() -> Vec<Frame<u32>> {
    vec![
        hop4(YOU, 40),
        hop4(YOU, 1500),
        hop4(YOU, 1501),
        hop4(DIRECTED, 40),
        hop4(u32::MAX, 40),
        hop4(0xe000_0001, 40),
        hop4(0x0a00_0009, 40),
        hop6(V6, 40),
        hop6(0xff02 << 112 | 1, 40),
        hop6(0xfe80 << 112 | 2, 40),
        hop6(0, 40),
        hop6(1, 40),
        hop6(V6, 1281),
    ]
}

/// `send_to` is the link's `header` with the destination in place of the
/// header: under `Now` the destination is `destination_for_send`'s and
/// the link after it is the link after `destination_for_send`; otherwise
/// the link is unchanged. Under `Now`, `wrap_resolved` to that destination
/// on the link after `send_to` writes what `wrap` writes on the link
/// before it, and leaves the same link.
#[test]
fn send_to_is_header_with_the_destination() {
    let mut answers = std::collections::BTreeSet::new();
    for k in 0..STATES {
        for rq in requests() {
            let mut a = state(k);
            let mut b = state(k);
            let before = seen_all(&mut a);
            let r = a.send_to(&rq);
            let o = b.header(&rq);
            answers.insert(format!("{r:?}"));
            match (r, o) {
                (fictionet_layer_link::SendTo::Now(mac), Sending::Now(_)) => {
                    if matches!(a.medium, Medium::Ethernet) {
                        let mut c = state(k);
                        assert_eq!(c.destination_for_send(&rq.next_hop), Some(mac));
                        assert_eq!(seen_all(&mut c), seen_all(&mut a), "{k} {rq:?}");
                    } else {
                        assert_eq!(mac, [0; 6]);
                        assert_eq!(seen_all(&mut a), before);
                    }
                    for now in [0, 100, 7_000, u64::MAX] {
                        let mut d = state(k);
                        let mut e = state(k);
                        let _ = e.send_to(&rq);
                        let mut out_d = [0x5au8; 80];
                        let mut out_e = [0x5au8; 80];
                        d.wrap(now, &rq, &mut out_d);
                        e.wrap_resolved(now, &rq, mac, &mut out_e);
                        assert_eq!(out_d, out_e, "{k} {rq:?} {now}");
                        assert_eq!(seen_all(&mut d), seen_all(&mut e), "{k} {rq:?} {now}");
                    }
                }
                (fictionet_layer_link::SendTo::Later, Sending::Later) => {
                    assert_eq!(seen_all(&mut a), before);
                }
                (fictionet_layer_link::SendTo::Never(w), Sending::Never(v)) => {
                    assert_eq!(w, v);
                    assert_eq!(seen_all(&mut a), before);
                }
                (r, o) => panic!("{k} {rq:?}: send_to {r:?}, header {o:?}"),
            }
        }
    }
    for want in ["Later", "Never(LocalNetwork)", "Never(TooLarge(1500))"] {
        assert!(answers.contains(want), "{want} never answered: {answers:?}");
    }
    assert!(answers.iter().any(|a| a.starts_with("Now")));
}

/// For an IPv4 hop on Ethernet, `wrap_resolved` writes the 14 octets
/// `emit_tcp_eth` writes by hand (the destination, the link's address,
/// type 0800), leaves the rest of the buffer and changes no link state.
#[test]
fn the_ipv4_ethernet_header_is_the_one_written_by_hand() {
    let mut checked = 0;
    for k in 0..STATES {
        for rq in requests() {
            let mut l = state(k);
            if !matches!(l.medium, Medium::Ethernet) || !matches!(rq.next_hop, Address::V4(_)) {
                continue;
            }
            for mac in [PEER, BROADCAST, [1, 0, 0x5e, 0, 0, 1]] {
                let before = seen_all(&mut l);
                for now in [0, 100, 70_000, u64::MAX] {
                    let mut out: Vec<u8> = (0..90u8).collect();
                    let was = out.clone();
                    l.wrap_resolved(now, &rq, mac, &mut out);
                    let mut by_hand = was.clone();
                    by_hand[0..6].copy_from_slice(&mac);
                    by_hand[6..12].copy_from_slice(&l.address);
                    by_hand[12..14].copy_from_slice(&[0x08, 0x00]);
                    assert_eq!(out, by_hand, "{k} {rq:?} {now}");
                    assert_eq!(seen_all(&mut l), before, "{k} {rq:?} {now}");
                    checked += 1;
                }
            }
        }
    }
    assert!(checked > 100);
}

/// A unicast IPv4 frame of at least 60 octets to the link's address,
/// within the receive limit, at a time that does not move the link's
/// clock: `arrive` hands its octets after the header up as a unicast IPv4
/// packet and changes nothing (the fused `deliver_frame_eth` fast path).
#[test]
fn a_unicast_ipv4_frame_to_us_goes_up_and_changes_nothing() {
    let mut checked = 0;
    for k in 0..STATES {
        let mut l = state(k);
        if !matches!(l.medium, Medium::Ethernet) {
            continue;
        }
        let limit = l.receive_limit().min(1996);
        for len in [60usize, 61, 64, 100, 576, 1514, 1996, limit] {
            if len > limit {
                continue;
            }
            for fill in [0u8, 0x45, 0x60, 0xff] {
                let mut frame = vec![fill; len];
                frame[0..6].copy_from_slice(&l.address);
                frame[6..12].copy_from_slice(&PEER);
                frame[12..14].copy_from_slice(&[0x08, 0x00]);
                if len > 20 {
                    frame[14] = 0x45;
                }
                for now in [0, l.now / 2, l.now] {
                    let before = seen_all(&mut l);
                    match l.arrive(now, Wire { bytes: &frame }) {
                        Arrival::Up(ToIp::Packet(IpInput::Ipv4 { bytes, link })) => {
                            assert_eq!(bytes, &frame[14..]);
                            assert!(matches!(link, LinkCast::Unicast));
                        }
                        _ => panic!("{k} {len} {now}"),
                    }
                    assert_eq!(seen_all(&mut l), before, "{k} {len} {now}");
                    checked += 1;
                }
            }
        }
    }
    assert!(checked > 100);
}
