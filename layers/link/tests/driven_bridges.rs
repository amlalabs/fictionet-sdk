//! Native checks of the link bridges the driven stack theorem reads
//! (#338, unit D-L1: L1, L5, L6). Each test checks one statement proved in
//! `verification/LinkLayer/Step/Driven/`, or shows a statement false as
//! first typed.
#![allow(missing_docs, clippy::pedantic, clippy::nursery)]

use fictionet_core::Address;
use fictionet_core::layer::{Arrival, Header, Layer, Sending, Takes};
use fictionet_interface_datagrams::SendRefusal;
use fictionet_interface_frames::{Device, Wire};
use fictionet_interface_packets::{
    Address4Request, AddressRequest, Frame, IpInput, LinkAnswer, LinkCall, LinkCast, ToIp,
};
use fictionet_layer_link::{Announced, Arenas, Arrays, BROADCAST, Config, Insert, Link, Medium};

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

fn made(medium: Medium, mtu: u32) -> Link<Arrays> {
    Link::new(
        &Config::DEFAULT,
        Arenas::arrays(),
        medium,
        OURS,
        sources(1),
        mtu,
    )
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
fn seen(l: &Link<Arrays>) -> String {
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

fn configured(medium: Medium, mtu: u32, at: u64) -> Link<Arrays> {
    let mut l = made(medium, mtu);
    l.advance(at);
    l.address4(Address4Request::Install(ME));
    l
}

/// L1: `advance` moves the clock forward to `call_time(now)` and changes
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
            let before = seen(&l);
            let was = l.now;
            l.advance(to);
            let expected = was.max(fictionet_core::layer::call_time(to));
            assert_eq!(l.now, expected);
            let mut after = seen(&l);
            after = after.replace(&format!("now={expected} "), &format!("now={was} "));
            assert_eq!(before, after, "advance({to}) on {mtu}");
        }
    }
}

/// L5: on a bare IP medium `arrive` is `arrive_ip` and changes nothing,
/// `header` is `Now` with an empty header exactly when the family is
/// supported and the datagram fits, and `wrap` writes nothing.
#[test]
fn a_bare_ip_link_changes_nothing() {
    for mtu in [1500, 1000] {
        let mut l = configured(Medium::Ip, mtu, 100);
        let before = seen(&l);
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
            assert_eq!(before, seen(&l));
        }
        l.set_receive_limit(10);
        assert!(matches!(l.arrive(9, Wire { bytes: &v4 }), Arrival::Done));
        l.set_receive_limit(usize::MAX);
        assert_eq!(before, seen(&l));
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
            assert_eq!(before, seen(&l));
        }
    }
}

/// L6: `address4`, `request` at the link's own time and `report` are what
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
                    assert_eq!(seen(&direct), seen(&called));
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
                    assert_eq!(seen(&direct), seen(&called));
                }
                for address in [V6, V6 + 1] {
                    let report = direct.report(address);
                    let answer = called.call(now, LinkCall::Report(address));
                    match (report, answer) {
                        (Some(r), LinkAnswer::Reported(a)) => assert_eq!(r, a),
                        (None, LinkAnswer::Unreported) => {}
                        (r, a) => panic!("{r:?} {a:?}"),
                    }
                    assert_eq!(seen(&direct), seen(&called));
                }
            }
        }
    }
}

/// L6 as first typed is false for `learn`: it makes the link answer `Now`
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

/// L6 as first typed is false for `set_ipv4_broadcasts`: the link spec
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

/// L6 as restated: on a link only configured so far (address calls, the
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
        assert_eq!(seen(&late), seen(&early), "{mtu}");
        if matches!(medium, Medium::Ethernet) {
            assert!(matches!(late.header(&hop4(DIRECTED, 40)), Sending::Now(_)));
        }
    }
}
