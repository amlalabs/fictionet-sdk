//! Packets written by hand, one thing a router must do each.

use super::hosts::{host4, host6, station};
use super::machine::STATIONS;
use super::packets::{DF, MF, V4, V6, check4, frame};
use crate::wire::build_arp_reply;

/// What is done to a router.
pub enum Step {
    /// It gets a frame on a link.
    Give(usize, Vec<u8>),
    /// So many milliseconds pass.
    Run(u64),
}

/// A name and what is done; the routers must send the same.
pub type Case = (&'static str, Vec<Step>);

/// A frame to the router from a host of the link `port`.
fn give(port: usize, packet: &[u8]) -> Step {
    let from = station(port, &host4(port, 9));
    Step::Give(port, frame(STATIONS[port], from, packet))
}

fn give_to(port: usize, to: [u8; 6], packet: &[u8]) -> Step {
    let from = station(port, &host4(port, 9));
    Step::Give(port, frame(to, from, packet))
}

const HERE: [u8; 4] = host4(0, 9);
const THERE: [u8; 4] = host4(1, 9);
const HERE6: [u8; 16] = host6(0, 9);
const THERE6: [u8; 16] = host6(1, 9);

fn with_options(options: &[u8]) -> V4 {
    V4 {
        options: options.to_vec(),
        ..V4::udp(HERE, THERE, 20)
    }
}

fn with_header(kind: u8, rest: &[u8]) -> V6 {
    V6 {
        extensions: vec![(kind, rest.to_vec())],
        ..V6::udp(HERE6, THERE6, 20)
    }
}

fn arp_request(port: usize, from: [u8; 4], to: [u8; 4]) -> Step {
    let mac = station(port, &host4(port, 9));
    let mut request = build_arp_reply(mac, from, [0; 6], to);
    request[..6].fill(0xff);
    request[21] = 1;
    Step::Give(port, request)
}

/// A Neighbor Solicitation from `from` for `target`, to its solicited-node
/// group, with the sender's link address when `has_station`.
fn solicitation(from: [u8; 16], target: [u8; 16], hops: u8, has_station: bool) -> Step {
    let mut group = [0; 16];
    group[..2].copy_from_slice(&[0xff, 2]);
    group[11..13].copy_from_slice(&[1, 0xff]);
    group[13..].copy_from_slice(&target[13..]);
    let mac = station(0, &HERE6);
    let mut message = [&[135, 0, 0, 0, 0, 0, 0, 0][..], &target].concat();
    if has_station {
        message.extend([1, 1]);
        message.extend(mac);
    }
    let mut packet = V6::icmp(from, group, message);
    packet.hops = hops;
    let to = [0x33, 0x33, 0xff, group[13], group[14], group[15]];
    Step::Give(0, frame(to, mac, &packet.octets()))
}

fn link_local(at: u8) -> [u8; 16] {
    let mut ip = [0; 16];
    ip[..2].copy_from_slice(&[0xfe, 0x80]);
    ip[15] = at;
    ip
}

pub const fn group6(reach: u8, at: u8) -> [u8; 16] {
    let mut ip = [0; 16];
    ip[0] = 0xff;
    ip[1] = reach;
    ip[15] = at;
    ip
}

fn far6(net: u8, at: u8) -> [u8; 16] {
    host6(net.into(), at)
}

/// Every case.
#[allow(clippy::too_many_lines, reason = "a list")]
pub fn all() -> Vec<Case> {
    let udp = |from, to| V4::udp(from, to, 20);
    let udp6 = |from, to| V6::udp(from, to, 20);
    let ttl = |ttl| {
        V4 {
            ttl,
            ..udp(HERE, THERE)
        }
        .octets()
    };
    let hops = |hops| {
        V6 {
            hops,
            ..udp6(HERE6, THERE6)
        }
        .octets()
    };
    let flags = |flags, len| {
        V4 {
            flags,
            ..V4::udp(HERE, THERE, len)
        }
        .octets()
    };
    let mut wrong_sum = udp(HERE, THERE).octets();
    wrong_sum[10] ^= 1;
    let mut wrong_version = udp(HERE, THERE).octets();
    wrong_version[0] = 0x55;
    check4(&mut wrong_version);
    let mut short_header = udp(HERE, THERE).octets();
    short_header[0] = 0x44;
    check4(&mut short_header);
    let mut long_total = udp(HERE, THERE).octets();
    long_total[2..4].copy_from_slice(&900u16.to_be_bytes());
    check4(&mut long_total);
    let mut short_total = udp(HERE, THERE).octets();
    short_total[2..4].copy_from_slice(&30u16.to_be_bytes());
    check4(&mut short_total);
    let mut long6 = udp6(HERE6, THERE6).octets();
    long6[4..6].copy_from_slice(&900u16.to_be_bytes());
    let mut short6 = udp6(HERE6, THERE6).octets();
    short6[4..6].copy_from_slice(&10u16.to_be_bytes());
    let mut error = V4::echo(HERE, THERE, 40);
    error.payload[0] = 3;
    let mut fragment_of_error = error.clone();
    fragment_of_error.flags = 8;
    let to_none = |payload: &V4| {
        V4 {
            to: [192, 0, 2, 1],
            ..payload.clone()
        }
        .octets()
    };
    let route = |kind: u8, via: [u8; 4]| {
        let [a, b, c, d] = via;
        V4 {
            to: [10, 0, 0, 2],
            ..with_options(&[kind, 7, 4, a, b, c, d])
        }
    };
    let many = |steps: Vec<Step>, ms| steps.into_iter().chain([Step::Run(ms)]).collect::<Vec<_>>();
    let dead = |at| udp(HERE, host4(1, at)).octets();
    let dead6 = |at| udp6(HERE6, host6(1, at)).octets();
    let one = |packet: Vec<u8>| vec![give(0, &packet)];
    vec![
        ("ipv4", one(ttl(64))),
        ("ipv6", one(hops(64))),
        ("ipv4-back", vec![give(1, &udp(THERE, HERE).octets())]),
        ("ipv6-back", vec![give(1, &udp6(THERE6, HERE6).octets())]),
        (
            "ipv4-tos",
            one(V4 {
                tos: 0xb9,
                ..udp(HERE, THERE)
            }
            .octets()),
        ),
        (
            "ipv6-class-flow",
            one(V6 {
                class_and_flow: 0x0b9_12345,
                ..udp6(HERE6, THERE6)
            }
            .octets()),
        ),
        ("ipv4-by-a-route", one(udp(HERE, [10, 2, 3, 4]).octets())),
        ("ipv6-by-a-route", one(udp6(HERE6, far6(2, 4)).octets())),
        ("ttl-2", one(ttl(2))),
        ("ttl-1", one(ttl(1))),
        ("ttl-0", one(ttl(0))),
        ("hops-2", one(hops(2))),
        ("hops-1", one(hops(1))),
        ("hops-0", one(hops(0))),
        (
            "ttl-1-and-no-route",
            one(V4 {
                ttl: 1,
                ..udp(HERE, [192, 0, 2, 1])
            }
            .octets()),
        ),
        (
            "hops-1-and-no-route",
            one(V6 {
                hops: 1,
                ..udp6(HERE6, far6(9, 1))
            }
            .octets()),
        ),
        (
            "ttl-1-and-too-big",
            one(V4 {
                ttl: 1,
                flags: DF,
                ..V4::udp(HERE, THERE, 1400)
            }
            .octets()),
        ),
        (
            "hops-1-and-too-big",
            one(V6 {
                hops: 1,
                ..V6::udp(HERE6, THERE6, 1400)
            }
            .octets()),
        ),
        (
            "ttl-1-to-the-router",
            one(V4 {
                ttl: 1,
                ..V4::echo(HERE, [10, 0, 0, 2], 20)
            }
            .octets()),
        ),
        ("ipv4-no-route", one(udp(HERE, [192, 0, 2, 1]).octets())),
        ("ipv6-no-route", one(udp6(HERE6, far6(9, 1)).octets())),
        (
            "ipv4-no-route-large",
            one(V4::udp(HERE, [192, 0, 2, 1], 1400).octets()),
        ),
        (
            "ipv6-no-route-large",
            one(V6::udp(HERE6, far6(9, 1), 1400).octets()),
        ),
        (
            "ipv4-no-route-tos",
            one(V4 {
                tos: 0xb8,
                ..udp(HERE, [192, 0, 2, 1])
            }
            .octets()),
        ),
        (
            "ipv4-no-route-options",
            one(to_none(&with_options(&[7, 11, 4, 0, 0, 0, 0, 0, 0, 0, 0]))),
        ),
        ("ipv4-cut", one(flags(0, 1400))),
        ("ipv4-cut-a-fragment", one(flags(MF | 0x64, 1400))),
        ("ipv4-cut-the-last-fragment", one(flags(100, 1400))),
        ("ipv4-cut-to-the-last-offset", one(flags(MF | 0x1f62, 1400))),
        (
            "ipv4-cut-past-the-last-offset",
            one(flags(MF | 0x1f63, 1400)),
        ),
        (
            "ipv4-cut-with-options",
            one(V4 {
                options: vec![7, 7, 4, 0, 0, 0, 0, 0x88, 4, 0, 1],
                ..V4::udp(HERE, THERE, 1400)
            }
            .octets()),
        ),
        ("ipv4-too-big", one(flags(DF, 1400))),
        ("ipv4-reserved-flag", one(flags(0x8000, 20))),
        ("ipv6-too-big", one(V6::udp(HERE6, THERE6, 1400).octets())),
        ("ipv4-redirect", one(udp(HERE, [10, 3, 0, 1]).octets())),
        ("ipv6-redirect", one(udp6(HERE6, far6(3, 1)).octets())),
        (
            "ipv4-redirect-to-a-neighbor",
            one(udp(HERE, host4(0, 11)).octets()),
        ),
        (
            "ipv6-redirect-to-a-neighbor",
            one(udp6(HERE6, host6(0, 11)).octets()),
        ),
        (
            "ipv4-no-redirect-far-source",
            one(udp([10, 2, 0, 1], [10, 3, 0, 1]).octets()),
        ),
        (
            "ipv6-no-redirect-far-source",
            one(udp6(far6(2, 1), far6(3, 1)).octets()),
        ),
        (
            "ipv4-redirect-ttl-1",
            one(V4 {
                ttl: 1,
                ..udp(HERE, [10, 3, 0, 1])
            }
            .octets()),
        ),
        (
            "ipv4-redirect-source-route",
            one(V4 {
                options: vec![131, 7, 4, 10, 1, 0, 9],
                to: [10, 0, 0, 2],
                ..udp(HERE, THERE)
            }
            .octets()),
        ),
        ("echo-ipv4", one(V4::echo(HERE, [10, 0, 0, 2], 56).octets())),
        ("echo-ipv6", one(V6::echo(HERE6, host6(0, 2), 56).octets())),
        (
            "echo-ipv4-other-address",
            one(V4::echo(HERE, [10, 1, 0, 2], 56).octets()),
        ),
        (
            "echo-ipv6-other-address",
            one(V6::echo(HERE6, host6(1, 2), 56).octets()),
        ),
        (
            "echo-ipv4-tos",
            one(V4 {
                tos: 0x10,
                ..V4::echo(HERE, [10, 0, 0, 2], 56)
            }
            .octets()),
        ),
        (
            "echo-ipv4-options",
            one(V4 {
                options: vec![7, 11, 4, 0, 0, 0, 0, 0, 0, 0, 0],
                ..V4::echo(HERE, [10, 0, 0, 2], 56)
            }
            .octets()),
        ),
        (
            "echo-ipv4-broadcast",
            vec![give_to(
                0,
                [0xff; 6],
                &V4::echo(HERE, [10, 0, 0, 255], 56).octets(),
            )],
        ),
        (
            "echo-ipv6-all-nodes",
            vec![give_to(
                0,
                [0x33, 0x33, 0, 0, 0, 1],
                &V6::echo(HERE6, group6(2, 1), 56).octets(),
            )],
        ),
        (
            "echo-ipv6-all-routers",
            vec![give_to(
                0,
                [0x33, 0x33, 0, 0, 0, 2],
                &V6::echo(HERE6, group6(2, 2), 56).octets(),
            )],
        ),
        (
            "option-record-route",
            one(with_options(&[7, 11, 4, 0, 0, 0, 0, 0, 0, 0, 0]).octets()),
        ),
        (
            "option-record-route-full",
            one(with_options(&[7, 7, 8, 1, 2, 3, 4]).octets()),
        ),
        (
            "option-record-route-wrong",
            one(with_options(&[7, 7, 3, 0, 0, 0, 0]).octets()),
        ),
        (
            "option-record-route-no-room",
            one(with_options(&[7, 6, 4, 0, 0, 0]).octets()),
        ),
        (
            "option-timestamp",
            one(with_options(&[68, 12, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0]).octets()),
        ),
        (
            "option-timestamp-address",
            one(with_options(&[68, 12, 5, 1, 0, 0, 0, 0, 0, 0, 0, 0]).octets()),
        ),
        (
            "option-timestamp-given",
            one(with_options(&[68, 12, 5, 3, 10, 1, 0, 2, 0, 0, 0, 0]).octets()),
        ),
        (
            "option-timestamp-given-other",
            one(with_options(&[68, 12, 5, 3, 10, 9, 0, 2, 0, 0, 0, 0]).octets()),
        ),
        (
            "option-timestamp-full",
            one(with_options(&[68, 8, 9, 0, 1, 2, 3, 4]).octets()),
        ),
        (
            "option-timestamp-overflow",
            one(with_options(&[68, 8, 9, 0xf0, 1, 2, 3, 4]).octets()),
        ),
        (
            "option-loose-route",
            one(route(131, [10, 1, 0, 9]).octets()),
        ),
        (
            "option-strict-route",
            one(route(137, [10, 1, 0, 9]).octets()),
        ),
        (
            "option-strict-route-far",
            one(route(137, [10, 2, 0, 9]).octets()),
        ),
        (
            "option-loose-route-far",
            one(route(131, [10, 2, 0, 9]).octets()),
        ),
        (
            "option-loose-route-passing",
            one(with_options(&[131, 7, 4, 10, 2, 0, 9]).octets()),
        ),
        (
            "option-strict-route-passing",
            one(V4 {
                to: [10, 2, 0, 1],
                ..with_options(&[137, 7, 4, 10, 2, 0, 9])
            }
            .octets()),
        ),
        (
            "option-two-source-routes",
            one(with_options(&[131, 7, 4, 10, 2, 0, 9, 137, 7, 4, 10, 2, 0, 9]).octets()),
        ),
        (
            "option-router-alert",
            one(with_options(&[148, 4, 0, 0]).octets()),
        ),
        (
            "option-security",
            one(with_options(&[130, 11, 0, 0, 0, 0, 0, 0, 0, 0, 0]).octets()),
        ),
        (
            "option-unknown",
            one(with_options(&[0x9e, 4, 1, 2]).octets()),
        ),
        (
            "option-length-0",
            one(with_options(&[0x9e, 0, 1, 2]).octets()),
        ),
        (
            "option-length-1",
            one(with_options(&[0x9e, 1, 1, 2]).octets()),
        ),
        (
            "option-too-long",
            one(with_options(&[0x9e, 9, 1, 2]).octets()),
        ),
        ("option-nops-end", one(with_options(&[1, 1, 0, 7]).octets())),
        (
            "hop-by-hop-pad",
            one(with_header(0, &[0, 1, 4, 0, 0, 0, 0]).octets()),
        ),
        (
            "hop-by-hop-alert",
            one(with_header(0, &[0, 5, 2, 0, 0, 1, 0]).octets()),
        ),
        (
            "hop-by-hop-unknown-skip",
            one(with_header(0, &[0, 0x1e, 4, 0, 0, 0, 0]).octets()),
        ),
        (
            "hop-by-hop-unknown-drop",
            one(with_header(0, &[0, 0x5e, 4, 0, 0, 0, 0]).octets()),
        ),
        (
            "hop-by-hop-unknown-tell",
            one(with_header(0, &[0, 0x9e, 4, 0, 0, 0, 0]).octets()),
        ),
        (
            "hop-by-hop-unknown-tell-unicast",
            one(with_header(0, &[0, 0xde, 4, 0, 0, 0, 0]).octets()),
        ),
        (
            "hop-by-hop-damaged",
            one(with_header(0, &[0, 1, 9, 0, 0, 0, 0]).octets()),
        ),
        (
            "hop-by-hop-too-long",
            one(with_header(0, &[9, 1, 4, 0, 0, 0, 0]).octets()),
        ),
        (
            "routing-header-0",
            one(V6 {
                to: host6(0, 2),
                ..with_header(
                    43,
                    &[[2, 0, 1, 0, 0, 0, 0].to_vec(), THERE6.to_vec()].concat(),
                )
            }
            .octets()),
        ),
        (
            "routing-header-passing",
            one(with_header(
                43,
                &[[2, 0, 1, 0, 0, 0, 0].to_vec(), THERE6.to_vec()].concat(),
            )
            .octets()),
        ),
        (
            "fragment-header",
            one(with_header(44, &[0, 0, 1, 0, 0, 0, 9]).octets()),
        ),
        (
            "broadcast",
            vec![give_to(0, [0xff; 6], &udp(HERE, [255; 4]).octets())],
        ),
        (
            "broadcast-on-the-link",
            vec![give_to(0, [0xff; 6], &udp(HERE, host4(0, 255)).octets())],
        ),
        ("broadcast-unicast-frame", one(udp(HERE, [255; 4]).octets())),
        (
            "broadcast-to-the-next-link",
            one(udp(HERE, host4(1, 255)).octets()),
        ),
        (
            "broadcast-net-address",
            one(udp(HERE, host4(1, 0)).octets()),
        ),
        (
            "broadcast-frame-unicast-packet",
            vec![give_to(0, [0xff; 6], &ttl(64))],
        ),
        (
            "broadcast-frame-no-route",
            vec![give_to(0, [0xff; 6], &udp(HERE, [192, 0, 2, 1]).octets())],
        ),
        (
            "multicast-frame-unicast-packet",
            vec![give_to(0, [1, 0, 0x5e, 0, 0, 9], &ttl(64))],
        ),
        (
            "multicast-frame-unicast-ipv6",
            vec![give_to(0, [0x33, 0x33, 0, 0, 0, 1], &hops(64))],
        ),
        (
            "frame-for-another",
            vec![give_to(0, [2, 9, 9, 9, 9, 9], &ttl(64))],
        ),
        (
            "multicast-on-the-link",
            vec![give_to(
                0,
                [1, 0, 0x5e, 0, 0, 5],
                &udp(HERE, [224, 0, 0, 5]).octets(),
            )],
        ),
        (
            "multicast-wide",
            vec![give_to(
                0,
                [1, 0, 0x5e, 1, 1, 1],
                &udp(HERE, [239, 1, 1, 1]).octets(),
            )],
        ),
        (
            "multicast-ipv6-link",
            vec![give_to(
                0,
                [0x33, 0x33, 0, 0, 0, 1],
                &udp6(HERE6, group6(2, 1)).octets(),
            )],
        ),
        (
            "multicast-ipv6-site",
            vec![give_to(
                0,
                [0x33, 0x33, 0, 0, 0, 77],
                &udp6(HERE6, group6(5, 77)).octets(),
            )],
        ),
        ("source-zero", one(udp([0; 4], THERE).octets())),
        ("source-this-net", one(udp([0, 1, 2, 3], THERE).octets())),
        ("source-loopback", one(udp([127, 0, 0, 1], THERE).octets())),
        ("source-multicast", one(udp([224, 0, 0, 9], THERE).octets())),
        ("source-broadcast", one(udp([255; 4], THERE).octets())),
        (
            "source-link-broadcast",
            one(udp(host4(0, 255), THERE).octets()),
        ),
        (
            "source-link-broadcast-no-route",
            one(udp(host4(0, 255), [192, 0, 2, 1]).octets()),
        ),
        ("source-class-e", one(udp([240, 0, 0, 1], THERE).octets())),
        ("source-the-router", one(udp([10, 0, 0, 2], THERE).octets())),
        (
            "source-other-link",
            one(udp(host4(1, 9), host4(1, 10)).octets()),
        ),
        (
            "source-link-local",
            one(udp([169, 254, 1, 1], THERE).octets()),
        ),
        (
            "source-no-route-back",
            one(V4 {
                ttl: 1,
                ..udp([192, 0, 2, 7], THERE)
            }
            .octets()),
        ),
        ("destination-zero", one(udp(HERE, [0; 4]).octets())),
        (
            "destination-this-net",
            one(udp(HERE, [0, 1, 2, 3]).octets()),
        ),
        (
            "destination-loopback",
            one(udp(HERE, [127, 0, 0, 1]).octets()),
        ),
        (
            "destination-class-e",
            one(udp(HERE, [240, 0, 0, 1]).octets()),
        ),
        (
            "destination-link-local",
            one(udp(HERE, [169, 254, 1, 1]).octets()),
        ),
        ("ipv6-source-zero", one(udp6([0; 16], THERE6).octets())),
        (
            "ipv6-source-loopback",
            one(udp6(group6(0, 1).map(|o| if o == 0xff { 0 } else { o }), THERE6).octets()),
        ),
        (
            "ipv6-source-multicast",
            one(udp6(group6(2, 1), THERE6).octets()),
        ),
        (
            "ipv6-source-link-local",
            one(udp6(link_local(9), THERE6).octets()),
        ),
        (
            "ipv6-source-link-local-same-link",
            one(udp6(link_local(9), host6(0, 11)).octets()),
        ),
        (
            "ipv6-source-the-router",
            one(udp6(host6(0, 2), THERE6).octets()),
        ),
        ("ipv6-destination-zero", one(udp6(HERE6, [0; 16]).octets())),
        (
            "ipv6-destination-loopback",
            one(udp6(HERE6, group6(0, 1).map(|o| if o == 0xff { 0 } else { o })).octets()),
        ),
        (
            "ipv6-destination-link-local",
            one(udp6(HERE6, link_local(9)).octets()),
        ),
        (
            "ipv6-destination-anycast",
            one(V6::echo(HERE6, host6(1, 0), 20).octets()),
        ),
        ("error-about-an-error", one(to_none(&error))),
        (
            "error-about-a-fragment",
            one(to_none(&V4 {
                flags: 8,
                ..udp(HERE, THERE)
            })),
        ),
        (
            "error-about-the-first-fragment",
            one(to_none(&V4 {
                flags: MF,
                ..V4::udp(HERE, THERE, 24)
            })),
        ),
        (
            "error-about-a-fragment-of-an-error",
            one(to_none(&fragment_of_error)),
        ),
        (
            "error-about-an-echo",
            one(to_none(&V4::echo(HERE, THERE, 20))),
        ),
        (
            "ipv6-error-about-an-error",
            one(V6::icmp(HERE6, far6(9, 1), vec![1; 60]).octets()),
        ),
        (
            "ipv6-error-about-an-echo",
            one(V6::echo(HERE6, far6(9, 1), 20).octets()),
        ),
        ("damaged-checksum", one(wrong_sum)),
        ("damaged-version", one(wrong_version)),
        ("damaged-header-length", one(short_header)),
        ("damaged-total-long", one(long_total)),
        ("damaged-total-short", one(short_total)),
        ("damaged-ipv6-long", one(long6)),
        ("damaged-ipv6-short", one(short6)),
        ("damaged-cut-off", one(ttl(64)[..15].to_vec())),
        ("damaged-ipv6-cut-off", one(hops(64)[..30].to_vec())),
        (
            "arp-for-the-router",
            vec![arp_request(0, HERE, [10, 0, 0, 2])],
        ),
        (
            "arp-for-its-other-address",
            vec![arp_request(0, HERE, [10, 1, 0, 2])],
        ),
        ("arp-for-a-host-behind", vec![arp_request(0, HERE, THERE)]),
        ("arp-probe", vec![arp_request(0, [0; 4], [10, 0, 0, 2])]),
        (
            "arp-from-elsewhere",
            vec![arp_request(0, [192, 0, 2, 9], [10, 0, 0, 2])],
        ),
        (
            "arp-from-its-own-address",
            vec![arp_request(0, [10, 0, 0, 2], [10, 0, 0, 2])],
        ),
        (
            "solicitation",
            vec![solicitation(HERE6, host6(0, 2), 255, true)],
        ),
        (
            "solicitation-link-local",
            vec![solicitation(link_local(9), host6(0, 2), 255, true)],
        ),
        (
            "solicitation-other-address",
            vec![solicitation(HERE6, host6(1, 2), 255, true)],
        ),
        (
            "solicitation-hops-64",
            vec![solicitation(HERE6, host6(0, 2), 64, true)],
        ),
        (
            "solicitation-no-station",
            vec![solicitation(HERE6, host6(0, 2), 255, false)],
        ),
        (
            "solicitation-test",
            vec![solicitation([0; 16], host6(0, 2), 255, false)],
        ),
        ("dead-host", many(vec![give(0, &dead(201))], 5000)),
        ("dead-host-ipv6", many(vec![give(0, &dead6(202))], 5000)),
        (
            "dead-router",
            many(vec![give(0, &udp(HERE, [10, 4, 0, 1]).octets())], 5000),
        ),
        (
            "dead-router-ipv6",
            many(vec![give(0, &udp6(HERE6, far6(4, 1)).octets())], 5000),
        ),
        (
            "dead-host-many",
            many((0..5).map(|_| give(0, &dead(203))).collect(), 5000),
        ),
        (
            "dead-host-many-ipv6",
            many((0..5).map(|_| give(0, &dead6(204))).collect(), 5000),
        ),
        (
            "dead-host-late-packet",
            many(
                vec![give(0, &dead(205)), Step::Run(2500), give(0, &dead(205))],
                8000,
            ),
        ),
        (
            "dead-host-late-packet-ipv6",
            many(
                vec![give(0, &dead6(206)), Step::Run(2500), give(0, &dead6(206))],
                8000,
            ),
        ),
        (
            "dead-host-again",
            many(
                vec![give(0, &dead(207)), Step::Run(3500), give(0, &dead(207))],
                8000,
            ),
        ),
        (
            "dead-host-again-ipv6",
            many(
                vec![give(0, &dead6(208)), Step::Run(3500), give(0, &dead6(208))],
                8000,
            ),
        ),
    ]
}
