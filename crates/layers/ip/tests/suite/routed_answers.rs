//! Where the messages go that IP answers with, on a host with static routes:
//! Time Exceeded for a reassembly that timed out, Parameter Problem, Echo
//! Reply, and the errors about a packet no transport takes. The first hop is
//! the destination on its own link, else the router of the longest prefix
//! whose route has not expired, else the default router (RFC 1122 section
//! 3.3.1.1, RFC 4861 section 5.2); without one nothing is sent. An error about
//! a datagram that the host sent to itself goes straight to its source.
#![allow(missing_docs, clippy::pedantic, clippy::nursery)]

use fictionet_core::Address;
use fictionet_core::layer::{Arrival, Holds, Layer, PairRefusal, Takes};
use fictionet_interface_datagrams::{PortUnreachable, Up, Upward};
use fictionet_interface_packets::{IpInput, LinkCast, ToIp};
use fictionet_layer_ip::{
    Arenas, BURST, Cidr4, Cidr6, Config, FREE, Ip, Limits, Memory, Message, NO_CIDR4, NO_CIDR6,
    NO_MESSAGE, NO_ROUTE4, NO_ROUTE6, Route4, Route6, SLOTS, Slot, layout,
};
use fictionet_proto_ip::{icmp, ipv4, ipv6};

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

const ME: u32 = 0x0a00_0001;
const ME6: u128 = 0x2001_0db8_0000_0000_0000_0000_0000_0001;
/// The routers, all on the link: of the short prefix, of the long one, and
/// the default router.
const SHORT: u128 = ME6 + 0x10;
const LONG: u128 = ME6 + 0x20;
const DEFAULT: u128 = ME6 + 0x30;
const SHORT4: u32 = ME + 0x10;
const LONG4: u32 = ME + 0x20;
const DEFAULT4: u32 = ME + 0x30;
/// When the route of the long prefix expires.
const EXPIRY: u64 = 100_000;
/// Both reassembly timeouts (RFC 8200 section 4.5; RFC 1122 section 3.3.2
/// has 60 to 120 seconds).
const TIMEOUT: u64 = 60_000;

const ROUTES6: [Route6; 2] = [
    Route6 {
        prefix: 0x3000 << 112,
        prefix_len: 16,
        gateway: SHORT,
        expires_at: u64::MAX,
    },
    Route6 {
        prefix: 0x3000_0001 << 96,
        prefix_len: 32,
        gateway: LONG,
        expires_at: EXPIRY,
    },
];
const ROUTES4: [Route4; 2] = [
    Route4 {
        prefix: 0x1400_0000,
        prefix_len: 8,
        gateway: SHORT4,
        expires_at: u64::MAX,
    },
    Route4 {
        prefix: 0x1401_0000,
        prefix_len: 16,
        gateway: LONG4,
        expires_at: EXPIRY,
    },
];
/// On the link, in the short prefix alone, in both, and in neither.
const PEERS6: [u128; 4] = [
    ME6 + 1,
    0x3000_0002 << 96 | 5,
    0x3000_0001 << 96 | 5,
    0x4000 << 112 | 5,
];
const PEERS4: [u32; 4] = [ME + 1, 0x1402_0005, 0x1401_0005, 0x1e00_0005];

const LIMITS: Limits = Limits {
    messages: 4 + SLOTS,
    ..Limits::new(1504)
};

/// The host with the routes, and the default routers if it has them.
fn host(with_default: bool) -> Ip<Heap> {
    let mut config = Config::new(1500);
    if with_default {
        config.gateway4 = DEFAULT4;
        config.gateway6 = DEFAULT;
    }
    config.reassembly_timeout_ms = TIMEOUT;
    let four = Cidr4 {
        address: ME,
        prefix: 24,
    };
    let six = Cidr6 {
        address: ME6,
        prefix: 64,
    };
    let mut ip =
        Ip::build(config, &LIMITS, heap(&LIMITS), &[four], &[six], &[], &[]).expect("builds");
    for route in ROUTES4 {
        assert!(ip.host.add_route4(0, route));
    }
    for route in ROUTES6 {
        assert!(ip.host.add_route6(0, route));
    }
    ip
}

/// What makes the host answer.
#[derive(Clone, Copy, Debug, PartialEq)]
enum Cause {
    Expiry6,
    ParameterProblem,
    ParameterProblemInFragments,
    Echo,
    EchoInFragments,
    NoPort,
    NoTransport,
    Expiry4,
}

const CAUSES: [Cause; 8] = [
    Cause::Expiry6,
    Cause::ParameterProblem,
    Cause::ParameterProblemInFragments,
    Cause::Echo,
    Cause::EchoInFragments,
    Cause::NoPort,
    Cause::NoTransport,
    Cause::Expiry4,
];

impl Cause {
    /// The type and code of the message.
    fn message(self) -> [u8; 2] {
        match self {
            Self::Expiry6 => [3, 1],
            Self::ParameterProblem | Self::ParameterProblemInFragments => [4, 2],
            Self::Echo | Self::EchoInFragments => [129, 0],
            Self::NoPort => [1, 4],
            Self::NoTransport => [4, 1],
            Self::Expiry4 => [11, 1],
        }
    }

    /// Whether the limit on the rate of errors holds for it (RFC 4443
    /// section 2.4 (f)).
    fn is_error(self) -> bool {
        !matches!(self, Self::Echo | Self::EchoInFragments)
    }
}

fn v6(next: u8, source: u128, payload: &[u8]) -> Vec<u8> {
    let mut p = vec![0u8; 40 + payload.len()];
    p[40..].copy_from_slice(payload);
    let outgoing = ipv6::Outgoing {
        traffic_class: 0,
        flow_label: 0,
        next_header: next,
        hop_limit: 64,
        source,
        destination: ME6,
    };
    assert!(ipv6::write(&mut p, &outgoing));
    p
}

/// The fragment of a packet of `next` with `data` at `offset` eights.
fn fragment6(source: u128, next: u8, offset: u16, more: bool, data: &[u8]) -> Vec<u8> {
    let mut payload = vec![next, 0];
    payload.extend_from_slice(&((offset << 3) | u16::from(more)).to_be_bytes());
    payload.extend_from_slice(&7u32.to_be_bytes());
    payload.extend_from_slice(data);
    v6(44, source, &payload)
}

/// The fragment of a datagram of `protocol` with `data` at `offset` eights:
/// all of it at 0 with no more to come.
fn fragment4(source: u32, protocol: u8, offset: u8, more: bool, data: &[u8]) -> Vec<u8> {
    let mut p = vec![0u8; 20 + data.len()];
    p[20..].copy_from_slice(data);
    let outgoing = ipv4::Outgoing {
        tos: 0,
        identification: 7,
        dont_fragment: false,
        ttl: 64,
        protocol,
        source,
        destination: ME,
    };
    assert!(ipv4::write(&mut p, &outgoing));
    p[6..8].copy_from_slice(&[u8::from(more) << 5, offset]);
    p[10..12].copy_from_slice(&[0, 0]);
    let sum = fictionet_codec::checksum::internet(&p[..20]);
    p[10..12].copy_from_slice(&sum.to_be_bytes());
    p
}

fn arrive(ip: &mut Ip<Heap>, now: u64, p: &[u8]) {
    let input = if p[0] >> 4 == 6 {
        IpInput::Ipv6 {
            bytes: p,
            multicast: false,
        }
    } else {
        IpInput::Ipv4 {
            bytes: p,
            link: LinkCast::Unicast,
        }
    };
    match ip.arrive(now, ToIp::Packet(input)) {
        Arrival::Up(Up::Upward(Upward::Transport { protocol: 17, d })) => {
            ip.refused(now, PairRefusal::Refused(PortUnreachable { datagram: d }));
        }
        Arrival::Up(up) => ip.refused(now, PairRefusal::Neither(up)),
        // The transport takes what was put together.
        Arrival::Held => ip.release(now, None),
        _ => {}
    }
}

/// The host gives its answer to `cause` at `now`, for a packet from peer
/// number `peer`.
fn cause(ip: &mut Ip<Heap>, cause: Cause, peer: usize, now: u64) {
    let from = PEERS6[peer];
    let mut request = vec![128u8, 0, 0, 0, 0, 1, 0, 1, 1, 2, 3, 4, 5, 6, 7, 8];
    assert!(icmp::seal6(from, ME6, &mut request));
    // Destination Options with an option that is answered (RFC 8200 section
    // 4.2, action 10), then No Next Header.
    let options = [59, 0, 0x80, 4, 0, 0, 0, 0, 1, 2, 3, 4, 5, 6, 7, 8];
    let mut in_fragments = |next: u8, whole: &[u8]| {
        arrive(ip, now, &fragment6(from, next, 0, true, &whole[..8]));
        arrive(ip, now, &fragment6(from, next, 1, false, &whole[8..]));
    };
    match cause {
        Cause::Expiry6 => {
            arrive(ip, now - TIMEOUT, &fragment6(from, 17, 0, true, &[0; 8]));
            ip.expire(now);
        }
        Cause::Expiry4 => {
            arrive(
                ip,
                now - TIMEOUT,
                &fragment4(PEERS4[peer], 17, 0, true, &[0; 8]),
            );
            ip.expire(now);
        }
        Cause::ParameterProblem => arrive(ip, now, &v6(60, from, &options)),
        Cause::ParameterProblemInFragments => in_fragments(60, &options),
        Cause::Echo => arrive(ip, now, &v6(58, from, &request)),
        Cause::EchoInFragments => in_fragments(58, &request),
        Cause::NoPort => arrive(ip, now, &v6(17, from, &[0, 1, 0, 2, 0, 8, 0, 0])),
        Cause::NoTransport => arrive(ip, now, &v6(99, from, &[0; 8])),
    }
}

/// Every message owed at `now`, with its next hop.
fn owed(ip: &mut Ip<Heap>, now: u64) -> Vec<(Address, Vec<u8>)> {
    let mut out = Vec::new();
    while let Some(head) = ip.prepare(now) {
        let mut bytes = vec![0u8; head.len];
        let hop = head.requested.next_hop;
        ip.emit(now, &mut bytes);
        out.push((hop, bytes));
    }
    out
}

/// The first hop to peer number `peer` at `now`. A rule in another form of
/// the same type is a wrong one.
type Rule = fn(peer: usize, now: u64, with_default: bool) -> Option<usize>;

/// The routers by number: the peer itself, then the routers.
fn router(cause: Cause, peer: usize, number: usize) -> Address {
    if cause == Cause::Expiry4 {
        Address::v4([PEERS4[peer], SHORT4, LONG4, DEFAULT4][number])
    } else {
        Address::v6([PEERS6[peer], SHORT, LONG, DEFAULT][number])
    }
}

fn first_hop(peer: usize, now: u64, with_default: bool) -> Option<usize> {
    match peer {
        0 => Some(0),
        2 if now < EXPIRY => Some(2),
        1 | 2 => Some(1),
        _ => with_default.then_some(3),
    }
}

/// The causes for which `rule` and the host say the same of every peer,
/// before and after the route of the long prefix expired, with a default
/// router and without.
fn causes_that_follow(rule: Rule) -> Vec<Cause> {
    let same = |c: Cause| {
        [false, true].into_iter().all(|with_default| {
            [EXPIRY - 1, EXPIRY].into_iter().all(|now| {
                (0..4).all(|peer| {
                    let mut ip = host(with_default);
                    cause(&mut ip, c, peer, now);
                    let hop = rule(peer, now, with_default).map(|n| router(c, peer, n));
                    let sent = owed(&mut ip, now);
                    for (_, m) in &sent {
                        check_message(c, peer, m);
                    }
                    sent.iter().map(|(hop, _)| *hop).eq(hop)
                })
            })
        })
    };
    CAUSES.into_iter().filter(|&c| same(c)).collect()
}

/// The message is the one `cause` asks for, from this host to the peer.
fn check_message(cause: Cause, peer: usize, m: &[u8]) {
    if cause == Cause::Expiry4 {
        assert_eq!(m[12..16], ME.to_be_bytes());
        assert_eq!(m[16..20], PEERS4[peer].to_be_bytes());
        assert_eq!(m[20..22], cause.message());
    } else {
        assert_eq!(m[8..24], ME6.to_be_bytes());
        assert_eq!(m[24..40], PEERS6[peer].to_be_bytes());
        assert_eq!(m[40..42], cause.message());
    }
}

#[test]
fn every_answer_goes_by_the_route_to_its_destination() {
    assert_eq!(causes_that_follow(first_hop), CAUSES);
}

/// The runs above tell the rule from four wrong ones, for every cause: no
/// static route is used, an expired one still is, the first route that fits
/// is taken, and a message without a first hop goes to the default router's
/// place on the link.
#[test]
fn an_answer_by_another_route_is_refused() {
    let wrong: [Rule; 4] = [
        |peer, _, with_default| {
            if peer == 0 {
                Some(0)
            } else {
                with_default.then_some(3)
            }
        },
        |peer, _, with_default| {
            if peer == 2 {
                Some(2)
            } else {
                first_hop(peer, 0, with_default)
            }
        },
        |peer, now, with_default| {
            if peer == 2 {
                Some(1)
            } else {
                first_hop(peer, now, with_default)
            }
        },
        |peer, now, _| first_hop(peer, now, true),
    ];
    for (at, rule) in wrong.into_iter().enumerate() {
        assert_eq!(causes_that_follow(rule), [], "wrong rule {at}");
    }
}

/// With no place for a reply, or past the limit on the rate of errors,
/// nothing is sent, but the Time Exceeded of a reassembly, which has a place
/// of its own; a reassembly ends all the same.
#[test]
fn a_full_ring_or_the_error_rate_keeps_an_answer_back() {
    let now = EXPIRY - 1;
    for c in CAUSES {
        let mut full = host(true);
        for _ in 0..full.host.icmp.most {
            cause(&mut full, Cause::Echo, 1, now - TIMEOUT);
        }
        cause(&mut full, c, 2, now);
        let sent = owed(&mut full, now);
        let (replies, after) = sent.split_at(full.host.icmp.most);
        let expiry = matches!(c, Cause::Expiry4 | Cause::Expiry6);
        assert_eq!(after.len(), usize::from(expiry), "{c:?}");
        assert!(
            replies.iter().all(|(hop, _)| *hop == Address::v6(SHORT)),
            "{c:?}"
        );

        if c.is_error() && c != Cause::Expiry4 {
            let mut busy = host(true);
            if c == Cause::Expiry6 {
                arrive(
                    &mut busy,
                    now - TIMEOUT,
                    &fragment6(PEERS6[2], 17, 0, true, &[0; 8]),
                );
            }
            for _ in 0..BURST {
                cause(&mut busy, Cause::ParameterProblem, 1, now - 1);
                assert_eq!(owed(&mut busy, now - 1).len(), 1);
            }
            if c == Cause::Expiry6 {
                busy.expire(now);
            } else {
                cause(&mut busy, c, 2, now);
            }
            assert!(owed(&mut busy, now).is_empty(), "{c:?}");
        }
    }
}

/// An `ICMPv6` message that is no Echo Request.
#[derive(Clone, Copy, Debug, PartialEq)]
enum Told {
    Unreachable,
    TooBig,
    /// A Packet Too Big of less than the minimum link MTU (RFC 8201 section 4).
    TooBigBelowMinimum,
    TimeExceeded,
    ParameterProblem,
    UnknownError,
    /// An error about an `ICMPv6` message, which names no transport.
    AboutIcmp,
    UnknownInformational,
    EchoReply,
    /// An error of 4 octets.
    Truncated,
    BadChecksum,
}

const TOLD: [Told; 11] = [
    Told::Unreachable,
    Told::TooBig,
    Told::TooBigBelowMinimum,
    Told::TimeExceeded,
    Told::ParameterProblem,
    Told::UnknownError,
    Told::AboutIcmp,
    Told::UnknownInformational,
    Told::EchoReply,
    Told::Truncated,
    Told::BadChecksum,
];

/// The message, from `source`, about a packet of this host to it.
fn told(what: Told, source: u128) -> Vec<u8> {
    let (kind, word) = match what {
        Told::Unreachable | Told::AboutIcmp | Told::Truncated | Told::BadChecksum => (1, 0),
        Told::TooBig => (2, 1280),
        Told::TooBigBelowMinimum => (2, 1279),
        Told::TimeExceeded => (3, 0),
        Told::ParameterProblem => (4, 40u32),
        Told::UnknownError => (100, 0),
        Told::UnknownInformational => (200, 0),
        Told::EchoReply => (129, 0),
    };
    let about = if what == Told::AboutIcmp { 58 } else { 17 };
    let mut quote = v6(about, ME6, &[0, 9, 0, 7, 0, 8, 0, 0]);
    quote[24..40].copy_from_slice(&source.to_be_bytes());
    let mut message = vec![kind, 0, 0, 0];
    message.extend_from_slice(&word.to_be_bytes());
    message.extend_from_slice(&quote);
    if what == Told::Truncated {
        message.truncate(4);
    }
    assert!(icmp::seal6(source, ME6, &mut message));
    if what == Told::BadChecksum {
        message[2] ^= 1;
    }
    v6(58, source, &message)
}

/// The messages that go up, each to the transport of the packet it quotes.
/// For no message is anything owed.
fn told_to_the_transport() -> Vec<Told> {
    let goes_up = |what: Told| {
        let up: Vec<bool> = (0..4)
            .map(|peer| {
                let mut ip = host(true);
                let p = told(what, PEERS6[peer]);
                let input = IpInput::Ipv6 {
                    bytes: &p[..],
                    multicast: false,
                };
                let up = match ip.arrive(EXPIRY - 1, ToIp::Packet(input)) {
                    Arrival::Done => false,
                    Arrival::Up(Up::Upward(Upward::Error { protocol, e })) => {
                        assert_eq!((protocol, e.protocol), (17, 17));
                        assert_eq!(e.packet, p);
                        assert_eq!(&p[e.upper as usize..], [0, 9, 0, 7, 0, 8, 0, 0]);
                        true
                    }
                    _ => panic!("{what:?} is no error and no answer"),
                };
                assert!(owed(&mut ip, EXPIRY - 1).is_empty(), "{what:?}");
                up
            })
            .collect();
        assert!(up.iter().all(|same| *same == up[0]), "{what:?}");
        up[0]
    };
    TOLD.into_iter().filter(|&what| goes_up(what)).collect()
}

/// RFC 4443 section 2.4: an error goes to the transport it quotes (d), one
/// of an unknown type too (a), an unknown informational message is dropped
/// (b), and none is answered.
#[test]
fn an_icmpv6_error_goes_up_and_no_other_message_does() {
    assert_eq!(
        told_to_the_transport(),
        [
            Told::Unreachable,
            Told::TooBig,
            Told::TimeExceeded,
            Told::ParameterProblem,
            Told::UnknownError,
        ]
    );
}

/// An `ICMPv4` message of `kind` whose rest, at the length of the quote of an
/// error, is a UDP datagram of this host.
fn message4(kind: u8) -> Vec<u8> {
    let mut m = vec![kind, 0, 0, 0, 0, 0, 0, 0];
    m.extend_from_slice(&fragment4(
        PEERS4[0],
        17,
        0,
        false,
        &[0, 9, 0, 7, 0, 8, 0, 0],
    ));
    m[20..28].copy_from_slice(&[ME.to_be_bytes(), PEERS4[0].to_be_bytes()].concat());
    let sum = fictionet_codec::checksum::internet(&m);
    m[2..4].copy_from_slice(&sum.to_be_bytes());
    m
}

/// Only a Redirect gives a message already owed a new next hop (RFC 1122
/// section 3.2.2.2). An Echo Reply is owed by the route of the long prefix,
/// which then expires. No other `ICMPv4` message, whole or in fragments, moves
/// the reply to the route its destination has now.
#[test]
fn no_message_but_a_redirect_moves_an_owed_one() {
    let sent_to_far = |ip: &mut Ip<Heap>, now| -> Vec<Address> {
        let to_far = |m: &[u8]| m[16..20] == PEERS4[2].to_be_bytes();
        owed(ip, now)
            .into_iter()
            .filter(|(_, m)| to_far(m))
            .map(|(hop, _)| hop)
            .collect()
    };
    let echo = message4(8);
    let mut later = host(true);
    arrive(
        &mut later,
        EXPIRY,
        &fragment4(PEERS4[2], 1, 0, false, &echo),
    );
    assert_eq!(sent_to_far(&mut later, EXPIRY), [Address::v4(SHORT4)]);

    for kind in (0..=255).filter(|&kind| kind != 5) {
        for in_fragments in [false, true] {
            let mut ip = host(true);
            arrive(
                &mut ip,
                EXPIRY - 1,
                &fragment4(PEERS4[2], 1, 0, false, &echo),
            );
            let m = message4(kind);
            if in_fragments {
                arrive(&mut ip, EXPIRY, &fragment4(PEERS4[0], 1, 0, true, &m[..8]));
                arrive(&mut ip, EXPIRY, &fragment4(PEERS4[0], 1, 1, false, &m[8..]));
            } else {
                arrive(&mut ip, EXPIRY, &fragment4(PEERS4[0], 1, 0, false, &m));
            }
            assert_eq!(
                sent_to_far(&mut ip, EXPIRY),
                [Address::v4(LONG4)],
                "type {kind}, in fragments: {in_fragments}"
            );
        }
    }
}

/// What the host owes at `now` when it sent itself a datagram from an address
/// that `any_ip` takes in, and has no port for it. The route to that address
/// goes to the host's own address `ME`, until `EXPIRY`.
fn owed_about_its_own(now: u64) -> Vec<(Address, Vec<u8>)> {
    let mut ip = host(false);
    assert!(ip.host.add_route4(
        0,
        Route4 {
            prefix: 0x1500_0000,
            prefix_len: 8,
            gateway: ME,
            expires_at: EXPIRY,
        }
    ));
    ip.set_any_ip(0, true);
    let datagram = fragment4(TAKEN, 17, 0, false, &[0, 1, 0, 2, 0, 8, 0, 0]);
    let Arrival::Up(Up::Upward(Upward::Transport { protocol: 17, d })) =
        ip.host.arrive_local(now, &datagram)
    else {
        panic!("the datagram goes up");
    };
    let route = ip.host.next_hop4_v4(TAKEN);
    assert_eq!(route, (now < EXPIRY).then_some(ME));
    ip.host
        .refused_local(now, PairRefusal::Refused(PortUnreachable { datagram: d }));
    owed(&mut ip, now)
}

/// The source of the datagrams of `owed_about_its_own`.
const TAKEN: u32 = 0x1500_0005;

/// `sent` is one Port Unreachable from `ME` to `TAKEN`, straight to `TAKEN`.
fn goes_straight_to_its_source(sent: &[(Address, Vec<u8>)]) {
    assert_eq!(sent.len(), 1, "one error");
    let (hop, error) = &sent[0];
    assert_eq!(*hop, Address::v4(TAKEN));
    assert_eq!(error[12..16], ME.to_be_bytes());
    assert_eq!(error[16..20], TAKEN.to_be_bytes());
    assert_eq!(error[20..22], [3, 3]);
}

#[test]
fn an_error_about_the_hosts_own_datagram_goes_to_its_source_and_not_to_a_router() {
    goes_straight_to_its_source(&owed_about_its_own(EXPIRY - 1));
}

#[test]
fn an_error_about_the_hosts_own_datagram_goes_without_a_route() {
    goes_straight_to_its_source(&owed_about_its_own(EXPIRY));
}
