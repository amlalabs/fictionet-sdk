//! Which router a host sends to, as Redirects and Router Advertisements tell
//! it.
//!
//! The harness is three routers on the host's link, and the addresses behind
//! them. A datagram from behind them comes to a UDP socket that sends it back,
//! and the Ethernet address the reply goes to names the router the host chose.
//! Between two datagrams a router sends a message, whole or with one thing
//! wrong. What an RFC says with MUST fails a case. A choice that is not Linux's
//! fails it for Fictionet, whose rules follow Linux there, and is a note for
//! another stack. What an RFC says with SHOULD is a note for each.
//!
//! Only Fictionet and Linux are asked: the other stacks' hosts here have no
//! router to start with, or none they learn of.

use std::net::{IpAddr, Ipv6Addr};
use std::time::Duration;

use fictionet_difftest_guest::{GUEST_MAC, GUEST_V4};

use crate::dst::frames::{self, Checksum, Ip4};
use crate::link::Direction;
use crate::monitor::Violation;
use crate::probe::{self, LinuxTarget, Role, SimTarget, Target};
use crate::scenarios::{peer_host, peer_ip};
use crate::stack::{HostConfig, Stack};
use crate::suite::{Cell, Options, Pairing, boot_failure};
use crate::vm::{Vm, VmConfig};
use crate::wire::{self, Packet, Transport};

/// The routers.
pub(crate) const A: u8 = 11;
pub(crate) const B: u8 = 12;
pub(crate) const C: u8 = 13;

pub(crate) const fn mac(station: u8) -> [u8; 6] {
    [2, 0, 0, 0, 0xc, station]
}

/// The station's address on the link (IPv6: its link-local one).
pub(crate) fn near(v6: bool, station: u8) -> IpAddr {
    if v6 {
        Ipv6Addr::new(0xfe80, 0, 0, 0, 0, 0, 0, station.into()).into()
    } else {
        [10, 0, 0, station].into()
    }
}

/// An address behind the routers.
fn far(v6: bool, host: u8) -> IpAddr {
    if v6 {
        Ipv6Addr::new(0x2001, 0xdb8, 0, 0, 0, 0, 0, host.into()).into()
    } else {
        [192, 0, 2, host].into()
    }
}

fn octets(address: IpAddr) -> Vec<u8> {
    match address {
        IpAddr::V4(a) => a.octets().to_vec(),
        IpAddr::V6(a) => a.octets().to_vec(),
    }
}

/// An ICMP message of a station, and what may be wrong with it.
#[derive(Clone)]
pub(crate) struct Message {
    /// The station that sends it, by its Ethernet address.
    pub(crate) by: u8,
    pub(crate) src: IpAddr,
    pub(crate) dst: IpAddr,
    pub(crate) kind: u8,
    pub(crate) code: u8,
    pub(crate) rest: u32,
    pub(crate) data: Vec<u8>,
    pub(crate) hop_limit: u8,
    pub(crate) is_checksum_right: bool,
}

impl Message {
    pub(crate) fn frame(&self) -> Vec<u8> {
        let (v6, kind) = (self.src.is_ipv6(), (self.kind, self.code));
        let mut m = frames::icmp(self.src, self.dst, kind, self.rest, &self.data);
        if !self.is_checksum_right {
            m[2] ^= 0x55;
        }
        let protocol = if v6 { 58 } else { 1 };
        let mut packet = frames::ip_packet(self.src, self.dst, protocol, &m, Ip4::default());
        let mut to = GUEST_MAC;
        if v6 {
            packet[7] = self.hop_limit;
            if self.dst.is_multicast() {
                // RFC 2464 section 7.
                to = [0x33, 0x33, packet[36], packet[37], packet[38], packet[39]];
            }
        }
        frames::ethernet(mac(self.by), to, &packet)
    }
}

/// A Router Advertisement of `by` (RFC 4861 4.2) for `lifetime` seconds.
pub(crate) fn advertisement(by: u8, lifetime: u16, cur_hop_limit: u8) -> Message {
    // Reachable Time and Retrans Timer unspecified; the Source Link-Layer
    // Address option.
    let mut data = vec![0; 8];
    data.extend([1, 1]);
    data.extend(mac(by));
    Message {
        by,
        src: near(true, by),
        dst: Ipv6Addr::new(0xff02, 0, 0, 0, 0, 0, 0, 1).into(),
        kind: 134,
        code: 0,
        rest: u32::from(cur_hop_limit) << 24 | u32::from(lifetime),
        data,
        hop_limit: 255,
        is_checksum_right: true,
    }
}

/// The Redirect of `by` that sends what goes where `packet` went to `target`
/// (RFC 792, RFC 4861 4.5). `station` is the one that has `target`.
fn redirect(by: u8, target: IpAddr, station: u8, packet: &[u8]) -> Message {
    let v6 = target.is_ipv6();
    let (code, rest, data) = match target {
        IpAddr::V4(a) => (1, a.into(), packet[..packet.len().min(28)].to_vec()),
        IpAddr::V6(a) => {
            let mut data = a.octets().to_vec();
            data.extend(packet.get(24..40).unwrap_or(&[0; 16]));
            data.extend([2, 1]);
            data.extend(mac(station));
            (0, 0, data)
        }
    };
    Message {
        by,
        src: near(v6, by),
        dst: peer_ip(v6),
        kind: if v6 { 137 } else { 5 },
        code,
        rest,
        data,
        hop_limit: 255,
        is_checksum_right: true,
    }
}

/// The unsolicited Neighbor Advertisement of `by`, which says that it is no
/// router (RFC 4861 4.4).
fn no_router(by: u8) -> Message {
    let mut data = octets(near(true, by));
    data.extend([2, 1]);
    data.extend(mac(by));
    Message {
        kind: 136,
        // Override, and neither Router nor Solicited.
        rest: 0x2000_0000,
        data,
        ..advertisement(by, 0, 0)
    }
}

/// One thing that makes an `ICMPv6` message invalid (RFC 4861 6.1.2, 7.1.1,
/// 7.1.2, 8.1).
pub(crate) type Fault = (&'static str, fn(&mut Message));

/// What makes each message of Neighbor Discovery invalid.
pub(crate) const FAULTS: &[Fault] = &[
    ("a hop limit of 254", |m| m.hop_limit = 254),
    ("a wrong checksum", |m| m.is_checksum_right = false),
    ("code 1", |m| m.code = 1),
    ("an option of length 0", |m| {
        m.data.extend([253, 0, 0, 0, 0, 0, 0, 0]);
    }),
    ("its last octets missing", |m| m.data.truncate(4)),
];

/// What also makes a router's message invalid.
const FAR_SOURCE: &[Fault] = &[("a source that is not link-local", |m| {
    m.src = far(true, 200);
})];

/// The router a datagram went to.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Hop {
    Station(u8),
    Nowhere,
}

/// How strong the words of a rule are.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Word {
    Must,
    Should,
    /// The rule has no such word. Linux does it, and Fictionet after it.
    Linux,
}

/// A host on its way through a case.
struct Walk<'a> {
    target: &'a mut dyn Target,
    pairing: Pairing,
    v6: bool,
    /// The datagrams so far.
    number: u32,
    /// The last reply's packet.
    reply: Vec<u8>,
    lines: Vec<String>,
    problems: Vec<String>,
    /// What no MUST asks and the host did not do.
    notes: Vec<Violation>,
}

impl Walk<'_> {
    /// The frames the host sends in `ms`. The stations answer for their
    /// addresses, and station `n` for the far address `n`.
    fn frames(&mut self, ms: u64) -> Vec<Vec<u8>> {
        let mut all = Vec::new();
        for _ in 0..ms.div_ceil(10) {
            for frame in self.target.frames(10) {
                if let Some(answer) = resolved(&frame) {
                    self.target.send(answer);
                }
                all.push(frame);
            }
        }
        all
    }

    fn tell(&mut self, message: &Message) {
        self.target.send(message.frame());
        let _ = self.frames(50);
    }

    /// Where the host's reply to a datagram of the far address `host` goes.
    fn hop(&mut self, host: u8) -> Hop {
        self.number += 1;
        let (src, dst) = (far(self.v6, host), peer_ip(self.v6));
        let data = self.number.to_be_bytes();
        let datagram = frames::udp((src, 5000), (dst, port(self.v6)), &data, Checksum::Right);
        let packet = frames::ip_packet(src, dst, 17, &datagram, Ip4::default());
        self.target
            .send(frames::ethernet(mac(A), GUEST_MAC, &packet));
        for _ in 0..waits(self.pairing) {
            for frame in self.frames(150) {
                let Some(Packet::Ip(ip)) = wire::parse(&frame).map(|f| f.packet) else {
                    continue;
                };
                if ip.dst == src
                    && let Transport::Udp { payload, .. } = ip.transport
                    && payload == data
                {
                    self.reply = frames::ip_of(&frame).to_vec();
                    return Hop::Station(frame[5]);
                }
            }
        }
        Hop::Nowhere
    }

    /// A datagram to `host` after `what` has to go to one of `wanted`, by
    /// `rule`; gives where it went.
    fn goes(&mut self, host: u8, what: &str, wanted: &[Hop], word: Word, rule: &str) -> Hop {
        let hop = self.hop(host);
        let is_right = wanted.contains(&hop);
        let mut line = format!("after {what}: to {host} by {hop:?}");
        if !is_right {
            line = format!("{line}, not {wanted:?} ({rule} {word:?})");
            self.wrong(line.clone(), word);
        }
        self.lines.push(line);
        hop
    }

    /// The host did `what` against a rule of this `word`.
    fn wrong(&mut self, what: String, word: Word) {
        let fails = match word {
            Word::Must => true,
            Word::Linux => self.pairing.subject_is_ours(),
            Word::Should => false,
        };
        if fails {
            self.problems.push(what);
        } else {
            self.note(what);
        }
    }

    fn note(&mut self, what: String) {
        let note = Violation::new("next-hop-should", Direction::Out, 0, what);
        self.notes.push(note);
    }

    /// None of `faults` in `message` may move the datagrams to `host`.
    fn ignores(&mut self, host: u8, message: &Message, faults: &[Fault], stays: Hop, rule: &str) {
        for (what, fault) in faults {
            let mut bad = message.clone();
            fault(&mut bad);
            self.tell(&bad);
            let what = format!("a message with {what}");
            self.goes(host, &what, &[stays], Word::Must, rule);
        }
    }

    /// No router has anything to give any more.
    fn withdraw(&mut self) {
        for by in [A, B, C] {
            self.tell(&advertisement(by, 0, 0));
        }
    }
}

const fn port(v6: bool) -> u16 {
    24_100 + v6 as u16
}

/// The answer to `frame` when it asks for a station's Ethernet address, or
/// for that of a far address taken to be on the link.
fn resolved(frame: &[u8]) -> Option<Vec<u8>> {
    answer(frame, |target| {
        let last = octets(target).pop()?;
        let is_router = [A, B, C].contains(&last);
        (is_router || target == far(true, last)).then_some(is_router)
    })
}

/// The answer to `frame` when it asks for the Ethernet address of an IP
/// address that `is_router` knows: [`mac`] of its last octet, and for an IPv6
/// address whether it is a router.
pub(crate) fn answer(frame: &[u8], is_router: impl Fn(IpAddr) -> Option<bool>) -> Option<Vec<u8>> {
    match wire::parse(frame)?.packet {
        Packet::Arp {
            op: 1,
            target: IpAddr::V4(target),
            ..
        } => {
            is_router(target.into())?;
            let station = mac(target.octets()[3]);
            Some(wire::build_arp_reply(
                station,
                target.octets(),
                GUEST_MAC,
                GUEST_V4,
            ))
        }
        Packet::Ip(ip) => {
            let Transport::Icmp {
                kind: 135, body, ..
            } = ip.transport
            else {
                return None;
            };
            let target = <[u8; 16]>::try_from(body.get(4..20)?).ok()?;
            let mut answer = no_router(target[15]);
            answer.src = target.into();
            answer.dst = ip.src;
            // Solicited and Override, and Router for a router.
            answer.rest = if is_router(target.into())? {
                0xe000_0000
            } else {
                0x6000_0000
            };
            answer.data[..16].copy_from_slice(&target);
            Some(answer.frame())
        }
        _ => None,
    }
}

const VALID_REDIRECT: &str = "RFC 4861 8.1";
const VALID_ADVERTISEMENT: &str = "RFC 4861 6.1.2";
const REDIRECT4: &str = "RFC 1122 3.2.2.2";

/// The station says by ARP who it is (RFC 826), as a router that has sent the
/// host anything before.
fn introduce(w: &mut Walk<'_>, station: u8) {
    let IpAddr::V4(address) = near(false, station) else {
        return;
    };
    let mut ask = wire::build_arp_reply(mac(station), address.octets(), GUEST_MAC, GUEST_V4);
    ask[21] = 1;
    w.target.send(ask);
    let _ = w.frames(50);
}

/// Redirects of the first hop, of another router and to another net.
fn redirect_v4(w: &mut Walk<'_>) {
    use {Hop::Station, Word::Linux, Word::Must, Word::Should};
    for station in [A, B, C] {
        introduce(w, station);
    }
    w.goes(1, "the start", &[Station(A)], Must, "RFC 1122 3.3.1.2");
    let good = redirect(A, near(false, B), B, &w.reply);
    let mut bad = good.clone();
    bad.is_checksum_right = false;
    w.tell(&bad);
    w.goes(1, "a wrong checksum", &[Station(A)], Linux, "RFC 792");
    let faults: [Fault; 2] = [
        ("code 4", |m| m.code = 4),
        ("half a header quoted", |m| m.data.truncate(12)),
    ];
    for (what, fault) in faults {
        let mut bad = good.clone();
        fault(&mut bad);
        w.tell(&bad);
        w.goes(1, what, &[Station(A)], Linux, "RFC 792");
    }
    w.tell(&redirect(C, near(false, B), B, &w.reply));
    let what = "a Redirect of a router that is not its first hop";
    w.goes(1, what, &[Station(A)], Should, REDIRECT4);
    w.tell(&redirect(A, far(false, 77), B, &w.reply));
    let what = "a Redirect to a gateway on another net";
    w.goes(1, what, &[Station(A)], Should, REDIRECT4);
    w.tell(&good);
    w.goes(1, "a Host Redirect to 12", &[Station(B)], Must, REDIRECT4);
    let mut network = redirect(B, near(false, C), C, &w.reply);
    network.code = 0;
    w.tell(&network);
    let what = "a Network Redirect to 13";
    w.goes(1, what, &[Station(C)], Must, REDIRECT4);
    w.goes(2, "both", &[Station(A)], Should, "RFC 1122 3.3.1.2");
}

/// Redirects of the first hop that Linux drops (`ipv4_redirect`
/// and `__ip_do_redirect`, `net/ipv4/route.c`), and one that it takes.
fn bad_redirects_v4(w: &mut Walk<'_>) {
    use {Hop::Station, Word::Linux, Word::Must};
    for station in [A, B] {
        introduce(w, station);
    }
    // One guest goes through all cases and remembers the paths of 1 to 3.
    w.goes(5, "the start", &[Station(A)], Must, "RFC 1122 3.3.1.2");
    let gateways = [
        ("the host itself", peer_ip(false)),
        ("the net's broadcast address", near(false, 255)),
    ];
    for (what, gateway) in gateways {
        w.tell(&redirect(A, gateway, B, &w.reply));
        let what = format!("a Redirect to {what}");
        w.goes(5, &what, &[Station(A)], Linux, "__ip_do_redirect");
    }
    let good = redirect(A, near(false, B), B, &w.reply);
    let mut other = good.clone();
    other.data[12..16].copy_from_slice(&octets(near(false, C)));
    w.tell(&good);
    w.goes(5, "a Redirect to 12", &[Station(B)], Must, REDIRECT4);
    // Fictionet has room for one, which the next two must not take.
    w.tell(&other);
    let what = "a Redirect about a datagram of another host";
    w.goes(5, what, &[Station(B)], Linux, "__ip_do_redirect");
    w.goes(6, "the start", &[Station(A)], Must, "RFC 1122 3.3.1.2");
    w.tell(&redirect(A, near(false, A), A, &w.reply));
    let what = "a Redirect of 6 to the router that sends it";
    w.goes(5, what, &[Station(B)], Linux, "__ip_do_redirect");
}

/// Redirects of two paths. Fictionet keeps the last (rfc/ip/DEVIATIONS.md,
/// "The host keeps one IPv4 Redirect").
fn two_redirects_v4(w: &mut Walk<'_>) {
    use {Hop::Station, Word::Must};
    for station in [A, B, C] {
        introduce(w, station);
    }
    for (host, to) in [(3, B), (4, C)] {
        w.goes(host, "the start", &[Station(A)], Must, "RFC 1122 3.3.1.2");
        w.tell(&redirect(A, near(false, to), to, &w.reply));
        let what = format!("its Redirect to {to}");
        w.goes(host, &what, &[Station(to)], Must, REDIRECT4);
    }
    let hop = w.hop(3);
    if hop != Station(B) {
        w.note(format!(
            "after the other's Redirect: to 3 by {hop:?}, and Linux keeps {B}"
        ));
    }
}

/// Invalid advertisements, and then a valid one.
fn advertisement_v6(w: &mut Walk<'_>) {
    use {Hop::Nowhere, Hop::Station, Word::Linux, Word::Must};
    let good = advertisement(A, 1800, 0);
    w.goes(1, "the start", &[Nowhere], Linux, "RFC 4861 6.3.4");
    for faults in [FAULTS, FAR_SOURCE] {
        w.ignores(1, &good, faults, Nowhere, VALID_ADVERTISEMENT);
    }
    let mut new = good;
    // A reserved flag and an option of no known type.
    new.rest |= 1 << 16;
    new.data.extend([253, 1, 0, 0, 0, 0, 0, 0]);
    w.tell(&new);
    let what = "an advertisement with a reserved bit and an unknown option";
    w.goes(1, what, &[Station(A)], Must, VALID_ADVERTISEMENT);
    w.withdraw();
    let rule = "RFC 4861 6.3.5";
    w.goes(1, "its lifetime of 0", &[Nowhere], Must, rule);
}

/// A way for a router to go: its name, its rule, and what the router does.
type Leaving = (&'static str, &'static str, fn(&mut Walk<'_>, u8));

/// Two routers, each of which goes in its own way.
fn routers_go_v6(w: &mut Walk<'_>) {
    use {Hop::Nowhere, Hop::Station, Word::Linux, Word::Must};
    let both = [Station(A), Station(B)];
    let ways: [Leaving; 3] = [
        ("a lifetime of 0", "RFC 4861 6.3.5", |w, by| {
            w.tell(&advertisement(by, 0, 0));
        }),
        ("the end of its lifetime", "RFC 4861 6.3.5", |w, by| {
            w.tell(&advertisement(by, 1, 0));
            let _ = w.frames(1500);
        }),
        ("its word that it is a host", "RFC 4861 7.2.5", |w, by| {
            w.tell(&no_router(by));
        }),
    ];
    for (what, rule, leave) in ways {
        for by in [A, B] {
            w.tell(&advertisement(by, 1800, 0));
        }
        let first = w.goes(1, "two advertisements", &both, Linux, "RFC 4861 6.3.4");
        let Station(first) = first else { continue };
        let other = if first == A { B } else { A };
        leave(w, first);
        w.goes(1, what, &[Station(other)], Must, rule);
        leave(w, other);
        w.goes(1, what, &[Nowhere], Must, rule);
    }
}

/// A third router. It doesn't take the place of the one in use: "subsequent traffic for
/// that destination using the same router" (RFC 4861 6.3.6). When the others go, a host
/// "MUST retain at least two router addresses and SHOULD retain more" (6.3.4).
fn three_routers_v6(w: &mut Walk<'_>) {
    use {Hop::Nowhere, Hop::Station, Word::Linux, Word::Must, Word::Should};
    for by in [A, B] {
        w.tell(&advertisement(by, 1800, 0));
    }
    let both = [Station(A), Station(B)];
    let first = w.goes(1, "two advertisements", &both, Linux, "RFC 4861 6.3.4");
    let Station(first) = first else { return };
    w.tell(&advertisement(C, 1800, 0));
    let what = "a third advertisement";
    w.goes(1, what, &[Station(first)], Linux, "RFC 4861 6.3.6");
    let second = if first == A { B } else { A };
    w.tell(&advertisement(first, 0, 0));
    let left = [Station(second), Station(C)];
    w.goes(1, "the first router's end", &left, Must, "RFC 4861 6.3.4");
    w.tell(&advertisement(second, 0, 0));
    let what = "the second router's end";
    w.goes(1, what, &[Station(C)], Should, "RFC 4861 6.3.4");
    w.tell(&advertisement(C, 1800, 0));
    let what = "the third router's next advertisement";
    w.goes(1, what, &[Station(C)], Must, "RFC 4861 6.3.4");
    w.tell(&advertisement(C, 0, 0));
    w.goes(1, "its end", &[Nowhere], Must, "RFC 4861 6.3.5");
}

/// The hop limit of an advertisement, and one that says nothing of it: "a host
/// MUST NOT interpret the unspecified value as meaning change back to the
/// default value" (RFC 4861 6.3.4).
fn hop_limit_v6(w: &mut Walk<'_>) {
    use {Hop::Station, Word::Linux, Word::Must};
    /// The default of both hosts.
    const DEFAULT: Option<u8> = Some(64);
    let rule = "RFC 4861 6.3.4";
    w.tell(&advertisement(A, 1800, 33));
    w.goes(1, "a Cur Hop Limit of 33", &[Station(A)], Linux, rule);
    let told = w.reply.get(7).copied();
    if told != Some(33) {
        w.note(format!("hop limit {told:?}, not 33 ({rule} Should)"));
    }
    w.tell(&advertisement(A, 1800, 0));
    w.goes(1, "one unspecified", &[Station(A)], Linux, rule);
    let after = w.reply.get(7).copied();
    if after != told {
        let word = if after == DEFAULT { Must } else { Linux };
        let what = format!("hop limit {after:?} after an unspecified one, not {told:?}");
        w.wrong(format!("{what} ({rule} {word:?})"), word);
    }
}

/// Redirects that are invalid, to another router, and to the link.
fn redirect_v6(w: &mut Walk<'_>) {
    use {Hop::Station, Word::Linux, Word::Should};
    w.tell(&advertisement(A, 1800, 0));
    w.goes(1, "the start", &[Station(A)], Linux, "RFC 4861 6.3.4");
    let good = redirect(A, near(true, B), B, &w.reply);
    let more: &[Fault] = &[
        ("another router as its source", |m| m.src = near(true, C)),
        ("a target that is neither link-local nor its host", |m| {
            m.data[..16].copy_from_slice(&octets(far(true, 99)));
        }),
    ];
    for faults in [FAULTS, FAR_SOURCE, more] {
        w.ignores(1, &good, faults, Station(A), VALID_REDIRECT);
    }
    w.tell(&good);
    let rule = "RFC 4861 8.3";
    w.goes(1, "a Redirect to 12", &[Station(B)], Should, rule);
    w.goes(2, "the start", &[Station(A)], Linux, "RFC 4861 6.3.4");
    w.tell(&redirect(A, far(true, 2), 2, &w.reply));
    w.goes(2, "a Redirect to the link", &[Station(2)], Should, rule);
    w.withdraw();
}

type Case = (&'static str, bool, fn(&mut Walk<'_>));

const CASES: &[Case] = &[
    ("next-hop-redirect", false, redirect_v4),
    ("next-hop-two-redirects", false, two_redirects_v4),
    ("next-hop-bad-redirects", false, bad_redirects_v4),
    ("next-hop-advertisement-v6", true, advertisement_v6),
    ("next-hop-routers-go-v6", true, routers_go_v6),
    ("next-hop-three-routers-v6", true, three_routers_v6),
    ("next-hop-hop-limit-v6", true, hop_limit_v6),
    ("next-hop-redirect-v6", true, redirect_v6),
];

/// Takes `target` through `case`.
fn walk<'a>(&(_, v6, steps): &Case, target: &'a mut dyn Target, pairing: Pairing) -> Walk<'a> {
    let mut w = Walk {
        target,
        pairing,
        v6,
        number: 0,
        reply: Vec::new(),
        lines: Vec::new(),
        problems: Vec::new(),
        notes: Vec::new(),
    };
    // Its IPv6 addresses are under their duplicate test at first.
    let _ = w.frames(2000);
    steps(&mut w);
    if v6 {
        w.withdraw();
    }
    w
}

/// How many times 150 ms the host has for a reply: Linux runs in real time, and
/// a loaded machine makes it slow.
fn waits(pairing: Pairing) -> u32 {
    if pairing == Pairing::Linux { 20 } else { 1 }
}

fn run_case(case: &Case, target: &mut dyn Target, pairing: Pairing, options: &Options) -> Cell {
    let w = walk(case, target, pairing);
    let events = w.target.take_events();
    Cell {
        violations: w.notes,
        ..probe::cell(case.0, pairing, w.lines, w.problems, events, options)
    }
}

/// How the host is set up: at the guest's addresses, with a router.
#[must_use]
pub fn host(seed: u64) -> HostConfig {
    HostConfig {
        router4: Some(near(false, A)),
        ..peer_host(seed)
    }
}

/// What `stack`, set up as [`host`], does wrong in the case `name`, judged as
/// Fictionet. `None`: no such case.
#[must_use]
pub fn problems(name: &str, stack: Box<dyn Stack>) -> Option<Vec<String>> {
    let case = CASES.iter().find(|case| case.0 == name)?;
    let role = Role::UdpEcho { v6: case.1 };
    let mut target = SimTarget::new(stack, role, port(case.1), 5000);
    Some(walk(case, &mut target, Pairing::OursSmol).problems)
}

/// Every case on Fictionet, and on Linux when `vm` is given.
#[must_use]
pub fn run(options: &Options, vm: Option<&VmConfig>) -> Vec<Cell> {
    let wanted = || {
        CASES
            .iter()
            .filter(|(name, ..)| options.only.as_ref().is_none_or(|o| name.contains(&**o)))
    };
    let mut cells = Vec::new();
    if let Some(config) = vm {
        let mut config = config.clone();
        config.dir = config.dir.join("next-hops");
        match Vm::boot(&config) {
            Ok(mut vm) => {
                let IpAddr::V4(router) = near(false, A) else {
                    unreachable!("an IPv4 address")
                };
                let route = format!("route dev=eth0 to=0.0.0.0 prefix=0 via={router}");
                let _ = vm.run(&route, Duration::from_secs(2));
                for v6 in [false, true] {
                    let (port, v6) = (port(v6), u8::from(v6));
                    vm.command(&format!(
                        "udp echo port={port} count=1000 v6={v6} unroutable=1 timeout_ms=600000"
                    ));
                }
                for case in wanted() {
                    vm.flush_frames();
                    let mut target = LinuxTarget::new(&mut vm);
                    cells.push(run_case(case, &mut target, Pairing::Linux, options));
                }
            }
            Err(e) => cells.push(boot_failure(Pairing::Linux, &e.to_string())),
        }
    }
    if options.sim || vm.is_some() {
        for case in wanted() {
            let config = host(options.seed + 500);
            let pairing = Pairing::OursSmol;
            let stack = pairing.subject().make(&config, &options.turns);
            let role = Role::UdpEcho { v6: case.1 };
            let mut target = SimTarget::new(stack, role, port(case.1), 5000);
            cells.push(run_case(case, &mut target, pairing, options));
        }
    }
    cells
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A host that sends every datagram back to station 12, 200 ms late.
    #[derive(Default)]
    struct Slow {
        reply: Option<Vec<u8>>,
        waited_ms: u64,
    }

    impl Target for Slow {
        fn send(&mut self, frame: Vec<u8>) {
            let data = &frames::ip_of(&frame)[28..];
            let (src, dst) = (peer_ip(false), far(false, 1));
            let datagram = frames::udp((src, port(false)), (dst, 5000), data, Checksum::Right);
            let packet = frames::ip_packet(src, dst, 17, &datagram, Ip4::default());
            self.reply = Some(frames::ethernet(GUEST_MAC, mac(B), &packet));
            self.waited_ms = 0;
        }

        fn frames(&mut self, window_ms: u64) -> Vec<Vec<u8>> {
            self.waited_ms += window_ms;
            let is_due = self.waited_ms >= 200;
            self.reply.take_if(|_| is_due).into_iter().collect()
        }

        fn take_events(&mut self) -> Vec<crate::monitor::Event> {
            Vec::new()
        }
    }

    #[test]
    fn a_late_reply_of_linux_counts_and_one_in_simulated_time_does_not() {
        let passes = |pairing| {
            let case: Case = ("late", false, |w| {
                let _ = w.goes(1, "the start", &[Hop::Station(B)], Word::Must, "");
            });
            let mut slow = Slow::default();
            walk(&case, &mut slow, pairing).problems.is_empty()
        };
        assert!(passes(Pairing::Linux));
        assert!(!passes(Pairing::OursSmol));
    }
}
