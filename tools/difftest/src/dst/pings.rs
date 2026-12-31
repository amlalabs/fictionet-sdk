//! Echo Requests the network sends a host, and what it must answer.
//!
//! They come at any time beside the connections, over IPv4 and IPv6, whole
//! or in fragments, and with more data than one packet of the link holds,
//! so that the reply leaves in fragments too. The replies are read off the
//! wire as they leave, before the link can lose one.

use std::net::IpAddr;

use fictionet_difftest_guest::{GUEST_MAC, fill};

use super::frames::{self, IcmpMessage, Ip4};
use super::judge::{Finding, Level, TENTATIVE_US, Who, finding, learned_after, may_be_evicted};
use super::plan::{Net, Rng, Scenario};
use super::world::Outcome;
use crate::link::Direction;
use crate::scenarios::{SUBJECT_MAC, peer_ip, subject_ip};
use crate::wire::{self, Packet};

/// An Echo Request the network delivers.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Ping {
    /// When (µs).
    pub at: i64,
    /// Over IPv6.
    pub v6: bool,
    /// Its data octets.
    pub size: usize,
    /// The octets of each fragment, if it comes in fragments.
    pub pieces: Option<usize>,
    /// Its fragments come last one first.
    pub reversed: bool,
}

/// The Identifier of every ping; its Sequence Number is its place.
const IDENTIFIER: u32 = 0x5049;

/// The least datagram every host takes (RFC 1122 3.3.2, RFC 8200 5).
const fn emtu_r(v6: bool) -> usize {
    if v6 { 1500 } else { 576 }
}

impl Ping {
    const fn header(&self) -> usize {
        if self.v6 { 40 } else { 20 }
    }

    /// Its fragments' Identification.
    const fn id(s: &Scenario, i: usize) -> u32 {
        super::world::udp_fragment_id(s, s.udp.len() + i)
    }

    /// The request or, with `reply`, the message that answers it.
    fn message(self, s: &Scenario, i: usize, to_subject: bool, reply: bool) -> Vec<u8> {
        let (mut src, mut dst) = ends(self.v6, to_subject);
        if reply {
            (src, dst) = (dst, src);
        }
        let kind = match (self.v6, reply) {
            (false, false) => 8,
            (false, true) => 0,
            (true, false) => 128,
            (true, true) => 129,
        };
        let mut data = vec![0; self.size];
        fill(s.seed ^ i as u64, 0, &mut data);
        frames::icmp(src, dst, (kind, 0), IDENTIFIER << 16 | i as u32, &data)
    }
}

/// Where a ping comes from and goes to.
fn ends(v6: bool, to_subject: bool) -> (IpAddr, IpAddr) {
    if to_subject {
        (peer_ip(v6), subject_ip(v6))
    } else {
        (subject_ip(v6), peer_ip(v6))
    }
}

/// `s` with one to four pings in one scenario of ten, from a draw of its own.
pub(super) fn draw(mut s: Scenario) -> Scenario {
    let mut r = Rng::new(s.seed ^ 0x0f15_2026_1228_0015);
    if !r.chance(10) {
        return s;
    }
    // An IPv6 item keeps the link at 1280 octets or more.
    let v6_ok = s.mtu >= 1280
        && !s
            .events
            .iter()
            .any(|e| matches!(e.net, Net::Mtu(m) if m < 1280));
    for _ in 0..r.range(1, 4) {
        let v6 = v6_ok && r.chance(50);
        let mut ping = Ping {
            at: r.log(1, s.finish_at.max(2) as u64) as i64,
            v6,
            size: if r.chance(40) {
                r.range(1400, 8000)
            } else {
                r.log(1, 1500)
            } as usize,
            pieces: None,
            reversed: r.chance(30),
        };
        let room = usize::from(s.mtu.min(1500)) - ping.header() - if v6 { 8 } else { 0 };
        if ping.header() + 8 + ping.size > usize::from(s.mtu) || r.chance(30) {
            let sizes: Vec<usize> = [64, 256, 512, 1232, 1448]
                .into_iter()
                .filter(|p| *p <= room)
                .collect();
            ping.pieces = Some(r.pick(&sizes));
        }
        s.pings.push(ping);
    }
    s
}

/// The frames of every ping, in the order they go, each with when.
pub(super) fn requests(s: &Scenario, to_subject: bool) -> Vec<(i64, Vec<u8>)> {
    let mut out = Vec::new();
    for (i, p) in s.pings.iter().enumerate() {
        let (src, dst) = ends(p.v6, to_subject);
        let message = p.message(s, i, to_subject, false);
        let protocol = if p.v6 { 58 } else { 1 };
        let mut packets = if let Some(size) = p.pieces {
            let pieces = frames::cut(&message, size);
            frames::fragments(src, dst, protocol, Ping::id(s, i), &pieces)
        } else {
            vec![frames::ip_packet(
                src,
                dst,
                protocol,
                &message,
                Ip4::default(),
            )]
        };
        if p.reversed {
            packets.reverse();
        }
        let (from, to) = if to_subject {
            (GUEST_MAC, SUBJECT_MAC)
        } else {
            (SUBJECT_MAC, GUEST_MAC)
        };
        for (k, packet) in packets.iter().enumerate() {
            out.push((p.at + k as i64 * 50, frames::ethernet(from, to, packet)));
        }
    }
    out.sort_by_key(|(at, _)| *at);
    out
}

/// Whether `reply` answers a ping of its family at place `i`.
fn answers(reply: &IcmpMessage, v6: bool, i: usize) -> bool {
    let kind = if v6 { 129 } else { 0 };
    let rest = IDENTIFIER << 16 | i as u32;
    reply.octets.first() == Some(&kind) && reply.octets.get(4..8) == Some(&rest.to_be_bytes()[..])
}

/// What is wrong with `reply`, the message `right`, on a link of `mtu`
/// octets: the rules, their RFC sections and what happened.
fn wrong(reply: &IcmpMessage, right: &[u8], mtu: u16) -> Vec<(&'static str, &'static str, String)> {
    let packets = &reply.packets;
    let mut out = Vec::new();
    if packets.iter().any(|len| *len > usize::from(mtu)) {
        out.push((
            "echo-over-link",
            "RFC 1122 3.3.3, RFC 8200 5",
            format!("a reply in packets of {packets:?} on a link of {mtu}"),
        ));
    }
    if packets.len() > 1 && reply.dont_fragment {
        out.push((
            "echo-fragment-df",
            "RFC 791 3.2",
            format!("a reply in {} fragments with Don't Fragment", packets.len()),
        ));
    }
    if !reply.whole || reply.octets != right {
        out.push((
            "echo-octets",
            "RFC 1122 3.2.2.6 (MUST: all the data), RFC 4443 4.2 (MUST)",
            format!(
                "a reply of {} octets, whole {}, that is not the one of {} owed",
                reply.octets.len(),
                reply.whole,
                right.len()
            ),
        ));
    }
    out
}

/// Judges every ping: exactly one reply to each that came, with all its data,
/// in packets the link holds.
pub(super) fn checks(s: &Scenario, out: &Outcome) -> Vec<Finding> {
    let mut findings = Vec::new();
    if s.pings.is_empty() {
        return findings;
    }
    let to_subject = !out.real_time;
    let (toward, back, who) = if to_subject {
        (Direction::In, Direction::Out, Who::Subject)
    } else {
        (Direction::Out, Direction::In, Who::Peer)
    };
    let mut messages = Vec::new();
    for v6 in [false, true] {
        let (src, dst) = ends(v6, to_subject);
        let read = |direction, sent, src, dst| {
            let events = out.events.iter();
            let of = events.filter(|e| e.direction == direction && e.sent == sent);
            frames::icmp_messages(of.map(|e| &e.frame[..]), src, dst)
        };
        messages.push((read(toward, false, src, dst), read(back, true, dst, src)));
    }
    for (i, p) in s.pings.iter().enumerate() {
        let (requests, replies) = &messages[usize::from(p.v6)];
        let mut find = |rule, rfc, level, detail| {
            let detail = format!("{detail} ({p:?})");
            findings.push(finding(rule, rfc, level, who, format!("ping {i}"), detail));
        };
        let asked = p.message(s, i, to_subject, false);
        let came = requests.iter().filter(|m| m.whole && m.octets == asked);
        let came = came.count();
        let mine: Vec<_> = replies.iter().filter(|m| answers(m, p.v6, i)).collect();
        if mine.len() > came {
            find(
                "echo-twice",
                "RFC 1122 3.2.2.6, RFC 4443 4.2",
                Level::Must,
                format!("{} replies to {came} requests", mine.len()),
            );
        }
        let right = p.message(s, i, to_subject, true);
        for reply in &mine {
            for (rule, rfc, detail) in wrong(reply, &right, s.mtu) {
                find(rule, rfc, Level::Must, detail);
            }
        }
        let gone = p.v6 && (p.at < TENTATIVE_US || s.dad_conflict)
            || p.pieces.is_some() && lost_in_reassembly(s, out, i, p)
            || to_subject && learned_after(s, out, p.v6, p.at).is_some();
        if came == 1 && mine.is_empty() && !gone {
            let every_host = p.header() + asked.len() <= emtu_r(p.v6);
            find(
                "echo-missing",
                "RFC 1122 3.2.2.6 (MUST), RFC 4443 4.2 (MUST); RFC 1122 3.3.2, RFC 8200 5 (what a host reassembles)",
                if every_host {
                    Level::Must
                } else {
                    Level::Should
                },
                "no reply".into(),
            );
        }
    }
    findings
}

/// Whether the host may have given ping `i`'s fragments up: it had no room
/// for them, or it is Linux and they came too far apart.
fn lost_in_reassembly(s: &Scenario, out: &Outcome, i: usize, p: &Ping) -> bool {
    if out.real_time {
        super::judge::linux_fragments_full(s, out, p.at, p.v6)
            || !p.v6 && far_apart(out, Ping::id(s, i) & 0xffff)
    } else {
        may_be_evicted(out, Ping::id(s, i), p.v6)
    }
}

/// Whether Linux gave up the reassembly of the IPv4 datagram `id`: it does
/// when `ipfrag_max_dist` (64) or more fragments of other datagrams came from
/// the same source between two of its own (`ip_fragment.c` `ip_frag_too_far`).
fn far_apart(out: &Outcome, id: u32) -> bool {
    let (src, _) = ends(false, false);
    let came = out.events.iter();
    let came = came.filter(|e| e.direction == Direction::Out && !e.sent && !e.dropped);
    let ids: Vec<u32> = came
        .filter_map(|e| match wire::parse(&e.frame)?.packet {
            Packet::Ip(ip) if ip.src == src => ip.fragment.map(|(_, _, id)| id),
            _ => None,
        })
        .collect();
    let mine: Vec<usize> = (0..ids.len()).filter(|&at| ids[at] == id).collect();
    mine.windows(2).any(|pair| pair[1] - pair[0] > 64)
}

#[cfg(test)]
mod tests {
    use super::super::plan::{DrawSettings, generate};
    use super::*;
    use crate::monitor::Event;

    fn scenarios() -> impl Iterator<Item = (Scenario, Scenario)> {
        let without = DrawSettings {
            round14: true,
            ..DrawSettings::default()
        };
        let with = DrawSettings {
            round15: true,
            ..DrawSettings::default()
        };
        (15_000_001..15_003_001)
            .map(move |seed| (generate(seed, 300, &without), generate(seed, 300, &with)))
    }

    #[test]
    fn the_draw_adds_pings_of_every_kind_and_changes_nothing_else() {
        // Over IPv4 and IPv6: whole, in fragments, and longer than a packet.
        let mut n = [[0; 3]; 2];
        for (before, mut s) in scenarios() {
            for p in std::mem::take(&mut s.pings) {
                let n = &mut n[usize::from(p.v6)];
                n[usize::from(p.pieces.is_some())] += 1;
                n[2] += usize::from(p.size + p.header() + 8 > usize::from(s.mtu));
            }
            assert_eq!(format!("{before:?}"), format!("{s:?}"));
        }
        assert!(n.iter().flatten().all(|n| *n >= 30), "{n:?}");
    }

    /// A run of `s` in which each ping came and the frames `replies` left.
    fn run(s: &Scenario, replies: Vec<Vec<u8>>) -> Vec<&'static str> {
        let event = |direction, sent, frame| Event {
            time_us: 0,
            direction,
            sent,
            frame,
            dropped: false,
        };
        let came = requests(s, true).into_iter();
        let came = came.map(|(_, f)| event(Direction::In, false, f));
        let left = replies.into_iter().map(|f| event(Direction::Out, true, f));
        let out = Outcome {
            events: came.chain(left).collect(),
            ..Outcome::default()
        };
        checks(s, &out).iter().map(|f| f.rule).collect()
    }

    #[test]
    fn a_reply_missing_doubled_cut_wrong_or_changed_is_found() {
        let mut s = generate(1, 0, &DrawSettings::default());
        (s.mtu, s.dad_conflict) = (1500, false);
        for v6 in [false, true] {
            s.pings = vec![Ping {
                at: TENTATIVE_US,
                v6,
                size: 1400,
                pieces: None,
                reversed: false,
            }];
            let ping = s.pings[0];
            let (dst, src) = ends(v6, true);
            let right = ping.message(&s, 0, true, true);
            let protocol = if v6 { 58 } else { 1 };
            let frame = |p: &Vec<u8>| frames::ethernet(SUBJECT_MAC, GUEST_MAC, p);
            let whole = |octets: &[u8]| {
                frame(&frames::ip_packet(
                    src,
                    dst,
                    protocol,
                    octets,
                    Ip4::default(),
                ))
            };
            let cut = |size| -> Vec<_> {
                let pieces = frames::cut(&right, size);
                let packets = frames::fragments(src, dst, protocol, 7, &pieces);
                packets.iter().map(frame).collect()
            };
            assert_eq!(run(&s, vec![whole(&right)]), [""; 0]);
            assert_eq!(run(&s, cut(512)), [""; 0]);
            assert_eq!(run(&s, vec![]), ["echo-missing"]);
            assert_eq!(run(&s, vec![whole(&right); 2]), ["echo-twice"]);
            assert_eq!(run(&s, cut(512)[..2].to_vec()), ["echo-octets"]);
            let mut changed = right.clone();
            changed[900] ^= 1;
            assert_eq!(run(&s, vec![whole(&changed)]), ["echo-octets"]);
            s.mtu = 1280;
            assert_eq!(run(&s, vec![whole(&right)]), ["echo-over-link"]);
            s.mtu = 1500;
        }
    }

    #[test]
    fn linux_answers_a_ping_unless_64_other_fragments_came_between_two_of_its_own() {
        let mut s = generate(1, 0, &DrawSettings::default());
        (s.mtu, s.dad_conflict) = (1500, false);
        let missing = |s: &Scenario, v6: bool, between: u32| {
            let (src, dst) = ends(v6, false);
            let other = |id| {
                let pieces = frames::cut(&[0; 16], 8);
                frames::fragments(src, dst, 17, id, &pieces)[0].clone()
            };
            let mut came: Vec<_> = requests(s, false).into_iter().map(|(_, f)| f).collect();
            let others =
                (0..between).map(|n| frames::ethernet(SUBJECT_MAC, GUEST_MAC, &other(n + 1)));
            came.splice(1..1, others);
            let event = |frame| Event {
                time_us: TENTATIVE_US,
                direction: Direction::Out,
                sent: false,
                frame,
                dropped: false,
            };
            let out = Outcome {
                events: came.into_iter().map(event).collect(),
                real_time: true,
                ..Outcome::default()
            };
            let rules = checks(s, &out).into_iter().map(|f| f.rule);
            rules.collect::<Vec<_>>() == ["echo-missing"]
        };
        for v6 in [false, true] {
            s.pings = vec![Ping {
                at: TENTATIVE_US,
                v6,
                size: 1617,
                pieces: Some(1232),
                reversed: false,
            }];
            assert!(missing(&s, v6, 63));
            // Linux keeps to its limit over IPv4 only.
            assert_eq!(missing(&s, v6, 64), v6);
        }
    }
}
