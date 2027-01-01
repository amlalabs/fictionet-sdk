//! What a host must have done in a run, by the RFCs' own words.

use std::collections::{BTreeMap, BTreeSet};
use std::net::IpAddr;

use super::Seen;
use super::frames::{self, host};
use super::host::{TO, words};
use super::plan::{HOST_V6, Plan, Station, TESTED_US, What};
use crate::link::Direction;
use crate::monitor::Event;
use crate::wire::{self, Ip, Packet, Transport};

/// Time for an answer that waits for nothing, in microseconds.
const SOON_US: i64 = 500_000;
/// The most addresses that the host looked for shortly before a neighbor, for
/// that neighbor to have its place among them: no RFC says how many places a host
/// has.
const NEIGHBORS: usize = 32;
/// How long a host looks for a neighbor that does not answer (RFC 4861 10), and
/// some.
const LOOKUP_US: i64 = 4_000_000;
/// The clock of a host may count in milliseconds.
const TICK_US: i64 = 1_000;

/// The ECN codepoints (RFC 3168 5).
const NOT_ECT: u8 = 0;
const CE: u8 = 3;

/// What a host keeps for a neighbor whose Ethernet address it looks for.
const fn kept(station: &Station) -> &'static str {
    if station.address.is_ipv6() {
        "RFC 4861 7.2.2: the queue for a neighbor \"MUST hold at least one packet\" while the \
         host looks for its address, and when it overflows \"the new arrival SHOULD replace the \
         oldest entry\""
    } else {
        "RFC 1122 2.3.2.2: \"The link layer SHOULD save (rather than discard) at least one (the \
         latest) packet of each set of packets destined to the same unresolved IP address\""
    }
}

/// What was found in a run.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct Judged {
    /// The rules that the host broke, each by a sentence of an RFC that says
    /// MUST of just that.
    pub broken: Vec<String>,
    /// What it did against the sense of an RFC that has no MUST for it.
    pub noted: Vec<String>,
    /// What the RFCs leave to it, in numbers.
    pub counts: BTreeMap<&'static str, Vec<u64>>,
}

impl Judged {
    fn count(&mut self, what: &'static str, n: u64) {
        self.counts.entry(what).or_default().push(n);
    }

    /// Takes `what` as a broken rule if an RFC `must` have it so, and as a note
    /// if not.
    fn add(&mut self, must: bool, what: String) {
        if must {
            self.broken.push(what);
        } else {
            self.noted.push(what);
        }
    }
}

/// An IP packet on the link, and when it went.
struct Went<'a> {
    at: i64,
    frame: &'a [u8],
    ip: Ip,
}

fn packets(seen: &Seen, way: Direction) -> Vec<Went<'_>> {
    (seen.events.iter())
        .filter(|event| event.direction == way)
        .filter_map(|event| match wire::parse(&event.frame)?.packet {
            Packet::Ip(ip) => Some(Went {
                at: event.time_us,
                frame: &event.frame,
                ip,
            }),
            _ => None,
        })
        .collect()
}

/// Holds what the host did in `plan` to the RFCs.
#[must_use]
pub fn judge(plan: &Plan, seen: &Seen) -> Judged {
    let mut judged = Judged::default();
    let out = packets(seen, Direction::Out);
    let has_address = tested(plan, seen, &out, &mut judged);
    asks(plan, seen, &mut judged);
    let can = |address: IpAddr| address.is_ipv4() || has_address;
    pings(plan, seen, &out, &can, &mut judged);
    unfinished(plan, seen, &out, &can, &mut judged);
    datagrams(plan, seen, &out, &can, &mut judged);
    judged
}

/// The test of the host's IPv6 address. Gives whether the host may use it.
fn tested(plan: &Plan, seen: &Seen, out: &[Went<'_>], judged: &mut Judged) -> bool {
    let advertises = |went: &&Went<'_>| {
        matches!(&went.ip.transport, Transport::Icmp { kind: 136, body, .. }
            if body.get(4..20) == Some(&HOST_V6.octets()))
    };
    let claim = frames::claim();
    let claimed =
        (seen.events.iter()).find(|event| event.direction == Direction::In && event.frame == claim);
    if let Some(claimed) = claimed {
        // Later the test may be over, and the address the host's.
        if plan.test.claimed.is_some_and(|at| at >= plan.retrans_us()) {
            return false;
        }
        let late = claimed.time_us + plan.busy_us + SOON_US + seen.late_us;
        let uses = |went: &&Went<'_>| went.ip.src == HOST_V6 || advertises(went);
        if let Some(went) = out.iter().find(|w| w.at > late && uses(w)) {
            judged.broken.push(format!(
                "duplicate-assigned: another station said that it has the address under test, \
                 and {:.3} s later the host uses it (RFC 4862 5.4.5: \"A tentative address that \
                 is determined to be a duplicate as described above MUST NOT be assigned to an \
                 interface\")",
                (went.at - claimed.time_us) as f64 / 1e6
            ));
        }
        return false;
    }
    let until = TESTED_US + plan.busy_us + SOON_US + seen.late_us;
    let answers =
        (out.iter()).any(|went| went.at >= TESTED_US && went.at <= until && advertises(&went));
    let replied = reply(out, frames::asker(), frames::ASKED).is_some_and(|at| at <= until);
    if answers && replied {
        return true;
    }
    // A host that says it has the address owes the Echo Reply.
    let what = format!(
        "address-never-assigned: no other station claimed the address under test, and {} s after \
         the start the host {} (RFC 4862 5.4: an address \"is considered unique if none of the \
         tests indicate the presence of a duplicate address within RetransTimer milliseconds\"; \
         RFC 4861 7.2.4; RFC 4443 4.2: \"Every node MUST implement an ICMPv6 Echo responder \
         function\")",
        TESTED_US / 1_000_000,
        if answers {
            "answers a solicitation for it and not an Echo Request to it"
        } else {
            "does not answer a solicitation for it"
        }
    );
    judged.add(answers, what);
    false
}

/// How often the host asks for a neighbor's Ethernet address.
fn asks(plan: &Plan, seen: &Seen, judged: &mut Judged) {
    let mut asked: BTreeMap<IpAddr, Vec<i64>> = BTreeMap::new();
    let mut told: Vec<IpAddr> = Vec::new();
    for event in seen.events.iter().filter(|e| e.direction == Direction::Out) {
        let Some((target, by)) = frames::asked(&event.frame) else {
            continue;
        };
        // The test of an address of the host's own has its own times.
        if by.is_unspecified() || told.contains(&target) {
            continue;
        }
        let spacing = if target.is_ipv6() {
            plan.retrans_us()
        } else {
            1_000_000
        };
        let times = asked.entry(target).or_default();
        let early = times
            .iter()
            .copied()
            .rev()
            .zip(1..)
            .find(|(before, n)| event.time_us - before < n * spacing - seen.late_us - TICK_US);
        times.push(event.time_us);
        if let Some((before, n)) = early {
            told.push(target);
            let what = format!(
                "asks-too-often: {target} is asked for {} times in {:.3} s ({})",
                n + 1,
                (event.time_us - before) as f64 / 1e6,
                if target.is_ipv6() {
                    "RFC 4861 7.2.2: \"Retransmissions MUST be rate-limited to at most one \
                     solicitation per neighbor every RetransTimer milliseconds\""
                } else {
                    "RFC 1122 2.3.2.1: \"A mechanism to prevent ARP flooding [...] MUST be \
                     included. The recommended maximum rate is 1 per second per destination\""
                }
            );
            judged.add(target.is_ipv6(), what);
        }
    }
}

/// When the host sent the Echo Reply to item `at`, if it did.
fn reply(out: &[Went<'_>], to: IpAddr, at: usize) -> Option<i64> {
    let kind = if to.is_ipv6() { 129 } else { 0 };
    let number = (at as u32).to_be_bytes();
    (out.iter())
        .find(|went| {
            went.ip.dst == to
                && matches!(&went.ip.transport, Transport::Icmp { kind: k, body, .. }
                    if *k == kind && body.get(..4) == Some(&number))
        })
        .map(|went| went.at)
}

/// Whether the host keeps the packet that it has for `station` from `since` on,
/// by an RFC's MUST: none that another for the station may have replaced before
/// one went there, and none that waits for ARP.
fn must_keep(
    plan: &Plan,
    seen: &Seen,
    out: &[Went<'_>],
    (at, since): (usize, i64),
    station: &Station,
) -> bool {
    let went = out
        .iter()
        .find(|went| went.at >= since && went.ip.dst == station.address);
    let until = went.map_or(i64::MAX, |went| went.at);
    if station.address.is_ipv4() {
        let asks = |event: &Event| {
            event.direction == Direction::Out
                && (since - LOOKUP_US..=until).contains(&event.time_us)
                && frames::asked(&event.frame).is_some_and(|(target, _)| target == station.address)
        };
        return !seen.events.iter().any(asks);
    }
    let has = |n: usize| plan.stations[n].address == station.address;
    !(plan.items[at + 1..].iter())
        .take_while(|item| item.at <= until)
        .any(|item| matches!(item.what, What::Say(n) | What::Ping(n, _) if has(n)))
}

/// Whether what waited for `station` from `since` to `until` waited longer than
/// the station took to answer, and for no reason of its own.
fn waited_for_others(
    plan: &Plan,
    seen: &Seen,
    station: &Station,
    since: i64,
    until: i64,
) -> Option<String> {
    let own = station.answers? + 3 * plan.busy_us + SOON_US + seen.late_us;
    if station.address.is_ipv4() || until - since <= own {
        return None;
    }
    let asked: BTreeSet<IpAddr> = (seen.events.iter())
        .filter(|e| {
            e.direction == Direction::Out && (since - LOOKUP_US..until).contains(&e.time_us)
        })
        .filter_map(|event| Some(frames::asked(&event.frame)?.0))
        .filter(IpAddr::is_ipv6)
        .collect();
    (asked.len() <= NEIGHBORS).then(|| {
        format!(
            "waits-for-others: what the host has for {} waits {:.3} s, and the station answers \
             for its address after {:.3} s (RFC 4861 7.2.2: \"While waiting for address resolution \
             to complete, the sender MUST, for each neighbor, retain a small queue of packets \
             waiting for address resolution to complete\")",
            station.address,
            (until - since) as f64 / 1e6,
            station.answers.unwrap_or_default() as f64 / 1e6
        )
    })
}

/// The Echo Requests, whole or in fragments with different codepoints.
fn pings(
    plan: &Plan,
    seen: &Seen,
    out: &[Went<'_>],
    can: &dyn Fn(IpAddr) -> bool,
    judged: &mut Judged,
) {
    let came = packets(seen, Direction::In);
    for (at, item) in plan.items.iter().enumerate() {
        let What::Ping(from, marks) = &item.what else {
            continue;
        };
        let station = plan.stations[*from];
        if !plan.is_live(&station) || !can(station.address) {
            continue;
        }
        let request = frames::ping(station.address, at, marks);
        let Some(asked) = came.iter().find(|went| went.frame == request[0]) else {
            continue;
        };
        let answered = reply(out, station.address, at);
        let is_mixed = marks.iter().any(|mark| *mark != marks[0]);
        let has = |mark| marks.contains(&mark);
        if has(CE) && has(NOT_ECT) {
            if answered.is_some() {
                judged.broken.push(format!(
                    "marks-of-a-mix: an Echo Request in fragments with the ECN codepoints \
                     {marks:?} is answered (RFC 3168 5.3: a reassembled packet has CE or is \
                     dropped, and CE \"MUST NOT occur if any of the other fragments contributing \
                     to this reassembly carries the Not-ECT codepoint\")"
                ));
            }
            continue;
        }
        if is_mixed && !has(CE) {
            let what = match (has(NOT_ECT), answered.is_some()) {
                (true, true) => "Not-ECT with ECT, taken",
                (true, false) => "Not-ECT with ECT, dropped",
                (false, true) => "ECT(0) with ECT(1), taken",
                (false, false) => "ECT(0) with ECT(1), dropped",
            };
            judged.count(what, 1);
            continue;
        }
        if let Some(answered) = answered {
            let waited = (answered - asked.at) as u64 / 1000;
            judged.count("ms until an Echo Request is answered", waited);
            let behind = waited_for_others(plan, seen, &station, asked.at, answered);
            judged.noted.extend(behind);
            continue;
        }
        // One that waits for the station's Ethernet address may give its place to
        // a later one, but not the last.
        let later = plan.items[at + 1..].iter();
        let is_last = !later
            .into_iter()
            .any(|item| matches!(&item.what, What::Ping(n, _) if n == from));
        if is_last {
            let what = format!(
                "no-echo-reply: the last Echo Request of {}, a station that answers for its \
                 address, is never answered (RFC 1122 3.2.2.6, RFC 4443 4.2: every host \"MUST\" \
                 answer; {})",
                station.address,
                kept(&station)
            );
            let must = must_keep(plan, seen, out, (at, asked.at), &station);
            judged.add(must, what);
        } else {
            judged.count("Echo Requests before the last, not answered", 1);
        }
    }
}

/// The Echo Request with a fragment that comes too late.
fn unfinished(
    plan: &Plan,
    seen: &Seen,
    out: &[Went<'_>],
    can: &dyn Fn(IpAddr) -> bool,
    judged: &mut Judged,
) {
    let Some(it) = plan.unfinished else {
        return;
    };
    let station = plan.stations[it.from];
    let Some((_, first)) = plan.pieces().into_iter().find(|(at, _)| *at < plan.end()) else {
        return;
    };
    let came = seen.events.iter().find(|event| event.frame == first);
    let (Some(came), true) = (came, plan.is_live(&station) && can(station.address)) else {
        return;
    };
    let v6 = station.address.is_ipv6();
    if reply(out, station.address, frames::UNFINISHED).is_some() {
        if v6 {
            judged.broken.push(
                "kept-too-long: an Echo Request in fragments is answered, and its last fragment \
                 came 125 s after the others (RFC 8200 4.5: \"If insufficient fragments are \
                 received to complete reassembly of a packet within 60 seconds of the reception \
                 of the first-arriving fragment of that packet, reassembly of that packet must be \
                 abandoned\")"
                    .into(),
            );
        } else {
            judged.count(
                "IPv4 packets whose last fragment came after 125 s, taken",
                1,
            );
        }
    }
    let kind = if v6 { 3 } else { 11 };
    let told = out.iter().find(|went| {
        went.at > came.time_us
            && went.ip.dst == station.address
            && matches!(&went.ip.transport, Transport::Icmp { kind: k, code: 1, .. } if *k == kind)
    });
    match told {
        Some(told) => judged.count(
            "ms until Time Exceeded for a missing fragment",
            (told.at - came.time_us) as u64 / 1000,
        ),
        None if it.late == 0 => judged.count("no Time Exceeded, the first fragment missing", 1),
        None if v6 => judged.count("no Time Exceeded over IPv6", 1),
        None => judged.broken.push(format!(
            "no-time-exceeded: {} sent the first fragment of a packet and another one never came \
             in time, and it is told nothing (RFC 1122 3.3.2: \"If this timeout expires, the \
             partially-reassembled datagram MUST be discarded and an ICMP Time Exceeded message \
             sent to the source host (if fragment zero has been received)\")",
            station.address
        )),
    }
}

/// The program's datagrams: to stations that answer, and to those that don't.
fn datagrams(
    plan: &Plan,
    seen: &Seen,
    out: &[Went<'_>],
    can: &dyn Fn(IpAddr) -> bool,
    judged: &mut Judged,
) {
    let mut lost = None;
    for (at, item) in plan.items.iter().enumerate() {
        let What::Say(to) = item.what else {
            continue;
        };
        let station = plan.stations[to];
        if !can(station.address) {
            continue;
        }
        if !seen.program.taken.contains(&at) {
            judged.count("datagrams that the host refused", 1);
            continue;
        }
        if station.answers.is_none() {
            if station.address.is_ipv6() {
                lost = Some(station.address);
            }
            continue;
        }
        if !plan.is_live(&station) {
            continue;
        }
        let words = words(at);
        let went = out.iter().find(|went| {
            went.ip.dst == station.address
                && went.ip.src == host(station.address)
                && matches!(&went.ip.transport, Transport::Udp { dport: TO, payload, .. }
                    if *payload == words)
        });
        if let Some(went) = went {
            let waited = (went.at - item.at).max(0) as u64 / 1000;
            judged.count("ms until a datagram to a live neighbor goes", waited);
            let behind = waited_for_others(plan, seen, &station, item.at, went.at);
            judged.noted.extend(behind);
            continue;
        }
        let what = format!(
            "datagram-never-sent: the host took a datagram to {}, a station that answers for its \
             address, and never sent it ({})",
            station.address,
            kept(&station)
        );
        let must = station.address.is_ipv6() && must_keep(plan, seen, out, (at, item.at), &station);
        judged.add(must, what);
    }
    if let (Some(address), Some(0)) = (lost, seen.program.told) {
        judged.broken.push(format!(
            "no-answer-untold: {address} never answered for its address, and the program that \
             sent to it was told no error (RFC 4861 7.2.2: \"If no Neighbor Advertisement is \
             received after MAX_MULTICAST_SOLICIT solicitations, address resolution has failed. \
             The sender MUST return ICMP destination unreachable indications [...] for each \
             packet queued awaiting address resolution\")"
        ));
    }
}
