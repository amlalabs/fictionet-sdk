//! What an IPv6 host takes from Neighbor Advertisements and Solicitations, and how
//! it answers a solicitation.
//!
//! The harness is one neighbor after another on the host's link, each with an
//! address of its own, so no step knows the one before. An Echo Request of the
//! neighbor makes the host look for its Ethernet address, and the reply shows the
//! one that the host holds. Each step says by which sentence of RFC 4861 it is
//! judged. Fictionet and Linux go through the same steps.

use std::net::{IpAddr, Ipv6Addr};

use fictionet_difftest_guest::{GUEST_MAC, GUEST_V6};

use crate::dst::frames::{self, Ip4};
use crate::left_out::{left_out, note};
use crate::monitor::Violation;
use crate::next_hops::{self, FAULTS, Fault, Message, mac};
use crate::probe::{self, LinuxTarget, Role, SimTarget, Target};
use crate::scenarios::{peer_host, peer_ip};
use crate::stack::Stack;
use crate::suite::{Cell, Options, Pairing, boot_failure};
use crate::vm::{Vm, VmConfig};
use crate::wire::{pseudo, sum};

/// The stations that a neighbor's address is at, by their Ethernet addresses.
const FIRST: u8 = 21;
const OTHER: u8 = 22;

/// The flags of an advertisement (RFC 4861 4.4).
const SOLICITED: u32 = 0x4000_0000;
const OVERRIDE: u32 = 0x2000_0000;

const ROUTER_SOLICITATION: u8 = 133;
const SOLICITATION: u8 = 135;
const ADVERTISEMENT: u8 = 136;

const ALL_NODES: Ipv6Addr = Ipv6Addr::new(0xff02, 0, 0, 0, 0, 0, 0, 1);

/// The solicited-node address of the host (RFC 4291 2.7.1).
const fn host_group() -> Ipv6Addr {
    let [.., a, b, c] = GUEST_V6;
    Ipv6Addr::from_octets([0xff, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0xff, a, b, c])
}

/// The address of neighbor `n`, on the host's link.
fn neighbor(n: u8) -> Ipv6Addr {
    let mut octets = GUEST_V6;
    octets[15] = n;
    octets.into()
}

/// The option of `kind` that gives the Ethernet address of `station`.
fn address_option(kind: u8, station: u8) -> Vec<u8> {
    [&[kind, 1][..], &mac(station)].concat()
}

/// The advertisement of neighbor `n` to the host: its address is at `station`.
fn advertisement(n: u8, station: u8, flags: u32) -> Message {
    let mut data = neighbor(n).octets().to_vec();
    data.extend(address_option(2, station));
    Message {
        by: station,
        src: neighbor(n).into(),
        dst: peer_ip(true),
        kind: ADVERTISEMENT,
        code: 0,
        rest: flags,
        data,
        hop_limit: 255,
        is_checksum_right: true,
    }
}

/// The solicitation of neighbor `n`, at `station`, for the host's address.
fn solicitation(n: u8, station: u8) -> Message {
    let mut data = GUEST_V6.to_vec();
    data.extend(address_option(1, station));
    Message {
        dst: host_group().into(),
        kind: SOLICITATION,
        data,
        ..advertisement(n, station, 0)
    }
}

/// The same for an address under its duplicate test (RFC 4862 5.4.2).
fn duplicate_test(n: u8) -> Message {
    let mut ask = solicitation(n, FIRST);
    ask.src = Ipv6Addr::UNSPECIFIED.into();
    ask.data.truncate(16);
    ask
}

/// Reserved bits, an option of no known type and one that has no place here
/// (MTU).
fn with_extras(mut message: Message) -> Message {
    message.rest |= 0x1234;
    message.data.extend([253, 1, 0, 0, 0, 0, 0, 0]);
    message.data.extend([5, 1, 0, 0, 0, 0, 5, 0]);
    message
}

/// A host on its way through a case.
struct Walk<'a> {
    target: &'a mut dyn Target,
    pairing: Pairing,
    /// The neighbor of the step.
    n: u8,
    lines: Vec<String>,
    problems: Vec<String>,
    notes: Vec<Violation>,
}

impl Walk<'_> {
    /// Its addresses are under their duplicate test at first.
    fn settle(&mut self) {
        let _ = self.target.frames(2000);
    }

    /// An Echo Request of the neighbor. Gives the station that the reply goes to
    /// within 300 ms, if any.
    fn echo(&mut self) -> Option<u8> {
        self.ask(b"where?");
        self.replied()
    }

    /// An Echo Request of the neighbor with `data`.
    fn ask(&mut self, data: &[u8]) {
        let (src, dst) = (neighbor(self.n).into(), peer_ip(true));
        let request = frames::icmp(src, dst, (128, 0), u32::from(self.n), data);
        let packet = frames::ip_packet(src, dst, 58, &request, Ip4::default());
        self.target
            .send(frames::ethernet(mac(FIRST), GUEST_MAC, &packet));
    }

    /// What no RFC asks with a MUST: `line`, and whether it is right.
    fn judge_softly(&mut self, line: String, is_right: bool, rule: &str) {
        let missing = (!is_right).then(|| format!("{line} ({rule})"));
        let (problems, notes) = left_out(self.pairing, missing);
        self.lines.push(line);
        self.problems.extend(problems);
        self.notes.extend(notes);
    }

    /// The station that an Echo Reply to the neighbor goes to in the next 300 ms.
    fn replied(&mut self) -> Option<u8> {
        let to = neighbor(self.n).octets();
        let sent = self.target.frames(300);
        let reply = sent
            .iter()
            .find(|f| f.len() > 54 && f[20] == 58 && f[38..54] == to && f[54] == 129);
        reply.map(|f| f[5])
    }

    /// The next neighbor, whose address the host looks for, or whose address it
    /// has: [`FIRST`].
    fn next(&mut self, is_known: bool) {
        self.n += 1;
        let _ = self.echo();
        if is_known {
            self.tell(&advertisement(self.n, FIRST, SOLICITED | OVERRIDE));
        }
    }

    /// What the host sends until a frame `is_it`, for 3 s at most: Linux runs in real
    /// time and may be slow.
    fn until(&mut self, is_it: impl Fn(&[u8]) -> bool) -> Vec<Vec<u8>> {
        let mut sent = Vec::new();
        for _ in 0..10 {
            sent.extend(self.target.frames(300));
            if sent.iter().any(|f| is_it(f)) {
                break;
            }
        }
        sent
    }

    fn tell(&mut self, message: &Message) {
        self.target.send(message.frame());
        let _ = self.target.frames(50);
    }

    fn judge(&mut self, what: &str, is_right: bool, did: &str, rule: &str) {
        let line = format!("{what}: {did}");
        if !is_right {
            self.problems.push(format!("{line} (RFC 4861 {rule})"));
        }
        self.lines.push(line);
    }

    /// The host looks for the next neighbor, and `message` of it comes. The reply
    /// that waits goes to `wanted`, or goes on waiting.
    fn resolves(&mut self, what: &str, wanted: Option<u8>, rule: &str, message: Told<'_>) {
        self.next(false);
        self.target.send(message(self.n).frame());
        let went = self.replied();
        let what = format!("not known, {what}");
        self.judge(&what, went == wanted, &format!("to {went:?}"), rule);
        // No reply waits on into the next step.
        if went.is_none() {
            self.tell(&advertisement(self.n, FIRST, SOLICITED | OVERRIDE));
        }
    }

    /// The host has the next neighbor's address, and `message` of it comes. The
    /// next reply goes to `wanted`.
    fn keeps(&mut self, what: &str, wanted: u8, rule: &str, message: Told<'_>) {
        self.next(true);
        self.tell(&message(self.n));
        let went = self.echo();
        let what = format!("known, {what}");
        self.judge(&what, went == Some(wanted), &format!("to {went:?}"), rule);
    }

    /// `message` of the next neighbor comes to the host, which has to answer it
    /// as `wanted` says.
    fn answers(&mut self, what: &str, wanted: Answer, rule: &str, message: Told<'_>) {
        self.n += 1;
        self.target.send(message(self.n).frame());
        let sent = if wanted == Answer::Silence {
            self.target.frames(300)
        } else {
            self.until(|f| f.len() > 54 && (f[20], f[54]) == (58, ADVERTISEMENT))
        };
        let did = advertised(&sent, self.n);
        let overrides = !matches!(did, Ok((_, false)));
        let did = did.map(|(answer, _)| answer);
        self.judge(what, did == Ok(wanted), &format!("{did:?}"), rule);
        if !overrides {
            self.judge(what, false, "no Override flag", "7.2.4 SHOULD");
        }
    }
}

/// The message of neighbor `n`.
type Told<'a> = &'a dyn Fn(u8) -> Message;

/// How the host answers a solicitation.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Answer {
    /// To the neighbor, with the Solicited flag.
    ToNeighbor,
    /// To all nodes, without it.
    ToAll,
    Silence,
}

/// The advertisement for the host's address among `sent`, and whether it has the
/// Override flag. Each has the host's Ethernet address, and not the Router flag
/// (RFC 4861 7.2.4).
fn advertised(sent: &[Vec<u8>], n: u8) -> Result<(Answer, bool), String> {
    let mut found = sent
        .iter()
        .filter(|f| f.len() > 54 && f[12..14] == [0x86, 0xdd] && f[20] == 58)
        .filter(|f| f[54] == ADVERTISEMENT);
    let Some(frame) = found.next() else {
        return Ok((Answer::Silence, true));
    };
    if found.next().is_some() {
        return Err("more than one advertisement".into());
    }
    let (src, dst) = (peer_ip(true), <[u8; 16]>::try_from(&frame[38..54]));
    let dst = Ipv6Addr::from(dst.map_err(|e| e.to_string())?);
    let message = &frame[54..];
    let (answer, flags) = if dst == neighbor(n) {
        (Answer::ToNeighbor, SOLICITED)
    } else if dst == ALL_NODES {
        (Answer::ToAll, 0)
    } else {
        return Err(format!("to {dst}"));
    };
    let overrides = message.get(4).is_some_and(|flags| flags & 0x20 != 0);
    let flags = if overrides { flags | OVERRIDE } else { flags };
    let mut right = flags.to_be_bytes().to_vec();
    right.extend(GUEST_V6);
    right.extend([2, 1]);
    right.extend(GUEST_MAC);
    if frame[21] != 255 {
        return Err(format!("hop limit {}", frame[21]));
    }
    if message.get(1) != Some(&0) || message.get(4..32) != Some(&right[..]) {
        return Err(format!("{message:02x?}"));
    }
    let base = pseudo(src, IpAddr::V6(dst), 58, message.len());
    if sum(base, message) as u16 != 0xffff {
        return Err("a wrong checksum".into());
    }
    Ok((answer, overrides))
}

/// `message` with `fault`.
fn spoilt(mut message: Message, (_, fault): &Fault) -> Message {
    fault(&mut message);
    message
}

/// Advertisements, and the Ethernet address the host then has.
fn advertised_v6(w: &mut Walk<'_>) {
    w.settle();
    let good = |n| advertisement(n, FIRST, SOLICITED | OVERRIDE);
    let moved = |n| advertisement(n, OTHER, OVERRIDE);
    w.resolves("an advertisement", Some(FIRST), "7.2.5", &good);
    let plain = |n| advertisement(n, FIRST, 0);
    w.resolves("one without a flag", Some(FIRST), "7.2.5", &plain);
    let extras = |n| with_extras(good(n));
    w.resolves("one with extras", Some(FIRST), "7.1.2 MUST", &extras);
    w.resolves("one without an address", None, "7.2.5 SHOULD", &|n| {
        let mut message = good(n);
        message.data.truncate(16);
        message
    });
    w.resolves("a solicited one to all nodes", None, "7.1.2 MUST", &|n| {
        Message {
            dst: ALL_NODES.into(),
            ..good(n)
        }
    });
    for fault in FAULTS {
        let (bad, lie) = (|n| spoilt(good(n), fault), |n| spoilt(moved(n), fault));
        w.resolves(fault.0, None, "7.1.2 MUST", &bad);
        w.keeps(fault.0, FIRST, "7.1.2 MUST", &lie);
    }
    w.keeps("another address, Override", OTHER, "7.2.5 MUST", &moved);
    let claimed = |n| advertisement(n, OTHER, 0);
    w.keeps("another address, no Override", FIRST, "7.2.5", &claimed);
    w.n += 1;
    w.tell(&moved(w.n));
    let went = w.echo();
    let did = format!("to {went:?}");
    w.judge(
        "never looked for, an advertisement",
        went.is_none(),
        &did,
        "7.2.5 SHOULD",
    );
}

/// Solicitations: the host's answer, and the Ethernet address it then has.
fn solicited_v6(w: &mut Walk<'_>) {
    use Answer::{Silence, ToAll, ToNeighbor};
    w.settle();
    let good = |n| solicitation(n, FIRST);
    w.answers("a solicitation", ToNeighbor, "7.2.4 MUST", &good);
    let went = w.echo();
    let did = format!("to {went:?}");
    w.judge("its sender", went == Some(FIRST), &did, "7.2.3 SHOULD");
    let extras = |n| with_extras(good(n));
    w.answers("one with extras", ToNeighbor, "7.1.1 MUST", &extras);
    w.answers("a duplicate test", ToAll, "7.2.4 MUST", &duplicate_test);
    w.answers("one with an address option", Silence, "7.1.1 MUST", &|n| {
        let mut message = duplicate_test(n);
        message.data.extend(address_option(1, FIRST));
        message
    });
    w.answers("one to the host alone", Silence, "7.1.1 MUST", &|n| {
        Message {
            dst: peer_ip(true),
            ..duplicate_test(n)
        }
    });
    w.answers("one for another address", Silence, "7.2.3 MUST", &|n| {
        let mut message = good(n);
        message.data[14] ^= 1;
        message
    });
    w.answers("one for a group", Silence, "7.1.1 MUST", &|n| {
        let mut message = good(n);
        message.data[..16].copy_from_slice(&host_group().octets());
        message
    });
    for fault in FAULTS {
        let (bad, lie) = (
            |n| spoilt(good(n), fault),
            |n| spoilt(solicitation(n, OTHER), fault),
        );
        w.answers(fault.0, Silence, "7.1.1 MUST", &bad);
        w.keeps(fault.0, FIRST, "7.1.1 MUST", &lie);
    }
    let moved = |n| solicitation(n, OTHER);
    w.keeps(
        "a solicitation from another address",
        OTHER,
        "7.2.3",
        &moved,
    );
    let for_routers = |n| Message {
        kind: ROUTER_SOLICITATION,
        dst: peer_ip(true),
        data: address_option(1, OTHER),
        ..moved(n)
    };
    let rule = "6.2.6 MUST";
    w.keeps("a Router Solicitation", FIRST, rule, &for_routers);
}

/// The advertisement of another station that has the host's own address.
fn claim() -> Message {
    let mut claim = advertisement(0, OTHER, OVERRIDE);
    claim.src = peer_ip(true);
    claim.dst = ALL_NODES.into();
    claim.data[..16].copy_from_slice(&GUEST_V6);
    claim
}

/// Another station claims an address that the host uses. "How to handle such a
/// case is beyond the scope of this document" (RFC 4862 5.4.4): judged by Linux
/// (`ndisc_recv_na`), which goes on with its address.
fn claimed_v6(w: &mut Walk<'_>) {
    w.settle();
    w.tell(&claim());
    let good = |n| solicitation(n, FIRST);
    let what = "a solicitation after another's claim";
    w.answers(
        what,
        Answer::ToNeighbor,
        "7.2.4, if the address stays, as in Linux",
        &good,
    );
    let went = w.echo();
    let did = format!("to {went:?}");
    w.judge(
        "an echo then",
        went == Some(FIRST),
        &did,
        "7.2.3, if the address stays, as in Linux",
    );
}

/// Another station has the address that the host tests. RFC 4862 5.4.5: "A
/// tentative address that is determined to be a duplicate as described above
/// MUST NOT be assigned to an interface". So the host has none to answer for.
fn duplicate_v6(w: &mut Walk<'_>) {
    w.tell(&claim());
    w.settle();
    let good = |n| solicitation(n, FIRST);
    let to_it = |n| Message {
        dst: peer_ip(true),
        ..good(n)
    };
    let to_all = |n| Message {
        dst: ALL_NODES.into(),
        ..good(n)
    };
    for told in [&good as Told<'_>, &to_it, &to_all, &duplicate_test] {
        let what = "a solicitation for a duplicate address";
        w.answers(what, Answer::Silence, "7.2.3 MUST", told);
    }
    w.next(true);
    let went = w.echo();
    if went.is_some() {
        let line = "answers at a duplicate address (RFC 4862 5.4.5 MUST NOT)";
        w.problems.push(line.into());
    }
}

/// Whether `frame` is the message of `kind` about `target` that goes to neighbor `n`
/// or, when that is `None`, to a group.
fn is_about(frame: &[u8], kind: u8, target: [u8; 16], n: Option<u8>) -> bool {
    frame.len() >= 78
        && frame[12..14] == [0x86, 0xdd]
        && (frame[20], frame[54]) == (58, kind)
        && frame[62..78] == target
        && n.map_or(frame[38] == 0xff, |n| {
            frame[5] == FIRST && frame[38..54] == neighbor(n).octets()
        })
}

/// A neighbor that knows the host's Ethernet address asks at it, and does not say its
/// own: "unicast Neighbor Solicitations are not required to include a Source
/// Link-Layer Address", and a host without it "will first have to use Neighbor
/// Discovery to determine the link-layer address of its neighbor" (RFC 4861 7.2.4).
/// That has no MUST, and Fictionet's rules let the host say nothing
/// (rfc/link/DEVIATIONS.md). They do ask for the answer to a neighbor it knows.
fn asked_alone_v6(w: &mut Walk<'_>) {
    w.settle();
    for is_known in [true, false] {
        if is_known {
            w.next(true);
        } else {
            w.n += 1;
        }
        let n = w.n;
        let mut ask = solicitation(n, FIRST);
        ask.dst = peer_ip(true);
        ask.data.truncate(16);
        w.target.send(ask.frame());
        let asks = |f: &[u8]| is_about(f, SOLICITATION, neighbor(n).octets(), None);
        let answers = |f: &[u8]| is_about(f, ADVERTISEMENT, GUEST_V6, Some(n));
        let mut sent = w.until(|f| asks(f) || answers(f));
        let has_asked = sent.iter().any(|f| asks(f));
        if has_asked {
            let here = advertisement(n, FIRST, SOLICITED | OVERRIDE);
            w.target.send(here.frame());
            sent.extend(w.until(answers));
        }
        let has_answered = sent.iter().any(|f| answers(f));
        let did = format!("asked for its address: {has_asked}, answered: {has_answered}");
        let what = if is_known { "known" } else { "not known" };
        let what = format!("{what}, a solicitation without an address option");
        let line = format!("{what}: {did}");
        if is_known || has_answered {
            w.judge_softly(line, has_answered, "RFC 4861 7.2.4");
        } else {
            w.notes.push(note(format!("{line} (RFC 4861 7.2.4)")));
            w.lines.push(line);
        }
    }
}

/// A router's Retrans Timer, and one that is unspecified: "The `RetransTimer` variable
/// SHOULD be copied from the Retrans Timer field, if the received value is non-zero"
/// (RFC 4861 6.3.4). "Retransmissions MUST be rate-limited to at most one solicitation
/// per neighbor every `RetransTimer` milliseconds" (7.2.2).
fn retrans_timer_v6(w: &mut Walk<'_>) {
    w.settle();
    for (what, timer) in [("of 3000 ms", 3000), ("unspecified", 0)] {
        let mut router = next_hops::advertisement(next_hops::A, 1800, 0);
        router.data[4..8].copy_from_slice(&u32::to_be_bytes(timer));
        w.tell(&router);
        w.n += 1;
        let asked = neighbor(w.n).octets();
        w.ask(b"where?");
        let mut times = Vec::new();
        for at in (0..8000).step_by(100) {
            let sent = w.target.frames(100);
            let asks = sent
                .iter()
                .filter(|f| is_about(f, SOLICITATION, asked, None));
            times.extend(asks.map(|_| at));
        }
        // The guest runs in real time, and the harness may see one late.
        let gaps = if w.pairing == Pairing::Linux {
            2500..=4000
        } else {
            3000..=3100
        };
        let is_right = times.len() == 3 && times.windows(2).all(|t| gaps.contains(&(t[1] - t[0])));
        let line = format!("a Retrans Timer {what}: solicitations at {times:?} ms");
        w.judge_softly(line, is_right, "RFC 4861 6.3.4, 7.2.2");
    }
    restore(w);
}

/// A router's Reachable Time: "the host SHOULD set its `BaseReachableTime` variable to
/// the received value", and it holds a neighbor for reachable for half of that to one
/// and a half times as long (RFC 4861 6.3.4). Unspecified, it changes nothing. A host
/// that sends to a neighbor after that time asks 5 s later whether it is there (7.3.3).
fn reachable_time_v6(w: &mut Walk<'_>) {
    w.settle();
    // 15 to 45 s by default, and 2 to 6 s by 4000 ms.
    let steps = [
        ("by default", None, false),
        ("of 4000 ms", Some(4000), true),
        ("unspecified", Some(0), true),
    ];
    for (what, time, is_due) in steps {
        if let Some(time) = time {
            w.tell(&reachable_for(time));
        }
        w.next(true);
        let _ = w.target.frames(7000);
        w.ask(b"where?");
        let n = w.n;
        let asks = |f: &Vec<u8>| is_about(f, SOLICITATION, neighbor(n).octets(), Some(n));
        let has_asked = w.target.frames(7000).iter().any(asks);
        if has_asked {
            w.tell(&advertisement(n, FIRST, SOLICITED | OVERRIDE));
        }
        let line = format!("a Reachable Time {what}: asked after 7 s: {has_asked}");
        w.judge_softly(line, has_asked == is_due, "RFC 4861 6.3.4, 7.3.3");
    }
    w.tell(&reachable_for(30_000));
    restore(w);
}

/// The advertisement of a router with a Reachable Time.
fn reachable_for(ms: u32) -> Message {
    let mut router = next_hops::advertisement(next_hops::A, 1800, 0);
    router.data[..4].copy_from_slice(&ms.to_be_bytes());
    router
}

/// A router's MTU option: "hosts SHOULD copy the option's value into `LinkMTU` so long as
/// the value is greater than or equal to the minimum link MTU [IPv6] and does not exceed
/// the maximum `LinkMTU` value" (RFC 4861 6.3.4).
fn link_mtu_v6(w: &mut Walk<'_>) {
    w.settle();
    let steps = [(1300, 1300), (1279, 1300), (9000, 1300), (1500, 1500)];
    for (told, limit) in steps {
        w.tell(&router_mtu(told));
        w.next(true);
        // A packet of 1448 octets.
        w.ask(&[7; 1400]);
        let to = neighbor(w.n).octets();
        // A fragment, or the whole reply.
        let is_reply = |f: &[u8]| {
            f.len() > 54 && f[38..54] == to && (f[20] == 44 || (f[20], f[54]) == (58, 129))
        };
        let sizes: Vec<_> = w
            .until(is_reply)
            .iter()
            .filter(|f| is_reply(f))
            .map(|f| frames::ip_of(f).len())
            .collect();
        let whole = if limit < 1448 { 2 } else { 1 };
        let is_right = sizes.len() == whole && sizes.iter().all(|&size| size <= limit);
        let line = format!("an MTU option of {told}: a reply of {sizes:?} octets, to fit {limit}");
        w.judge_softly(line, is_right, "RFC 4861 6.3.4");
    }
    restore(w);
}

/// The advertisement of a router with an MTU option.
fn router_mtu(mtu: u32) -> Message {
    let mut router = next_hops::advertisement(next_hops::A, 1800, 0);
    router.data.extend([5, 1, 0, 0]);
    router.data.extend(mtu.to_be_bytes());
    router
}

/// One guest goes through all cases: the router takes its values back and goes.
fn restore(w: &mut Walk<'_>) {
    let mut router = router_mtu(1500);
    router.rest = 0;
    router.data[4..8].copy_from_slice(&1000_u32.to_be_bytes());
    w.tell(&router);
}

type Case = (&'static str, fn(&mut Walk<'_>));

const CASES: &[Case] = &[
    ("neighbor-advertised-v6", advertised_v6),
    ("neighbor-solicited-v6", solicited_v6),
    ("neighbor-claims-address-v6", claimed_v6),
    (DUPLICATE, duplicate_v6),
    ("neighbor-asked-alone-v6", asked_alone_v6),
    ("neighbor-retrans-timer-v6", retrans_timer_v6),
    ("neighbor-link-mtu-v6", link_mtu_v6),
    ("neighbor-reachable-time-v6", reachable_time_v6),
];

/// The guest's addresses are past their test when the harness comes, so Linux
/// is not asked.
const DUPLICATE: &str = "neighbor-duplicate-address-v6";

/// Takes `target` through `case`. The neighbors start after `n`.
fn walk<'a>(case: &Case, n: u8, target: &'a mut dyn Target, pairing: Pairing) -> Walk<'a> {
    let mut w = Walk {
        target,
        pairing,
        n,
        lines: Vec::new(),
        problems: Vec::new(),
        notes: Vec::new(),
    };
    (case.1)(&mut w);
    w
}

fn target(stack: Box<dyn Stack>) -> SimTarget {
    SimTarget::new(stack, Role::Closed, 24_130, 5000)
}

/// What `stack`, set up as [`peer_host`], does wrong in the case `name`. `None`:
/// no such case.
#[must_use]
pub fn problems(name: &str, stack: Box<dyn Stack>) -> Option<Vec<String>> {
    let case = CASES.iter().find(|case| case.0 == name)?;
    Some(walk(case, 0x40, &mut target(stack), Pairing::OursSmol).problems)
}

/// Every case on Fictionet, and on Linux when `vm` is given.
#[must_use]
pub fn run(options: &Options, vm: Option<&VmConfig>) -> Vec<Cell> {
    let only = options.only.as_ref();
    // One guest goes through its cases and remembers the neighbors.
    let wanted: Vec<_> = (CASES
        .iter()
        .zip([0x40, 0x80, 0xc0, 0xd0, 0xe0, 0xe8, 0xf0, 0xf8]))
    .filter(|(case, _)| only.is_none_or(|o| case.0.contains(&**o)))
    .collect();
    let mut cells = Vec::new();
    if wanted.is_empty() {
        return cells;
    }
    let cell = |case: &Case, n, target: &mut dyn Target, pairing| {
        let w = walk(case, n, target, pairing);
        let events = w.target.take_events();
        Cell {
            violations: w.notes,
            ..probe::cell(case.0, pairing, w.lines, w.problems, events, options)
        }
    };
    if let Some(config) = vm {
        let mut config = config.clone();
        config.dir = config.dir.join("neighbors");
        match Vm::boot(&config) {
            Ok(mut vm) => {
                for (case, n) in wanted.iter().filter(|(case, _)| case.0 != DUPLICATE) {
                    vm.flush_frames();
                    let mut target = LinuxTarget::new(&mut vm);
                    cells.push(cell(case, *n, &mut target, Pairing::Linux));
                }
            }
            Err(e) => cells.push(boot_failure(Pairing::Linux, &e.to_string())),
        }
    }
    if options.sim || vm.is_some() {
        for (case, n) in wanted {
            let pairing = Pairing::OursSmol;
            let config = peer_host(options.seed + 800);
            let stack = pairing.subject().make(&config, &options.turns);
            cells.push(cell(case, n, &mut target(stack), pairing));
        }
    }
    cells
}
