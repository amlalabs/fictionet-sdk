//! Where Fictionet's router differs from Linux's and stays so. Each has its
//! reason in `rfc/router/DEVIATIONS.md`.

use super::cases::group6;
use super::compare::Seen;
use super::hosts::{host4, host6};
use super::machine::MTUS;
use super::packets::check4;

/// The router's own addresses, but the link-local ones.
const OWN4: [[u8; 4]; 2] = [[10, 0, 0, 2], [10, 1, 0, 2]];

/// The packet in `frame`, of the version its type says.
fn packet(frame: &[u8], kind: [u8; 2]) -> Option<&[u8]> {
    let least = if kind == [8, 0] { 20 } else { 40 };
    (frame.get(12..14)? == kind && frame.len() >= 14 + least).then(|| &frame[14..])
}

fn header(p: &[u8]) -> usize {
    usize::from(p[0] & 15) * 4
}

/// The ICMP message in `frame`, with its source, where it has one.
fn icmp(frame: &[u8]) -> Option<(&[u8], &[u8])> {
    if let Some(p) = packet(frame, [8, 0]) {
        return (p[9] == 1).then_some((p.get(header(p)..)?, &p[12..16]));
    }
    let p = packet(frame, [0x86, 0xdd])?;
    (p[6] == 58).then_some((&p[40..], &p[8..24]))
}

/// Whether both frames carry the same ICMP message to the same machine, but
/// for its checksum, its source and what it quotes.
fn is_same_message(a: &Seen, b: &Seen) -> bool {
    match (icmp(&a.1), icmp(&b.1)) {
        (Some((x, _)), Some((y, _))) if x.len() >= 8 && y.len() >= 8 => {
            a.0 == b.0 && a.1[..14] == b.1[..14] && x[..2] == y[..2] && x[4..8] == y[4..8]
        }
        _ => false,
    }
}

/// Whether `ours` is `linux` but for the pairs that `is_alike` takes.
fn pairs(linux: &[Seen], ours: &[Seen], is_alike: impl Fn(&Seen, &Seen) -> bool) -> bool {
    linux.len() == ours.len()
        && linux
            .iter()
            .zip(ours)
            .all(|(a, b)| a == b || is_alike(a, b))
}

/// `all` without the ICMP messages of the type `kind`.
fn without(all: &[Seen], kind: u8) -> Vec<Seen> {
    let is_other = |one: &&Seen| icmp(&one.1).is_none_or(|(m, _)| m.first() != Some(&kind));
    all.iter().filter(is_other).cloned().collect()
}

/// `all` with the ICMP messages at the end.
fn messages_last(all: &[Seen]) -> Vec<Seen> {
    let mut all = all.to_vec();
    all.sort_by_key(|one| icmp(&one.1).is_some());
    all
}

/// Whether `linux`, a Redirect, quotes the packet a hop on, and `ours` as it
/// came in.
fn quotes_a_hop_on(linux: &Seen, ours: &Seen) -> bool {
    let mut undone = linux.1.clone();
    let is_redirect = icmp(&undone).is_some_and(|(m, _)| m.len() >= 28 && m[0] == 5);
    if !is_redirect || !is_same_message(linux, ours) {
        return false;
    }
    let start = 14 + 20 + 8;
    let end = start + header(&undone[start..]);
    if end < start + 20 || undone.len() < end {
        return false;
    }
    undone[start + 8] += 1;
    check4(&mut undone[start..end]);
    undone[start..] == ours.1[start..]
}

/// Whether `ours` passed the packet on as `linux` did, but for the time and
/// address in a Timestamp option, the octets after End of Option List, and in
/// a later fragment the options that belong in the first alone.
fn differs_in_options(linux: &Seen, ours: &Seen) -> bool {
    let (a, b) = (&linux.1, &ours.1);
    let (Some(p), true) = (packet(a, [8, 0]), a.len() == b.len() && linux.0 == ours.0) else {
        return false;
    };
    let is_part = u16::from_be_bytes([p[6], p[7]]) & 0x1fff != 0;
    let mut free = [false; 60];
    free[10] = true;
    free[11] = true;
    let mut at = 20;
    while at < header(p) {
        match p[at] {
            0 => {
                free[at..].fill(true);
                break;
            }
            1 => at += 1,
            kind => {
                let end = at + usize::from(p[at + 1]);
                if kind == 68 {
                    free[at + 4..end].fill(true);
                }
                if is_part && kind & 0x80 == 0 {
                    free[at..end].fill(true);
                }
                at = end;
            }
        }
    }
    let q = &b[14..];
    a[..14] == b[..14] && (0..p.len()).all(|at| p[at] == q[at] || (at < header(p) && free[at]))
}

/// Whether one of the options of the IPv4 packet `p` is as `is_it` says.
fn has_option(p: &[u8], is_it: impl Fn(&[u8]) -> bool) -> bool {
    let mut at = 20;
    while at + 1 < header(p) && p[at] != 0 {
        if is_it(&p[at..]) {
            return true;
        }
        at += match p[at] {
            1 => 1,
            _ => usize::from(p[at + 1]).max(2),
        };
    }
    false
}

fn has_route(p: &[u8]) -> bool {
    has_option(p, |option| matches!(option[0], 131 | 137))
}

/// Whether `p` has a Timestamp with a flag RFC 791 does not define, one that
/// is full with its addresses given, a Timestamp or route with a part of an
/// entry, or a Router Alert longer than RFC 2113 makes it.
fn has_odd_option(p: &[u8]) -> bool {
    has_option(p, |option| {
        let [kind, length, pointer, ..] = *option else {
            return false;
        };
        let is_cut = |first, entry| {
            length % entry != (first - 1) % entry
                || (pointer <= length && pointer % entry != first % entry)
        };
        match (kind, option.get(3).map(|flags| flags & 15)) {
            (7 | 131 | 137, _) => is_cut(4, 4),
            (68, Some(0)) => is_cut(5, 4),
            (68, Some(1 | 3)) => option[3] == 0xf3 || is_cut(5, 8),
            (68, _) => true,
            (148, _) => length > 4,
            _ => false,
        }
    })
}

/// Why the routers may differ in what they sent for the frame `given`, if it
/// is for one of the reasons written down.
#[must_use]
pub fn why(given: &[u8], linux: &[Seen], ours: &[Seen]) -> Option<&'static str> {
    let is_silent = ours.is_empty();
    // That it waited in vain for the rest of an earlier packet.
    let gave_up = |one: &Seen| {
        icmp(&one.1).is_some_and(|(m, from)| match from.len() {
            4 => m.starts_with(&[11, 1]),
            _ => m.starts_with(&[3, 1]),
        })
    };
    if is_silent && !linux.is_empty() && linux.iter().all(gave_up) {
        return Some("what is for the router itself");
    }
    if let Some(p) = packet(given, [8, 0]) {
        return why4(given, p, linux, ours, is_silent);
    }
    if let Some(p) = packet(given, [0x86, 0xdd]) {
        return why6(given, p, linux, ours, is_silent);
    }
    let arp = given.get(14..42)?;
    if arp[14..18] == OWN4[0] && linux.is_empty() {
        return Some("ARP requests from its own address");
    }
    let is_other = arp[24..28] == OWN4[1];
    (is_other && is_silent).then_some("ARP for the address of another port")
}

/// Whether a part of the IPv4 packet `p` would start past offset 8,191, cut as
/// RFC 791 section 3.2 says for a link that takes `mtu` octets.
fn part_has_no_offset(p: &[u8], mtu: usize) -> bool {
    let length = usize::from(u16::from_be_bytes([p[2], p[3]]));
    let first = usize::from(u16::from_be_bytes([p[6], p[7]]) & 0x1fff);
    let blocks = (mtu - header(p)) / 8;
    (0..length)
        .take_while(|cut| mtu + cut * blocks * 8 < length)
        .any(|cut| first + (cut + 1) * blocks > 0x1fff)
}

fn why4(
    given: &[u8],
    p: &[u8],
    linux: &[Seen],
    ours: &[Seen],
    is_silent: bool,
) -> Option<&'static str> {
    let is_martian = |ip: &[u8]| ip[0] == 0 || ip[0] >= 240 || ip[..2] == [169, 254];
    let all_messages = linux.iter().all(|one| icmp(&one.1).is_some());
    let is_broadcast = p[12] == 10 && p[13] < 2 && p[14..16] == [0, 255];
    if is_silent && (is_martian(&p[12..16]) || is_broadcast) {
        return Some("martian source addresses");
    }
    let is_message =
        |kind| matches!(ours, [one] if icmp(&one.1).is_some_and(|(m, _)| m[0] == kind));
    let is_answer = |one: &Seen| icmp(&one.1).is_some_and(|(_, from)| *from == p[16..20]);
    if p[12..14] == [169, 254] && linux.is_empty() && ours.iter().all(is_answer) {
        return Some("an echo reply to an IPv4 link-local address");
    }
    // Linux has no error to send where the next entry has no room.
    let is_error = is_message(12) || (linux.is_empty() && (is_message(3) || is_message(11)));
    if has_odd_option(p) && (is_silent || is_error) {
        return Some("a damaged option that Linux passes on");
    }
    let has_no_offset = |(port, frame): &Seen| {
        packet(frame, [8, 0]).is_some_and(|q| q[4..6] == p[4..6] && q[12..16] == p[12..16])
            && part_has_no_offset(p, MTUS[*port])
    };
    if is_silent && p[6] & 0x40 == 0 && linux.iter().any(has_no_offset) {
        return Some("a fragment with a part that would have no offset");
    }
    if is_silent && all_messages {
        if is_martian(&p[16..20]) {
            return Some("no error for a martian destination");
        }
        if given[0] & 1 != 0 {
            return Some("a frame to a group with a packet for one machine");
        }
        if OWN4.iter().any(|own| *own == p[16..20]) && (header(p) > 20 || p[9] != 1) {
            return Some("what is for the router itself");
        }
    }
    if p[12..15] != host4(0, 0)[..3] && p[12..15] != host4(1, 0)[..3] {
        let told = without(linux, 5);
        if told.len() < linux.len() && pairs(&told, ours, differs_in_options) {
            return Some("a Redirect only to a machine on the network of the next hop");
        }
    }
    let told = without(ours, 5);
    if told.len() < ours.len() && pairs(linux, &told, differs_in_options) {
        return Some("Linux limits its Redirects for each machine");
    }
    if (p[16..20] == host4(0, 0) || p[16..20] == host4(1, 0)) && is_silent {
        return Some("a network's address with zeros at its end is a broadcast address");
    }
    if pairs(linux, ours, quotes_a_hop_on) {
        return Some("a Redirect quotes the packet as it came");
    }
    if header(p) > 20 {
        let is_error = |one: &Seen| icmp(&one.1).is_some_and(|(m, _)| [3, 11, 12].contains(&m[0]));
        if has_route(p) && linux.iter().chain(ours).all(is_error) {
            return Some("an error does not go back along the source route");
        }
        if pairs(linux, ours, differs_in_options) {
            return Some("the clock and address of a Timestamp, and what follows the options");
        }
        // A message with options comes elsewhere in the order.
        let is_alike = |a: &Seen, b: &Seen| is_same_message(a, b) || differs_in_options(a, b);
        if pairs(&messages_last(linux), &messages_last(ours), is_alike) {
            return Some("options in an error and in what it quotes");
        }
    }
    None
}

/// Whether the IPv6 packet `p` carries an `ICMPv6` error.
fn carries_error(p: &[u8]) -> bool {
    let (mut next, mut at) = (p[6], 40);
    while matches!(next, 0 | 43 | 44 | 60) && at + 1 < p.len() {
        next = p[at];
        at += 8 * (usize::from(p[at + 1]) + 1);
    }
    next == 58 && p.get(at).is_some_and(|kind| *kind < 128)
}

/// Whether `ip` is one of the router's own addresses, but the link-local ones.
fn is_own(ip: &[u8]) -> bool {
    ip == host6(0, 2) || ip == host6(1, 2)
}

/// Whether `ip` is an anycast address of the router's networks, or a group it
/// is in.
fn is_shared(ip: &[u8]) -> bool {
    is_anycast(ip)
        || [group6(2, 1), group6(2, 2), group6(5, 2)]
            .iter()
            .any(|group| ip == group)
}

fn is_anycast(ip: &[u8]) -> bool {
    ip == host6(0, 0) || ip == host6(1, 0) || (ip[..2] == [0xfe, 0x80] && ip[2..] == [0; 14])
}

/// Why the router may drop the IPv6 packet `p` where Linux does not.
fn why_dropped6(given: &[u8], p: &[u8]) -> Option<&'static str> {
    if p[8..24] == [0; 16] {
        return Some("martian source addresses");
    }
    if is_own(&p[8..24]) || is_anycast(&p[8..24]) {
        return Some("a source address of the router's own");
    }
    if p[24..40] == [0; 16] {
        return Some("no error for a martian destination");
    }
    if given[0] & 1 != 0 && p[24] != 0xff {
        return Some("a frame to a group with a packet for one machine");
    }
    if is_own(&p[24..40]) || is_shared(&p[24..40]) {
        if p[6] != 58 {
            return Some("what is for the router itself");
        }
        if p.len() > 1280 {
            return Some("an echo reply longer than its link takes");
        }
    }
    None
}

fn why6(
    given: &[u8],
    p: &[u8],
    linux: &[Seen],
    ours: &[Seen],
    is_silent: bool,
) -> Option<&'static str> {
    if p[6] == 0 {
        if p[4..6] == [0, 0] && is_silent {
            return Some("the form of a jumbogram is dropped");
        }
        let is_error = |one: &Seen| icmp(&one.1).is_some_and(|(m, _)| m.first() == Some(&4));
        if linux.iter().all(is_error) {
            return Some("Hop-by-Hop options are not looked at");
        }
    }
    let is_reply = |one: &Seen| icmp(&one.1).is_some_and(|(m, _)| m.first() == Some(&129));
    if linux.is_empty() && !is_silent && ours.iter().all(is_reply) {
        let is_far = p[8..14] != host6(0, 0)[..6] && p[8..14] != host6(1, 0)[..6];
        if is_shared(&p[24..40]) && is_far {
            return Some("an echo reply for a group goes by another port");
        }
    }
    if is_silent && let Some(reason) = why_dropped6(given, p) {
        return Some(reason);
    }
    let told = without(linux, 137);
    let is_refused = matches!(ours, [one] if icmp(&one.1).is_some_and(|(m, _)| m[0] < 128));
    if (is_refused || carries_error(p)) && told.len() < linux.len() && told == ours {
        return Some("a Redirect only for a packet that is sent on and is no ICMPv6 error");
    }
    let told = without(ours, 137);
    if told.len() < ours.len() && told == linux {
        return Some("Linux limits its Redirects for each machine");
    }
    let is_from_other = |a: &Seen, b: &Seen| match (icmp(&a.1), icmp(&b.1)) {
        (Some((theirs, from)), Some((own, port))) => {
            is_same_message(a, b) && theirs[8..] == own[8..] && is_own(from) && is_own(port)
        }
        _ => false,
    };
    let is_shorter = |a: &Seen, b: &Seen| match (icmp(&a.1), icmp(&b.1)) {
        (Some((theirs, _)), Some((own, _))) => {
            is_same_message(a, b)
                && theirs[0] == 137
                && theirs[4..40] == own[4..40]
                && theirs[40..42] == [2, 1]
                && own[40] == 4
        }
        _ => false,
    };
    if pairs(linux, ours, |a, b| is_shorter(a, b) || is_shorter(b, a)) {
        return Some("a hardware address in an IPv6 Redirect only when it is known");
    }
    pairs(linux, ours, is_from_other).then_some("an ICMPv6 error comes from the port it leaves by")
}
