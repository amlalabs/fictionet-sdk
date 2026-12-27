//! Between Ethernet links: next hops resolved, the router's own addresses
//! answered for, and Redirects.

use super::*;

pub const HOST: [u8; 6] = [2, 0, 0, 0, 2, 1];
const EVERYONE: [u8; 6] = [255; 6];

fn frame(to: [u8; 6], from: [u8; 6], kind: u16, data: &[u8]) -> Vec<u8> {
    let mut f = [&to[..], &from[..], &kind.to_be_bytes(), data].concat();
    if f.len() < 60 {
        f.resize(60, 0);
    }
    f
}

/// The frame a host on port `at` sends its packet `p` to the router in.
pub fn sent_in(at: u8, p: &[u8]) -> Vec<u8> {
    let kind = if p[0] >> 4 == 4 { 0x0800 } else { 0x86dd };
    frame(station(at), HOST, kind, p)
}

/// The frame the router passes `p` on in, to `HOST` on port `at`.
fn passed_on(at: u8, p: &[u8]) -> Vec<u8> {
    let kind = if p[0] >> 4 == 4 { 0x0800 } else { 0x86dd };
    frame(HOST, station(at), kind, &one_hop_on(p))
}

fn arp(operation: u8, from: ([u8; 6], [u8; 4]), to: ([u8; 6], [u8; 4])) -> Vec<u8> {
    [
        &[0, 1, 8, 0, 6, 4, 0, operation][..],
        &from.0,
        &from.1,
        &to.0,
        &to.1,
    ]
    .concat()
}

/// The answer of `HOST` to the ARP request for its address on port `at`.
pub fn tells_its_address(at: u8) -> Vec<u8> {
    let router = (station(at), [10, 0, at, 1]);
    frame(
        station(at),
        HOST,
        0x0806,
        &arp(2, (HOST, [10, 0, at, 9]), router),
    )
}

/// The answer of `HOST` to the Neighbor Solicitation for `target` the
/// router sends from `asker` on port `at`.
fn advertisement(at: u8, target: u128, asker: &[u8]) -> Vec<u8> {
    let mut m = vec![136, 0, 0, 0, 0x60, 0, 0, 0];
    m.extend(target.to_be_bytes());
    m.extend([2, 1]);
    m.extend(HOST);
    let sum = checksum6(&target.to_be_bytes(), asker, &m);
    m[2..4].copy_from_slice(&sum.to_be_bytes());
    let mut p = vec![0x60, 0, 0, 0, 0, 32, 58, 255];
    p.extend(target.to_be_bytes());
    p.extend(asker);
    p.extend(m);
    frame(station(at), HOST, 0x86dd, &p)
}

/// The time the test of the router's own IPv6 addresses is over by.
pub fn settled<R: Rule>(r: &mut Rig<R>) -> u64 {
    let mut now = 0;
    while now < 5_000 {
        r.poll(now);
        now += 500;
    }
    now
}

#[test]
fn asks_for_the_next_hop_and_then_passes_the_packet_on() {
    let mut r = rig(&[ETHERNET, ETHERNET], vec![]);
    let now = settled(&mut r);
    let p = packet4(A, B, 100, 0, 64);
    let sent = r.give(now, 0, &sent_in(0, &p));
    let question = arp(1, (station(1), [10, 0, 1, 1]), ([0; 6], B));
    assert_eq!(sent, [(1, frame(EVERYONE, station(1), 0x0806, &question))]);

    let sent = r.give(now + 5, 1, &tells_its_address(1));
    assert_eq!(sent, [(1, passed_on(1, &p))]);
    // The next one goes at once, and a short one is padded with zeros.
    let p = packet4(A, B, 28, 0, 64);
    let sent = r.give(now + 6, 0, &sent_in(0, &p));
    assert_eq!(sent, [(1, passed_on(1, &p))]);
}

#[test]
fn asks_for_an_ipv6_next_hop_and_then_passes_the_packet_on() {
    let mut r = rig(&[ETHERNET, ETHERNET], vec![]);
    let now = settled(&mut r);
    let p = packet6(A6, B6, 100, 64);
    let sent = r.give(now, 0, &sent_in(0, &p));
    let [(1, question)] = &sent[..] else {
        panic!("not one question: {sent:x?}");
    };
    assert_eq!(question[54], 135);
    assert_eq!(question[62..78], B6.to_be_bytes());
    let answer = advertisement(1, B6, &question[22..38]);
    let sent = r.give(now + 5, 1, &answer);
    assert_eq!(sent, [(1, passed_on(1, &p))]);
}

#[test]
fn answers_arp_for_its_own_address_only() {
    let mut r = rig(&[ETHERNET, ETHERNET], vec![]);
    let now = settled(&mut r);
    let ask = |target| frame(EVERYONE, HOST, 0x0806, &arp(1, (HOST, A), ([0; 6], target)));
    let sent = r.give(now, 0, &ask([10, 0, 0, 1]));
    let answer = arp(2, (station(0), [10, 0, 0, 1]), (HOST, A));
    assert_eq!(sent, [(0, frame(HOST, station(0), 0x0806, &answer))]);
    assert_eq!(r.give(now, 0, &ask([10, 0, 1, 1])), []);
    assert_eq!(r.give(now, 0, &ask(B)), []);
}

#[test]
fn a_next_hop_that_does_not_answer_is_reported() {
    let mut r = rig(&[(Medium::Ip, 1500), ETHERNET], vec![]);
    let mut now = settled(&mut r);
    let four = packet4(A, B, 100, 0, 64);
    let six = packet6(A6, B6, 100, 64);
    r.give(now, 0, &four);
    r.give(now, 0, &six);
    let mut back = Vec::new();
    for _ in 0..100 {
        now += 100;
        let sent = r.poll(now);
        back.extend(sent.into_iter().filter(|(port, _)| *port == 0));
    }
    let kinds: Vec<_> = back
        .iter()
        .map(|(_, p)| {
            if p[0] == 0x45 {
                (4, p[20], p[21])
            } else {
                (6, p[40], p[41])
            }
        })
        .collect();
    assert_eq!(kinds.len(), 2);
    assert!(kinds.contains(&(4, 3, 1)));
    assert!(kinds.contains(&(6, 1, 3)));
}

#[test]
fn a_packet_that_comes_after_a_failed_lookup_is_not_reported_for_it() {
    let mut r = rig(&[IP, ETHERNET], vec![]);
    let now = settled(&mut r);
    let p = packet4(A, B, 100, 0, 64);
    for wait in [0, 1_000, 2_000] {
        r.give(now + wait, 0, &p);
    }
    let much_later = now + 3_600_000;
    let to_sender =
        |sent: Vec<(usize, Vec<u8>)>| sent.iter().filter(|(port, _)| *port == 0).count();
    assert_eq!(to_sender(r.give(much_later, 0, &p)), 3);
    assert_eq!(to_sender(r.give(much_later + 1, 0, &p)), 0);
}

#[test]
fn an_ipv6_lookup_goes_on_when_others_need_a_place() {
    let mut r = rig(&[IP, ETHERNET, IP], vec![]);
    let mut now = settled(&mut r);
    let p = packet6(A6, B6, 100, 64);
    let asks = |sent: &[(usize, Vec<u8>)]| {
        let is_ask = |f: &[u8]| f[54] == 135 && f[62..78] == B6.to_be_bytes();
        sent.iter()
            .filter(|(port, f)| *port == 1 && is_ask(f))
            .count()
    };
    r.give(now, 0, &p);
    while r.router.counts(0).unwrap().no_answer == 0 {
        now += 100;
        r.poll(now);
    }
    let mut asked = asks(&r.give(now, 0, &p));
    for n in 0..200 {
        let other = packet6(ula(2, 9), ula(1, 1_000 + n), 100, 64);
        asked += asks(&r.give(now + 1, 2, &other));
    }
    for _ in 0..100 {
        now += 100;
        asked += asks(&r.poll(now));
    }
    assert_eq!(asked, 3);
    // No packet waits for ever: each had its answer or no place to wait.
    let counts = r.router.counts(2).unwrap();
    assert_eq!(counts.no_answer + counts.full, 200);
}

/// Whether the router sends anything by port 0 in the ten seconds from `now`.
fn tells(r: &mut Rig, now: u64) -> bool {
    (0..100).any(|n| r.poll(now + 100 * n).iter().any(|(port, _)| *port == 0))
}

#[test]
fn no_next_hop_is_reported_that_was_never_asked() {
    let far = [203, 0, 113, 5];
    let by = route(1, cidr(v4(far), 24), v4(B));
    let mut r = rig(&[IP, ETHERNET], vec![by]);
    let now = settled(&mut r);
    r.router.set_ip_addrs(1, &[]).unwrap();
    assert_eq!(r.give(now, 0, &packet4(A, far, 100, 0, 64)), []);
    assert!(!tells(&mut r, now));
    assert_eq!(r.router.counts(0).unwrap().no_answer, 1);
}

#[test]
fn no_ipv6_next_hop_is_reported_whose_questions_never_went() {
    let far = ula(9, 5);
    let by = route(1, cidr(v6(far), 64), v6(B6));
    let mut r = rig(&[IP, ETHERNET], vec![by]);
    let now = settled(&mut r);
    r.wire(1).room = 0;
    assert_eq!(r.give(now, 0, &packet6(A6, far, 100, 64)), []);
    let addrs = addresses(&Wire::new(Medium::Ethernet, 1500), 1);
    r.router.set_ip_addrs(1, &[]).unwrap();
    r.router.set_ip_addrs(1, &addrs).unwrap();
    assert!(!tells(&mut r, now));
}

#[test]
fn a_packet_after_a_failed_ipv6_lookup_is_asked_for_again() {
    let mut r = rig(&[IP, ETHERNET], vec![]);
    let mut now = settled(&mut r);
    let p = packet6(A6, B6, 100, 64);
    let asks = |sent: &[(usize, Vec<u8>)]| sent.iter().filter(|(port, _)| *port == 1).count();
    assert_eq!(asks(&r.give(now, 0, &p)), 1);
    let is_told = (0..100).any(|_| {
        now += 100;
        r.poll(now).iter().any(|(port, _)| *port == 0)
    });
    assert!(is_told);
    let mut asked = asks(&r.give(now, 0, &p));
    for _ in 0..9 {
        now += 100;
        asked += asks(&r.poll(now));
    }
    assert_eq!(asked, 1);
}

#[test]
fn a_packet_that_waits_does_not_hold_up_the_rest() {
    let mut r = rig(&[(Medium::Ip, 1500), ETHERNET, (Medium::Ip, 1500)], vec![]);
    let now = settled(&mut r);
    let waits = packet4(A, B, 100, 0, 64);
    r.give(now, 0, &waits);
    for _ in 0..100 {
        let p = packet4(A, [10, 0, 2, 9], 100, 0, 64);
        let sent = r.give(now, 0, &p);
        assert_eq!(sent, [(2, one_hop_on(&p))]);
    }
    let sent = r.give(now + 5, 1, &tells_its_address(1));
    assert_eq!(sent, [(1, passed_on(1, &waits))]);
}

#[test]
fn a_better_first_hop_on_the_same_link_is_told_to_an_ipv4_sender() {
    let other = [10, 0, 0, 3];
    let far = route(0, cidr(v4([192, 0, 2, 0]), 24), v4(other));
    let mut r = rig(&[ETHERNET, ETHERNET], vec![far]);
    let now = settled(&mut r);
    for host in [A, other] {
        let known = arp(1, (HOST, host), ([0; 6], [10, 0, 0, 1]));
        r.give(now, 0, &frame(EVERYONE, HOST, 0x0806, &known));
    }
    let p = packet4(A, [192, 0, 2, 1], 100, 0, 64);
    let sent = r.give(now, 0, &sent_in(0, &p));
    assert_eq!(sent.len(), 2);
    assert!(sent.contains(&(0, passed_on(0, &p))));
    let (_, told) = sent.iter().find(|(_, f)| f[23] == 1).unwrap();
    assert_eq!(told[26..34], [10, 0, 0, 1, 10, 0, 0, 9]);
    assert_eq!(told[34..36], [5, 1]);
    assert_eq!(told[38..42], other);
    assert_eq!(told[42..], p);
    // A sender from elsewhere is told nothing.
    let p = packet4(B, [192, 0, 2, 1], 100, 0, 64);
    let sent = r.give(now, 0, &sent_in(0, &p));
    assert_eq!(sent, [(0, passed_on(0, &p))]);
}

#[test]
fn a_better_first_hop_on_the_same_link_is_told_to_an_ipv6_sender() {
    let mut r = rig(&[ETHERNET, ETHERNET], vec![]);
    let now = settled(&mut r);
    // To a neighbor of the sender: the better first hop is the destination.
    let neighbor = ula(0, 8);
    let p = packet6(A6, neighbor, 1500, 64);
    let first = r.give(now, 0, &sent_in(0, &p));
    let asker = first[0].1[22..38].to_vec();
    for host in [A6, neighbor] {
        r.give(now + 5, 0, &advertisement(0, host, &asker));
    }
    let sent = r.give(now + 6, 0, &sent_in(0, &p));
    assert!(sent.contains(&(0, passed_on(0, &p))));
    let (_, told) = sent.iter().find(|(_, f)| f[54] == 137).unwrap();
    assert_eq!(told.len(), 14 + 1280);
    assert_eq!(told[22..38], LINK_LOCAL.to_be_bytes());
    assert_eq!((told[21], &told[38..54]), (255, &A6.to_be_bytes()[..]));
    assert_eq!(checksum6(&told[22..38], &told[38..54], &told[54..]), 0);
    assert_eq!(told[62..78], neighbor.to_be_bytes());
    assert_eq!(told[78..94], neighbor.to_be_bytes());
    // Its Target Link-Layer Address, and the packet.
    assert_eq!(told[94..102], [&[2, 1][..], &HOST].concat());
    assert_eq!(told[102..110], [4, 149, 0, 0, 0, 0, 0, 0]);
    assert_eq!(told[110..], p[..1184]);
}

#[test]
fn a_solicitation_for_the_subnet_router_address_is_answered() {
    let mut r = rig(&[ETHERNET, ETHERNET], vec![]);
    let now = settled(&mut r);
    // That of fd00::/32, as of a router with another address in it.
    let target = ula(0, 0);
    let mut m = vec![135, 0, 0, 0, 0, 0, 0, 0];
    m.extend(target.to_be_bytes());
    m.extend([1, 1]);
    m.extend(HOST);
    let sum = checksum6(&A6.to_be_bytes(), &target.to_be_bytes(), &m);
    m[2..4].copy_from_slice(&sum.to_be_bytes());
    let mut p = vec![0x60, 0, 0, 0, 0, 32, 58, 255];
    p.extend(A6.to_be_bytes());
    p.extend(target.to_be_bytes());
    p.extend(m);
    let mut sent = r.give(now, 0, &sent_in(0, &p));
    // An answer for an anycast address may be put off by a second.
    for later in (0..=1_000).step_by(100) {
        sent.extend(r.poll(now + later));
    }
    let (_, told) = sent.iter().find(|(_, f)| f[54] == 136).unwrap();
    assert_eq!(told[62..78], target.to_be_bytes());
    // A router, asked, whose answer does not override another's.
    assert_eq!(told[58], 0xc0);
}
