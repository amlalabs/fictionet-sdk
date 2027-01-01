//! Between Ethernet links: next hops resolved, the router's own addresses
//! answered for, and Redirects.

use super::*;

pub const HOST: [u8; 6] = [2, 0, 0, 0, 2, 1];
const EVERYONE: [u8; 6] = [255; 6];

pub fn frame(to: [u8; 6], from: [u8; 6], kind: u16, data: &[u8]) -> Vec<u8> {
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

pub fn arp(operation: u8, from: ([u8; 6], [u8; 4]), to: ([u8; 6], [u8; 4])) -> Vec<u8> {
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

#[test]
fn an_ipv6_lookup_with_no_usable_source_reports_address_unreachable() {
    let far = ula(9, 5);
    let by = route(1, cidr(v6(far), 64), v6(B6));
    let mut r = rig(&[IP, ETHERNET], vec![by]);
    let now = settled(&mut r);

    // Queue an IPv4 packet on port 1 (triggers ARP) and an IPv6 packet for B6
    // (triggers an IPv6 neighbor lookup).
    let v4_pkt = packet4(A, B, 100, 0, 64);
    r.give(now, 0, &v4_pkt);
    let _ = r.give(now + 1, 0, &packet6(A6, far, 100, 64));

    // Block port 1's device and answer ARP for B: poll leaves port 1 blocked
    // on the IPv4 packet and keeps the IPv6 packet waiting behind it.
    r.wire(1).room = 0;
    r.wire(1).received.push_back(tells_its_address(1));
    r.router.poll(at_ms(now + 2));

    // Replace port 1's IPv6 address with a tentative /128 address so no
    // assigned IPv6 address remains while the tentative address is under test.
    let v4_own = cidr(v4([10, 0, 1, 1]), 24);
    let tentative = ula(1, 2);
    r.router
        .set_ip_addrs(1, &[v4_own, cidr(v6(tentative), 128)])
        .unwrap();

    // At now + 1001, the tentative address fails duplicate address detection
    // while port 1 is still blocked on the IPv4 packet, leaving port 1 with no
    // usable or tentative IPv6 source.
    let all_nodes: u128 = (0xff02 << 112) | 1;
    let mut na = vec![136, 0, 0, 0, 0x20, 0, 0, 0];
    na.extend(tentative.to_be_bytes());
    na.extend([2, 1]);
    na.extend(HOST);
    let sum = checksum6(&tentative.to_be_bytes(), &all_nodes.to_be_bytes(), &na);
    na[2..4].copy_from_slice(&sum.to_be_bytes());
    let mut ip6 = vec![0x60, 0, 0, 0, 0, 32, 58, 255];
    ip6.extend(tentative.to_be_bytes());
    ip6.extend(all_nodes.to_be_bytes());
    ip6.extend(na);
    let na_frame = frame([0x33, 0x33, 0, 0, 0, 1], HOST, 0x86dd, &ip6);
    r.wire(1).received.push_back(na_frame);
    r.router.poll(at_ms(now + 1_001));
    let mut sent: Vec<(usize, Vec<u8>)> = r.wire(0).sent.drain(..).map(|f| (0, f)).collect();

    // Restore device room without adding a new IPv6 address: port 1 still has
    // no usable IPv6 source, so the next poll ends the queued IPv6 packet with
    // ICMPv6 Destination Unreachable, code 3 (Address Unreachable).
    r.wire(1).room = usize::MAX;
    sent.extend(r.poll(now + 1_002));

    assert!(
        sent.iter().any(|(port, pkt)| *port == 0
            && pkt.len() >= 48
            && pkt[0] >> 4 == 6
            && pkt[6] == 58
            && pkt[40] == 1
            && pkt[41] == 3),
        "lookup ended with no usable IPv6 source must emit ICMPv6 Address Unreachable, got {sent:x?}"
    );
}

#[test]
fn a_no_source_notice_is_quiet_once_a_new_address_is_set() {
    let far = ula(9, 5);
    let by = route(1, cidr(v6(far), 64), v6(B6));
    let mut r = rig(&[IP, ETHERNET], vec![by]);
    let now = settled(&mut r);

    let v4_pkt = packet4(A, B, 100, 0, 64);
    r.give(now, 0, &v4_pkt);
    let _ = r.give(now + 1, 0, &packet6(A6, far, 100, 64));

    r.wire(1).room = 0;
    r.wire(1).received.push_back(tells_its_address(1));
    r.router.poll(at_ms(now + 2));

    let v4_own = cidr(v4([10, 0, 1, 1]), 24);
    let tentative = ula(1, 2);
    r.router
        .set_ip_addrs(1, &[v4_own, cidr(v6(tentative), 128)])
        .unwrap();

    let all_nodes: u128 = (0xff02 << 112) | 1;
    let mut na = vec![136, 0, 0, 0, 0x20, 0, 0, 0];
    na.extend(tentative.to_be_bytes());
    na.extend([2, 1]);
    na.extend(HOST);
    let sum = checksum6(&tentative.to_be_bytes(), &all_nodes.to_be_bytes(), &na);
    na[2..4].copy_from_slice(&sum.to_be_bytes());
    let mut ip6 = vec![0x60, 0, 0, 0, 0, 32, 58, 255];
    ip6.extend(tentative.to_be_bytes());
    ip6.extend(all_nodes.to_be_bytes());
    ip6.extend(na);
    let na_frame = frame([0x33, 0x33, 0, 0, 0, 1], HOST, 0x86dd, &ip6);
    r.wire(1).received.push_back(na_frame);
    r.router.poll(at_ms(now + 1_001));
    let mut sent: Vec<(usize, Vec<u8>)> = r.wire(0).sent.drain(..).map(|f| (0, f)).collect();

    r.wire(1).room = usize::MAX;
    r.router
        .set_ip_addrs(1, &[v4_own, cidr(v6(ula(1, 3)), 64)])
        .unwrap();
    sent.extend(r.poll(now + 1_002));

    assert!(
        !sent.iter().any(|(port, _)| *port == 0),
        "no-source notice must not emit Address Unreachable after a new IPv6 address is set, got {sent:x?}"
    );
}

fn nd_frame(dst_mac: [u8; 6], src: u128, dst: u128, icmp: &[u8]) -> Vec<u8> {
    let mut body = icmp.to_vec();
    let sum = checksum6(&src.to_be_bytes(), &dst.to_be_bytes(), &body);
    body[2..4].copy_from_slice(&sum.to_be_bytes());
    let mut ip6 = vec![0x60, 0, 0, 0, 0, 32, 58, 255];
    ip6.extend(src.to_be_bytes());
    ip6.extend(dst.to_be_bytes());
    ip6.extend(body);
    frame(dst_mac, HOST, 0x86dd, &ip6)
}

#[test]
fn a_no_source_notice_is_quiet_once_neighbor_is_learned_from_solicitation() {
    let far = ula(9, 5);
    let by = route(1, cidr(v6(far), 64), v6(B6));
    let mut r = rig(&[IP, ETHERNET], vec![by]);
    let now = settled(&mut r);

    // Queue two IPv6 packets waiting for B6 on port 1.
    let _ = r.give(now + 1, 0, &packet6(A6, far, 100, 64));
    let _ = r.give(now + 1, 0, &packet6(A6, far, 100, 64));

    // Replace port 1's IPv6 address with a tentative /64 unicast address,
    // whose subnet-router anycast address ula(1, 0) is assigned immediately.
    let v4_own = cidr(v4([10, 0, 1, 1]), 24);
    let tentative = ula(1, 2);
    let anycast = ula(1, 0);
    r.router
        .set_ip_addrs(1, &[v4_own, cidr(v6(tentative), 64)])
        .unwrap();

    // Frame 1: DAD conflict NA for `tentative` -> unicast becomes Duplicate,
    // leaving no assigned or tentative unicast source while `anycast` stays assigned.
    let all_nodes: u128 = (0xff02 << 112) | 1;
    let mut na = vec![136, 0, 0, 0, 0x20, 0, 0, 0];
    na.extend(tentative.to_be_bytes());
    na.extend([2, 1]);
    na.extend(HOST);
    let conflict_frame = nd_frame([0x33, 0x33, 0, 0, 0, 1], tentative, all_nodes, &na);

    // Frame 2: NS from B6 with SLLA targeting the surviving anycast address.
    // Its timer check runs unsendable6 (queuing a no-source failure for B6),
    // and then solicited learns B6's link-layer address from the SLLA option.
    let mut ns = vec![135, 0, 0, 0, 0, 0, 0, 0];
    ns.extend(anycast.to_be_bytes());
    ns.extend([1, 1]);
    ns.extend(HOST);
    let solicit_frame = nd_frame(station(1), B6, anycast, &ns);

    // Allow only 1 frame out of port 1 during this poll so the first queued
    // IPv6 packet is forwarded using the newly learned neighbor entry while
    // the second remains queued until the next poll pops the stale notice.
    r.wire(1).room = 1;
    r.wire(1).received.push_back(conflict_frame);
    r.wire(1).received.push_back(solicit_frame);
    r.router.poll(at_ms(now + 1_001));
    let first_forwarded = r.wire(1).sent.drain(..).count();
    let mut sent: Vec<(usize, Vec<u8>)> = r.wire(0).sent.drain(..).map(|f| (0, f)).collect();

    r.wire(1).room = usize::MAX;
    sent.extend(r.poll(now + 1_002));

    assert!(
        !sent.iter().any(|(port, pkt)| *port == 0
            && pkt.len() >= 48
            && pkt[0] >> 4 == 6
            && pkt[6] == 58
            && pkt[40] == 1
            && pkt[41] == 3),
        "learning the neighbor from a solicitation must not still report Address Unreachable, got {sent:x?}"
    );
    let forwarded_after = sent
        .iter()
        .filter(|(port, frame)| {
            *port == 1
                && frame.len() >= 54
                && frame[12..14] == [0x86, 0xdd]
                && frame[14] >> 4 == 6
                && frame[20] == 17
        })
        .count();
    assert_eq!(
        first_forwarded, 1,
        "first queued packet must go out at once"
    );
    assert_eq!(
        forwarded_after, 1,
        "second queued packet must be forwarded once the neighbor is known, got {sent:x?}"
    );
    let counts = r.router.counts(0).unwrap();
    assert_eq!(counts.forwarded, 2);
    assert_eq!(counts.no_answer, 0);
}

#[test]
fn a_full_ipv6_neighbor_table_drops_silently_without_address_unreachable() {
    let mut r = rig(&[IP, ETHERNET], vec![]);
    let now = settled(&mut r);

    // Fill all eight IPv6 neighbor cache entries on port 1 with ongoing lookups.
    for host in 2u64..10 {
        let _ = r.give(now + 1, 0, &packet6(A6, ula(1, host), 100, 64));
    }
    assert_eq!(r.router.counts(0).unwrap().full, 0);

    // A packet for a ninth unresolved neighbor has no cache place and must be
    // dropped silently without sending ICMPv6 Address Unreachable.
    let sent = r.give(now + 2, 0, &packet6(A6, ula(1, 10), 100, 64));
    assert!(
        !sent.iter().any(|(port, pkt)| *port == 0
            && pkt.len() >= 48
            && pkt[0] >> 4 == 6
            && pkt[6] == 58
            && pkt[40] == 1
            && pkt[41] == 3),
        "a full neighbor table must not report Address Unreachable, got {sent:x?}"
    );
    let counts = r.router.counts(0).unwrap();
    assert_eq!(counts.full, 1);
    assert_eq!(counts.no_answer, 0);
}

#[test]
fn neighbor_solicitation_does_not_use_anycast_source_while_unicast_is_tentative() {
    let p0 = port(Wire::new(Medium::Ip, 1500), 0);
    let p1 = Port::new(
        Wire::new(Medium::Ethernet, 1500),
        hardware(Medium::Ethernet, 1),
        link_secrets(1),
        &[cidr(v6(ula(1, 1)), 64)],
    )
    .unwrap();
    let mut r = Rig {
        router: Router::builder(vec![p0, p1], vec![Slot::EMPTY; 9])
            .routes(vec![])
            .build()
            .unwrap(),
    };

    // At time 0 the port's unicast address is still tentative under duplicate
    // address detection, while its subnet-router anycast address is assigned.
    // A Neighbor Solicitation for B6 must not use the anycast address as source.
    let sent = r.give(0, 0, &packet6(A6, B6, 100, 64));
    let anycast = ula(1, 0).to_be_bytes();
    let from_anycast = sent.iter().any(|(port, f)| {
        *port == 1
            && f.len() >= 78
            && f[12..14] == [0x86, 0xdd]
            && f[20] == 58
            && f[54] == 135
            && f[62..78] == B6.to_be_bytes()
            && f[22..38] == anycast
    });
    assert!(
        !from_anycast,
        "Neighbor Solicitation must not be sent from the subnet-router anycast address"
    );
}

#[test]
fn an_ipv6_packet_does_not_wait_past_three_retrans_timers_while_addresses_stay_tentative() {
    let far = ula(9, 5);
    let by = route(1, cidr(v6(far), 64), v6(B6));
    let mut r = rig(&[IP, ETHERNET], vec![by]);
    let now = settled(&mut r);

    // Queue an IPv6 packet waiting for B6 on port 1; its first solicitation goes at now + 1.
    let _ = r.give(now + 1, 0, &packet6(A6, far, 100, 64));

    // Repeatedly replace port 1's IPv6 address with fresh tentative /128 addresses
    // before duplicate address detection finishes.
    for (i, at) in [now + 100, now + 900, now + 1_700, now + 2_500, now + 3_300]
        .into_iter()
        .enumerate()
    {
        r.router
            .set_ip_addrs(1, &[cidr(v6(ula(1, (i + 2) as u64)), 128)])
            .unwrap();
        let _ = r.poll(at);
    }

    // By now + 3_001 (three RetransTimers after the solicitation at now + 1) the
    // lookup and queued packet must have ended, so a late Neighbor Advertisement
    // for B6 must not forward the stale packet.
    let all_nodes: u128 = (0xff02 << 112) | 1;
    let mut na = vec![136, 0, 0, 0, 0x20, 0, 0, 0];
    na.extend(B6.to_be_bytes());
    na.extend([2, 1]);
    na.extend(HOST);
    let na_frame = nd_frame([0x33, 0x33, 0, 0, 0, 1], B6, all_nodes, &na);
    r.wire(1).received.push_back(na_frame);
    let sent = r.poll(now + 3_310);

    let forwarded = sent.iter().any(|(port, f)| {
        *port == 1
            && f.len() >= 14 + 40
            && f[12..14] == [0x86, 0xdd]
            && f[14 + 24..14 + 40] == far.to_be_bytes()
    });
    assert!(
        !forwarded,
        "IPv6 packet must not stay queued past three RetransTimers while addresses stay tentative"
    );
}

fn conflict_na(target: u128) -> Vec<u8> {
    let all_nodes: u128 = (0xff02 << 112) | 1;
    let mut na = vec![136, 0, 0, 0, 0x20, 0, 0, 0];
    na.extend(target.to_be_bytes());
    na.extend([2, 1]);
    na.extend(HOST);
    nd_frame([0x33, 0x33, 0, 0, 0, 1], target, all_nodes, &na)
}

fn is_dad_ns_for(f: &[u8], target: u128) -> bool {
    f.len() >= 14 + 40 + 24
        && f[12..14] == [0x86, 0xdd]
        && f[14 + 6] == 58
        && f[14 + 8..14 + 24] == [0u8; 16]
        && f[14 + 40] == 135
        && f[14 + 48..14 + 64] == target.to_be_bytes()
}

fn is_nud_ns_from(f: &[u8], src: u128, target: u128) -> bool {
    f.len() >= 14 + 40 + 24
        && f[12..14] == [0x86, 0xdd]
        && f[14 + 6] == 58
        && f[14 + 8..14 + 24] == src.to_be_bytes()
        && f[14 + 40] == 135
        && f[14 + 48..14 + 64] == target.to_be_bytes()
}

#[test]
fn a_late_poll_conflict_fails_unprobed_address_while_probing_the_next() {
    let far = ula(9, 5);
    let a1 = ula(1, 0x11);
    let a2 = ula(1, 0x22);
    let by = route(1, cidr(v6(far), 64), v6(B6));
    let mut r = rig(&[IP, ETHERNET], vec![by]);
    let now = settled(&mut r);

    let first = r.give(now, 0, &packet6(A6, far, 100, 64));
    assert!(
        first
            .iter()
            .any(|(p, f)| *p == 1 && f.len() >= 78 && f[54] == 135)
    );

    // Replace port 1's IPv6 addresses with two tentative /128 addresses and do not poll for 1.5 s.
    r.router
        .set_ip_addrs(1, &[cidr(v6(a1), 128), cidr(v6(a2), 128)])
        .unwrap();

    // At now + 1_500 with transmission open, a conflicting advertisement arrives for a1 before
    // any probe has gone out: a1 fails without being probed, a2 is probed immediately, and the
    // waiting lookup stays alive until a2 becomes assigned.
    r.wire(1).received.push_back(conflict_na(a1));
    let at_late = r.poll(now + 1_500);
    assert!(
        !at_late.iter().any(|(p, f)| *p == 1 && is_dad_ns_for(f, a1)),
        "conflicted unprobed address must not be probed"
    );
    assert!(
        at_late.iter().any(|(p, f)| *p == 1 && is_dad_ns_for(f, a2)),
        "remaining tentative address must be probed on the first open poll"
    );

    let at_assigned = r.poll(now + 2_500);
    assert!(
        at_assigned
            .iter()
            .any(|(p, f)| *p == 1 && is_nud_ns_from(f, a2, B6)),
        "waiting lookup must send its solicitation once the second address finishes testing"
    );
}

#[test]
fn a_post_refusal_conflict_fails_unprobed_address_while_probing_the_next() {
    let far = ula(9, 5);
    let a1 = ula(1, 0x11);
    let a2 = ula(1, 0x22);
    let by = route(1, cidr(v6(far), 64), v6(B6));
    let mut r = rig(&[IP, ETHERNET], vec![by]);
    let now = settled(&mut r);

    let _ = r.give(now, 0, &packet6(A6, far, 100, 64));
    r.router
        .set_ip_addrs(1, &[cidr(v6(a1), 128), cidr(v6(a2), 128)])
        .unwrap();

    // Refuse transmission past one second so neither tentative address can emit its probe yet.
    r.wire(1).room = 0;
    r.router.poll(at_ms(now));
    r.router.poll(at_ms(now + 1_000));
    assert_eq!(r.wire(1).sent.len(), 0);

    // Once transmission opens alongside a conflicting advertisement for a1, a1 fails without a
    // probe, a2 emits its probe at once, and the waiting lookup sends from a2 once tested.
    r.wire(1).room = usize::MAX;
    r.wire(1).received.push_back(conflict_na(a1));
    let at_open = r.poll(now + 1_500);
    assert!(!at_open.iter().any(|(p, f)| *p == 1 && is_dad_ns_for(f, a1)));
    assert!(at_open.iter().any(|(p, f)| *p == 1 && is_dad_ns_for(f, a2)));

    let at_assigned = r.poll(now + 2_500);
    assert!(
        at_assigned
            .iter()
            .any(|(p, f)| *p == 1 && is_nud_ns_from(f, a2, B6))
    );
}

#[test]
fn a_late_poll_conflict_on_the_sole_unprobed_address_reports_address_unreachable() {
    let far = ula(9, 5);
    let a1 = ula(1, 0x11);
    let by = route(1, cidr(v6(far), 64), v6(B6));
    let mut r = rig(&[IP, ETHERNET], vec![by]);
    let now = settled(&mut r);

    r.give(now, 0, &packet4(A, B, 100, 0, 64));
    let _ = r.give(now + 1, 0, &packet6(A6, far, 100, 64));

    r.wire(1).room = 0;
    r.wire(1).received.push_back(tells_its_address(1));
    r.router.poll(at_ms(now + 2));

    let v4_own = cidr(v4([10, 0, 1, 1]), 24);
    r.router
        .set_ip_addrs(1, &[v4_own, cidr(v6(a1), 128)])
        .unwrap();

    // A conflicting advertisement arrives past one second while a1 is still unprobed.
    r.wire(1).received.push_back(conflict_na(a1));
    r.router.poll(at_ms(now + 1_500));

    r.wire(1).room = usize::MAX;
    let sent = r.poll(now + 1_501);
    assert!(
        sent.iter().any(|(port, pkt)| *port == 0
            && pkt.len() >= 48
            && pkt[0] >> 4 == 6
            && pkt[6] == 58
            && pkt[40] == 1
            && pkt[41] == 3),
        "conflict failing the sole unprobed IPv6 address must emit ICMPv6 Address Unreachable"
    );
}

#[test]
fn an_old_packet_behind_a_failed_lookup_does_not_wait_past_a_second() {
    let mut r = rig(&[IP, ETHERNET], vec![]);
    let now = settled(&mut r);
    let known = [10, 0, 1, 8];
    let router1 = (station(1), [10, 0, 1, 1]);
    let reply = frame(station(1), HOST, 0x0806, &arp(2, (HOST, known), router1));
    r.give(now, 1, &reply);

    // Start an ARP lookup for B and let all three requests go out.
    let p_b = packet4(A, B, 100, 0, 64);
    r.give(now, 0, &p_b);
    r.poll(now + 1_000);
    r.poll(now + 2_000);

    // Queue a resolved packet ahead of a second packet for B while port 1 takes
    // no frames, so the second packet stays unasked with timestamp now + 2000.
    r.wire(1).room = 0;
    r.wire(0).received.push_back(packet4(A, known, 100, 0, 64));
    r.wire(0).received.push_back(p_b);
    r.router.poll(at_ms(now + 2_000));

    // At now + 3000 with port 1 accepting frames, the lookup fails, the first
    // packet for B is dropped, the resolved packet goes out, and the second
    // packet (already a full second old) must not wait on the failed lookup.
    r.wire(1).room = usize::MAX;
    r.router.poll(at_ms(now + 3_000));

    let counts = r.router.counts(0).unwrap();
    assert_eq!(counts.forwarded, 1);
    assert_eq!(counts.no_answer, 2);
}

fn solicited_na_frame(src: u128, dst: u128, mac: [u8; 6]) -> Vec<u8> {
    let mut na = vec![136, 0, 0, 0, 0x60, 0, 0, 0];
    na.extend(src.to_be_bytes());
    na.extend([2, 1]);
    na.extend(mac);
    let sum = checksum6(&src.to_be_bytes(), &dst.to_be_bytes(), &na);
    na[2..4].copy_from_slice(&sum.to_be_bytes());
    let mut ip6 = vec![0x60, 0, 0, 0, 0, 32, 58, 255];
    ip6.extend(src.to_be_bytes());
    ip6.extend(dst.to_be_bytes());
    ip6.extend(na);
    frame(station(1), mac, 0x86dd, &ip6)
}

fn peer_ns_frame(src: u128, dst: u128, mac: [u8; 6]) -> Vec<u8> {
    let mut ns = vec![135, 0, 0, 0, 0, 0, 0, 0];
    ns.extend(dst.to_be_bytes());
    ns.extend([1, 1]);
    ns.extend(mac);
    let sum = checksum6(&src.to_be_bytes(), &dst.to_be_bytes(), &ns);
    ns[2..4].copy_from_slice(&sum.to_be_bytes());
    let mut ip6 = vec![0x60, 0, 0, 0, 0, 32, 58, 255];
    ip6.extend(src.to_be_bytes());
    ip6.extend(dst.to_be_bytes());
    ip6.extend(ns);
    frame(station(1), mac, 0x86dd, &ip6)
}

#[test]
fn a_fresh_lookup_does_not_keep_a_packet_from_an_earlier_lookup() {
    let mut r = rig(&[IP, ETHERNET], vec![]);
    let now = settled(&mut r);

    let router1_ip = ula(1, 1);
    let target_a = ula(1, 0x0a);
    let neighbor_c = ula(1, 0x0c);
    let peers_b: [u128; 7] = [
        ula(1, 0x11),
        ula(1, 0x12),
        ula(1, 0x13),
        ula(1, 0x14),
        ula(1, 0x15),
        ula(1, 0x16),
        ula(1, 0x17),
    ];

    // Start the first lookup for target_a and let all three solicitations go out.
    let pkt_a = packet6(A6, target_a, 100, 64);
    r.give(now, 0, &pkt_a);
    r.poll(now + 1_000);
    r.poll(now + 2_000);

    // Fill the other seven ND cache slots with reachable neighbors.
    for &b in &peers_b {
        r.wire(0).received.push_back(packet6(A6, b, 100, 64));
    }
    r.poll(now + 2_500);
    for (idx, &b) in peers_b.iter().enumerate() {
        let mac = [0x02, 0x00, 0x00, 0x00, 0x10, idx as u8 + 1];
        r.wire(1)
            .received
            .push_back(solicited_na_frame(b, router1_ip, mac));
    }
    r.poll(now + 2_600);

    // Queue a resolved neighbor ahead of [first target_a, C, second target_a]
    // while port 1 refuses transmission, so all four stay unasked in the queue.
    r.wire(1).room = 0;
    r.wire(0)
        .received
        .push_back(packet6(A6, peers_b[1], 100, 64));
    r.wire(0).received.push_back(pkt_a.clone());
    r.wire(0)
        .received
        .push_back(packet6(A6, neighbor_c, 100, 64));
    r.wire(0).received.push_back(pkt_a);
    r.router.poll(at_ms(now + 2_999));

    // At now + 3000 with port 1 unblocked, the first lookup fails into cooldown,
    // the first queued packet waits on cooldown unasked, C evicts failed
    // target_a, and the second queued packet starts a second lookup behind it.
    r.wire(1).room = usize::MAX;
    r.poll(now + 3_000);

    // target_a answers the second lookup while port 1 refuses transmission, so
    // the unasked packet and the asked packet both remain in the queue.
    let target_mac = [0x02, 0x00, 0x00, 0x00, 0x00, 0x0a];
    r.wire(1).room = 0;
    r.wire(1)
        .received
        .push_back(solicited_na_frame(target_a, router1_ip, target_mac));
    r.router.poll(at_ms(now + 3_050));

    // After ReachableTime elapses, eight peer solicitations evict stale
    // target_a. Port 1 accepts frames again, so the unasked packet starts a
    // third lookup while the packet from the second lookup is still queued.
    r.wire(1).room = usize::MAX;
    for idx in 1..=8u8 {
        let mac = [0x02, 0x00, 0x00, 0x00, 0x20, idx];
        r.wire(1).received.push_back(peer_ns_frame(
            ula(1, 0x20 + u64::from(idx)),
            router1_ip,
            mac,
        ));
    }
    let before = r.router.counts(0).unwrap();
    r.poll(now + 55_000);

    // Answer the third lookup so whatever is waiting on it is forwarded.
    r.wire(1)
        .received
        .push_back(solicited_na_frame(target_a, router1_ip, target_mac));
    r.poll(now + 55_500);
    let after = r.router.counts(0).unwrap();

    assert_eq!(after.forwarded - before.forwarded, 1);
    assert_eq!(after.full - before.full, 1);
}
