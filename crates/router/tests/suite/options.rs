//! IPv4 options in packets on their way (RFC 1812 section 5.3.13).

use super::*;

/// The packet from `from` to `to` with these options.
pub fn with_options(from: [u8; 4], to: [u8; 4], options: &[u8], ttl: u8) -> Vec<u8> {
    let header = 20 + options.len().next_multiple_of(4);
    let mut p = packet4(from, to, header + 40, 0, ttl);
    p[0] = 0x40 | (header / 4) as u8;
    p[20..header].fill(0);
    p[20..20 + options.len()].copy_from_slice(options);
    seal(&mut p);
    p
}

/// `p` one hop on, with these options and destination.
fn on_with(p: &[u8], options: &[u8], to: [u8; 4]) -> Vec<u8> {
    let mut p = p.to_vec();
    p[8] -= 1;
    p[16..20].copy_from_slice(&to);
    p[20..20 + options.len()].copy_from_slice(options);
    seal(&mut p);
    p
}

/// Where the one Parameter Problem in `sent`, about `p`, says the problem is.
fn problem_at(sent: &[(usize, Vec<u8>)], p: &[u8]) -> u32 {
    let (kind, code, word) = errors::error(sent, p);
    assert_eq!((kind, code), (12, 0));
    word >> 24
}

/// `start`, then the address `to`, then `end`.
pub fn around(start: &[u8], to: [u8; 4], end: &[u8]) -> Vec<u8> {
    [start, &to, end].concat()
}

/// The router's address on the port the packets leave by.
const OUT: [u8; 4] = [10, 0, 1, 1];

fn passes(options: &[u8], after: &[u8]) {
    let mut r = rig(&[IP, IP], vec![]);
    let p = with_options(A, B, options, 64);
    assert_eq!(r.answers(0, &p), [(1, on_with(&p, after, B))]);
}

#[test]
fn options_no_router_writes_pass_unchanged() {
    // One nobody knows, a Stream ID, and a Router Alert.
    let options = [0x9e, 4, 1, 2, 0x88, 4, 7, 7, 0x94, 4, 0, 0];
    passes(&options, &options);
}

#[test]
fn record_route_takes_the_address_of_the_leaving_port() {
    passes(
        &[7, 11, 4, 0, 0, 0, 0, 5, 5, 5, 5],
        &[7, 11, 8, 10, 0, 1, 1, 5, 5, 5, 5],
    );
    // Full: it passes unchanged.
    let full = [7, 7, 8, 1, 2, 3, 4];
    passes(&full, &full);
}

#[test]
fn timestamp_takes_the_time_where_it_asks_this_router() {
    // The tests' packets go at time 0, and the time is no standard one.
    passes(&[68, 8, 5, 0, 0, 0, 0, 0], &[68, 8, 9, 0, 0x80, 0, 0, 0]);
    passes(
        &[68, 12, 5, 1, 0, 0, 0, 0, 0, 0, 0, 0],
        &around(&[68, 12, 13, 1], OUT, &[0x80, 0, 0, 0]),
    );
    // Asked by name: any of the router's addresses is it, another is not.
    passes(
        &[68, 12, 5, 3, 10, 0, 0, 1, 0, 0, 0, 0],
        &[68, 12, 13, 3, 10, 0, 0, 1, 0x80, 0, 0, 0],
    );
    let other = [68, 12, 5, 3, 9, 9, 9, 9, 0, 0, 0, 0];
    passes(&other, &other);
    // Full: one more router is counted.
    passes(&[68, 8, 9, 0x20, 1, 1, 1, 1], &[68, 8, 9, 0x30, 1, 1, 1, 1]);
}

#[test]
fn a_timestamp_that_can_count_no_more_routers_is_an_error() {
    let mut r = rig(&[IP, IP], vec![]);
    let p = with_options(A, B, &[68, 8, 9, 0xf0, 1, 1, 1, 1], 64);
    assert_eq!(problem_at(&r.answers(0, &p), &p), 23);
    assert_eq!(r.router.counts(0).unwrap().malformed, 1);
}

#[test]
fn a_source_route_leads_on_from_one_of_the_routers_addresses() {
    for kind in [131, 137] {
        let mut r = rig(&[IP, IP], vec![]);
        let p = with_options(A, [10, 0, 0, 1], &around(&[kind, 7, 4], B, &[]), 64);
        let after = on_with(&p, &[kind, 7, 8, 10, 0, 1, 1], B);
        assert_eq!(r.answers(0, &p), [(1, after)]);
    }
}

#[test]
fn a_source_route_through_the_router_twice_leads_on_too() {
    let mut r = rig(&[IP, IP], vec![]);
    let p = with_options(
        A,
        [10, 0, 0, 1],
        &around(&[131, 11, 4, 10, 0, 1, 1], B, &[]),
        64,
    );
    let after = on_with(&p, &[131, 11, 12, 10, 0, 1, 1, 10, 0, 1, 1], B);
    assert_eq!(r.answers(0, &p), [(1, after)]);
}

#[test]
fn a_loose_source_route_passes_other_routers_untouched() {
    let mut r = rig(&[IP, IP], vec![]);
    let options = [131, 7, 4, 9, 9, 9, 9];
    let p = with_options(A, B, &options, 64);
    assert_eq!(r.answers(0, &p), [(1, on_with(&p, &options, B))]);
}

#[test]
fn a_source_route_that_cannot_be_followed_is_reported() {
    // Nowhere to go, and a strict one to a machine past a neighbor.
    let far = route(1, cidr(v4([192, 0, 2, 0]), 24), v4(B));
    for (kind, stop, code) in [(131, [198, 51, 100, 1], 5), (137, [192, 0, 2, 1], 5)] {
        let mut r = rig(&[IP, IP], vec![far]);
        let p = with_options(A, [10, 0, 0, 1], &around(&[kind, 7, 4], stop, &[]), 64);
        let sent = r.answers(0, &p);
        assert_eq!(sent.len(), 1);
        assert_eq!((sent[0].0, &sent[0].1[20..22]), (0, &[3, code][..]));
    }
    // A strict one that names another router than this.
    let mut r = rig(&[IP, IP], vec![]);
    let p = with_options(A, B, &[137, 7, 4, 9, 9, 9, 9], 64);
    let sent = r.answers(0, &p);
    assert_eq!(sent[0].1[20..25], [12, 0, sent[0].1[22], sent[0].1[23], 16]);
}

#[test]
fn every_fragment_of_a_source_routed_packet_is_led_on() {
    let mut r = rig(&[IP, (Medium::Ip, 576)], vec![]);
    let options = around(&[131, 7, 4], B, &[1, 7, 7, 4, 0, 0, 0, 0]);
    let mut p = with_options(A, [10, 0, 0, 1], &options, 64);
    p.resize(1000, 5);
    p[2..4].copy_from_slice(&1000u16.to_be_bytes());
    seal(&mut p);
    let sent = r.answers(0, &p);
    assert_eq!(sent.len(), 2);
    let route = [131, 7, 8, 10, 0, 1, 1, 1];
    for (_, f) in &sent {
        assert_eq!(f[16..20], B);
        assert_eq!(f[20..28], route);
        assert_eq!(checksum(&f[..36]), 0);
    }
    assert_eq!(sent[0].1[28..35], [7, 7, 8, 10, 0, 1, 1]);
    assert_eq!(sent[1].1[28..35], [1; 7]);
}

#[test]
fn a_damaged_option_is_reported_where_the_damage_is() {
    let route = |kind, len, pointer| vec![kind, len, pointer, 1, 1, 1, 1];
    let time = |len, pointer, flags| vec![68, len, pointer, flags, 0, 0, 0, 0];
    let mut cases = vec![
        // No length, one too short, and one past the header.
        (vec![1, 1, 1, 7], 23),
        (vec![0x9e, 1], 20),
        (vec![0x9e, 9], 20),
        // A length that ends inside an address.
        (vec![7, 8, 4, 0, 0, 0, 0, 0], 21),
        (vec![131, 8, 4, 0, 0, 0, 0, 0], 21),
        (vec![137, 6, 7, 0, 0, 0], 21),
        (time(3, 5, 0), 21),
        (time(8, 4, 0), 22),
        (time(8, 6, 0), 22),
        (time(8, 5, 2), 23),
        (time(8, 9, 0xf0), 23),
        // A Router Alert of three octets, after an option that holds.
        (vec![1, 0x94, 3, 0], 22),
        // An option that may be there once.
        ([&route(7, 7, 8)[..], &route(7, 7, 4)].concat(), 27),
        ([time(8, 5, 0), time(8, 5, 0)].concat(), 28),
        ([time(8, 5, 0), time(8, 6, 0)].concat(), 28),
        // A second source route.
        (around(&[131, 7, 8], B, &[137, 7, 8, 1, 1, 1, 1]), 27),
    ];
    for kind in [7, 131, 137] {
        cases.push((route(kind, 2, 4), 21));
        cases.push((route(kind, 7, 3), 22));
        cases.push((route(kind, 7, 5), 22));
    }
    for (options, at) in cases {
        let mut r = rig(&[IP, IP], vec![]);
        let p = with_options(A, B, &options, 64);
        assert_eq!(problem_at(&r.answers(0, &p), &p), at, "{options:?}");
        assert_eq!(r.router.counts(0).unwrap().malformed, 1);
    }
}
