//! Packets passed on between bare IP links: by the longest prefix, one hop
//! less, whole or in fragments.

use super::*;

#[test]
fn passes_ipv4_and_ipv6_on_with_one_hop_less() {
    let mut r = rig(&[IP, IP], vec![]);
    let p = packet4(A, B, 100, 0x4000, 64);
    assert_eq!(r.answers(0, &p), [(1, one_hop_on(&p))]);
    let p = packet6(A6, B6, 100, 64);
    assert_eq!(r.answers(0, &p), [(1, one_hop_on(&p))]);
}

#[test]
fn leaves_the_octets_after_the_packet_behind() {
    let mut r = rig(&[IP, IP], vec![]);
    let p = packet4(A, B, 28, 0, 64);
    let padded = [&p[..], &[7; 18]].concat();
    assert_eq!(r.answers(0, &padded), [(1, one_hop_on(&p))]);
    let p = packet6(A6, B6, 48, 64);
    let padded = [&p[..], &[7; 6]].concat();
    assert_eq!(r.answers(0, &padded), [(1, one_hop_on(&p))]);
}

#[test]
fn takes_the_longest_prefix_that_covers_the_destination() {
    let more = vec![
        route(0, cidr(v4([0; 4]), 0), v4([10, 0, 0, 2])),
        route(1, cidr(v4([192, 0, 2, 0]), 24), v4([10, 0, 1, 2])),
        route(2, cidr(v4([192, 0, 2, 7]), 32), v4([10, 0, 2, 2])),
        route(2, cidr(v6(0), 0), v6(ula(2, 2))),
    ];
    let mut r = rig(&[IP, IP, IP], more);
    for (last, port) in [(6, 1), (7, 2)] {
        let p = packet4(A, [192, 0, 2, last], 40, 0, 9);
        assert_eq!(r.answers(0, &p), [(port, one_hop_on(&p))]);
    }
    let p = packet4(B, [198, 51, 100, 1], 40, 0, 9);
    assert_eq!(r.answers(1, &p), [(0, one_hop_on(&p))]);
    let p = packet6(A6, 0x2001_0db8 << 96 | 5, 60, 9);
    assert_eq!(r.answers(0, &p), [(2, one_hop_on(&p))]);
}

/// The data and header options of `fragments` put together again.
fn joined(fragments: &[(usize, Vec<u8>)]) -> Vec<u8> {
    let mut data = Vec::new();
    for (at, (_, f)) in fragments.iter().enumerate() {
        let header = usize::from(f[0] & 15) * 4;
        assert_eq!(checksum(&f[..header]), 0);
        assert_eq!(usize::from(u16::from_be_bytes([f[2], f[3]])), f.len());
        let flags = u16::from_be_bytes([f[6], f[7]]);
        assert_eq!(usize::from(flags & 0x1fff) * 8, data.len());
        assert_eq!(flags & 0x2000 != 0, at + 1 < fragments.len());
        data.extend(&f[header..]);
    }
    data
}

#[test]
fn cuts_ipv4_that_may_be_cut_to_the_next_link() {
    let mut r = rig(&[IP, (Medium::Ip, 576)], vec![]);
    let p = packet4(A, B, 1500, 0, 64);
    let sent = r.answers(0, &p);
    assert_eq!(sent.len(), 3);
    assert!(sent.iter().all(|(port, f)| *port == 1 && f.len() <= 576));
    assert!(sent.iter().all(|(_, f)| f[8] == 63 && f[4..6] == p[4..6]));
    assert_eq!(joined(&sent), p[20..]);
}

#[test]
fn a_fragment_cut_again_keeps_its_place() {
    let mut r = rig(&[IP, (Medium::Ip, 576)], vec![]);
    // The middle of a larger packet: More Fragments, 800 octets in.
    let p = packet4(A, B, 1220, 0x2000 + 100, 64);
    let sent = r.answers(0, &p);
    let places: Vec<u16> = sent
        .iter()
        .map(|(_, f)| u16::from_be_bytes([f[6], f[7]]))
        .collect();
    assert_eq!(places, [0x2000 + 100, 0x2000 + 169, 0x2000 + 238]);
}

#[test]
fn a_fragment_is_not_cut_when_a_part_would_have_no_offset() {
    let mut r = rig(&[IP, (Medium::Ip, 576), IP], vec![]);
    // Each part before the last carries 69 times eight octets.
    let sent = r.answers(0, &packet4(A, B, 1500, 0x2000 + 8053, 64));
    let places: Vec<u16> = sent
        .iter()
        .map(|(_, f)| u16::from_be_bytes([f[6], f[7]]))
        .collect();
    assert_eq!(places, [0x2000 + 8053, 0x2000 + 8122, 0x2000 + 8191]);
    // The last part would start at 8,192, or later.
    for flags in [0x2000 + 8054, 8054, 0x3fff, 0x1fff] {
        assert_eq!(r.answers(0, &packet4(A, B, 1500, flags, 64)), []);
    }
    assert_eq!(r.router.counts(0).unwrap().too_big, 4);
    // It goes on whole where it fits.
    let p = packet4(A, [10, 0, 2, 2], 1500, 0x3fff, 64);
    assert_eq!(r.answers(0, &p), [(2, one_hop_on(&p))]);
}

#[test]
fn later_fragments_carry_only_the_options_that_are_copied() {
    let mut r = rig(&[IP, (Medium::Ip, 576)], vec![]);
    let mut p = packet4(A, B, 1000, 0, 64);
    p[0] = 0x48;
    // A Record Route, not copied, and a Router Alert, copied.
    p[20..32].copy_from_slice(&[7, 7, 4, 0, 0, 0, 0, 1, 0x94, 4, 0, 0]);
    seal(&mut p);
    let sent = r.answers(0, &p);
    assert_eq!(sent.len(), 2);
    // The router's own address goes into the Record Route.
    assert_eq!(sent[0].1[20..32], [7, 7, 8, 10, 0, 1, 1, 1, 0x94, 4, 0, 0]);
    assert_eq!(sent[1].1[20..32], [1, 1, 1, 1, 1, 1, 1, 1, 0x94, 4, 0, 0]);
    assert_eq!(joined(&sent), p[32..]);
}

#[test]
fn passes_nothing_on_that_a_router_must_not() {
    let mut r = rig(
        &[IP, IP],
        vec![
            route(1, cidr(v4([0; 4]), 0), v4(B)),
            route(1, cidr(v6(0), 0), v6(B6)),
        ],
    );
    let group = 0xff0e << 112 | 9;
    let mut damaged = packet4(A, B, 40, 0, 9);
    damaged[10] ^= 1;
    let mut cut = packet4(A, B, 40, 0, 9);
    cut.truncate(39);
    for p in [
        packet4(A, [10, 0, 1, 1], 40, 0, 1),   // the router's own address
        packet4([10, 0, 1, 1], B, 40, 0, 9),   // from the router's own address
        packet4(A, [10, 0, 1, 255], 40, 0, 9), // a network's broadcast
        packet4(A, [10, 0, 1, 0], 40, 0, 9),   // and its older form
        packet4(A, [255; 4], 40, 0, 9),
        packet4(A, [224, 0, 0, 5], 40, 0, 9),
        packet4(A, [127, 0, 0, 1], 40, 0, 9),
        packet4(A, [169, 254, 0, 1], 40, 0, 9),
        packet4([0; 4], B, 40, 0, 9),
        packet4([224, 0, 0, 5], B, 40, 0, 9),
        packet4([169, 254, 0, 1], B, 40, 0, 9),
        packet6(A6, ula(1, 1), 60, 1),
        packet6(ula(1, 1), B6, 60, 9),
        packet6(A6, group, 60, 9),
        packet6(0, B6, 60, 9),
        packet6(1, B6, 60, 9),
        packet6(group, B6, 60, 9),
        damaged,
        cut,
        vec![],
        vec![0x45],
        vec![0x60; 39],
    ] {
        assert_eq!(r.answers(0, &p), [], "{p:x?}");
    }
}

#[test]
fn a_clone_goes_on_alike_and_apart() {
    let mut r = rig(&[IP, (Medium::Ip, 576)], vec![]);
    r.wire(1).room = 1;
    let p = packet4(A, B, 1500, 0, 64);
    assert_eq!(r.answers(0, &p).len(), 1);
    let mut twin = r.clone();
    r.wire(1).room = 9;
    twin.wire(1).room = 9;
    let rest = r.poll(1);
    assert_eq!(rest.len(), 2);
    assert_eq!(twin.poll(1), rest);
    assert_eq!(r.poll(2), []);
}

#[test]
fn a_device_that_takes_no_frame_keeps_the_packets_waiting() {
    let mut r = rig(&[IP, IP], vec![]);
    r.wire(1).room = 0;
    let all: Vec<_> = (0..3).map(|n| packet4(A, B, 60 + n, 0, 64)).collect();
    for p in &all {
        assert_eq!(r.answers(0, p), []);
    }
    assert!(r.router.poll_at(at_ms(0)).is_some());
    r.wire(1).room = usize::MAX;
    let sent: Vec<_> = all.iter().map(|p| (1, one_hop_on(p))).collect();
    assert_eq!(r.poll(1), sent);
}

#[test]
fn a_broadcast_address_is_passed_on_only_by_a_route_that_names_it() {
    let all = [10, 0, 1, 255];
    let p = packet4(A, all, 60, 0, 9);
    let named = route(1, cidr(v4(all), 32), v4(all));
    let mut r = rig(&[IP, IP], vec![named]);
    assert_eq!(r.answers(0, &p), [(1, one_hop_on(&p))]);
    let wide = route(1, cidr(v4([10, 0, 1, 128]), 25), v4(B));
    let mut r = rig(&[IP, IP], vec![wide]);
    assert_eq!(r.answers(0, &p), []);
}

#[test]
fn a_group_is_passed_on_only_by_a_route_for_groups() {
    let group = [239, 1, 2, 3];
    let p = packet4(A, group, 60, 0, 9);
    let default = route(1, cidr(v4([0; 4]), 0), v4(B));
    let mut r = rig(&[IP, IP], vec![default]);
    assert_eq!(r.answers(0, &p), []);
    let groups = route(1, cidr(v4([224, 0, 0, 0]), 4), v4(B));
    let mut r = rig(&[IP, IP], vec![default, groups]);
    assert_eq!(r.answers(0, &p), [(1, one_hop_on(&p))]);
    // The groups of one link stay there.
    let p = packet4(A, [224, 0, 0, 9], 60, 0, 9);
    assert_eq!(r.answers(0, &p), []);
}

#[test]
fn a_cut_packet_does_not_keep_the_reserved_flag() {
    let mut r = rig(&[IP, (Medium::Ip, 576)], vec![]);
    let sent = r.answers(0, &packet4(A, B, 1000, 0x8000, 9));
    let flags: Vec<u8> = sent.iter().map(|(_, p)| p[6] & 0xe0).collect();
    assert_eq!(flags, [0x20, 0]);
}
