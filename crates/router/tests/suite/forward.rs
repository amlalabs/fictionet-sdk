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

#[test]
fn equal_length_routes_take_the_first_active_and_live_entry() {
    let mut first = route(1, cidr(v4([192, 0, 2, 77]), 24), v4([10, 0, 1, 2]));
    first.1.expires_at = Some(at_ms(100));
    let second = route(2, cidr(v4([192, 0, 2, 0]), 24), v4([10, 0, 2, 2]));
    let mut first6 = route(
        1,
        cidr(v6((0x2001_0db8u128 << 96) | 0x63), 64),
        v6(ula(1, 2)),
    );
    first6.1.expires_at = Some(at_ms(100));
    let second6 = route(2, cidr(v6(0x2001_0db8u128 << 96), 64), v6(ula(2, 2)));
    let mut r = rig(&[IP, IP, IP], vec![first, second, first6, second6]);

    let p4 = packet4(A, [192, 0, 2, 9], 40, 0, 9);
    let p6 = packet6(A6, (0x2001_0db8u128 << 96) | 5, 60, 9);
    assert_eq!(r.give(0, 0, &p4), [(1, one_hop_on(&p4))]);
    assert_eq!(r.give(100, 0, &p4), [(1, one_hop_on(&p4))]);
    assert_eq!(r.give(101, 0, &p4), [(2, one_hop_on(&p4))]);
    assert_eq!(r.give(101, 0, &p6), [(2, one_hop_on(&p6))]);
}

#[test]
fn equal_length_routes_skip_a_down_port_until_it_returns() {
    let p4 = packet4(A, [192, 0, 2, 9], 40, 0, 9);
    let p6 = packet6(A6, (0x2001_0db8u128 << 96) | 5, 60, 9);
    let routes = vec![
        route(1, cidr(v4([192, 0, 2, 55]), 24), v4([10, 0, 1, 2])),
        route(2, cidr(v4([192, 0, 2, 0]), 24), v4([10, 0, 2, 2])),
        route(1, cidr(v6((0x2001_0db8u128 << 96) | 7), 64), v6(ula(1, 2))),
        route(2, cidr(v6(0x2001_0db8u128 << 96), 64), v6(ula(2, 2))),
    ];
    let ports = vec![
        port(Wire::new(Medium::Ip, 1500), 0),
        Port::UNUSED,
        port(Wire::new(Medium::Ip, 1500), 2),
    ];
    let mut r = Rig {
        router: Router::builder(ports, vec![Slot::EMPTY; 9])
            .routes(routes)
            .build()
            .unwrap(),
    };
    assert_eq!(r.answers(0, &p4), [(2, one_hop_on(&p4))]);
    assert_eq!(r.answers(0, &p6), [(2, one_hop_on(&p6))]);

    r.router
        .set_port(1, port(Wire::new(Medium::Ip, 1500), 1))
        .unwrap();
    assert_eq!(r.answers(0, &p4), [(1, one_hop_on(&p4))]);
    assert_eq!(r.answers(0, &p6), [(1, one_hop_on(&p6))]);
}

#[test]
fn borrowed_route_slice_keeps_longest_and_first_of_equals() {
    let mut ports: Vec<_> = (0..3)
        .map(|at| port(Wire::new(Medium::Ip, 1500), at))
        .collect();
    let mut slots = vec![Slot::<1500>::EMPTY; 4];
    let mut entries = [
        route(2, cidr(v4([0; 4]), 0), v4([10, 0, 2, 2])),
        route(1, cidr(v4([192, 0, 2, 9]), 24), v4([10, 0, 1, 2])),
        route(2, cidr(v4([192, 0, 2, 0]), 24), v4([10, 0, 2, 2])),
        route(1, cidr(v6(0), 0), v6(ula(1, 2))),
        route(2, cidr(v6(0x2001_0db8u128 << 96), 48), v6(ula(2, 2))),
    ];
    let mut router = Router::builder(&mut ports[..], &mut slots[..])
        .routes(&mut entries[..])
        .build()
        .unwrap();

    let p4 = packet4(A, [192, 0, 2, 5], 40, 0, 9);
    router.device_mut(0).unwrap().received.push_back(p4.clone());
    router.poll(at_ms(0));
    assert_eq!(router.device_mut(1).unwrap().sent, [one_hop_on(&p4)]);
    assert_eq!(router.device_mut(2).unwrap().sent, Vec::<Vec<u8>>::new());

    let p6 = packet6(A6, (0x2001_0db8u128 << 96) | 1, 60, 9);
    router.device_mut(0).unwrap().received.push_back(p6.clone());
    router.poll(at_ms(0));
    assert_eq!(router.device_mut(2).unwrap().sent, [one_hop_on(&p6)]);
}

struct RouteRng(u64);
impl RouteRng {
    const fn next(&mut self) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0
    }
    const fn range(&mut self, n: usize) -> usize {
        (self.next() as usize) % n
    }
}

fn spec_first_longest(
    routes: &[(usize, Route)],
    up: [bool; 4],
    now: Instant,
    to: Address,
) -> Option<(usize, Route)> {
    let leads = |&(p, r): &(usize, Route)| -> bool {
        let live = match r.expires_at {
            Some(end) => now.total_micros() <= end.total_micros(),
            None => true,
        };
        let same_fam = matches!(
            (r.via_router, to),
            (Address::V4(_), Address::V4(_)) | (Address::V6(_), Address::V6(_))
        );
        up[p] && live && same_fam && r.cidr.contains(to)
    };
    let max_len = routes
        .iter()
        .filter(|r| leads(r))
        .map(|(_, r)| r.cidr.length())
        .max()?;
    routes
        .iter()
        .copied()
        .find(|r| leads(r) && r.1.cidr.length() == max_len)
}

fn build_random_routes(rng: &mut RouteRng) -> Vec<(usize, Route)> {
    let v4_prefixes: [([u8; 4], u8); 10] = [
        ([0, 0, 0, 0], 0),
        ([192, 0, 0, 0], 8),
        ([192, 0, 2, 0], 24),
        ([192, 0, 2, 99], 24),
        ([192, 0, 2, 128], 25),
        ([192, 0, 2, 130], 32),
        ([198, 51, 100, 0], 24),
        ([198, 51, 100, 7], 32),
        ([203, 0, 113, 0], 24),
        ([203, 0, 113, 42], 24),
    ];
    let v6_base: u128 = 0x2001_0db8u128 << 96;
    let v6_prefixes: [(u128, u8); 8] = [
        (0, 0),
        (v6_base, 32),
        (v6_base | (1u128 << 64), 64),
        (v6_base | (1u128 << 64) | 0xdead, 64),
        (v6_base | (1u128 << 64) | 7, 128),
        (v6_base | (2u128 << 64), 64),
        (v6_base | (2u128 << 64) | 0x63, 64),
        (v6_base | (3u128 << 64), 48),
    ];
    let count = rng.range(48);
    let mut routes = Vec::with_capacity(count);
    for idx in 0..count {
        let p = 1 + rng.range(3);
        let via_host = 10 + (idx % 200) as u8;
        let expires_at = match rng.range(4) {
            0 => None,
            1 => Some(at_ms(50)),
            2 => Some(at_ms(100)),
            _ => Some(at_ms(200)),
        };
        if (rng.next() & 1) == 0 {
            let (addr, len) = v4_prefixes[rng.range(v4_prefixes.len())];
            let mut r = route(p, cidr(v4(addr), len), v4([10, 0, p as u8, via_host]));
            r.1.expires_at = expires_at;
            routes.push(r);
        } else {
            let (addr, len) = v6_prefixes[rng.range(v6_prefixes.len())];
            let mut r = route(
                p,
                cidr(v6(addr), len),
                v6(ula(p as u16, u64::from(via_host))),
            );
            r.1.expires_at = expires_at;
            routes.push(r);
        }
    }
    routes
}

struct CaptureHop(std::rc::Rc<std::cell::RefCell<Option<fictionet_router::Hop>>>);

impl Rule for CaptureHop {
    fn routed(
        &mut self,
        packet: &mut fictionet_router::Packet<'_>,
        hop: &mut fictionet_router::Hop,
    ) -> Result<(), fictionet_router::Refusal> {
        let dst = packet.destination();
        if dst != v4(A) && dst != v6(A6) {
            *self.0.borrow_mut() = Some(*hop);
        }
        Err(fictionet_router::Refusal::Drop)
    }
}

const RANDOM_V4_DESTS: [[u8; 4]; 8] = [
    [192, 0, 2, 5],
    [192, 0, 2, 129],
    [192, 0, 2, 130],
    [192, 1, 1, 1],
    [198, 51, 100, 7],
    [198, 51, 100, 8],
    [203, 0, 113, 9],
    [172, 16, 0, 1],
];

const RANDOM_V6_BASE: u128 = 0x2001_0db8u128 << 96;
const RANDOM_V6_DESTS: [u128; 6] = [
    RANDOM_V6_BASE | (1u128 << 64) | 7,
    RANDOM_V6_BASE | (1u128 << 64) | 8,
    RANDOM_V6_BASE | (2u128 << 64) | 1,
    RANDOM_V6_BASE | (3u128 << 64) | 1,
    RANDOM_V6_BASE | (9u128 << 64) | 1,
    (0x2001_0db9u128 << 96) | 1,
];

fn check_random_trial(rng: &mut RouteRng, trial: usize) {
    use std::cell::RefCell;
    use std::rc::Rc;

    use fictionet_router::Hop;

    let mut up = [true, false, false, false];
    for flag in &mut up[1..] {
        *flag = (rng.next() & 3) != 0;
    }
    if trial % 3 == 0 {
        up[1] = false;
        up[2] = true;
    }
    let ports: Vec<_> = (0u8..4)
        .map(|at| {
            if up[usize::from(at)] {
                port(Wire::new(Medium::Ip, 1500), at)
            } else {
                Port::UNUSED
            }
        })
        .collect();
    let table = build_random_routes(rng);
    let captured = Rc::new(RefCell::new(None));
    let mut router = Router::builder(ports, vec![Slot::<1500>::EMPTY; 8])
        .routes(table.clone())
        .rule(CaptureHop(Rc::clone(&captured)))
        .build()
        .unwrap();

    for &now_ms in &[0u64, 100, 150] {
        let now = at_ms(now_ms);
        for &dst in &RANDOM_V4_DESTS {
            let expected = spec_first_longest(&table, up, now, v4(dst)).map(|(p, r)| Hop::Port {
                port: p,
                address: r.via_router,
            });
            *captured.borrow_mut() = None;
            let pkt = packet4(A, dst, 40, 0, 64);
            router.device_mut(0).unwrap().received.push_back(pkt);
            router.poll(now);
            assert_eq!(*captured.borrow(), expected);
        }
        for &dst in &RANDOM_V6_DESTS {
            let expected = spec_first_longest(&table, up, now, v6(dst)).map(|(p, r)| Hop::Port {
                port: p,
                address: r.via_router,
            });
            *captured.borrow_mut() = None;
            let pkt = packet6(A6, dst, 60, 64);
            router.device_mut(0).unwrap().received.push_back(pkt);
            router.poll(now);
            assert_eq!(*captured.borrow(), expected);
        }
    }
}

#[test]
fn random_tables_choose_the_first_longest_active_live_route() {
    let mut rng = RouteRng(0xfeed_face_cafe_beef);
    for trial in 0..200usize {
        check_random_trial(&mut rng, trial);
    }
}

#[test]
fn large_mixed_route_table_matches_longest_prefixes() {
    let mut routes = Vec::with_capacity(1026);
    routes.push(route(2, cidr(v4([0; 4]), 0), v4([10, 0, 2, 2])));
    routes.push(route(2, cidr(v6(0), 0), v6(ula(2, 2))));
    for i in 0..512usize {
        let b = (i >> 8) as u8;
        let c = (i & 0xff) as u8;
        let p = 1 + (i % 2);
        let len = if i % 8 == 0 { 16 } else { 24 };
        routes.push(route(
            p,
            cidr(v4([192, b, c, 0]), len),
            v4([10, 0, p as u8, 2]),
        ));
        let net = (0x2001_0db8u128 << 96) | ((i as u128) << 64);
        let len6 = if i % 8 == 0 { 48 } else { 64 };
        routes.push(route(p, cidr(v6(net), len6), v6(ula(p as u16, 2))));
    }
    let mut r = rig(&[IP, IP, IP], routes);
    let hit4 = packet4(A, [192, 1, 7, 9], 40, 0, 64);
    assert_eq!(r.answers(0, &hit4), [(2, one_hop_on(&hit4))]);
    let hit4_odd = packet4(A, [192, 1, 8, 9], 40, 0, 64);
    assert_eq!(r.answers(0, &hit4_odd), [(1, one_hop_on(&hit4_odd))]);
    let def4 = packet4(A, [198, 51, 100, 9], 40, 0, 64);
    assert_eq!(r.answers(0, &def4), [(2, one_hop_on(&def4))]);
    let hit6 = packet6(A6, (0x2001_0db8u128 << 96) | (257u128 << 64) | 9, 60, 64);
    assert_eq!(r.answers(0, &hit6), [(2, one_hop_on(&hit6))]);
    let def6 = packet6(A6, (0x2001_0db9u128 << 96) | 9, 60, 64);
    assert_eq!(r.answers(0, &def6), [(2, one_hop_on(&def6))]);
}

/// `count` routes whose prefixes lie in one another, half of them IPv4. One in four has any
/// length, and the rest are long.
fn nested_routes(rng: &mut RouteRng, count: usize) -> Vec<(usize, Route)> {
    (0..count)
        .map(|_| {
            let port = 1 + rng.range(3);
            let host = 2 + rng.range(200) as u8;
            let any = rng.range(4) == 0;
            let mut entry = if rng.next() & 1 == 0 {
                let len = if any {
                    rng.range(33)
                } else {
                    14 + rng.range(19)
                };
                let via = v4([10, 0, port as u8, host]);
                route(port, cidr(v4(nested_v4(rng)), len as u8), via)
            } else {
                let len = if any {
                    rng.range(129)
                } else {
                    56 + rng.range(73)
                };
                let via = v6(ula(port as u16, host.into()));
                route(port, cidr(v6(nested_v6(rng)), len as u8), via)
            };
            entry.1.expires_at =
                [None, Some(at_ms(50)), Some(at_ms(100)), Some(at_ms(200))][rng.range(4)];
            entry
        })
        .collect()
}

/// An IPv4 address where the nested routes are, or just outside them.
const fn nested_v4(rng: &mut RouteRng) -> [u8; 4] {
    [
        192,
        rng.range(4) as u8,
        rng.range(5) as u8,
        rng.range(256) as u8,
    ]
}

/// The same for IPv6.
const fn nested_v6(rng: &mut RouteRng) -> u128 {
    RANDOM_V6_BASE
        | (rng.range(4) as u128) << 64
        | (rng.range(4) as u128) << 60
        | rng.range(256) as u128
}

/// Sends 300 packets, and compares the hop of each with a walk over all the routes.
fn check_nested(
    router: &mut OwnedRouter<Wire, CaptureHop>,
    captured: &std::cell::RefCell<Option<fictionet_router::Hop>>,
    rng: &mut RouteRng,
    table: &[(usize, Route)],
    up: [bool; 4],
    now: &mut u64,
) {
    for _ in 0..300 {
        *now += rng.range(2) as u64;
        let (to, packet) = if rng.next() & 1 == 0 {
            let to = nested_v4(rng);
            (v4(to), packet4(A, to, 40, 0, 64))
        } else {
            let to = nested_v6(rng);
            (v6(to), packet6(A6, to, 60, 64))
        };
        let expected = spec_first_longest(table, up, at_ms(*now), to).map(|(port, r)| {
            fictionet_router::Hop::Port {
                port,
                address: r.via_router,
            }
        });
        *captured.borrow_mut() = None;
        router.device_mut(0).unwrap().received.push_back(packet);
        router.poll(at_ms(*now));
        let count = table.len();
        assert_eq!(
            *captured.borrow(),
            expected,
            "{count} routes, to {to:?} at {now} ms"
        );
    }
}

#[test]
fn thousands_of_nested_routes_choose_as_a_walk_over_all_of_them() {
    let wire = |at: usize| port(Wire::new(Medium::Ip, 1500), at as u8);
    let mut rng = RouteRng(0x1234_5678_9abc_def1);
    for count in [
        0, 1, 2, 3, 63, 64, 65, 500, 1000, 1023, 1024, 1025, 4096, 5000,
    ] {
        let mut up = [
            true,
            rng.range(4) != 0,
            rng.range(4) != 0,
            rng.range(4) != 0,
        ];
        let ports = (0..4).map(|at| if up[at] { wire(at) } else { Port::UNUSED });
        let captured = std::rc::Rc::default();
        let mut table = nested_routes(&mut rng, count);
        let mut router = Router::builder(ports.collect(), vec![Slot::EMPTY; 9])
            .routes(table.clone())
            .rule(CaptureHop(std::rc::Rc::clone(&captured)))
            .build()
            .unwrap();
        let mut now = 0;
        check_nested(&mut router, &captured, &mut rng, &table, up, &mut now);

        let count = rng.range(5000);
        table = nested_routes(&mut rng, count);
        router.set_routes(table.clone()).unwrap();
        check_nested(&mut router, &captured, &mut rng, &table, up, &mut now);

        for (at, is_up) in up.iter_mut().enumerate().skip(1) {
            *is_up = !*is_up;
            let new = if *is_up { wire(at) } else { Port::UNUSED };
            router.set_port(at, new).unwrap();
        }
        check_nested(&mut router, &captured, &mut rng, &table, up, &mut now);
    }
}
