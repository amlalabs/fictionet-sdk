//! What the public calls answer about multicast groups and about lists of
//! addresses, compared at every boundary with the rule written out in numbers.
#![allow(missing_docs, clippy::pedantic, clippy::nursery)]

use fictionet_layer_ip::{
    Arenas, Cidr4, Cidr6, Config, FREE, Ip, Limits, Memory, Message, NO_CIDR4, NO_CIDR6,
    NO_MESSAGE, NO_ROUTE4, NO_ROUTE6, Route4, Route6, Slot, layout,
};

pub(super) struct Heap;

impl Memory for Heap {
    type Addresses4 = Vec<Cidr4>;
    type Addresses6 = Vec<Cidr6>;
    type Routes4 = Vec<Route4>;
    type Routes6 = Vec<Route6>;
    type Slots = Vec<Slot>;
    type Reassembly = Vec<u8>;
    type Messages = Vec<Message>;
    type MessageBytes = Vec<u8>;
    type PathMtu4 = Vec<fictionet_layer_ip::PathMtu4>;
    type PathMtu6 = Vec<fictionet_layer_ip::Pmtu6>;
}

/// IP on a link of `mtu` octets, with no address and no group.
pub(super) fn on_link(mtu: usize) -> Ip<Heap> {
    let limits = Limits::new(mtu, 1504);
    let need = layout(&limits);
    let arenas = Arenas {
        addresses4: vec![NO_CIDR4; need.addresses4],
        addresses6: vec![NO_CIDR6; need.addresses6],
        routes4: vec![NO_ROUTE4; need.routes4],
        routes6: vec![NO_ROUTE6; need.routes6],
        slots: vec![FREE; need.slots],
        reassembly: vec![0; need.reassembly_bytes],
        messages: vec![NO_MESSAGE; need.messages],
        message_bytes: vec![0; need.messages_bytes],
        path_mtu4: vec![fictionet_layer_ip::NO_PMTU4; need.path_mtu_entries.0],
        path_mtu6: vec![fictionet_layer_ip::NO_PMTU6; need.path_mtu_entries.1],
    };
    Ip::build(Config::new(mtu), &limits, arenas, &[], &[], &[], &[]).expect("a link IP runs on")
}

/// Whether a host joins and leaves the group: 224.0.0.0/4 without 224.0.0.1
/// (RFC 2236 section 6); ff00::/8 without ff02::1 and the scopes 0 and 1
/// (RFC 3810 section 6).
fn joins_and_leaves(v6: bool, group: u128) -> bool {
    if v6 {
        group >> 120 == 255
            && (group >> 112) % 16 >= 2
            && group != 0xff02_0000_0000_0000_0000_0000_0000_0001
    } else {
        group / (1 << 28) == 14 && group != 0xe000_0001
    }
}

/// Runs `calls` (a join or a leave, and the group) of one family against the
/// rule with `places` places and IPv6 from `least` octets on; the first call
/// that answers otherwise.
fn first_other_answer(
    mtu: usize,
    v6: bool,
    calls: &[(bool, u128)],
    places: usize,
    least: usize,
) -> Option<usize> {
    let mut ip = on_link(mtu);
    let mut joined: Vec<u128> = Vec::new();
    for (at, &(join, group)) in calls.iter().enumerate() {
        let held = joined.contains(&group);
        let refused = if join {
            !joins_and_leaves(v6, group) || (v6 && mtu < least) || (!held && joined.len() >= places)
        } else {
            !held
        };
        let answer = match (join, v6) {
            (true, false) => ip.host.join_group4(group as u32),
            (true, true) => ip.host.join_group6(group),
            (false, false) => ip.host.leave_group4(group as u32),
            (false, true) => ip.host.leave_group6(group),
        };
        if answer == refused {
            return Some(at);
        }
        if answer && join && !held {
            joined.push(group);
        }
        if answer && !join {
            joined.retain(|&g| g != group);
        }
    }
    None
}

/// Each group at the edge of the rule is joined twice and left twice; then
/// nine groups are joined, the eighth again, and one is left for the ninth.
fn calls(v6: bool) -> Vec<(bool, u128)> {
    let edges: Vec<u128> = if v6 {
        let scoped = |scope: u128, low: u128| (0xff00 + scope) << 112 | low;
        let mut edges = vec![0, 1, u128::MAX, (0xff00 << 112) - 1, 0xfe80 << 112];
        for scope in 0..16 {
            edges.extend([scoped(scope, 1), scoped(scope, 2)]);
        }
        edges.push(scoped(0xf2, 1));
        edges
    } else {
        vec![
            0,
            0xdfff_ffff,
            0xe000_0000,
            0xe000_0001,
            0xe000_0002,
            0xefff_ffff,
            0xf000_0000,
            0xffff_ffff,
        ]
    };
    let mut calls = Vec::new();
    for group in edges {
        calls.extend([(true, group), (true, group), (false, group), (false, group)]);
    }
    let nth = |n: u128| {
        if v6 {
            (0xff05 << 112) + n
        } else {
            0xefff_0000 + n
        }
    };
    calls.extend((1..=9).map(|n| (true, nth(n))));
    calls.extend([(true, nth(8)), (true, 0), (false, nth(9)), (false, nth(3))]);
    calls.extend([(true, nth(9)), (true, nth(3)), (false, nth(9))]);
    calls
}

#[test]
fn a_group_call_answers_false_only_for_the_reasons_of_the_rfc() {
    for mtu in [1279, 1280, 1500] {
        for v6 in [false, true] {
            assert_eq!(first_other_answer(mtu, v6, &calls(v6), 8, 1280), None);
        }
    }
    // The runs reach each edge: a rule that is one off there does not pass.
    for v6 in [false, true] {
        assert!(first_other_answer(1500, v6, &calls(v6), 7, 1280).is_some());
        assert!(first_other_answer(1500, v6, &calls(v6), 9, 1280).is_some());
    }
    assert!(first_other_answer(1279, true, &calls(true), 8, 1279).is_some());
    assert!(first_other_answer(1280, true, &calls(true), 8, 1281).is_some());
}

/// The broadcast address of the network of `c` (RFC 1122 section 3.2.1.3
/// (d)); a prefix of `none_from` or longer has none (31, RFC 3021).
fn broadcast_of(c: Cidr4, none_from: u8) -> Option<u64> {
    if c.prefix >= none_from {
        return None;
    }
    let size = 1_u64 << (32 - c.prefix);
    Some(u64::from(c.address) / size * size + (size - 1))
}

/// Whether no host may hold `c` in the list `all` (RFC 1122 section 3.2.1.3).
fn not_for_hosts4(all: &[Cidr4], c: Cidr4, none_from: u8) -> bool {
    let first = c.address / (1 << 24);
    c.prefix > 32
        || first == 0
        || first == 127
        || first >= 224
        || broadcast_of(c, none_from) == Some(u64::from(u32::MAX))
        || all
            .iter()
            .any(|&other| broadcast_of(other, none_from) == Some(u64::from(c.address)))
}

/// Whether no host may hold `c` (RFC 4291 sections 2.5.2, 2.5.3 and 2.7).
fn not_for_hosts6(c: Cidr6) -> bool {
    c.prefix > 128 || c.address <= 1 || c.address >> 120 == 255
}

#[test]
fn addrs_valid_refuses_the_addresses_no_host_may_hold_and_no_other() {
    let addresses = [
        0,
        1,
        0x00ff_ffff,
        0x0100_0000,
        0x0a00_0000,
        0x0a00_0001,
        0x0a00_0002,
        0x0a00_0003,
        0x0a00_00fe,
        0x0a00_00ff,
        0x0a00_01ff,
        0x0aff_ffff,
        0x7eff_ffff,
        0x7f00_0000,
        0x7fff_ffff,
        0x8000_0000,
        0xc000_0201,
        0xdfff_ffff,
        0xe000_0000,
        0xffff_fffe,
        0xffff_ffff,
    ];
    let prefixes = [0, 1, 2, 3, 4, 8, 23, 24, 29, 30, 31, 32, 33, 64, 255];
    let all: Vec<Cidr4> = addresses
        .iter()
        .flat_map(|&address| prefixes.map(|prefix| Cidr4 { address, prefix }))
        .collect();
    let (mut taken, mut refused, mut other_from_30, mut other_from_32) = (0, 0, 0, 0);
    let mut compare = |list: &[Cidr4]| {
        let answer = Ip::<Heap>::addrs_valid(list, &[]);
        let rule = |none_from| !list.iter().any(|&c| not_for_hosts4(list, c, none_from));
        assert_eq!(answer, rule(31), "{list:?}");
        other_from_30 += usize::from(answer != rule(30));
        other_from_32 += usize::from(answer != rule(32));
        if answer {
            taken += 1;
        } else {
            refused += 1;
        }
    };
    compare(&[]);
    for &a in &all {
        compare(&[a]);
        for &b in &all {
            compare(&[a, b]);
        }
    }
    assert!(taken > 0 && refused > 0);
    // The lists reach the edge: a rule that is one off there does not pass.
    assert!(other_from_30 > 0 && other_from_32 > 0);

    let good = Cidr4 {
        address: 0x0a00_0001,
        prefix: 24,
    };
    let broadcast = Cidr4 {
        address: 0x0a00_00ff,
        prefix: 32,
    };
    for address in [
        0,
        1,
        2,
        0xfe80 << 112 | 1,
        0x2001_0db8 << 96 | 1,
        (0xff00 << 112) - 1,
        0xff00 << 112,
        0xff02 << 112 | 1,
        u128::MAX,
    ] {
        for prefix in [0, 1, 64, 127, 128, 129, 255] {
            let c = Cidr6 { address, prefix };
            assert_eq!(
                Ip::<Heap>::addrs_valid(&[good], &[c]),
                !not_for_hosts6(c),
                "{c:?}"
            );
            assert!(!Ip::<Heap>::addrs_valid(&[good, broadcast], &[c]));
        }
    }
}
