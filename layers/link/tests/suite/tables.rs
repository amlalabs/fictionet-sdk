//! What teaching an ARP pair and asking for an IPv6 address leave of the link's tables, after random calls:
//! `Link.Calls.TaughtRule` and `Link.Calls.RequestRule` of `rfc-form`.
#![allow(missing_docs, clippy::pedantic, clippy::nursery)]

use fictionet_core::layer::{Layer, Takes};
use fictionet_interface_frames::Wire;
use fictionet_interface_packets::{AddressReport, AddressRequest, Frame};
use fictionet_layer_link::nd::OwnState;
use fictionet_layer_link::{
    Announced, Arenas, Arrays, Config, Insert, Kept, Link, Medium, Neighbour, Origin, OwedUp, When,
};

type Net = Link<Arrays>;
type Mac = [u8; 6];

struct Draw(u64);

impl Draw {
    fn below(&mut self, n: u64) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0 % n
    }
}

fn made(medium: Medium, mtu: u32, seed: u64) -> Net {
    Link::new(
        &Config::DEFAULT,
        Arenas::arrays(),
        medium,
        [2, 0, 0, 0, 0, 1],
        super::link_sources(seed),
        mtu,
    )
    .expect("the default layout")
}

fn rows(l: &Net) -> Vec<Neighbour> {
    l.neighbours().to_vec()
}

/// The pairs in date at `t`, with the time of their last update.
fn table(l: &Net, t: u64) -> Vec<(u32, Mac, u64)> {
    let held = |n: &Neighbour| n.kept == Kept::Resolved && t < n.until;
    let rows = l.neighbours();
    let live = rows.iter().filter(|n| held(n));
    live.map(|n| (n.address, n.link, n.updated)).collect()
}

/// The addresses a request went for, with its time.
fn asked(l: &Net) -> Vec<(u32, u64)> {
    let rows = l.neighbours();
    let at = |n: &Neighbour| match n.asked {
        When::At(at) => Some((n.address, at)),
        When::Never => None,
    };
    rows.iter().filter_map(at).collect()
}

/// `Link.Arp.learned` with Linux's lock of a second.
fn learned(before: &[(u32, Mac, u64)], a: u32, mac: Mac, t: u64) -> Vec<(u32, Mac, u64)> {
    let mut after = before.to_vec();
    if !before.iter().any(|x| x.0 == a) {
        after.push((a, mac, t));
    }
    for x in &mut after {
        if x.0 == a && (x.1 == mac || x.2 + 1000 <= t) {
            *x = (a, mac, t);
        }
    }
    after
}

/// No request went for the address of `n` within the last second.
fn spaced(n: &Neighbour, t: u64) -> bool {
    match n.asked {
        When::At(at) => at + 1000 <= t,
        When::Never => true,
    }
}

/// A place for `a`: its own, one never used, or one that holds nothing the link still needs.
fn has_room(l: &Net, a: u32, t: u64) -> bool {
    rows(l).iter().any(|n| {
        (n.kept != Kept::Empty && n.address == a)
            || (n.kept == Kept::Empty && n.until == 0)
            || (n.kept != Kept::Unresolved && n.until <= t && spaced(n, t))
    })
}

/// The pairs in date at `t` that a peer made and that no request went for within the last second.
fn give_way(l: &Net, t: u64) -> Vec<(u32, Mac, u64)> {
    let gives = |n: &&Neighbour| {
        n.kept == Kept::Resolved && t < n.until && n.origin == Origin::Peer && spaced(n, t)
    };
    let rows = rows(l);
    let live = rows.iter().filter(gives);
    live.map(|n| (n.address, n.link, n.updated)).collect()
}

fn arp_from(a: u32, mac: Mac, op: u8) -> Vec<u8> {
    let ours = [2, 0, 0, 0, 0, 1];
    let mut f = [&ours[..], &mac, &[8, 6, 0, 1, 8, 0, 6, 4, 0, op], &mac].concat();
    f.extend(a.to_be_bytes());
    f.extend(ours);
    f.extend([10, 0, 0, 1]);
    f.resize(60, 0);
    f
}

#[test]
fn a_taught_pair_is_merged_as_rfc_826_says() {
    let mut seen = [0; 10];
    for seed in 1..400 {
        let mut d = Draw(seed);
        let mut l = made(Medium::Ethernet, 1500, seed);
        l.addresses[0] = 0x0a00_0001;
        l.addresses_len = 1;
        let mut groups: Vec<u32> = vec![];
        let mut t = 0;
        for _ in 0..400 {
            t += [0, 1, 400, 999, 1000, 3000, 30_000][d.below(7) as usize];
            let a = match d.below(12) {
                0 => 0xe000_0001,
                1 => u32::MAX,
                n => 0x0a00_0000 + n as u32 + 2 * d.below(6) as u32,
            };
            let mac = [2, 0, 0, 0, 1, d.below(3) as u8];
            match d.below(6) {
                0 => {
                    // Now and then lookups for more addresses than the
                    // table has places, each with its request written.
                    let others = if d.below(4) == 0 { 10 } else { 0 };
                    l.advance(t);
                    for a in [a].into_iter().chain(0x0a00_0010..0x0a00_0010 + others) {
                        let hop = Frame {
                            next_hop: fictionet_core::Address::v4(a),
                            bytes: 40,
                            tos: 0,
                        };
                        l.want(t, &hop);
                        if let Some(h) = l.prepare(t) {
                            let mut out = vec![0; h.len];
                            l.emit(t, &mut out);
                        }
                    }
                }
                1 => {
                    let op = 1 + d.below(2) as u8;
                    let _ = l.arrive(
                        t,
                        Wire {
                            bytes: &arp_from(a, mac, op),
                        },
                    );
                }
                2 if d.below(4) == 0 => {
                    groups = (0..d.below(3))
                        .map(|k| 0x0a00_0007 + 4 * k as u32)
                        .collect();
                    l.set_ipv4_broadcasts(&groups);
                }
                _ => {
                    assert!(l.now <= t);
                    let (before, old) = (l.clone(), table(&l, t));
                    let flag = l.learn(a, mac, t, Insert::Yes, Announced::No);
                    let new = table(&l, t);
                    for x in asked(&before) {
                        assert!(
                            x.1 + 1000 <= t || asked(&l).contains(&x),
                            "forgot {x:?} at {t}"
                        );
                    }
                    for later in [t, t + 1, t + 59_999, t + 60_000, t + 90_000] {
                        let then = table(&l, later);
                        for x in &then {
                            assert!(x.0 == a || table(&before, later).contains(x));
                        }
                        if new.contains(&(a, mac, t)) {
                            assert_eq!(then.contains(&(a, mac, t)), later < t + 60_000);
                        }
                    }
                    for b in (0x0a00_0000..0x0a00_0020).chain([a]) {
                        let found = l.lookup(b, t);
                        let held: Vec<_> = new.iter().filter(|x| x.0 == b).map(|x| x.1).collect();
                        assert_eq!(found.into_iter().collect::<Vec<_>>(), held);
                    }
                    if a >> 28 == 14 || a == u32::MAX || groups.contains(&a) {
                        assert_eq!(old, new);
                        seen[0] += 1;
                        continue;
                    }
                    assert_eq!(flag, old.iter().any(|x| x.0 == a));
                    let want = learned(&old, a, mac, t);
                    assert!(new.iter().all(|x| want.contains(x)));
                    let lost = want.iter().filter(|&x| !new.contains(x));
                    let lost: Vec<_> = lost.collect();
                    let failed_slot = before
                        .neighbours()
                        .iter()
                        .position(|n| n.address == a && n.kept == Kept::Empty && t < n.until);
                    let room = has_room(&before, a, t);
                    let give = give_way(&before, t);
                    if let Some(slot) = failed_slot {
                        let row = &l.neighbours()[slot];
                        assert_eq!(row.kept, Kept::Resolved);
                        assert_eq!((row.address, row.link, row.updated), (a, mac, t));
                        assert!(lost.is_empty(), "lost {lost:?} recovering {a:#010x} at {t}");
                        let position = before.neighbours()[..slot]
                            .iter()
                            .filter(|n| n.kept == Kept::Resolved && t < n.until)
                            .count();
                        let mut expected = old.clone();
                        expected.insert(position, (a, mac, t));
                        assert_eq!(new, expected);
                        seen[9] += 1;
                    } else if room {
                        assert!(lost.is_empty(), "lost {lost:?} at {t}");
                    } else if let Some(oldest) = give.iter().map(|x| x.2).min() {
                        assert!(lost.len() == 1 && give.contains(lost[0]));
                        assert_eq!(lost[0].2, oldest);
                        seen[8] += usize::from(rows(&before).iter().any(|n| {
                            n.origin == Origin::Ours
                                && old.contains(&(n.address, n.link, n.updated))
                                && spaced(n, t)
                                && n.updated < oldest
                        }));
                    } else {
                        assert_eq!(lost, [&(a, mac, t)]);
                    }
                    seen[1] += usize::from(!flag && room);
                    seen[2] += usize::from(flag && want == old);
                    seen[3] += usize::from(flag && want != old);
                    seen[4] += usize::from(lost.iter().any(|x| x.0 != a));
                    seen[5] += usize::from(lost.iter().any(|x| x.0 == a));
                    seen[6] += usize::from(asked(&before).iter().any(|x| t < x.1 + 1000));
                    seen[7] += usize::from(!room);
                }
            }
        }
    }
    println!(
        "group, added, locked, merged, another lost, not taken, asked within 1 s, full, an older one of ours stayed, recovered own failed row: {seen:?}"
    );
    assert!(seen.iter().all(|&n| n > 20));
}

type OwnRow = (u128, bool, bool, u32);

/// The interface's addresses: anycast, assigned, solicitations sent. A duplicate is none of them.
fn own(l: &Net) -> Vec<OwnRow> {
    let held = l.nd.own[..l.nd.own_len].iter();
    let held = held.filter(|o| o.state != OwnState::Duplicate);
    let row = |o: &fictionet_layer_link::nd::Own| {
        let assigned = o.state == OwnState::Assigned;
        (
            o.address,
            o.anycast,
            assigned,
            if assigned { 0 } else { o.dad.sent },
        )
    };
    held.map(row).collect()
}

fn reports(l: &Net) -> Vec<AddressReport> {
    let at = |k| l.owed_up[(l.owed_up_start + k) % l.owed_up.len()];
    let report = |k| match at(k) {
        OwedUp::Address(r) => Some(r),
        _ => None,
    };
    (0..l.owed_up_len).filter_map(report).collect()
}

#[test]
fn a_request_for_an_address_does_what_rfc_4862_says() {
    let mut seen = [0; 8];
    for seed in 1..600 {
        let mut d = Draw(seed);
        let medium = if seed % 3 == 0 {
            Medium::Ip
        } else {
            Medium::Ethernet
        };
        let mtu = if seed % 7 == 0 { 1279 } else { 1280 };
        let mut l = made(medium, mtu, seed);
        let mut t = 0;
        for _ in 0..120 {
            t += [0, 1, 500, 1000, 5000][d.below(5) as usize];
            let address = match d.below(12) {
                0 => 0,
                1 => 1,
                2 => 0xff02 << 112 | 5,
                n => 0xfd00 << 112 | n as u128,
            };
            let anycast = d.below(3) == 0;
            match d.below(5) {
                0 => {
                    if let Some(h) = l.prepare(t) {
                        let mut out = vec![0; h.len];
                        l.emit(t, &mut out);
                    }
                }
                1 if d.below(2) == 0 => {
                    let _ = l.pull(t);
                }
                k => {
                    let valid_lifetime = (d.below(10) == 0).then_some(9);
                    let withdraw = k == 2;
                    let request = if withdraw {
                        AddressRequest::Withdraw(address)
                    } else {
                        AddressRequest::Install {
                            address,
                            anycast,
                            preferred_lifetime: None,
                            valid_lifetime,
                        }
                    };
                    let old = l.clone();
                    let held = &old.nd.own[..old.nd.own_len];
                    let others = held.iter().filter(|o| o.address != address).count();
                    l.request(t, request);
                    let mut want: Vec<_> = own(&old);
                    let mut told = reports(&old);
                    let fits = mtu >= 1280 && valid_lifetime.is_none() && others < 4;
                    let one = address > 1 && address >> 120 != 0xff;
                    if withdraw {
                        want.retain(|o| o.0 != address);
                        seen[0] += 1;
                    } else if fits && one {
                        want.retain(|o| o.0 != address);
                        let tested = matches!(medium, Medium::Ethernet) && !anycast;
                        want.push((address, anycast, !tested, 0));
                        if !tested {
                            told.push(AddressReport::Assigned(address));
                        }
                        seen[1 + usize::from(tested)] += 1;
                        seen[3] += usize::from(!tested && old.owed_up_len >= 16);
                    } else {
                        seen[4] += usize::from(!one);
                        seen[5] += usize::from(others >= 4);
                        seen[6] += usize::from(mtu < 1280);
                        seen[7] += usize::from(valid_lifetime.is_some());
                    }
                    assert_eq!(own(&l), want);
                    if old.owed_up_len >= 16 {
                        told = reports(&old);
                    }
                    assert_eq!(reports(&l), told);
                }
            }
        }
    }
    println!(
        "withdrawn, assigned, tested, queue full, no address, full, short MTU, lifetime: {seen:?}"
    );
    assert!(seen.iter().all(|&n| n > 20));
}
