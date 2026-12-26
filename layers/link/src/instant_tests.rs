//! Native check of `PullKeepsPlan` (driven stack): the stack's
//! `prepare_link` pulls the link's notices between the link's `prepare` and
//! the `emit` of the frame it planned, and each `pull` runs `pull_owed`
//! (the link's timers and its ARP-failure pass) again at the same instant.
//! Over random link histories (a third never drained, so the owed-up
//! ring fills), a copy of the link after `prepare` is pulled dry and
//! compared with the original: a `prepare` again at the same time answers
//! the same header and changes nothing, also after the pulls. Besides: the
//! pulls change only the owed-up ring and the ARP table (a second ARP
//! failure pass in a plan that is not an ARP request, which never reads
//! it), and the frame `emit` writes is the same.
//!
//! At the clock's end (`u64::MAX - 1`) a neighbour the plan's timers just
//! failed is held until that same instant, so the next pass of the timers
//! empties its row: `StackDriven.PullKeepsPlan` claims the plan settled from
//! the first pull on (`first`, `pulled`). The second test runs histories up
//! to the clock's end and checks that, with each fact its proof reads
//! (`plan_facts`) and what a quiet pass of the timers does.

#![allow(clippy::pedantic, clippy::nursery)]

extern crate std;

use std::format;
use std::string::String;
use std::vec;
use std::vec::Vec;

use fictionet_core::Address;
use fictionet_core::layer::{Layer, Pulled, Takes};
use fictionet_interface_frames::Wire;
use fictionet_interface_packets::{Address4Request, AddressRequest, Frame};

use crate::nd::Nd;
use crate::{Arenas, Arrays, Config, Link, Medium, NeighbourHint, Sources};

pub(crate) const OURS: [u8; 6] = [2, 0, 0, 0, 0, 1];
pub(crate) const ME4: u32 = 0x0a00_0001;
pub(crate) const ME6: u128 = 0xfe80_0000_0000_0000_0000_0000_0000_0001;
const ROUTER: u128 = 0xfe80_0000_0000_0000_0000_0000_0000_00fe;

pub(crate) fn sources(seed: u64) -> Sources {
    let mut nd = [3; 32];
    nd[..8].copy_from_slice(&seed.to_le_bytes());
    let mut dad = [6; 32];
    dad[..8].copy_from_slice(&seed.to_le_bytes());
    Sources {
        nd: fictionet_core::NdSource::new(nd),
        dad: fictionet_core::DadSource::new(dad),
    }
}

/// The link, field by field.
pub(crate) fn copy(l: &Link<Arrays>) -> Link<Arrays> {
    Link {
        medium: l.medium,
        receive_limit: l.receive_limit,
        device_mtu: l.device_mtu,
        address: l.address,
        addresses: l.addresses,
        addresses_len: l.addresses_len,
        ipv4_broadcasts: l.ipv4_broadcasts,
        broadcasts_capacity: l.broadcasts_capacity,
        broadcasts_len: l.broadcasts_len,
        neighbours: l.neighbours,
        neighbours_used: l.neighbours_used,
        neighbour_hint: NeighbourHint {
            at: l.neighbour_hint.at,
            address: l.neighbour_hint.address,
            link: l.neighbour_hint.link,
            until: l.neighbour_hint.until,
        },
        keep_ms: l.keep_ms,
        unreachable_ms: l.unreachable_ms,
        resolution_serial: l.resolution_serial,
        nd: Nd {
            own: l.nd.own,
            own_len: l.nd.own_len,
            cache: l.nd.cache,
            routers: l.nd.routers,
            base_reachable_ms: l.nd.base_reachable_ms,
            reachable_ms: l.nd.reachable_ms,
            retrans_ms: l.nd.retrans_ms,
            cur_hop_limit: l.nd.cur_hop_limit,
            link_mtu: l.nd.link_mtu,
            dad_transmits: l.nd.dad_transmits,
            solicitations: l.nd.solicitations,
            solicit_at: l.nd.solicit_at,
            random: l.nd.random.clone(),
            nonces: l.nd.nonces.clone(),
            generation: l.nd.generation,
            router_told: l.nd.router_told,
            router_next: l.nd.router_next,
            dests: l.nd.dests,
            enabled: l.nd.enabled,
            enabled_at: l.nd.enabled_at,
            rs_delay: l.nd.rs_delay,
            last_rs: l.nd.last_rs,
            ns_unheld: l.nd.ns_unheld,
            dest_next: l.nd.dest_next,
        },
        owed: l.owed,
        owed_start: l.owed_start,
        owed_len: l.owed_len,
        owed_up: l.owed_up,
        owed_up_start: l.owed_up_start,
        owed_up_len: l.owed_up_len,
        upward_notices: l.upward_notices,
        now: l.now,
        due: l.due,
        arp_due: l.arp_due,
        deferred: l.deferred,
        last_deferral: l.last_deferral,
        prior_deferral: l.prior_deferral,
    }
}

/// Every field but the owed-up ring, named, and the next octets of the
/// two random streams.
pub(crate) fn fields(l: &Link<Arrays>) -> Vec<(&'static str, String)> {
    let mut random = l.nd.random.clone();
    let mut nonces = l.nd.nonces.clone();
    let mut r = [0u8; 8];
    let mut n = [0u8; 8];
    random.fill(&mut r);
    nonces.fill(&mut n);
    vec![
        ("medium", format!("{:?}", l.medium)),
        ("receive_limit", format!("{}", l.receive_limit)),
        ("device_mtu", format!("{}", l.device_mtu)),
        (
            "addresses",
            format!("{:?} {}", l.addresses, l.addresses_len),
        ),
        (
            "broadcasts",
            format!(
                "{:?} {} {}",
                l.ipv4_broadcasts, l.broadcasts_capacity, l.broadcasts_len
            ),
        ),
        ("neighbours", format!("{:?}", l.neighbours)),
        ("neighbours_used", format!("{}", l.neighbours_used)),
        (
            "neighbour_hint",
            format!(
                "{} {} {} {:?}",
                l.neighbour_hint.at,
                l.neighbour_hint.address,
                l.neighbour_hint.until,
                l.neighbour_hint.link
            ),
        ),
        (
            "keep_unreachable",
            format!("{} {}", l.keep_ms, l.unreachable_ms),
        ),
        ("nd.own", format!("{:?} {}", l.nd.own, l.nd.own_len)),
        ("nd.cache", format!("{:?}", l.nd.cache)),
        ("nd.routers", format!("{:?}", l.nd.routers)),
        (
            "nd.vars",
            format!(
                "{} {} {} {} {} {}",
                l.nd.base_reachable_ms,
                l.nd.reachable_ms,
                l.nd.retrans_ms,
                l.nd.cur_hop_limit,
                l.nd.link_mtu,
                l.nd.dad_transmits
            ),
        ),
        (
            "nd.solicit",
            format!(
                "{} {} {:?} {:?}",
                l.nd.solicitations, l.nd.solicit_at, l.nd.last_rs, l.nd.ns_unheld
            ),
        ),
        ("nd.streams", format!("{r:?} {n:?}")),
        ("nd.generation", format!("{}", l.nd.generation)),
        ("nd.dests", format!("{:?} {}", l.nd.dests, l.nd.dest_next)),
        (
            "nd.enabled",
            format!("{:?} {} {}", l.nd.enabled, l.nd.enabled_at, l.nd.rs_delay),
        ),
        (
            "owed",
            format!("{:?} {} {}", l.owed, l.owed_start, l.owed_len),
        ),
        ("now", format!("{}", l.now)),
        ("due", format!("{}", l.due)),
        ("arp_due", format!("{}", l.arp_due)),
        ("deferred", format!("{:?}", l.deferred)),
        ("last_deferral", format!("{:?}", l.last_deferral)),
        ("prior_deferral", format!("{:?}", l.prior_deferral)),
    ]
}

pub(crate) fn differ(
    a: &[(&'static str, String)],
    b: &[(&'static str, String)],
) -> Vec<&'static str> {
    a.iter()
        .zip(b)
        .filter(|(x, y)| x.1 != y.1)
        .map(|(x, _)| x.0)
        .collect()
}

/// A deterministic generator (xorshift64*).
pub(crate) struct Rng(pub(crate) u64);
impl Rng {
    pub(crate) fn next(&mut self) -> u64 {
        self.0 ^= self.0 >> 12;
        self.0 ^= self.0 << 25;
        self.0 ^= self.0 >> 27;
        self.0.wrapping_mul(0x2545_f491_4f6c_dd1d)
    }
    pub(crate) fn below(&mut self, n: u64) -> u64 {
        self.next() % n
    }
}

fn checksum(source: u128, destination: u128, message: &[u8]) -> u16 {
    let mut bytes = Vec::new();
    bytes.extend_from_slice(&source.to_be_bytes());
    bytes.extend_from_slice(&destination.to_be_bytes());
    bytes.extend_from_slice(&(message.len() as u32).to_be_bytes());
    bytes.extend_from_slice(&[0, 0, 0, 58]);
    bytes.extend_from_slice(message);
    if bytes.len() % 2 == 1 {
        bytes.push(0);
    }
    let mut sum: u32 = 0;
    for pair in bytes.chunks(2) {
        sum += u32::from(u16::from_be_bytes([pair[0], pair[1]]));
    }
    while sum > 0xffff {
        sum = (sum & 0xffff) + (sum >> 16);
    }
    !(sum as u16)
}

pub(crate) fn icmp6(
    to: [u8; 6],
    from: [u8; 6],
    source: u128,
    destination: u128,
    message: &[u8],
) -> Vec<u8> {
    let mut m = message.to_vec();
    let sum = checksum(source, destination, &m);
    m[2..4].copy_from_slice(&sum.to_be_bytes());
    let mut f = Vec::new();
    f.extend_from_slice(&to);
    f.extend_from_slice(&from);
    f.extend_from_slice(&0x86ddu16.to_be_bytes());
    f.extend_from_slice(&[0x60, 0, 0, 0]);
    f.extend_from_slice(&(m.len() as u16).to_be_bytes());
    f.extend_from_slice(&[58, 255]);
    f.extend_from_slice(&source.to_be_bytes());
    f.extend_from_slice(&destination.to_be_bytes());
    f.extend_from_slice(&m);
    f
}

pub(crate) fn peer_mac(k: u8) -> [u8; 6] {
    [2, 0, 0, 0, 1, k]
}

pub(crate) fn peer6(k: u8) -> u128 {
    0xfe80_0000_0000_0000_0000_0000_0000_0100 | u128::from(k)
}

fn arp(op: u16, k: u8) -> Vec<u8> {
    let to = if op == 1 { [0xff; 6] } else { OURS };
    let mut f = Vec::new();
    f.extend_from_slice(&to);
    f.extend_from_slice(&peer_mac(k));
    f.extend_from_slice(&0x0806u16.to_be_bytes());
    f.extend_from_slice(&[0, 1, 8, 0, 6, 4]);
    f.extend_from_slice(&op.to_be_bytes());
    f.extend_from_slice(&peer_mac(k));
    f.extend_from_slice(&(0x0a00_0000 | u32::from(k)).to_be_bytes());
    f.extend_from_slice(&if op == 1 { [0; 6] } else { OURS });
    f.extend_from_slice(&ME4.to_be_bytes());
    f.resize(60, 0);
    f
}

/// A frame from the wire: ARP from a peer, or a Neighbor Solicitation,
/// Advertisement or Router Advertisement.
pub(crate) fn frame(rng: &mut Rng) -> Vec<u8> {
    let k = 2 + rng.below(10) as u8;
    match rng.below(6) {
        0 => arp(2, k),
        1 => arp(1, k),
        2 => {
            let mut m = vec![135, 0, 0, 0, 0, 0, 0, 0];
            m.extend_from_slice(&ME6.to_be_bytes());
            m.extend_from_slice(&[1, 1]);
            m.extend_from_slice(&peer_mac(k));
            icmp6(OURS, peer_mac(k), peer6(k), ME6, &m)
        }
        3 | 4 => {
            let flags = 0x60 | if rng.below(4) == 0 { 0x80 } else { 0 };
            let solicited = rng.below(3) != 0;
            let mut m = vec![
                136,
                0,
                0,
                0,
                if solicited { flags } else { flags & 0xa0 },
                0,
                0,
                0,
            ];
            m.extend_from_slice(&peer6(k).to_be_bytes());
            if rng.below(3) != 0 {
                m.extend_from_slice(&[2, 1]);
                m.extend_from_slice(&peer_mac(k));
            }
            icmp6(OURS, peer_mac(k), peer6(k), ME6, &m)
        }
        _ => {
            let lifetime: u16 = [0, 3, 1800][rng.below(3) as usize];
            let mut m = vec![134, 0, 0, 0, 64, 0];
            m.extend_from_slice(&lifetime.to_be_bytes());
            m.extend_from_slice(&[0, 0, 0x0b, 0xb8, 0, 0, 0x03, 0xe8]);
            m.extend_from_slice(&[1, 1]);
            m.extend_from_slice(&peer_mac(0xfe));
            let all: u128 = 0xff02_0000_0000_0000_0000_0000_0000_0001;
            icmp6([0x33, 0x33, 0, 0, 0, 1], peer_mac(0xfe), ROUTER, all, &m)
        }
    }
}

pub(crate) fn hop(rng: &mut Rng) -> Frame<u32> {
    let k = 2 + rng.below(20) as u8;
    let next_hop = if rng.below(2) == 0 {
        Address::v4(0x0a00_0000 | u32::from(k))
    } else {
        Address::v6(peer6(k))
    };
    Frame {
        next_hop,
        bytes: 40,
        tos: 0,
    }
}

#[derive(Default)]
struct Seen {
    plans: usize,
    pulled: usize,
    changed: usize,
    frames_differ: usize,
    after_differ: usize,
    kinds: std::collections::BTreeMap<String, usize>,
    full: usize,
    unsettled: usize,
    unsettled_pulled: usize,
    moved_else: usize,
}

/// One planned frame: a copy pulled dry at `now`, compared with the link.
fn check(l: &mut Link<Arrays>, now: u64, seen: &mut Seen, drain: bool) -> bool {
    let Some(hd) = l.prepare(now) else {
        return false;
    };
    seen.plans += 1;
    let mut pulled = copy(l);
    let mut pulls = 0;
    if pulled.owed_up_len > 0 {
        while let Pulled::Up(_) = pulled.pull(now) {
            pulls += 1;
        }
    }
    if pulls > 0 {
        seen.pulled += 1;
    }
    let l_owed = l.owed_len;
    let before = fields(l);
    let full = |x: &Link<Arrays>| {
        let mut f = fields(x);
        f.push((
            "owed_up",
            format!("{:?} {} {}", x.owed_up, x.owed_up_start, x.owed_up_len),
        ));
        f
    };
    {
        let mut again = copy(l);
        let h2 = again.prepare(now);
        let same = h2.map(|h| (h.len, h.least)) == Some((hd.len, hd.least));
        let fixed = differ(&full(l), &full(&again));
        seen.unsettled += usize::from(!same || !fixed.is_empty());
        let mut again2 = copy(&pulled);
        let h3 = again2.prepare(now);
        let same2 = h3.map(|h| (h.len, h.least)) == Some((hd.len, hd.least));
        let fixed2 = differ(&full(&pulled), &full(&again2));
        seen.unsettled_pulled += usize::from(!same2 || !fixed2.is_empty());
    }
    let mid = fields(&pulled);
    let moved = differ(&before, &mid);
    let changed = !moved.is_empty();
    let mut direct = vec![0u8; hd.len];
    let mut late = vec![0u8; hd.len];
    l.emit(now, &mut direct);
    pulled.emit(now, &mut late);
    let frames_differ = direct != late;
    let after = differ(&fields(l), &fields(&pulled));
    let after_differ = !after.is_empty();
    if changed || frames_differ || after_differ {
        let kind = if direct[12..14] == [8, 6] {
            "arp"
        } else {
            "nd"
        };
        let request = kind == "arp" && direct[21] == 1;
        *seen
            .kinds
            .entry(format!(
                "moved {moved:?} after {after:?} frame {kind} request {request} owed {}",
                l_owed
            ))
            .or_insert(0) += 1;
        if seen.changed < 3 {
            for ((name, x), (_, y)) in before.iter().zip(&mid) {
                if x != y {
                    std::println!("  {name}\n    before {x}\n    pulled {y}");
                }
            }
        }
    }
    seen.changed += usize::from(changed);
    seen.moved_else += usize::from(moved.iter().any(|m| *m != "neighbours"));
    seen.frames_differ += usize::from(frames_differ);
    seen.after_differ += usize::from(after_differ);
    if drain {
        while let Pulled::Up(_) = l.pull(now) {}
    }
    true
}

#[test]
fn a_second_pass_at_the_plans_instant_changes_nothing_emit_reads() {
    let mut seen = Seen::default();
    for seed in 1..=120u64 {
        let mut rng = Rng(seed.wrapping_mul(0x9e37_79b9_7f4a_7c15) | 1);
        let config = Config {
            upward_notices: if seed % 2 == 0 {
                1
            } else {
                Config::DEFAULT.upward_notices
            },
            ..Config::DEFAULT
        };
        let mut l = Link::new(
            &config,
            Arenas::arrays(),
            Medium::Ethernet,
            OURS,
            sources(seed),
            crate::MTU,
        )
        .unwrap();
        l.address4(Address4Request::Install(ME4));
        if rng.below(2) == 0 {
            l.request(
                0,
                AddressRequest::Install {
                    address: ME6,
                    anycast: false,
                    preferred_lifetime: None,
                    valid_lifetime: None,
                },
            );
        }
        let mut now = 0u64;
        for _ in 0..600 {
            now += [0, 0, 1, 7, 100, 333, 999, 1000, 1001, 3000][rng.below(10) as usize]
                + rng.below(3) * rng.below(700);
            for _ in 0..rng.below(4) {
                match rng.below(3) {
                    0 => l.want(now, &hop(&mut rng)),
                    _ => {
                        let f = frame(&mut rng);
                        let _ = l.arrive(now, Wire { bytes: &f });
                    }
                }
            }
            let drain = seed % 3 != 0 && rng.below(4) == 0;
            for _ in 0..12 {
                if !check(&mut l, now, &mut seen, drain) {
                    break;
                }
            }
            seen.full += usize::from(l.owed_up_len >= 30);
            if drain {
                while let Pulled::Up(_) = l.pull(now) {}
            }
        }
    }
    for (k, n) in &seen.kinds {
        std::println!("{n} x {k}");
    }
    std::println!(
        "steps with 30 or more owed up {}, plans {}, with notices pulled before the emit {}, link changed by the pulls {}, frames differ {}, link after emit differs {}",
        seen.full,
        seen.plans,
        seen.pulled,
        seen.changed,
        seen.frames_differ,
        seen.after_differ
    );
    assert!(
        seen.pulled > 0,
        "the runs pull notices between plans and emits"
    );
    assert_eq!(
        seen.frames_differ, 0,
        "the frame planned is the frame written"
    );
    assert_eq!(
        seen.moved_else, 0,
        "the pulls change only the owed-up ring and the ARP table"
    );
    assert_eq!(
        seen.unsettled, 0,
        "prepare again answers the same and changes nothing"
    );
    assert_eq!(seen.unsettled_pulled, 0, "after the pulls too");
}

/// What the proof of `PullKeepsPlan` reads of a link at its clock, by name
/// of the fact that fails: the timers settled (`TimersAlmost`), and calm
/// too (`TimersCalm`) when `calm`; no queued anycast advertisement late;
/// no spent resolution when `arp`; a ready ND frame has its timer due.
pub(crate) fn plan_facts(l: &Link<Arrays>, calm: bool, arp: bool) -> Vec<&'static str> {
    use crate::nd::{OwnState, Reach, Solicit};
    let mut bad = Vec::new();
    let now = u128::from(l.now);
    let retrans = u128::from(l.nd.retrans_ms);
    if l.now >= l.due {
        for o in &l.nd.own[..l.nd.own_len] {
            if matches!(o.state, OwnState::Tentative)
                && o.dad.sent == 1
                && now >= u128::from(o.last) + retrans
            {
                bad.push("own");
            }
        }
        for n in l.nd.cache.iter().filter(|n| n.address != 0) {
            if n.failed {
                if calm && l.now >= n.deadline {
                    bad.push("failed");
                }
            } else if matches!(n.want_ns, Solicit::Nothing) {
                let since = u128::from(n.since);
                let quiet = match n.entry.reach {
                    Reach::Reachable => now < since + u128::from(l.nd.reachable_ms),
                    Reach::Delay => now < since + 5000,
                    Reach::Incomplete | Reach::Probe => now < since + retrans,
                    Reach::Stale => true,
                };
                if !quiet {
                    bad.push("live row");
                }
            }
            if l.nd.assigned_source() == 0
                && !matches!(n.want_ns, Solicit::Nothing)
                && !l.nd.has_tentative()
                && l.now >= l.ns_ready_at(n.ns_spaced_from)
            {
                bad.push("want");
            }
        }
        for r in l.nd.routers.iter().filter(|r| r.address != 0) {
            if now >= u128::from(r.since) + u128::from(r.lifetime_ms) {
                bad.push("router");
            }
        }
        // RFC 4861 section 6.3.7: the first solicitation waits the drawn
        // delay.
        let early = l.nd.solicitations == 0
            && l.nd.solicit_at != u64::MAX
            && u128::from(l.nd.solicit_at)
                < u128::from(l.nd.enabled_at) + u128::from(l.nd.rs_delay);
        if early {
            bad.push("solicit");
        }
        if l.next_due() != l.due {
            bad.push("due");
        }
    }
    for k in 0..l.owed_len {
        if let crate::Owed::Nd(out) = l.owed[crate::ring_at(l.owed_start, k, l.owed.len())]
            && let crate::When::At(t) = out.anycast_at
            && now >= u128::from(t) + 1001
        {
            bad.push("anycast");
        }
    }
    if arp
        && l.neighbours.iter().any(|n| {
            matches!(n.kept, crate::Kept::Unresolved)
                && n.sent == 3
                && crate::spaced(n.asked, l.now)
        })
    {
        bad.push("spent");
    }
    if l.nd_ready_len(l.now) > 0 && l.next_due() > l.now {
        bad.push("ready");
    }
    bad
}

#[test]
fn the_plan_is_settled_from_the_first_pull_up_to_the_clocks_end() {
    let mut bad: std::collections::BTreeMap<String, usize> = std::collections::BTreeMap::new();
    let (mut plans, mut at_end, mut pulls) = (0, 0, 0);
    for start in [0, u64::MAX - 200_000] {
        for seed in 1..=120u64 {
            let mut rng = Rng(seed.wrapping_mul(0x9e37_79b9_7f4a_7c15) | 1);
            let config = Config {
                upward_notices: if seed % 2 == 0 {
                    1
                } else {
                    Config::DEFAULT.upward_notices
                },
                ..Config::DEFAULT
            };
            let mut l = Link::new(
                &config,
                Arenas::arrays(),
                Medium::Ethernet,
                OURS,
                sources(seed),
                crate::MTU,
            )
            .unwrap();
            l.address4(Address4Request::Install(ME4));
            if rng.below(2) == 0 {
                l.request(
                    0,
                    AddressRequest::Install {
                        address: ME6,
                        anycast: false,
                        preferred_lifetime: None,
                        valid_lifetime: None,
                    },
                );
            }
            let mut now = start;
            for _ in 0..600 {
                now = now.saturating_add(
                    [0, 0, 1, 7, 100, 333, 999, 1000, 1001, 3000][rng.below(10) as usize]
                        + rng.below(3) * rng.below(700),
                );
                for _ in 0..rng.below(4) {
                    if rng.below(3) == 0 {
                        l.want(now, &hop(&mut rng));
                    } else {
                        let f = frame(&mut rng);
                        let _ = l.arrive(now, Wire { bytes: &f });
                    }
                }
                let drain = seed % 3 != 0 && rng.below(4) == 0;
                for _ in 0..12 {
                    let Some(hd) = l.prepare(now) else {
                        break;
                    };
                    plans += 1;
                    at_end += usize::from(l.now == u64::MAX - 1);
                    let arp = l.owed_len == 0 && (l.now < l.due || l.nd_ready_len(l.now) == 0);
                    let mut note = |what: &str, fails: Vec<&'static str>| {
                        for f in fails {
                            *bad.entry(format!("{what} {f}")).or_default() += 1;
                        }
                    };
                    note("planned", plan_facts(&l, false, arp));
                    if l.now >= l.due {
                        let mut pass = copy(&l);
                        pass.timers(l.now);
                        for (a, b) in l.nd.cache.iter().zip(pass.nd.cache.iter()) {
                            let due = a.address != 0 && a.failed && a.deadline <= l.now;
                            let kept = !due && format!("{a:?}") == format!("{b:?}");
                            if !kept && !(due && b.address == 0) {
                                note("quiet pass", vec!["row"]);
                            }
                        }
                    }
                    let mut pulled = copy(&l);
                    loop {
                        let p = pulled.pull(now);
                        pulls += 1;
                        note("pulled", plan_facts(&pulled, true, arp));
                        let mut again = copy(&pulled);
                        let h = again.prepare(now);
                        let up = |x: &Link<Arrays>| (x.owed_up_start, x.owed_up_len);
                        if h.map(|h| h.len) != Some(hd.len)
                            || !differ(&fields(&pulled), &fields(&again)).is_empty()
                            || up(&pulled) != up(&again)
                        {
                            note("pulled", vec!["unsettled"]);
                        }
                        if !matches!(p, Pulled::Up(_)) {
                            break;
                        }
                    }
                    let mut out = vec![0u8; hd.len];
                    l.emit(now, &mut out);
                    if drain {
                        while let Pulled::Up(_) = l.pull(now) {}
                    }
                }
                if drain {
                    while let Pulled::Up(_) = l.pull(now) {}
                }
            }
        }
    }
    std::println!("plans {plans} ({at_end} at the clock's end), pulls {pulls}, failures {bad:?}");
    assert!(at_end > 0, "the runs reach the clock's end");
    assert!(bad.is_empty(), "{bad:?}");
}

#[test]
fn resolved_ethernet_prepare_matches_layer_header_state() {
    use crate::{Announced, Insert, SendTo};

    let first = 0x0a00_0002;
    let second = 0x0a00_0003;
    let first_mac = [2, 0, 0, 0, 0, 2];
    let second_mac = [2, 0, 0, 0, 0, 3];
    let mut fast = Link::new(
        &Config::DEFAULT,
        Arenas::arrays(),
        Medium::Ethernet,
        OURS,
        sources(1),
        crate::MTU,
    )
    .unwrap();
    fast.address4(Address4Request::Install(ME4));
    fast.learn(first, first_mac, 0, Insert::Yes, Announced::No);
    fast.learn(second, second_mac, 0, Insert::Yes, Announced::No);
    let mut joined = copy(&fast);
    let request = Frame {
        next_hop: Address::v4(first),
        bytes: 64,
        tos: 0,
    };
    let SendTo::Now(mac) = fast.send_to(&request) else {
        panic!("the first peer is resolved");
    };
    assert_eq!(mac, first_mac);
    assert!(matches!(
        Layer::header(&mut joined, &request),
        fictionet_core::layer::Sending::Now(_)
    ));
    let fast_prepared = fast.neighbour_hint.address;
    let joined_prepared = joined.neighbour_hint.address;
    let mut fast_frame = [0u8; 78];
    let mut joined_frame = [0u8; 78];
    fast.wrap_resolved(0, &request, mac, &mut fast_frame);
    Layer::wrap(&mut joined, 0, &request, &mut joined_frame);
    assert_eq!(fast_frame, joined_frame);
    assert_eq!(fields(&fast), fields(&joined));
    assert_eq!(
        fast_prepared, joined_prepared,
        "neighbor hint after prepare"
    );
}

#[test]
fn a_later_resolution_of_the_same_neighbour_has_its_own_failure() {
    use crate::discovery::Confirmed;
    use crate::nd::{Event, IsRouter, NO_ACTIONS, na_update, nud_step};
    use fictionet_interface_packets::ToIp;

    let mut link = Link::new(
        &Config::DEFAULT,
        Arenas::arrays(),
        Medium::Ethernet,
        OURS,
        sources(1),
        crate::MTU,
    )
    .unwrap();
    let request = Frame {
        next_hop: Address::v6(ROUTER),
        bytes: 64,
        tos: 0,
    };
    let (incomplete, solicit) = nud_step(None, Event::Send(IsRouter::No));
    link.apply6(0, ROUTER, incomplete, solicit, Confirmed::No);
    let first = link.resolving_v6(&request).expect("the first resolution");

    let (reachable, send) = na_update(true, true, true, Some([2, 0, 0, 0, 0, 2]), incomplete);
    link.apply6(1, ROUTER, reachable, send, Confirmed::Yes);
    assert_eq!(link.resolving_v6(&request), None);
    link.apply6(2, ROUTER, None, NO_ACTIONS, Confirmed::No);
    link.apply6(3, ROUTER, incomplete, solicit, Confirmed::No);
    let second = link.resolving_v6(&request).expect("the second resolution");
    assert_ne!(first, second);

    let (failed, unreachable) = nud_step(incomplete, Event::RetransTimeout(3));
    link.apply6(4, ROUTER, failed, unreachable, Confirmed::No);
    let Pulled::Up(ToIp::Unreachable(notice)) = link.pull(4) else {
        panic!("the second resolution failed");
    };
    assert_eq!(notice.next_hop, request.next_hop);
    assert_eq!(notice.resolution, second);
}

#[test]
fn resolution_token_exhaustion_refuses_new_episodes() {
    use fictionet_interface_datagrams::SendRefusal;

    let mut link = Link::new(
        &Config::DEFAULT,
        Arenas::arrays(),
        Medium::Ethernet,
        OURS,
        sources(1),
        crate::MTU,
    )
    .unwrap();
    link.nd.dad_transmits = 0;
    link.request(
        0,
        AddressRequest::Install {
            address: ME6,
            anycast: false,
            preferred_lifetime: None,
            valid_lifetime: None,
        },
    );
    let request = |next_hop| Frame {
        next_hop: Address::v6(next_hop),
        bytes: 64,
        tos: 0,
    };
    let last = request(ROUTER);
    let another = request(ROUTER + 1);

    link.resolution_serial = u64::MAX - 1;
    assert_eq!(link.send_to(&last), crate::SendTo::Later);
    link.want(0, &last);
    assert_eq!(link.send_to(&last), crate::SendTo::Later);
    assert_eq!(
        link.send_to(&another),
        crate::SendTo::Never(SendRefusal::LocalNetwork)
    );
    link.want(0, &another);
    assert_eq!(link.resolving_v6(&another), None);
    assert_eq!(link.resolving_v6(&last), Some(u64::MAX - 1));
    assert_eq!(link.resolution_serial, u64::MAX);
}
