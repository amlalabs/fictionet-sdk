//! Native check of the count the proof uses: the notices the link hands up at
//! one time come to an end, also when frames are sent between the pulls.
//! `notices_due` counts the notices queued and those the link may still queue
//! at its clock: for each timer that ran out, and for each place that another
//! address may take from an unanswered lookup. Over random link histories (up
//! to the clock's end, a third never drained, set up anew now and then), no call of the sending side
//! raises the count, and each `pull` that hands a notice up lowers it. A
//! `prepare` that offers no frame while nothing is owed up leaves a later wake,
//! also while the layer below holds a frame back; and while nothing is owed at
//! all, the wake is not before the timers.

#![allow(clippy::pedantic, clippy::nursery)]

use std::alloc::Global;
use std::collections::BTreeMap;
use std::format;
use std::string::String;
use std::vec;
use std::vec::Vec;

use fictionet_core::Address;
use fictionet_core::layer::{Layer, Pulled, Sending, Takes};
use fictionet_interface_datagrams::SendRefusal;
use fictionet_interface_frames::Wire;
use fictionet_interface_packets::{Address4Request, AddressRequest, Frame};

use crate::nd::{DELAY_FIRST_PROBE_TIME_MS, Neighbour6, OwnState, Reach, Solicit};
use crate::tests::instant::{ME4, ME6, OURS, Rng, frame, peer_mac, peer6};
use crate::tests::suite::{icmp6, link_sources};
use crate::{ARP_ATTEMPTS, Announced, Config, Insert, Kept, Link, Medium, OwnedLink, RETRY_MS};

pub(super) fn notices_left(l: &Link<OwnedLink<Global>>) -> usize {
    let pending_router = l.upward_notices != 0
        && l.owed_up_len >= l.upward_notices
        && l.nd.default_router() != l.nd.router_told;
    l.owed_up_len + usize::from(pending_router)
}

/// What the place of `n` may still give at the clock: 2 when it is free or
/// its lookup failed. Else 4 when its timer ran out or it wants a solicitation
/// that no address is there to send from, 1 when the link address
/// is known, and 1 when `n` is no listed router.
fn place_left(l: &Link<OwnedLink<Global>>, n: &Neighbour6) -> usize {
    if (n.address == 0) | n.failed {
        return 2;
    }
    let lasts = match n.entry.reach {
        Reach::Reachable => l.nd.reachable_ms,
        Reach::Delay => DELAY_FIRST_PROBE_TIME_MS,
        Reach::Incomplete | Reach::Probe => l.nd.retrans_ms,
        Reach::Stale => u64::MAX,
    };
    let known = !matches!(n.entry.reach, Reach::Incomplete);
    let taken = usize::from(known) + usize::from(!l.nd.is_router(n.address));
    let unsendable = !matches!(n.want_ns, Solicit::Nothing) & (l.nd.assigned_source() == 0);
    4 * usize::from(unsendable | crate::elapsed(l.now, n.since, lasts)) + taken
}

/// The notices the link may still queue at its clock and those it holds.
fn notices_due(l: &Link<OwnedLink<Global>>) -> usize {
    let tests = l.nd.own[..l.nd.own_len]
        .iter()
        .filter(|o| matches!(o.state, OwnState::Tentative))
        .count();
    let routers =
        l.nd.routers
            .iter()
            .filter(|r| (r.address != 0) & crate::elapsed(l.now, r.since, r.lifetime_ms))
            .count();
    let requests = l
        .neighbours
        .iter()
        .filter(|n| {
            matches!(n.kept, Kept::Unresolved)
                & (n.sent == ARP_ATTEMPTS)
                & crate::when_elapsed(n.asked, l.now, RETRY_MS)
        })
        .count();
    let places: usize = l.nd.cache.iter().map(|n| place_left(l, n)).sum();
    l.owed_up_len
        + usize::from(l.nd.default_router() != l.nd.router_told)
        + tests
        + 3 * routers
        + requests
        + places
}

#[derive(Default)]
struct Seen {
    calls: BTreeMap<&'static str, usize>,
    evictions: usize,
    at_end: usize,
    longest: usize,
    /// The rests by the link they are of: bare IP or not, IPv6 disabled or not.
    rests: BTreeMap<(bool, bool), usize>,
    held: usize,
    waits: usize,
    bad: BTreeMap<String, usize>,
}

/// `notices_due` at the clock a call at `now` moves the link to.
fn notices_due_at(l: &Link<OwnedLink<Global>>, now: u64) -> usize {
    let mut at = l.clone();
    at.advance(now);
    notices_due(&at)
}

/// Makes one call and compares the count at `now` before and after it.
/// Answers how much it fell.
fn counted<R>(
    l: &mut Link<OwnedLink<Global>>,
    now: u64,
    what: &'static str,
    seen: &mut Seen,
    call: impl FnOnce(&mut Link<OwnedLink<Global>>) -> R,
) -> (usize, R) {
    let (before, queued) = (notices_due_at(l, now), l.owed_up_len);
    let answer = call(l);
    let after = notices_due_at(l, now);
    *seen.calls.entry(what).or_default() += 1;
    seen.at_end += usize::from(l.now >= u64::MAX - 1);
    seen.evictions += usize::from((what == "want") & (l.owed_up_len > queued));
    if after > before {
        let raised = format!("{what} raised the count by {}", after - before);
        *seen.bad.entry(raised).or_default() += 1;
    }
    (before.saturating_sub(after), answer)
}

/// Pulls `l` dry at `now`; each pull that hands a notice up lowers the count.
fn pull_dry(l: &mut Link<OwnedLink<Global>>, now: u64, seen: &mut Seen) {
    let mut pulls = 0;
    loop {
        let (fell, up) = counted(l, now, "pull", seen, |l| {
            matches!(l.pull(now), Pulled::Up(_))
        });
        if !up {
            break;
        }
        pulls += 1;
        if fell == 0 {
            let kept = String::from("a pull kept the count");
            *seen.bad.entry(kept).or_default() += 1;
        }
        assert!(pulls <= 200, "no end");
    }
    seen.longest = seen.longest.max(pulls);
}

/// A Router Advertisement of one of three routers.
fn advertised(rng: &mut Rng) -> Vec<u8> {
    let k = 2 + rng.below(3) as u8;
    let lifetime = [0u16, 1, 1800][rng.below(3) as usize];
    let mut m = vec![134, 0, 0, 0, 64, 0];
    m.extend_from_slice(&lifetime.to_be_bytes());
    m.extend_from_slice(&[0, 0, 0x0b, 0xb8, 0, 0, 0x03, 0xe8]);
    if rng.below(2) == 0 {
        m.extend_from_slice(&[1, 1]);
        m.extend_from_slice(&peer_mac(k));
    }
    let all: u128 = 0xff02_0000_0000_0000_0000_0000_0000_0001;
    icmp6(
        [0x33, 0x33, 0, 0, 0, 1],
        peer_mac(k),
        peer6(k),
        all,
        255,
        &m,
    )
}

/// A datagram to one of 20 hosts, most of them silent.
fn request(rng: &mut Rng) -> Frame<u32> {
    let k = 2 + rng.below(20) as u8;
    Frame {
        next_hop: if rng.below(4) == 0 {
            Address::v4(0x0a00_0000 | u32::from(k))
        } else {
            Address::v6(peer6(k))
        },
        bytes: 40,
        tos: 0,
    }
}

/// One of the calls that set the link up, made between two sending loops.
fn configure(l: &mut Link<OwnedLink<Global>>, now: u64, rng: &mut Rng, seen: &mut Seen) {
    *seen.calls.entry("set up").or_default() += 1;
    let k = 2 + rng.below(4) as u8;
    let address4 = 0x0a00_0000 | u32::from(k);
    match rng.below(8) {
        0 => l.address4(Address4Request::Install(address4)),
        1 => l.address4(Address4Request::Withdraw(ME4)),
        2 => l.address4(Address4Request::Install(ME4)),
        3 => l.set_ipv4_broadcasts(&[address4]),
        4 => {
            l.set_hardware_addr((l.medium == Medium::Ethernet).then_some([2, 0, 0, 0, 1, k]));
        }
        5 => {
            let clock = l.now;
            l.learn(address4, peer_mac(k), clock, Insert::Yes, Announced::No);
        }
        6 => l.request(now, AddressRequest::Withdraw(ME6)),
        _ => l.request(
            now,
            AddressRequest::Install {
                address: ME6 + u128::from(rng.below(2)),
                anycast: rng.below(4) == 0,
                preferred_lifetime: None,
                valid_lifetime: (rng.below(2) == 0).then_some(1),
            },
        ),
    }
}

/// With nothing owed, the wake is after each time both timers are after.
fn wake_waits(l: &Link<OwnedLink<Global>>, seen: &mut Seen) {
    let first = l.due.min(l.arp_due).min(u64::MAX - 1);
    if (l.owed_len > 0) | (l.owed_up_len > 0) | (first == 0) {
        return;
    }
    seen.waits += 1;
    if l.wake() < first {
        let early = String::from("a wake before the timers");
        *seen.bad.entry(early).or_default() += 1;
    }
}

/// The calls a sending loop makes at one time, in a random order.
fn send(l: &mut Link<OwnedLink<Global>>, now: u64, rng: &mut Rng, seen: &mut Seen) {
    for _ in 0..24 {
        wake_waits(l, seen);
        match rng.below(6) {
            0 => pull_dry(l, now, seen),
            1 => {
                counted(l, now, "unblocked", seen, |l| l.unblocked());
            }
            2 | 3 => {
                let wanted = request(rng);
                let (_, header) = counted(l, now, "header", seen, |l| l.header(&wanted));
                if let (Sending::Now(header), true) = (header, rng.below(3) != 0) {
                    let mut out = vec![0x20u8; header.len + 40];
                    counted(l, now, "wrap", seen, |l| l.wrap(now, &wanted, &mut out));
                } else if rng.below(2) == 0 {
                    counted(l, now, "want", seen, |l| l.want(now, &wanted));
                } else {
                    counted(l, now, "want", seen, |l| {
                        let _ = l.want_retry(now, &wanted);
                    });
                }
            }
            _ => {
                let (_, Some(header)) = counted(l, now, "prepare", seen, |l| l.prepare(now)) else {
                    if (l.owed_up_len == 0) & (now < u64::MAX / 2) {
                        let link = (l.medium == Medium::Ip, l.ipv6_disabled());
                        *seen.rests.entry(link).or_default() += 1;
                        seen.held += usize::from(l.deferred_now());
                        if l.wake() <= now {
                            let early =
                                String::from("a prepare without a frame left a wake of now");
                            *seen.bad.entry(early).or_default() += 1;
                        }
                    }
                    continue;
                };
                match rng.below(5) {
                    0 => {
                        counted(l, now, "unsent", seen, |l| {
                            l.unsent(now, SendRefusal::NoRoute);
                        });
                    }
                    1 => {
                        counted(l, now, "deferred", seen, |l| l.deferred(now));
                    }
                    _ => {
                        let mut out = vec![0u8; header.len];
                        counted(l, now, "emit", seen, |l| l.emit(now, &mut out));
                    }
                }
            }
        }
    }
}

#[test]
fn the_notices_of_one_time_come_to_an_end_while_frames_go() {
    let mut seen = Seen::default();
    let links = [
        (Medium::Ethernet, crate::MTU),
        (Medium::Ethernet, 1279),
        (Medium::Ip, crate::MTU),
    ];
    for start in [0, u64::MAX - 200_000] {
        for seed in 1..=720u64 {
            let (medium, mtu) = links[(seed / 3 % 3) as usize];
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
                super::suite::arenas(),
                medium,
                OURS,
                link_sources(seed),
                mtu,
            )
            .unwrap();
            l.address4(Address4Request::Install(ME4));
            if rng.below(4) != 0 {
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
                if rng.below(3) == 0 {
                    let bytes = if rng.below(4) == 0 {
                        advertised(&mut rng)
                    } else {
                        frame(&mut rng)
                    };
                    let _ = l.arrive(now, Wire { bytes: &bytes });
                }
                if rng.below(4) == 0 {
                    configure(&mut l, now, &mut rng, &mut seen);
                }
                // A call time: the link's own, one before it, or later.
                let at = match rng.below(4) {
                    0 => now.saturating_sub(rng.below(2000)),
                    1 => now.saturating_add(rng.below(5000)),
                    _ => now,
                };
                if seed % 3 != 0 {
                    pull_dry(&mut l, at, &mut seen);
                }
                send(&mut l, at, &mut rng, &mut seen);
            }
        }
    }
    std::println!(
        "calls {:?}, {} at the clock's end, {} lookups queued a notice, longest {}, rests {:?}, {} of them held, {} waits, failures {:?}",
        seen.calls,
        seen.at_end,
        seen.evictions,
        seen.longest,
        seen.rests,
        seen.held,
        seen.waits,
        seen.bad
    );
    assert!(seen.at_end > 0, "the runs reach the clock's end");
    assert!(seen.evictions > 0, "lookups take places of others");
    assert!(seen.rests.len() >= links.len(), "each link rests");
    assert!(seen.held > 0, "some rests hold a frame back");
    assert!(seen.bad.is_empty(), "{:?}", seen.bad);
}
