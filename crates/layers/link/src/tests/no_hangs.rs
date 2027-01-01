//! Native check of the measures a `link_no_hangs` proof would use
//! (`Machines.Calls.NoHangs`), over random Ethernet link
//! histories up to the clock's end: the calls `NoHangs` counts at one time
//! (`prepare` then `emit`, `unsent` or `deferred`; `pull`; the rest poll),
//! driven at random until the link rests.
//!
//! The measures, at the clock a call at `now` moves the link to:
//! * `potential`: what is left to do with no input, by its count, not by
//!   what is ready now (at the clock's end a deadline saturates to the same
//!   instant): per Neighbor Cache row (failed 1; `Incomplete` or `Probe`
//!   `2 + 2 * (3 - sent)`; `Delay` 9; `Reachable` 1; `Stale` 0), per
//!   tentative address its DAD solicitations left and 6, the Router
//!   Solicitations left and 1 while one is timed, 1 per live router, per
//!   unresolved ARP row its requests left and 2;
//! * `work = 1000 * potential + 10 * notices_left + 10 * owed_len +
//!   2 * ready DAD solicitations + [no deferral at the clock]`;
//! * `rank = 4 * potential + 2 * [arp_due stale] + [due stale]`.
//!
//! And the measures the Lean proof uses, built on what the link's
//! `MeetsRfc.progress` proof already has:
//! * `proof_rank = 4 * (coreWakeRank + ARP requests left) +
//!   2 * [arp_due < min(next_arp, u64::MAX - 1)] + [due < next_due]`: no silent move and no
//!   rest of a due link raises it, and a quiet due rest with a later finite
//!   wake lowers it;
//! * the work, in order: `burst` (`linkBurst * 2^67 + dadRetryRank`),
//!   which `emit` and `unsent` lower and nothing raises; whether the layer
//!   below deferred at the clock, which `deferred` sets; then `pullsLeft`,
//!   which a pull that hands up lowers (`LinkDriven.pullsLeft_lowers`).
//! * the silent measure, `tight_measure` (`LinkNoHangs.tightMeasure`):
//!   what the link can still offer at the call's clock, which every
//!   `unsent` lowers; at most 63, so at most 64 silent moves at one time.
//!
//! The second test calls the link at the times it asks to be woken with a
//! layer below that takes every frame, so the quiet due rests
//! `NoHangs.wakes` is about are many.

#![allow(clippy::pedantic, clippy::nursery)]

use std::alloc::Global;
use std::collections::BTreeMap;
use std::format;
use std::string::String;
use std::vec;

use fictionet_core::layer::{Layer, Pulled, Takes};
use fictionet_interface_datagrams::SendRefusal;
use fictionet_interface_frames::Wire;
use fictionet_interface_packets::{Address4Request, AddressRequest};

use crate::nd::{OwnState, Reach};
use crate::tests::instant::{ME4, ME6, OURS, Rng, frame, hop};
use crate::tests::suite::link_sources;
use crate::{Config, Link, Medium, OwnedLink, When};

fn at_clock(l: &Link<OwnedLink<Global>>, now: u64) -> Link<OwnedLink<Global>> {
    let mut a = l.clone();
    a.advance(now);
    a
}

fn potential(l: &Link<OwnedLink<Global>>) -> u64 {
    let mut p = 0u64;
    for n in l.nd.cache.iter().filter(|n| n.address != 0) {
        let sent = u64::from(n.sent.min(3));
        p += if n.failed {
            1
        } else {
            match n.entry.reach {
                Reach::Incomplete | Reach::Probe => {
                    2 + 2 * (3 - sent) + u64::from(matches!(n.want_ns, crate::nd::Solicit::Nothing))
                }
                Reach::Delay => 9,
                Reach::Reachable => 1,
                Reach::Stale => 0,
            }
        };
    }
    let transmits = u64::from(l.nd.dad_transmits);
    for o in &l.nd.own[..l.nd.own_len] {
        if matches!(o.state, OwnState::Tentative) {
            p += transmits.saturating_sub(u64::from(o.dad.sent)) + 6;
        }
    }
    if l.nd.solicit_at != u64::MAX {
        p += u64::from(crate::nd::MAX_RTR_SOLICITATIONS.saturating_sub(l.nd.solicitations)) + 1;
    }
    p += l.nd.routers.iter().filter(|r| r.address != 0).count() as u64;
    for n in l.neighbours.iter() {
        if crate::pending(n.kept) {
            p += 3u64.saturating_sub(u64::from(n.sent)) + 2;
        }
    }
    p
}

fn ready_dad(l: &Link<OwnedLink<Global>>) -> u64 {
    let transmits = u32::from(l.nd.dad_transmits);
    l.nd.own[..l.nd.own_len]
        .iter()
        .filter(|o| {
            let spaced = (o.dad.sent == 0) | crate::elapsed(l.now, o.last, l.nd.retrans_ms);
            matches!(o.state, OwnState::Tentative)
                && o.dad.sent < transmits
                && spaced
                && crate::when_elapsed(o.refused, l.now, l.nd.retrans_ms)
        })
        .count() as u64
}

fn work(l: &Link<OwnedLink<Global>>, now: u64) -> u64 {
    let a = at_clock(l, now);
    let deferred_now = matches!(a.deferred, When::At(t) if t == a.now);
    1000 * potential(&a)
        + 10 * crate::tests::pulls_end::notices_left(&a) as u64
        + 10 * a.owed_len as u64
        + 2 * ready_dad(&a)
        + u64::from(!deferred_now)
}

fn rank(l: &Link<OwnedLink<Global>>) -> u64 {
    // `request_header` stores `u64::MAX - 1` for "never" when every place is
    // held at the clock's end, so a waiting datagram still has a poll due:
    // that one deadline is not stale. Nothing hangs on it: it is after every
    // call `NoHangs` counts (those before `u64::MAX / 2`).
    let kept_at_the_end = l.now >= u64::MAX - 1
        && l.arp_due == u64::MAX - 1
        && l.next_arp() == u64::MAX
        && l.free_place(l.now) == l.neighbours.len();
    4 * potential(l)
        + 2 * u64::from(l.arp_due != l.next_arp() && !kept_at_the_end)
        + u64::from(l.due != l.next_due())
}

/// `LinkLayerWakeProgress.coreWakeRank`: 10 while a Router Solicitation
/// is timed, 10 per live router, 10 per tentative address, each Neighbor
/// Cache row's `cacheSlotWeight`, 100 per Neighbor Discovery message owed.
fn core_wake_rank(l: &Link<OwnedLink<Global>>) -> u128 {
    let mut r = 0u128;
    if l.nd.solicit_at != u64::MAX {
        r += 10;
    }
    r += 10 * l.nd.routers.iter().filter(|r| r.address != 0).count() as u128;
    r += 10
        * l.nd.own[..l.nd.own_len]
            .iter()
            .filter(|o| matches!(o.state, OwnState::Tentative))
            .count() as u128;
    for n in l.nd.cache.iter().filter(|n| n.address != 0) {
        r += if n.failed {
            1
        } else {
            match n.entry.reach {
                Reach::Reachable => 60,
                Reach::Delay => 40,
                Reach::Incomplete | Reach::Probe => {
                    4 * 4u128.saturating_sub(u128::from(n.sent))
                        + u128::from(matches!(n.want_ns, crate::nd::Solicit::Nothing)) * 2
                }
                Reach::Stale => 0,
            }
        };
    }
    let size = l.owed.len();
    for k in 0..l.owed_len {
        if matches!(
            l.owed[crate::ring_at(l.owed_start, k, size)],
            crate::Owed::Nd(_)
        ) {
            r += 100;
        }
    }
    r
}

/// The rank `link_no_hangs` uses, built on the measures the link's
/// `MeetsRfc.progress` proof already has: `4 * (coreWakeRank + ARP
/// requests left) + 2 * [arp_due < min(next_arp, u64::MAX - 1)] + [due <
/// next_due]`. The ARP flag reads `next_arp` short of the never-deadline,
/// as `request_header` stores it at the clock's end with every place held
/// (`witness_rest_at_the_clocks_end_called_early`).
fn proof_rank(l: &Link<OwnedLink<Global>>) -> u128 {
    4 * (core_wake_rank(l) + asks_left(l))
        + 2 * u128::from(l.arp_due < l.next_arp().min(u64::MAX - 1))
        + u128::from(l.due < l.next_due())
}

/// The requests left to each lookup, and one more until it fails.
fn asks_left(l: &Link<OwnedLink<Global>>) -> u128 {
    l.neighbours
        .iter()
        .filter(|n| crate::pending(n.kept))
        .map(|n| 4 - u128::from(n.sent))
        .sum()
}

/// `linkBurst * 2^67 + dadRetryRank`, the burst `MeetsRfc.progress` proves
/// `emit` and `unsent` lower: `linkBurst = coreWakeRank + owed_len +
/// tentative addresses with no solicitation sent + Router Solicitations
/// left + ARP requests left`; `dadRetryRank` the tentative addresses with
/// none sent, `2^64` if none refused, else `2^64 - 1 - t` for the last
/// refusal at `t`.
fn burst(l: &Link<OwnedLink<Global>>) -> u128 {
    let own = &l.nd.own[..l.nd.own_len];
    let tentative = |o: &&crate::nd::Own| matches!(o.state, OwnState::Tentative);
    let retry: u128 = own
        .iter()
        .filter(tentative)
        .filter(|o| o.dad.sent == 0)
        .map(|o| match o.refused {
            When::Never => 1u128 << 64,
            When::At(t) => (1u128 << 64) - 1 - u128::from(t),
        })
        .sum();
    (link_burst(l) << 67) + retry
}

/// `LinkLayerWakeProgress.linkBurst`.
fn link_burst(l: &Link<OwnedLink<Global>>) -> u128 {
    let own = &l.nd.own[..l.nd.own_len];
    let tentative = |o: &&crate::nd::Own| matches!(o.state, OwnState::Tentative);
    let unsent = own
        .iter()
        .filter(tentative)
        .filter(|o| o.dad.sent == 0)
        .count() as u128;
    let rs = if l.nd.solicit_at == u64::MAX {
        0
    } else {
        3u128.saturating_sub(u128::from(l.nd.solicitations))
    };
    let arp: u128 = l
        .neighbours
        .iter()
        .filter(|n| crate::pending(n.kept) && matches!(n.want, crate::Want::Yes))
        .map(|n| 3u128.saturating_sub(u128::from(n.sent)))
        .sum();
    core_wake_rank(l) + l.owed_len as u128 + unsent + rs + arp
}

/// Whether the layer below deferred a frame at the clock a call at `now`
/// moves the link to.
fn deferred_at_clock(l: &Link<OwnedLink<Global>>, now: u64) -> bool {
    let a = at_clock(l, now);
    matches!(a.deferred, When::At(t) if t == a.now)
}

/// What the helpers of `LinkNoHangs.rank_wake` read of a link before a
/// rest.
struct RestFacts {
    now: u64,
    owed_len: usize,
    owed_up_len: usize,
    arp_due: u64,
    due: u64,
    next_arp: u64,
    deferred_now: bool,
    arps: usize,
}

impl RestFacts {
    fn of(l: &Link<OwnedLink<Global>>) -> Self {
        RestFacts {
            now: l.now,
            owed_len: l.owed_len,
            owed_up_len: l.owed_up_len,
            arp_due: l.arp_due,
            due: l.due,
            next_arp: l.next_arp(),
            deferred_now: matches!(l.deferred, When::At(t) if t == l.now),
            arps: owed_arps(l),
        }
    }
}

/// The ARP replies in the ring of frames owed (`owedArps`).
fn owed_arps(l: &Link<OwnedLink<Global>>) -> usize {
    let size = l.owed.len();
    (0..l.owed_len)
        .filter(|&k| {
            matches!(
                l.owed[crate::ring_at(l.owed_start, k, size)],
                crate::Owed::Arp(_)
            )
        })
        .count()
}

/// The helper statements of `LinkNoHangs.rank_wake`, at a rest from a due
/// link (`pre`) at `now`: nothing was owed up; the wake came for a frame
/// owed, the ARP deadline or the ND deadline by `now`; a deferral at the
/// clock means the clock was before `now`; the rest keeps the ARP replies
/// owed and leaves no frame owed; an ARP deadline by `now` was stale
/// (`arp_due < min(next_arp, u64::MAX - 1)`).
fn rank_wake_helpers(
    pre: &RestFacts,
    l: &Link<OwnedLink<Global>>,
    now: u64,
    seen: &mut Seen,
    checked: bool,
) {
    let checked = checked && now < u64::MAX / 2;
    if pre.owed_up_len != 0 {
        note(
            seen,
            checked,
            String::from("rank_wake: a due rest started owing up"),
        );
    }
    if !(pre.owed_len > 0 || pre.arp_due <= now || pre.due <= now) {
        note(
            seen,
            checked,
            String::from("rank_wake: a due link with no reason"),
        );
    }
    if pre.deferred_now && pre.now >= now {
        note(
            seen,
            checked,
            String::from("rank_wake: a deferral at a clock not before now"),
        );
    }
    if owed_arps(l) != pre.arps {
        note(
            seen,
            checked,
            String::from("rank_wake: a rest changed the ARP replies owed"),
        );
    }
    if l.owed_len != 0 {
        note(
            seen,
            checked,
            String::from("rank_wake: a rest left a frame owed"),
        );
    }
    if pre.arp_due <= now && pre.arp_due >= pre.next_arp.min(u64::MAX - 1) {
        note(
            seen,
            checked,
            String::from("rank_wake: an ARP deadline by now not stale"),
        );
    }
}

#[derive(PartialEq, Eq, Clone, Copy, Debug)]
enum Move {
    Emitted,
    Up,
    Unsent,
    Deferred,
    Taken,
    Rested,
}

#[derive(Default)]
struct Seen {
    moves: u64,
    worst_silent: u64,
    /// Quiet due rests with a later finite wake: the end of a run of
    /// pulls that took, from a state whose wake had come.
    quiet_rests: u64,
    /// The due states such a rest's rank was checked against.
    quiet_starts: u64,
    /// Of the quiet due rests: those where the potential fell, else where
    /// only the stale ARP or the stale ND deadline was put right.
    fell_potential: u64,
    fell_arp: u64,
    fell_due: u64,
    at_end: u64,
    bad: BTreeMap<String, u64>,
}

impl Seen {
    fn note(&mut self, what: String) {
        *self.bad.entry(what).or_default() += 1;
    }
}

fn note(seen: &mut Seen, checked: bool, what: String) {
    if checked {
        seen.note(what);
    }
}

/// The moves at `now` until the link rests, the layer below answering at
/// random.
/// With `takes_all` the layer below takes every frame offered (no
/// `unsent`, no `deferred`), so every run is quiet.
fn settle(
    l: &mut Link<OwnedLink<Global>>,
    now: u64,
    rng: &mut Rng,
    seen: &mut Seen,
    takes_all: bool,
) {
    // `NoHangs` counts the calls before `u64::MAX / 2`; later ones only
    // move the history on.
    let checked = now < u64::MAX / 2;
    // The due states since the last move that was not a pull that took
    // (the starts of a `Quiet` run to the rest): their least rank and
    // potential, and how many.
    let mut starts: Option<(u64, u64, u64, u64)> = None;
    let mark = |l: &Link<OwnedLink<Global>>, starts: &mut Option<(u64, u64, u64, u64)>| {
        if l.wake() <= now {
            let (r, p) = (rank(l), potential(l));
            // The start of least rank, its potential and stale flags.
            *starts = Some(match *starts {
                Some((r0, p0, f0, n)) if r0 <= r => (r0, p0, f0, n + 1),
                Some((_, _, _, n)) => (r, p, r - 4 * p, n + 1),
                None => (r, p, r - 4 * p, 1),
            });
        }
    };
    mark(l, &mut starts);
    let mut proof_starts: Option<u128> = None;
    let proof_mark = |l: &Link<OwnedLink<Global>>, ps: &mut Option<u128>| {
        if l.wake() <= now {
            let r = proof_rank(l);
            *ps = Some(ps.map_or(r, |p| p.min(r)));
        }
    };
    proof_mark(l, &mut proof_starts);
    let mut silent = 0u64;
    seen.at_end += u64::from(checked && l.now >= u64::MAX - 1);
    loop {
        seen.moves += 1;
        if seen.moves.is_multiple_of(10_000_000) {
            seen.note(String::from("many moves"));
        }
        let (before, rank_before, due_here) = (work(l, now), rank(l), l.wake() <= now);
        let (burst_before, deferred_before, proof_rank_before) =
            (burst(l), deferred_at_clock(l, now), proof_rank(l));
        let measure_before = tight_measure(l, now);
        let pre = RestFacts::of(l);
        let m = if let Some(h) = l.prepare(now) {
            match if takes_all { 2 } else { rng.below(4) } {
                0 => {
                    l.unsent(now, SendRefusal::NoRoute);
                    Move::Unsent
                }
                1 => {
                    l.deferred(now);
                    Move::Deferred
                }
                _ => {
                    let mut out = vec![0u8; h.len];
                    l.emit(now, &mut out);
                    Move::Emitted
                }
            }
        } else {
            match l.pull(now) {
                Pulled::Nothing => Move::Rested,
                Pulled::Taken => Move::Taken,
                Pulled::Up(_) => Move::Up,
            }
        };
        if m == Move::Rested {
            let w = l.wake();
            if w <= now {
                note(
                    seen,
                    checked,
                    format!("a poll that found nothing left wake {w} at {now}"),
                );
                break;
            }
            if due_here && rank(l) > rank_before {
                note(seen, checked, String::from("a due rest raised the rank"));
            }
            if due_here {
                rank_wake_helpers(&pre, l, now, seen, checked);
            }
            if due_here && proof_rank(l) > proof_rank_before {
                note(
                    seen,
                    checked,
                    String::from("a due rest raised the proof rank"),
                );
            }
            if let (Some(r0), true) = (proof_starts, w != u64::MAX)
                && proof_rank(l) >= r0
            {
                note(
                    seen,
                    checked,
                    format!(
                        "due, quiet, rested at {w} with proof rank {} from {r0}",
                        proof_rank(l)
                    ),
                );
            }
            if let (Some((rank0, p0, flags0, n)), true) = (starts, w != u64::MAX) {
                if checked {
                    seen.quiet_rests += 1;
                    seen.quiet_starts += n;
                    let (r, p) = (rank(l), potential(l));
                    if p < p0 {
                        seen.fell_potential += 1;
                    } else if (flags0 & 2 != 0) && ((r - 4 * p) & 2 == 0) {
                        seen.fell_arp += 1;
                    } else {
                        seen.fell_due += 1;
                    }
                }
                if rank(l) >= rank0 {
                    note(
                        seen,
                        checked,
                        format!(
                            "due, quiet, rested at {w} with rank {} from {rank0}",
                            rank(l)
                        ),
                    );
                }
            }
            break;
        }
        // The proof's work: `burst` first, then the deferral at the clock,
        // then (for a record handed up) `pullsLeft`, which
        // `LinkDriven.pullsLeft_lowers` proves falls.
        let (b, d) = (burst(l), deferred_at_clock(l, now));
        let falls = match m {
            Move::Emitted | Move::Unsent => b < burst_before,
            Move::Up => b <= burst_before && d == deferred_before,
            Move::Deferred => b < burst_before || (b == burst_before && !deferred_before && d),
            Move::Taken | Move::Rested => true,
        };
        if !falls {
            note(
                seen,
                checked,
                format!("the proof's work did not fall ({m:?})"),
            );
        }
        if m == Move::Unsent && tight_measure(l, now) >= measure_before {
            note(
                seen,
                checked,
                String::from("an unsent kept the tight measure"),
            );
        }
        if deferred_before && matches!(m, Move::Unsent | Move::Deferred | Move::Emitted) {
            note(
                seen,
                checked,
                String::from("prepare offered a frame after a deferral at the clock"),
            );
        }
        if work(l, now) >= before {
            note(
                seen,
                checked,
                format!(
                    "a move kept work ({}) at {}",
                    match m {
                        Move::Emitted => "emitted",
                        Move::Up => "handed up",
                        Move::Unsent => "unsent",
                        Move::Deferred => "deferred",
                        _ => "taken",
                    },
                    if l.now >= u64::MAX - 1 {
                        "the clock's end"
                    } else {
                        "a time"
                    }
                ),
            );
        }
        if m != Move::Taken {
            starts = None;
            proof_starts = None;
        }
        mark(l, &mut starts);
        proof_mark(l, &mut proof_starts);
        if matches!(m, Move::Emitted | Move::Up) {
            silent = 0;
        } else {
            silent += 1;
            if due_here && rank(l) > rank_before {
                note(
                    seen,
                    checked,
                    String::from("a due silent move raised the rank"),
                );
            }
            if due_here && proof_rank(l) > proof_rank_before {
                note(
                    seen,
                    checked,
                    String::from("a due silent move raised the proof rank"),
                );
            }
        }
        if checked {
            seen.worst_silent = seen.worst_silent.max(silent);
        }
        if silent > 10_000 {
            seen.note(String::from("no end of silent moves"));
            break;
        }
    }
}

#[test]
fn every_move_at_one_time_lowers_the_link_measures() {
    let mut seen = Seen::default();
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
                super::suite::arenas(),
                Medium::Ethernet,
                OURS,
                link_sources(seed),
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
                if rng.below(6) == 0 {
                    l.unblocked();
                }
                // A call time: the link's own, before it, or a small one (a
                // link at the clock's end called before `u64::MAX / 2`).
                let at = match rng.below(5) {
                    0 => now.saturating_sub(rng.below(2000)),
                    1 => rng.below(1 << 20),
                    _ => now,
                };
                settle(&mut l, at, &mut rng, &mut seen, false);
            }
        }
    }
    report(&seen);
    assert!(seen.at_end > 0, "the runs reach the clock's end");
    assert!(seen.bad.is_empty(), "{:?}", seen.bad);
}

fn report(seen: &Seen) {
    std::println!(
        "moves {}, worst silent run {}, quiet due rests {} (from {} due starts; potential fell {}, ARP deadline put right {}, ND deadline put right {}), settles at the clock's end {}, failures {:?}",
        seen.moves,
        seen.worst_silent,
        seen.quiet_rests,
        seen.quiet_starts,
        seen.fell_potential,
        seen.fell_arp,
        seen.fell_due,
        seen.at_end,
        seen.bad
    );
}

/// The quiet due rests `NoHangs.wakes` is about: the link is called at the
/// time it asked to be woken, with something due, and the layer below
/// takes every frame offered. Addresses are installed and withdrawn (DAD,
/// Router Solicitations), hops wanted (ARP, NUD), frames arrive (routers,
/// advertisements), from 0 and near the clock's end; a third of the
/// settles answer at random first, so deferrals and refusals are left
/// behind for the quiet settles that follow.
#[test]
fn quiet_due_rests_lower_the_link_rank() {
    let mut seen = Seen::default();
    for start in [0, 1_000_000, u64::MAX - 200_000] {
        for seed in 1..=1000u64 {
            let mut rng = Rng(seed.wrapping_mul(0xd134_2543_de82_ef95) | 1);
            let config = Config {
                upward_notices: if seed % 3 == 0 {
                    1
                } else {
                    Config::DEFAULT.upward_notices
                },
                ..Config::DEFAULT
            };
            let mut l = Link::new(
                &config,
                super::suite::arenas(),
                Medium::Ethernet,
                OURS,
                link_sources(seed),
                crate::MTU,
            )
            .unwrap();
            if rng.below(4) != 0 {
                l.address4(Address4Request::Install(ME4));
            }
            let mut now = start;
            for _ in 0..500 {
                // Most often the time the link asked for, so it is due.
                let w = l.wake();
                now = if w != u64::MAX && w > now && rng.below(4) != 0 {
                    w.min(now.saturating_add(5_000_000))
                } else {
                    now.saturating_add([0, 1, 7, 999, 1000, 1001][rng.below(6) as usize])
                };
                for _ in 0..rng.below(3) {
                    match rng.below(8) {
                        0 | 1 => l.want(now, &hop(&mut rng)),
                        2 | 3 => {
                            let f = frame(&mut rng);
                            let _ = l.arrive(now, Wire { bytes: &f });
                        }
                        4 => {
                            let k = rng.below(4) as u128;
                            l.request(
                                now,
                                AddressRequest::Install {
                                    address: ME6 + (k << 64),
                                    anycast: rng.below(5) == 0,
                                    preferred_lifetime: None,
                                    valid_lifetime: None,
                                },
                            );
                        }
                        5 => {
                            let k = rng.below(4) as u128;
                            l.request(now, AddressRequest::Withdraw(ME6 + (k << 64)));
                        }
                        6 => l.unblocked(),
                        _ => {}
                    }
                }
                let at = match rng.below(6) {
                    0 => rng.below(1 << 20),
                    _ => now,
                };
                let takes_all = rng.below(3) != 0;
                settle(&mut l, at, &mut rng, &mut seen, takes_all);
            }
        }
    }
    report(&seen);
    assert!(seen.at_end > 0, "the runs reach the clock's end");
    assert!(seen.bad.is_empty(), "{:?}", seen.bad);
}

/// An ARP reply to `ME4` from the peer `10.0.0.k`.
fn arp_reply(k: u8) -> Vec<u8> {
    let peer = [2, 0, 0, 0, 1, k];
    let mut f = Vec::new();
    f.extend_from_slice(&OURS);
    f.extend_from_slice(&peer);
    f.extend_from_slice(&0x0806u16.to_be_bytes());
    f.extend_from_slice(&[0, 1, 8, 0, 6, 4]);
    f.extend_from_slice(&2u16.to_be_bytes());
    f.extend_from_slice(&peer);
    f.extend_from_slice(&(0x0a00_0000 | u32::from(k)).to_be_bytes());
    f.extend_from_slice(&OURS);
    f.extend_from_slice(&ME4.to_be_bytes());
    f.resize(60, 0);
    f
}

fn link_with_recent_arp_replies(peers: core::ops::Range<u8>) -> Link<OwnedLink<Global>> {
    let mut link = Link::new(
        &Config::DEFAULT,
        super::suite::arenas(),
        Medium::Ethernet,
        OURS,
        link_sources(1),
        crate::MTU,
    )
    .unwrap();
    link.address4(Address4Request::Install(ME4));
    for peer in peers.clone() {
        let address = 0x0a00_0000 | u32::from(peer);
        link.resolve4(0, address);
        assert!(link.prepare(0).is_some());
        let mut frame = [0; 60];
        link.emit(0, &mut frame);
        assert_eq!(frame[38..42], address.to_be_bytes());
    }
    for peer in peers {
        let frame = arp_reply(peer);
        let _ = link.arrive(1, Wire { bytes: &frame });
    }
    link
}

#[test]
fn installing_an_address_keeps_the_wake_for_an_arp_place() {
    let mut link = link_with_recent_arp_replies(2..10);
    link.resolve4(1, 0x0a00_000a);
    assert_eq!(link.wake(), 1000);
    link.advance(2);
    link.address4(Address4Request::Install(0x0a00_000b));
    assert_eq!(link.wake(), 1000);
    assert!(link.prepare(1000).is_none());
    assert_eq!(link.wake(), u64::MAX);
}

#[test]
fn withdrawing_an_address_keeps_the_wake_for_an_arp_place() {
    let mut link = link_with_recent_arp_replies(2..10);
    let second = 0x0a00_000b;
    link.address4(Address4Request::Install(second));
    link.resolve4(1, 0x0a00_000a);
    assert_eq!(link.wake(), 1000);
    link.advance(2);
    link.address4(Address4Request::Withdraw(second));
    assert_eq!(link.wake(), 1000);
    link.address4(Address4Request::Withdraw(ME4));
    assert_eq!(link.wake(), u64::MAX);
}

#[test]
fn installing_the_only_address_again_sets_the_wake_for_an_arp_place() {
    let mut link = link_with_recent_arp_replies(2..10);
    link.resolve4(1, 0x0a00_000a);
    link.address4(Address4Request::Withdraw(ME4));
    assert_eq!(link.wake(), u64::MAX);
    link.address4(Address4Request::Install(ME4));
    assert_eq!(link.wake(), 1000);
}

#[test]
fn changing_broadcasts_keeps_the_wake_for_an_arp_place() {
    let mut link = link_with_recent_arp_replies(2..10);
    link.resolve4(1, 0x0a00_000a);
    assert_eq!(link.wake(), 1000);
    link.advance(2);
    link.set_ipv4_broadcasts(&[0x0a00_00ff]);
    assert_eq!(link.wake(), 1000);
}

#[test]
fn sending_an_arp_request_keeps_the_wake_for_another_arp_place() {
    let mut link = link_with_recent_arp_replies(2..9);
    link.advance(2);
    link.resolve4(2, 0x0a00_0009);
    link.resolve4(2, 0x0a00_000a);
    assert!(link.prepare(2).is_some());
    let mut frame = [0; 60];
    link.emit(2, &mut frame);
    assert_eq!(frame[38..42], 0x0a00_0009_u32.to_be_bytes());
    assert_eq!(link.wake(), 1000);
    assert!(link.prepare(1000).is_none());
    assert_eq!(link.wake(), 1002);
}

/// The rank with the ARP flag read against `next_arp` itself, as
/// `proof_rank` read it first.
fn uncapped_rank(l: &Link<OwnedLink<Global>>) -> u128 {
    4 * (core_wake_rank(l) + asks_left(l))
        + 2 * u128::from(l.arp_due < l.next_arp())
        + u128::from(l.due < l.next_due())
}

/// A quiet due rest at the clock's end, called before `u64::MAX / 2`: eight
/// hops wanted at 3 (the ARP deadline 0), resolved by replies at the
/// clock's end, then a poll at 5. The rest stores `u64::MAX - 1` for the
/// ARP deadline (every place held, none wanted) and the wake is later and
/// finite. With the ARP flag read against `next_arp` the rank stays (2 to
/// 2), so `NoHangs.wakes` fails for it; read against `min(next_arp,
/// u64::MAX - 1)` it falls (2 to 0).
#[test]
fn a_quiet_due_rest_at_the_clocks_end_lowers_the_proof_rank() {
    let mut l = Link::new(
        &Config::DEFAULT,
        super::suite::arenas(),
        Medium::Ethernet,
        OURS,
        link_sources(1),
        crate::MTU,
    )
    .unwrap();
    l.address4(Address4Request::Install(ME4));
    for k in 2..10u8 {
        let f = fictionet_interface_packets::Frame {
            next_hop: fictionet_core::Address::v4(0x0a00_0000 | u32::from(k)),
            bytes: 40,
            tos: 0,
        };
        l.want(3, &f);
    }
    for k in 2..10u8 {
        let f = arp_reply(k);
        let _ = l.arrive(u64::MAX - 1, Wire { bytes: &f });
    }
    let now = 5;
    assert_eq!(l.now, u64::MAX - 1);
    assert!(l.wake() <= now);
    let (rank0, uncapped0) = (proof_rank(&l), uncapped_rank(&l));
    assert!(l.prepare(now).is_none());
    assert!(matches!(l.pull(now), Pulled::Nothing));
    let w = l.wake();
    assert!(now < w && w != u64::MAX);
    assert_eq!((l.arp_due, l.next_arp()), (u64::MAX - 1, u64::MAX));
    assert_eq!((uncapped0, uncapped_rank(&l)), (2, 2));
    assert_eq!((rank0, proof_rank(&l)), (2, 0));
}

/// An ARP request for `ME4` from the peer `10.0.0.k` (owes a reply).
fn arp_request(k: u8) -> Vec<u8> {
    let peer = [2, 0, 0, 0, 1, k];
    let mut f = Vec::new();
    f.extend_from_slice(&[0xff; 6]);
    f.extend_from_slice(&peer);
    f.extend_from_slice(&0x0806u16.to_be_bytes());
    f.extend_from_slice(&[0, 1, 8, 0, 6, 4]);
    f.extend_from_slice(&1u16.to_be_bytes());
    f.extend_from_slice(&peer);
    f.extend_from_slice(&(0x0a00_0000 | u32::from(k)).to_be_bytes());
    f.extend_from_slice(&[0; 6]);
    f.extend_from_slice(&ME4.to_be_bytes());
    f.resize(60, 0);
    f
}

/// Fills every table that makes the link offer frames: four IPv6
/// addresses (DAD), sixteen IPv4 and sixteen IPv6 hops wanted (ARP and
/// Neighbor Cache solicitations, more than the eight places of each), and
/// ARP requests and frames from the wire (frames owed).
fn fill(l: &mut Link<OwnedLink<Global>>, now: u64, rng: &mut Rng) {
    for k in 0..4u128 {
        l.request(
            now,
            AddressRequest::Install {
                address: ME6 + (k << 64),
                anycast: false,
                preferred_lifetime: None,
                valid_lifetime: None,
            },
        );
    }
    for k in 2..18u8 {
        let v4 = fictionet_interface_packets::Frame {
            next_hop: fictionet_core::Address::v4(0x0a00_0000 | u32::from(k)),
            bytes: 40,
            tos: 0,
        };
        l.want(now, &v4);
        let v6 = fictionet_interface_packets::Frame {
            next_hop: fictionet_core::Address::v6(
                0xfe80_0000_0000_0000_0000_0000_0000_0100 | u128::from(k),
            ),
            bytes: 40,
            tos: 0,
        };
        l.want(now, &v6);
    }
    for k in 2..18u8 {
        let f = arp_request(k);
        let _ = l.arrive(now, Wire { bytes: &f });
    }
    for _ in 0..rng.below(12) {
        let f = frame(rng);
        let _ = l.arrive(now, Wire { bytes: &f });
    }
}

/// The silent moves at `now` until the link sends or rests, the layer
/// below answering by `policy` (0: always "never", 1: always "later",
/// 2: at random, 3: "never" with one "later" at random). The link is
/// moved on to its rest either way.
fn silent_run(l: &mut Link<OwnedLink<Global>>, now: u64, rng: &mut Rng, policy: u64) -> u64 {
    let mut silent = 0u64;
    let mut worst = 0u64;
    for _ in 0..100_000 {
        let m = if let Some(h) = l.prepare(now) {
            let answer = match policy {
                0 => 0,
                1 => 1,
                2 => rng.below(3),
                _ => u64::from(rng.below(16) == 0),
            };
            match answer {
                0 => {
                    l.unsent(now, SendRefusal::NoRoute);
                    Move::Unsent
                }
                1 => {
                    l.deferred(now);
                    Move::Deferred
                }
                _ => {
                    let mut out = vec![0u8; h.len];
                    l.emit(now, &mut out);
                    Move::Emitted
                }
            }
        } else {
            match l.pull(now) {
                Pulled::Nothing => Move::Rested,
                Pulled::Taken => Move::Taken,
                Pulled::Up(_) => Move::Up,
            }
        };
        match m {
            Move::Rested => {
                // `NoHangs` counts the calls before `u64::MAX / 2`.
                if l.wake() <= now && now < u64::MAX / 2 {
                    silent += 1;
                    worst = worst.max(silent);
                    continue;
                }
                break;
            }
            Move::Emitted | Move::Up => silent = 0,
            _ => {
                silent += 1;
                worst = worst.max(silent);
            }
        }
    }
    worst
}

/// The longest silent run at one time, measured with every table full and
/// the layer below refusing or deferring what is offered, against
/// `LinkNoHangs.silentTicks` (`63 + 1 = 64`).
#[test]
fn worst_silent_run_with_full_tables() {
    let mut worst = 0u64;
    let mut by_policy = [0u64; 4];
    let mut runs = 0u64;
    for start in [0, 1_000_000, u64::MAX - 200_000] {
        for seed in 1..=300u64 {
            let mut rng = Rng(seed.wrapping_mul(0x9e37_79b9_7f4a_7c15) | 1);
            let mut l = Link::new(
                &Config::DEFAULT,
                super::suite::arenas(),
                Medium::Ethernet,
                OURS,
                link_sources(seed),
                crate::MTU,
            )
            .unwrap();
            l.address4(Address4Request::Install(ME4));
            let mut now = start;
            for round in 0..60 {
                if round % 4 == 0 || rng.below(3) == 0 {
                    fill(&mut l, now, &mut rng);
                }
                if rng.below(4) == 0 {
                    l.unblocked();
                }
                let policy = rng.below(4);
                // A link at the clock's end is counted when called before
                // `u64::MAX / 2`.
                let at = if now >= u64::MAX / 2 || rng.below(8) == 0 {
                    rng.below(1 << 20)
                } else {
                    now
                };
                let w = silent_run(&mut l, at, &mut rng, policy);
                runs += 1;
                by_policy[policy as usize] = by_policy[policy as usize].max(w);
                worst = worst.max(w);
                let wake = l.wake();
                now = if wake != u64::MAX && wake > now && rng.below(2) == 0 {
                    wake
                } else {
                    now.saturating_add([1, 7, 999, 1000, 1001, 3000][rng.below(6) as usize])
                };
            }
        }
    }
    std::println!(
        "full tables: {runs} settles, worst silent run {worst} (never {}, later {}, random {}, never+one later {})",
        by_policy[0],
        by_policy[1],
        by_policy[2],
        by_policy[3]
    );
    assert!(worst <= 64);
}

/// Neighbor Solicitations a Neighbor Cache row can still send with no
/// input: 3 less those sent while resolving or probing, 3 for a row that
/// may come to probe (`Reachable`, `Delay`), none for a failed or `Stale`
/// row (`LinkLayerWakeProgress.nsOfWeight` of the row's `cacheSlotWeight`).
fn ns_left(n: &crate::nd::Neighbour6) -> u64 {
    if n.address == 0 || n.failed {
        return 0;
    }
    match n.entry.reach {
        Reach::Incomplete | Reach::Probe => 3u64.saturating_sub(u64::from(n.sent)),
        Reach::Reachable | Reach::Delay => 3,
        Reach::Stale => 0,
    }
}

/// `LinkNoHangs.tightMeasure`, what the link can still offer at the clock
/// a call at `now` moves the link to: frames owed, tentative addresses
/// whose solicitation was not refused at that clock, ARP requests left,
/// Router Solicitations left, Neighbor Solicitations left.
fn tight_measure(l: &Link<OwnedLink<Global>>, now: u64) -> u64 {
    tight_parts(l, now).iter().sum()
}

/// The parts of `tight_measure`: frames owed, unrefused tentative
/// addresses, ARP requests left, Router Solicitations left, Neighbor
/// Solicitations left.
fn tight_parts(l: &Link<OwnedLink<Global>>, now: u64) -> [u64; 5] {
    let t = at_clock(l, now).now;
    let unrefused = l.nd.own[..l.nd.own_len]
        .iter()
        .filter(|o| {
            matches!(o.state, OwnState::Tentative) && !matches!(o.refused, When::At(x) if x == t)
        })
        .count() as u64;
    let rs = if l.nd.solicit_at == u64::MAX {
        0
    } else {
        3u64.saturating_sub(u64::from(l.nd.solicitations))
    };
    let arp: u64 = l
        .neighbours
        .iter()
        .filter(|n| crate::pending(n.kept) && matches!(n.want, crate::Want::Yes))
        .map(|n| 3u64.saturating_sub(u64::from(n.sent)))
        .sum();
    let ns: u64 = l.nd.cache.iter().map(ns_left).sum();
    [l.owed_len as u64, unrefused, arp, rs, ns]
}

/// `LinkNoHangs.tightMeasure` natively: `prepare` raises none of its parts,
/// every `unsent` lowers exactly one and raises none, no `deferred` (with
/// its `prepare`) raises it, and it stays within `8 + 4 + 24 + 3 + 24 = 63`
/// (`tightAt_le`).
#[test]
fn the_tight_silent_measure_falls() {
    let mut bad: BTreeMap<String, u64> = BTreeMap::new();
    let (mut most, mut unsents, mut worst) = (0u64, 0u64, 0u64);
    for start in [0, 1_000_000, u64::MAX - 200_000] {
        for seed in 1..=300u64 {
            let mut rng = Rng(seed.wrapping_mul(0xd134_2543_de82_ef95) | 1);
            let mut l = Link::new(
                &Config::DEFAULT,
                super::suite::arenas(),
                Medium::Ethernet,
                OURS,
                link_sources(seed),
                crate::MTU,
            )
            .unwrap();
            l.address4(Address4Request::Install(ME4));
            let mut now = start;
            for round in 0..300 {
                let w = l.wake();
                now = if w != u64::MAX && w > now && rng.below(3) != 0 {
                    w.min(now.saturating_add(5_000_000))
                } else {
                    now.saturating_add([0, 1, 7, 999, 1000, 1001, 5000][rng.below(7) as usize])
                };
                if round % 10 == 0 || rng.below(8) == 0 {
                    fill(&mut l, now, &mut rng);
                }
                for _ in 0..rng.below(3) {
                    match rng.below(6) {
                        0 | 1 => l.want(now, &hop(&mut rng)),
                        2 | 3 => {
                            let f = frame(&mut rng);
                            let _ = l.arrive(now, Wire { bytes: &f });
                        }
                        4 => l.unblocked(),
                        _ => {
                            let k = rng.below(4) as u128;
                            l.request(now, AddressRequest::Withdraw(ME6 + (k << 64)));
                        }
                    }
                }
                let at = if now >= u64::MAX / 2 || rng.below(6) == 0 {
                    rng.below(1 << 20)
                } else {
                    now
                };
                let checked = at < u64::MAX / 2;
                let mut silent = 0u64;
                for _ in 0..10_000 {
                    let before = tight_measure(&l, at);
                    let parts0 = tight_parts(&l, at);
                    if checked {
                        most = most.max(before);
                    }
                    let prepared = l.prepare(at);
                    let parts1 = tight_parts(&l, at);
                    for k in 0..5 {
                        if checked && parts1[k] > parts0[k] {
                            *bad.entry(format!("prepare raised part {k}")).or_default() += 1;
                        }
                    }
                    if let Some(h) = prepared {
                        match rng.below(5) {
                            0..=2 => {
                                l.unsent(at, SendRefusal::NoRoute);
                                silent += 1;
                                unsents += 1;
                                let parts2 = tight_parts(&l, at);
                                let fell = (0..5).filter(|&k| parts2[k] < parts1[k]).count();
                                let rose = (0..5).filter(|&k| parts2[k] > parts1[k]).count();
                                if checked && (fell != 1 || rose != 0) {
                                    *bad.entry(format!(
                                        "unsent moved parts {parts1:?} to {parts2:?}"
                                    ))
                                    .or_default() += 1;
                                }
                                if checked && tight_measure(&l, at) >= before {
                                    *bad.entry(String::from("an unsent kept the tight measure"))
                                        .or_default() += 1;
                                }
                            }
                            3 => {
                                l.deferred(at);
                                silent += 1;
                                if checked && tight_measure(&l, at) > before {
                                    *bad.entry(String::from(
                                        "a deferred raised the tight measure",
                                    ))
                                    .or_default() += 1;
                                }
                            }
                            _ => {
                                let mut out = vec![0u8; h.len];
                                l.emit(at, &mut out);
                                silent = 0;
                            }
                        }
                        if checked {
                            worst = worst.max(silent);
                        }
                    } else {
                        let _ = l.pull(at);
                        break;
                    }
                }
            }
        }
    }
    std::println!(
        "tight measure: most {most}, {unsents} unsents, worst silent run {worst}, failures {bad:?}"
    );
    assert!(bad.is_empty(), "{bad:?}");
    assert!(most <= 63);
}
