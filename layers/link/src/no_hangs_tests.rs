//! Native check of the measures a `link_no_hangs` proof would use
//! (`Machines.Calls.NoHangs`, #341 W-HL), over random Ethernet link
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
//! * `work = 1000 * potential + 10 * owed_up_len + 10 * owed_len +
//!   2 * ready DAD solicitations + [no deferral at the clock]`;
//! * `rank = 4 * potential + 2 * [arp_due stale] + [due stale]`.

#![allow(clippy::pedantic, clippy::nursery)]

extern crate std;

use std::collections::BTreeMap;
use std::format;
use std::string::String;
use std::vec;

use fictionet_core::layer::{Layer, Pulled, Takes};
use fictionet_interface_datagrams::SendRefusal;
use fictionet_interface_frames::Wire;
use fictionet_interface_packets::{Address4Request, AddressRequest};

use crate::instant_tests::{ME4, ME6, OURS, Rng, copy, frame, hop, sources};
use crate::nd::{OwnState, Reach};
use crate::{Arenas, Arrays, Config, Kept, Link, Medium, When};

fn at_clock(l: &Link<Arrays>, now: u64) -> Link<Arrays> {
    let mut a = copy(l);
    a.advance(now);
    a
}

fn potential(l: &Link<Arrays>) -> u64 {
    let mut p = 0u64;
    for n in l.nd.cache.iter().filter(|n| n.address != 0) {
        let sent = u64::from(n.sent.min(3));
        p += if n.failed {
            1
        } else {
            match n.entry.reach {
                Reach::Incomplete | Reach::Probe => 2 + 2 * (3 - sent),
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
        if matches!(n.kept, Kept::Unresolved) {
            p += 3u64.saturating_sub(u64::from(n.sent)) + 2;
        }
    }
    p
}

fn ready_dad(l: &Link<Arrays>) -> u64 {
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

fn work(l: &Link<Arrays>, now: u64) -> u64 {
    let a = at_clock(l, now);
    let deferred_now = matches!(a.deferred, When::At(t) if t == a.now);
    1000 * potential(&a)
        + 10 * a.owed_up_len as u64
        + 10 * a.owed_len as u64
        + 2 * ready_dad(&a)
        + u64::from(!deferred_now)
}

fn rank(l: &Link<Arrays>) -> u64 {
    4 * potential(l) + 2 * u64::from(l.arp_due != l.next_arp()) + u64::from(l.due != l.next_due())
}

#[derive(PartialEq, Eq, Clone, Copy)]
enum Move {
    Sent,
    Unsent,
    Deferred,
    Taken,
    Rested,
}

#[derive(Default)]
struct Seen {
    moves: u64,
    worst_silent: u64,
    quiet_rests: u64,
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
fn settle(l: &mut Link<Arrays>, now: u64, rng: &mut Rng, seen: &mut Seen) {
    // `NoHangs` counts the calls before `u64::MAX / 2`; later ones only
    // move the history on.
    let checked = now < u64::MAX / 2;
    let mut due = l.wake() <= now;
    let mut rank0 = rank(l);
    let mut quiet = true;
    let mut silent = 0u64;
    seen.at_end += u64::from(checked && l.now >= u64::MAX - 1);
    loop {
        seen.moves += 1;
        if seen.moves.is_multiple_of(10_000_000) {
            seen.note(String::from("many moves"));
        }
        let (before, rank_before, due_here) = (work(l, now), rank(l), l.wake() <= now);
        let m = if let Some(h) = l.prepare(now) {
            match rng.below(4) {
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
                    Move::Sent
                }
            }
        } else {
            match l.pull(now) {
                Pulled::Nothing => Move::Rested,
                Pulled::Taken => Move::Taken,
                Pulled::Up(_) => Move::Sent,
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
            if due && quiet && w != u64::MAX {
                seen.quiet_rests += u64::from(checked);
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
        if work(l, now) >= before {
            note(
                seen,
                checked,
                format!(
                    "a move kept work ({}) at {}",
                    match m {
                        Move::Sent => "sent",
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
        if m == Move::Sent {
            silent = 0;
            due = l.wake() <= now;
            rank0 = rank(l);
            quiet = true;
        } else {
            silent += 1;
            if m != Move::Taken {
                quiet = false;
            }
            if due_here && rank(l) > rank_before {
                note(
                    seen,
                    checked,
                    String::from("a due silent move raised the rank"),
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
                settle(&mut l, at, &mut rng, &mut seen);
            }
        }
    }
    std::println!(
        "moves {}, worst silent run {}, quiet due rests {}, settles at the clock's end {}, failures {:?}",
        seen.moves,
        seen.worst_silent,
        seen.quiet_rests,
        seen.at_end,
        seen.bad
    );
    assert!(seen.at_end > 0, "the runs reach the clock's end");
    assert!(seen.bad.is_empty(), "{:?}", seen.bad);
}
