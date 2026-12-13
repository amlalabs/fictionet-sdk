//! Native check of `PullsEnd` (driven stack): the notices the
//! link hands up at one time come to an end. Each `pull` that runs
//! `pull_owed` first runs the link's timers and its ARP-failure pass, which
//! may queue notices, then pops one. Over random link histories (up to the
//! clock's end, a third never drained), a copy of the link at a random point
//! is pulled dry at a random call time, and the measure the proof uses is
//! checked: queued notices plus a pending router report and
//! `33 * (2 - level)`, where the level is 0 for any
//! link, 1 once the timers are almost settled and nothing is spent on ARP
//! at the link's clock (`TimersAlmost`, `NoSpent`), and 2 once the timers
//! are calm (`TimersCalm`). The first pull reaches level 1, the second
//! level 2, and from then on a pull consumes one report, accounting for
//! the router report that can enter the ring when a slot opens.

#![allow(clippy::pedantic, clippy::nursery)]

extern crate std;

use std::collections::BTreeMap;
use std::format;
use std::string::String;
use std::vec;
use std::vec::Vec;

use fictionet_core::layer::{Layer, Pulled, Takes};
use fictionet_interface_datagrams::SendRefusal;
use fictionet_interface_frames::Wire;
use fictionet_interface_packets::{Address4Request, AddressRequest};

use crate::instant_tests::{
    ME4, ME6, OURS, Rng, copy, differ, fields, frame, hop, plan_facts, sources,
};
use crate::{Arenas, Arrays, Config, Link, Medium};

/// The facts that fail of the level asked: the timers' facts when they are
/// due (calm ones for level 2), nothing spent on ARP when its pass is due.
fn level_fails(l: &Link<Arrays>, calm: bool) -> Vec<&'static str> {
    plan_facts(l, calm, l.now >= l.arp_due)
        .into_iter()
        .filter(|f| *f != "anycast" && *f != "ready")
        .collect()
}

fn level(l: &Link<Arrays>) -> u64 {
    if level_fails(l, true).is_empty() {
        2
    } else if level_fails(l, false).is_empty() {
        1
    } else {
        0
    }
}

pub(super) fn notices_left(l: &Link<Arrays>) -> usize {
    let pending_router = l.upward_notices != 0
        && l.owed_up_len >= l.upward_notices
        && l.nd.default_router() != l.nd.router_told;
    l.owed_up_len + usize::from(pending_router)
}

fn measure(l: &Link<Arrays>) -> u64 {
    notices_left(l) as u64 + 33 * (2 - level(l))
}

#[derive(Default)]
struct Seen {
    runs: usize,
    pulls_up: usize,
    at_end: usize,
    first_queued: usize,
    longest: usize,
    bad: BTreeMap<String, usize>,
}

impl Seen {
    fn note(&mut self, what: String) {
        *self.bad.entry(what).or_default() += 1;
    }
}

/// Pulls a copy of `l` dry at `now`, checking the measure on each pull that
/// hands a notice up.
fn pull_dry(l: &Link<Arrays>, now: u64, seen: &mut Seen) {
    let mut x = copy(l);
    seen.runs += 1;
    seen.at_end += usize::from(l.now >= u64::MAX - 1);
    let mut k = 0usize;
    loop {
        let before = fields(&x);
        let (up_before, mu_before) = (x.owed_up_len, measure_at(&x, now));
        let notices_before = notices_left(&x);
        let p = x.pull(now);
        if x.owed_up_len > 32 {
            seen.note(format!("ring over 32 at pull {k}"));
        }
        let Pulled::Up(_) = p else { break };
        k += 1;
        seen.pulls_up += 1;
        let mu_after = measure(&x);
        if mu_after >= mu_before {
            seen.note(format!(
                "measure kept at pull {k}: {mu_before} -> {mu_after} (level {})",
                level(&x)
            ));
        }
        if k == 1 {
            seen.first_queued += usize::from(x.owed_up_len >= up_before);
            if level(&x) < 1 {
                for f in level_fails(&x, false) {
                    seen.note(format!("after the first pull: {f}"));
                }
            }
        } else {
            if notices_left(&x) + 1 != notices_before {
                seen.note(format!("pull {k} did not consume one notice"));
            }
            if level(&x) < 2 {
                for f in level_fails(&x, true) {
                    seen.note(format!("after pull {k}: {f}"));
                }
            }
        }
        if k >= 3 {
            let moved = differ(&before, &fields(&x));
            if !moved.is_empty() {
                seen.note(format!("pull {k} moved {moved:?}"));
            }
        }
        if k > 200 {
            seen.note(String::from("no end"));
            break;
        }
    }
    seen.longest = seen.longest.max(k);
}

/// The measure of `l` as a pull at `now` sees it: at the clock the pull
/// moves the link to.
fn measure_at(l: &Link<Arrays>, now: u64) -> u64 {
    let mut a = copy(l);
    a.advance(now);
    measure(&a)
}

#[test]
fn the_notices_pulled_at_one_time_come_to_an_end() {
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
                // A call time: the link's own, one before it, or later.
                let at = match rng.below(4) {
                    0 => now.saturating_sub(rng.below(2000)),
                    1 => now.saturating_add(rng.below(5000)),
                    _ => now,
                };
                pull_dry(&l, at, &mut seen);
                let drain = seed % 3 != 0 && rng.below(4) == 0;
                for _ in 0..12 {
                    let Some(hd) = l.prepare(now) else {
                        break;
                    };
                    match rng.below(4) {
                        0 => l.unsent(now, SendRefusal::NoRoute),
                        1 => l.deferred(now),
                        _ => {
                            let mut out = vec![0u8; hd.len];
                            l.emit(now, &mut out);
                        }
                    }
                    if rng.below(3) == 0 {
                        pull_dry(&l, now, &mut seen);
                    }
                    if rng.below(5) == 0 {
                        l.unblocked();
                    }
                }
                if drain {
                    while let Pulled::Up(_) = l.pull(now) {}
                }
            }
        }
    }
    std::println!(
        "pulled dry {} times ({} at the clock's end), {} notices up, longest {}, first pull queued {} times, failures {:?}",
        seen.runs,
        seen.at_end,
        seen.pulls_up,
        seen.longest,
        seen.first_queued,
        seen.bad
    );
    assert!(seen.at_end > 0, "the runs reach the clock's end");
    assert!(seen.first_queued > 0, "first pulls queue notices");
    assert!(seen.bad.is_empty(), "{:?}", seen.bad);
}
