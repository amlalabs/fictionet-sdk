//! `--part dst`: deterministic simulation testing of TCP/IP and UDP.
//!
//! Each seed generates a whole scenario: several TCP connections
//! opened at random simulated times (actively, passively, simultaneously,
//! to a closed port), scripts of application calls at times or on entering
//! a state (send, read pauses, read sizes, CLOSE, ABORT, every socket
//! setting, in any state including the handshake), IPv4 and IPv6, a link
//! with loss, duplication, jitter, holds, outages and MTU changes, SYN
//! options a middlebox strips from one side, forged RSTs, SYNs and ACKs,
//! replayed old segments, ICMP errors (unreachable, Packet Too Big, time
//! exceeded, parameter problem, source quench), and UDP datagrams of every
//! size and checksum, whole or in fragments (missing, duplicated,
//! overlapping, out of order, late, of odd length), to open and closed
//! ports, both ways.
//!
//! The seed runs on every in-process stack as the stack under test against
//! one peer the seed draws (Fictionet, smoltcp, or lwIP with the `lwip`
//! feature), and, for one seed in `--linux-every`, against Linux in the
//! guest. Every run is judged by [`judge()`]; differences between stacks on
//! the same seed are classified as one stack wrong (with the RFC section),
//! or as an allowed choice (the rule and its RFC section, in code). A
//! failing seed replays exactly with `--seed S --seeds 1`, and `--shrink`
//! reduces it to a minimal scenario, printed.

pub mod blame;
pub mod edge;
pub mod frames;
pub mod gaps;
pub mod judge;
pub mod plan;
pub mod world;

use std::collections::BTreeMap;
use std::collections::btree_map::Entry;
use std::fmt::Write as _;
use std::sync::Mutex;
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::Instant;

use judge::{Class, Finding, Judged, Level, Who, judge};
use plan::{DrawSettings, Net, Rng, Scenario, generate};

use crate::monitor::Flight;
use crate::scenarios::{peer_host, subject_host};
use crate::suite::{Kind, Turns};
use crate::vm::{Vm, VmConfig};

/// How the part runs.
#[derive(Debug, Clone)]
pub struct DstOptions {
    /// The first seed.
    pub seed: u64,
    /// How many seeds.
    pub seeds: u64,
    /// One seed in so many is drawn to run against Linux too (0: none).
    pub linux_every: u64,
    /// The Linux guest, if Linux runs.
    pub linux: Option<VmConfig>,
    /// Shrink each distinct finding's first seed.
    pub shrink: bool,
    /// Print each run's frames (for a replay of one seed).
    pub verbose: bool,
    /// Worker threads.
    pub threads: usize,
    /// Linux guests per stack under test, each in its own folder under
    /// the guest's `dir` (its sockets, initramfs and console log are
    /// there), the seeds dealt among them.
    pub linux_jobs: usize,
    /// A new guest for every Linux seed, so nothing a seed leaves in the
    /// guest (sockets still retransmitting, reassembly queues, route
    /// MTUs) reaches the next one.
    pub linux_fresh: bool,
    /// Which generator draws the seeds.
    pub draw: DrawSettings,
    /// The turns at the C stacks' libraries every host of the run takes.
    pub turns: Turns,
    /// For a replay of one seed: the shrink steps to take first.
    pub path: Vec<usize>,
}

/// What the other end of a run is.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum PeerKind {
    /// An in-process stack.
    Sim(Kind),
    /// Linux in the guest.
    Linux,
}

/// The short name of an in-process stack.
#[must_use]
pub const fn stack_name(kind: Kind) -> &'static str {
    match kind {
        Kind::Ours => "ours",
        Kind::Smol => "smol",
        #[cfg(feature = "lwip")]
        Kind::Lwip => "lwip",
        #[cfg(feature = "freertos")]
        Kind::Freertos => "freertos",
        #[cfg(feature = "gvisor")]
        Kind::Gvisor => "gvisor",
    }
}

const fn peer_name(p: PeerKind) -> &'static str {
    match p {
        PeerKind::Sim(k) => stack_name(k),
        PeerKind::Linux => "linux",
    }
}

/// A run: which stack under test against which peer.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct Pairing {
    /// The stack under test.
    pub subject: Kind,
    /// The peer.
    pub peer: PeerKind,
}

impl Pairing {
    /// `subject>peer`.
    #[must_use]
    pub fn name(self) -> String {
        format!("{}>{}", stack_name(self.subject), peer_name(self.peer))
    }
}

impl PartialOrd for Kind {
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        Some(self.cmp(other))
    }
}

impl Ord for Kind {
    fn cmp(&self, other: &Self) -> std::cmp::Ordering {
        stack_name(*self).cmp(stack_name(*other))
    }
}

impl std::hash::Hash for Kind {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        stack_name(*self).hash(state);
    }
}

fn in_process_stacks() -> Vec<Kind> {
    let all = vec![Kind::Ours, Kind::Smol];
    #[cfg(feature = "lwip")]
    let all = [all, vec![Kind::Lwip]].concat();
    #[cfg(feature = "gvisor")]
    let all = [all, vec![Kind::Gvisor]].concat();
    all
}

/// The in-process peer seed `seed` draws, or the one `DST_PEER` names
/// (`ours`, `smol`, `lwip`, `gvisor`; a stack this build has), so one
/// scenario can be replayed against every peer.
///
/// # Panics
///
/// When `DST_PEER` names a stack this build does not have.
#[must_use]
pub fn peer_of(seed: u64) -> Kind {
    let stacks = in_process_stacks();
    if let Ok(name) = std::env::var("DST_PEER") {
        return *stacks
            .iter()
            .find(|k| stack_name(**k) == name)
            .unwrap_or_else(|| panic!("DST_PEER={name}: not a stack in this build"));
    }
    let mut r = Rng::new(seed ^ 0x7e57_ab1e);
    let weights: Vec<u64> = stacks
        .iter()
        .map(|k| if stack_name(*k) == "lwip" { 2 } else { 4 })
        .collect();
    stacks[r.weighted(&weights)]
}

/// Whether the scenario can make IPv6 fragments.
///
/// lwIP 2.1.3, as built here, aborts the process in `ip6_reass` (`ip6_frag.c:655`, "moving
/// p->payload to ip6 header failed", seed 77) and crashes in `ip6_frag`
/// fragmenting its own TCP segment after a Packet Too Big (seed 10819),
/// so lwIP sits those out.
#[must_use]
pub fn v6_fragments(scenario: &Scenario) -> bool {
    let udp = scenario.udp.iter().any(|u| match u.udp {
        plan::Udp::Inbound { v6, fragments, .. } => v6 && fragments.is_some(),
        plan::Udp::Outbound { v6, size, .. } => v6 && size + 48 > 1500,
    });
    let smaller_path = scenario
        .events
        .iter()
        .any(|e| matches!(e.net, Net::Mtu(_) | Net::Icmp(_, _, plan::Icmp::TooBig(_))));
    udp || (smaller_path && scenario.conns.iter().any(|c| c.v6))
}

/// The in-process pairings of a scenario: every stack under test against
/// the peer its seed draws.
#[must_use]
pub fn sim_pairings(scenario: &Scenario) -> Vec<Pairing> {
    let no_lwip = v6_fragments(scenario);
    let drawn = peer_of(scenario.seed);
    let peer = if no_lwip && stack_name(drawn) == "lwip" {
        Kind::Smol
    } else {
        drawn
    };
    in_process_stacks()
        .into_iter()
        // One lwIP host at a time in a process: never lwIP on both ends.
        .filter(|s| !(stack_name(*s) == "lwip" && (stack_name(peer) == "lwip" || no_lwip)))
        .map(|subject| Pairing {
            subject,
            peer: PeerKind::Sim(peer),
        })
        .collect()
}

/// What the runs of a part share: the turns at the C stacks' libraries.
#[derive(Debug, Clone, Default)]
pub struct Shared {
    /// The turns every host takes.
    pub turns: Turns,
}

/// Runs `go`; a panic becomes a finding against the stack whose call
/// panicked (each stack is [`blame::Named`]), or the harness's.
fn guarded(p: Pairing, go: impl FnOnce() -> (world::Outcome, Judged)) -> (world::Outcome, Judged) {
    let caught = std::panic::catch_unwind(std::panic::AssertUnwindSafe(go));
    let payload = match caught {
        Ok(done) => return done,
        Err(payload) => payload,
    };
    let (stack, message) = match payload.downcast::<blame::StackPanic>() {
        Ok(named) => (named.stack, named.message),
        Err(payload) => ("harness", blame::message(payload.as_ref())),
    };
    let who = if stack == stack_name(p.subject) {
        Who::Subject
    } else if stack == peer_name(p.peer) {
        Who::Peer
    } else {
        Who::Either
    };
    let mut judged = Judged::default();
    judged.findings.push(Finding {
        rule: if stack == "harness" {
            "harness-panic"
        } else {
            "panic"
        },
        rfc: "",
        level: Level::Must,
        who,
        item: "run".into(),
        detail: format!("{stack} panicked: {message}"),
        flight: None,
    });
    (world::Outcome::default(), judged)
}

/// Runs `scenario` on the in-process pairing `p`.
#[must_use]
pub fn run_sim(scenario: &Scenario, p: Pairing, shared: &Shared) -> (world::Outcome, Judged) {
    let PeerKind::Sim(peer_kind) = p.peer else {
        return (world::Outcome::default(), Judged::default());
    };
    guarded(p, || {
        let mut subject_config = subject_host(scenario.seed);
        subject_config.mtu = usize::from(scenario.mtu);
        subject_config.tcp_sockets = scenario.tcp_sockets();
        subject_config.tcp_bytes = scenario.tcp_bytes(false);
        let mut subject = blame::Named::new(
            p.subject.make(&subject_config, &shared.turns),
            stack_name(p.subject),
        );
        let mut peer_config = peer_host(scenario.seed ^ 0x55);
        peer_config.mtu = usize::from(scenario.mtu);
        peer_config.tcp_sockets = scenario.tcp_sockets();
        peer_config.tcp_bytes = scenario.tcp_bytes(true);
        let mut peer = world::SimPeer::new(Box::new(blame::Named::new(
            peer_kind.make(&peer_config, &shared.turns),
            stack_name(peer_kind),
        )));
        let out = world::run(scenario, &mut subject, &mut peer);
        let judged = judge(scenario, &out);
        (out, judged)
    })
}

/// Runs `scenario` with `subject` against Linux in `vm`.
pub fn run_linux(
    scenario: &Scenario,
    subject: Kind,
    vm: &mut Vm,
    shared: &Shared,
) -> (world::Outcome, Judged) {
    let p = Pairing {
        subject,
        peer: PeerKind::Linux,
    };
    guarded(p, || {
        let mut config = subject_host(scenario.seed);
        config.tcp_sockets = scenario.tcp_sockets();
        config.tcp_bytes = scenario.tcp_bytes(false);
        let mut stack =
            blame::Named::new(subject.make(&config, &shared.turns), stack_name(subject));
        let mut peer = world::LinuxPeer::new(vm);
        let out = world::run(scenario, &mut stack, &mut peer);
        let judged = judge(scenario, &out);
        (out, judged)
    })
}

/// How a difference or failure is classified.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum Verdict {
    /// The stack named is wrong.
    Wrong,
    /// Every stack under test fails the same way against one peer: the
    /// peer is wrong, unless the oracle is.
    EveryoneFails,
    /// The stacks differ in a way the RFC allows.
    Allowed,
    /// A run too slow to end: which end stalls it is read off the frames.
    Slow,
}

/// One classified result.
#[derive(Debug, Clone)]
pub struct Classified {
    /// The stack it is about.
    pub stack: &'static str,
    /// The verdict.
    pub verdict: Verdict,
    /// The rule.
    pub rule: String,
    /// Its RFC section.
    pub rfc: String,
    /// MUST or SHOULD.
    pub level: Level,
    /// The pairing it showed on.
    pub pairing: String,
    /// The item and what happened.
    pub detail: String,
}

const fn stack_of_peer(p: PeerKind) -> &'static str {
    peer_name(p)
}

/// Classifies the runs of one seed.
#[must_use]
#[allow(
    clippy::too_many_lines,
    reason = "the three kinds of difference, in order"
)]
pub fn classify(scenario: &Scenario, runs: &[(Pairing, Judged)]) -> Vec<Classified> {
    let mut found = Vec::new();
    // Any finding the run cannot attribute, on the same item, counts as
    // the same failure (a hang on one stack is an incomplete run on another).
    let failed = |j: &Judged, f: &Finding| {
        j.findings
            .iter()
            .any(|g| g.who == Who::Either && g.item == f.item && g.rule != "slow")
    };
    for (p, j) in runs {
        // The peer's MUST failures that can end a connection (not how much
        // it sent at first, which ends nothing).
        let peer_must: Vec<&str> = j
            .findings
            .iter()
            .filter(|g| {
                g.who == Who::Peer
                    && g.level == Level::Must
                    && !g.rule.starts_with("initial-window")
            })
            .map(|g| g.rule)
            .collect();
        for f in &j.findings {
            let mut detail = format!("{}: {}", f.item, f.detail);
            // RFC 6928 (Experimental) lets the initial window be up to 10
            // segments, Linux's default, and recommends keeping it after one
            // SYN or SYN,ACK sent again: Linux cuts it to one segment only
            // after more than one (tcp_init_transfer). An allowed choice for
            // a stack that starts at Linux's window, on either end.
            let sender = match f.who {
                Who::Peer => Some((p.peer, stack_of_peer(p.peer))),
                Who::Subject => Some((PeerKind::Sim(p.subject), stack_name(p.subject))),
                Who::Either => None,
            };
            if let Some((kind, stack)) = sender
                && linux_initial_window(kind)
                && f.flight
                    .is_some_and(|flight| within_linux_window(f.rule, flight))
            {
                found.push(Classified {
                    stack,
                    verdict: Verdict::Allowed,
                    rule: format!("{}-iw10", f.rule),
                    rfc: "RFC 6928 2 (IW up to 10 segments, kept after one SYN sent again; Linux's initcwnd)".into(),
                    level: f.level,
                    pairing: p.name(),
                    detail: format!("{}: {}", f.item, f.detail),
                });
                continue;
            }
            let (stack, verdict) = match f.who {
                Who::Either if f.rule == "slow" => (stack_name(p.subject), Verdict::Slow),
                Who::Subject => (stack_name(p.subject), Verdict::Wrong),
                Who::Peer => (stack_of_peer(p.peer), Verdict::Wrong),
                Who::Either if !peer_must.is_empty() => {
                    let _ = write!(detail, " (after the peer broke {})", peer_must.join(", "));
                    (stack_of_peer(p.peer), Verdict::Wrong)
                }
                Who::Either => {
                    let others: Vec<&Judged> = runs
                        .iter()
                        .filter(|(q, _)| q.peer == p.peer && q.subject != p.subject)
                        .map(|(_, k)| k)
                        .collect();
                    if others.is_empty() {
                        (stack_name(p.subject), Verdict::EveryoneFails)
                    } else if others.iter().all(|k| failed(k, f)) {
                        (stack_of_peer(p.peer), Verdict::EveryoneFails)
                    } else {
                        (stack_name(p.subject), Verdict::Wrong)
                    }
                }
            };
            // An EveryoneFails is reported once per seed, on one pairing.
            if verdict == Verdict::EveryoneFails
                && found.iter().any(|c: &Classified| {
                    c.verdict == Verdict::EveryoneFails && c.rule == f.rule && c.stack == stack
                })
            {
                continue;
            }
            found.push(Classified {
                stack,
                verdict,
                rule: f.rule.to_owned(),
                rfc: f.rfc.to_owned(),
                level: f.level,
                pairing: p.name(),
                detail,
            });
        }
    }
    // Connections that end differently on different stacks under test
    // against the same peer, where no run failed a check on it: allowed by
    // the spoilers the scenario has there.
    for (i, _) in scenario.conns.iter().enumerate() {
        let item = format!("conn {i}");
        let mut by_peer: BTreeMap<PeerKind, Vec<(Pairing, Class, &Judged)>> = BTreeMap::new();
        for (p, j) in runs {
            if let Some((class, _)) = j.classes.get(i) {
                by_peer.entry(p.peer).or_default().push((*p, *class, j));
            }
        }
        for rows in by_peer.values() {
            let clean = rows
                .iter()
                .all(|(_, _, j)| !j.findings.iter().any(|f| f.item == item));
            let first = rows.first().map(|r| r.1);
            if clean && rows.iter().any(|r| Some(r.1) != first) {
                let mut all: Vec<(&str, &str)> = rows
                    .iter()
                    .flat_map(|r| r.2.classes[i].1.iter().copied())
                    .collect();
                all.sort_unstable();
                all.dedup();
                let spoilers = all.iter().map(|(r, _)| *r).collect::<Vec<_>>().join("+");
                let rfc = all.iter().map(|(_, f)| *f).collect::<Vec<_>>().join("; ");
                found.push(Classified {
                    stack: "all",
                    verdict: Verdict::Allowed,
                    rule: format!("ends-differ-under:{spoilers}"),
                    rfc,
                    level: Level::Must,
                    pairing: rows
                        .iter()
                        .map(|(p, c, _)| format!("{}={c:?}", p.name()))
                        .collect::<Vec<_>>()
                        .join(" "),
                    detail: item.clone(),
                });
            }
        }
    }
    // Inbound UDP: differences where the RFC allows either.
    for (i, u) in scenario.udp.iter().enumerate() {
        if let judge::Expect::Either(rule, rfc) = judge::expect(*u) {
            let counts: Vec<(String, u64)> = runs
                .iter()
                .filter_map(|(p, j)| j.delivered.get(i).map(|d| (p.name(), *d)))
                .collect();
            if counts
                .iter()
                .any(|(_, d)| Some(d) != counts.first().map(|c| &c.1))
            {
                found.push(Classified {
                    stack: "all",
                    verdict: Verdict::Allowed,
                    rule: rule.to_owned(),
                    rfc: rfc.to_owned(),
                    level: Level::Must,
                    pairing: counts
                        .iter()
                        .map(|(n, d)| format!("{n}={d}"))
                        .collect::<Vec<_>>()
                        .join(" "),
                    detail: format!("udp {i}: delivered counts differ"),
                });
            }
        }
    }
    found
}

/// Whether an initial-window finding's flight was at most 10 segments of
/// at most 1460 octets (RFC 6928's IW).
/// Whether the stack starts at Linux's initial window of 10 segments and
/// keeps it after one SYN sent again: Linux, and gVisor (`InitialCwnd` 10 in
/// tcp/snd.go, never cut after a SYN sent again).
const fn linux_initial_window(p: PeerKind) -> bool {
    match p {
        PeerKind::Linux => true,
        #[cfg(feature = "gvisor")]
        PeerKind::Sim(Kind::Gvisor) => true,
        PeerKind::Sim(_) => false,
    }
}

/// Whether an initial flight that broke `rule` is one Linux sends: at most
/// 10 segments and 10 full-sized segments' octets (RFC 6928 2), and for the
/// lost-SYN rule after exactly one SYN sent again (Linux cuts to one
/// segment after more than one).
const fn within_linux_window(rule: &str, flight: Flight) -> bool {
    let window = flight.segments <= 10 && flight.octets <= 10 * 1460;
    match rule.as_bytes() {
        b"initial-window" | b"initial-window-segments" => window,
        b"initial-window-syn-lost" => window && flight.syn_resends == 1,
        _ => false,
    }
}

/// A distinct finding over every seed.
#[derive(Debug, Clone)]
pub struct Distinct {
    /// Its first instance.
    pub first: Classified,
    /// The seed it first showed on.
    pub seed: u64,
    /// How many seeds showed it.
    pub seeds: u64,
    /// The first of them (at most 40).
    pub seed_list: Vec<u64>,
    /// The scenario shrunk.
    pub shrunk: Option<String>,
}

type Key = (&'static str, Verdict, String);

fn key(c: &Classified) -> Key {
    (c.stack, c.verdict, c.rule.clone())
}

/// What a whole run of the part gave.
#[derive(Debug, Default)]
pub struct Summary {
    /// Runs per pairing name.
    pub runs: BTreeMap<String, u64>,
    /// Runs with a finding about Fictionet, per pairing name.
    pub ours_failed: BTreeMap<String, u64>,
    /// Distinct findings.
    pub distinct: BTreeMap<Key, Distinct>,
    /// Seeds run in-process, and against Linux.
    pub seeds: (u64, u64),
    /// Seeds lwIP sat out (IPv6 fragments abort it).
    pub lwip_skipped: u64,
}

impl Summary {
    fn add(&mut self, seed: u64, runs: &[(Pairing, Judged)], classified: Vec<Classified>) {
        for (p, _) in runs {
            *self.runs.entry(p.name()).or_default() += 1;
        }
        let ours: std::collections::BTreeSet<String> = classified
            .iter()
            .filter(|c| c.stack == "ours" && matches!(c.verdict, Verdict::Wrong))
            .map(|c| c.pairing.clone())
            .collect();
        for p in ours {
            *self.ours_failed.entry(p).or_default() += 1;
        }
        let mut counted: Vec<Key> = Vec::new();
        for c in classified {
            let k = key(&c);
            if counted.contains(&k) {
                continue;
            }
            counted.push(k.clone());
            // Seeds finish in any order across the worker threads: the
            // lowest seed is the first, and the list keeps the lowest 40,
            // so the output does not depend on which thread was faster.
            match self.distinct.entry(k) {
                Entry::Occupied(mut found) => {
                    let d = found.get_mut();
                    d.seeds += 1;
                    let at = d.seed_list.partition_point(|s| *s < seed);
                    if at < 40 {
                        d.seed_list.insert(at, seed);
                        d.seed_list.truncate(40);
                    }
                    if seed < d.seed {
                        d.seed = seed;
                        d.first = c;
                    }
                }
                Entry::Vacant(new) => {
                    new.insert(Distinct {
                        first: c,
                        seed,
                        seeds: 1,
                        seed_list: vec![seed],
                        shrunk: None,
                    });
                }
            }
        }
    }
}

fn all_sim(scenario: &Scenario, shared: &Shared) -> Vec<(Pairing, Judged)> {
    sim_pairings(scenario)
        .into_iter()
        .map(|p| (p, run_sim(scenario, p, shared).1))
        .collect()
}

fn reproduces(scenario: &Scenario, k: &Key, shared: &Shared) -> bool {
    let runs = all_sim(scenario, shared);
    classify(scenario, &runs).iter().any(|c| key(c) == *k)
}

/// The candidates one step smaller than `s`.
#[allow(
    clippy::too_many_lines,
    reason = "one candidate kind after another, in the order shrinking tries them"
)]
fn smaller(s: &Scenario) -> Vec<Scenario> {
    let mut out = Vec::new();
    for i in 0..s.conns.len() {
        let mut t = s.clone();
        t.conns.remove(i);
        t.events.retain_mut(|e| match &mut e.net {
            Net::Icmp(k, ..) | Net::Forge(k, ..) => {
                if *k == i {
                    false
                } else {
                    if *k > i {
                        *k -= 1;
                    }
                    true
                }
            }
            _ => true,
        });
        out.push(t);
    }
    for i in 0..s.udp.len() {
        let mut t = s.clone();
        t.udp.remove(i);
        out.push(t);
    }
    for i in 0..s.events.len() {
        let mut t = s.clone();
        t.events.remove(i);
        out.push(t);
    }
    for (i, c) in s.conns.iter().enumerate() {
        for a in 0..c.actions.len() {
            let mut t = s.clone();
            t.conns[i].actions.remove(a);
            out.push(t);
        }
    }
    let chaos = s.chaos;
    for f in 0..5 {
        let mut t = s.clone();
        match f {
            0 => t.chaos.loss_ppm = 0,
            1 => t.chaos.dup_ppm = 0,
            2 => t.chaos.hold_ppm = 0,
            3 => t.chaos.jitter_us = 0,
            _ => t.chaos.delay_us = t.chaos.delay_us.min(200),
        }
        if t.chaos != chaos {
            out.push(t);
        }
    }
    for (i, c) in s.conns.iter().enumerate() {
        if c.strip.is_some() {
            let mut t = s.clone();
            t.conns[i].strip = None;
            out.push(t);
        }
        if c.peer.mode != crate::app::Mode::Sink {
            let mut t = s.clone();
            t.conns[i].peer.mode = crate::app::Mode::Sink;
            out.push(t);
        }
        let shrunk_mode = match c.peer.mode {
            crate::app::Mode::Source(n) if n > 1 => Some(crate::app::Mode::Source(n / 2)),
            crate::app::Mode::Duplex(n) if n > 1 => Some(crate::app::Mode::Duplex(n / 2)),
            crate::app::Mode::Trickle(n, w) if n > 1 => Some(crate::app::Mode::Trickle(n / 2, w)),
            _ => None,
        };
        if let Some(m) = shrunk_mode {
            let mut t = s.clone();
            t.conns[i].peer.mode = m;
            out.push(t);
        }
        for (a, act) in c.actions.iter().enumerate() {
            if let plan::Act::Send(n) = act.act
                && n > 1
            {
                let mut t = s.clone();
                t.conns[i].actions[a].act = plan::Act::Send(n / 2);
                out.push(t);
            }
        }
        // The socket's options to the defaults, its buffers kept: they are
        // its host's (`plan::generate`), shrunk below for every socket.
        let default = crate::stack::TcpOptions {
            rx_bytes: c.tcp.rx_bytes,
            tx_bytes: c.tcp.tx_bytes,
            ..crate::stack::TcpOptions::default()
        };
        if format!("{:?}", c.tcp) != format!("{default:?}") {
            let mut t = s.clone();
            t.conns[i].tcp = default;
            out.push(t);
        }
        if c.open_at > 0 {
            let mut t = s.clone();
            let shift = t.conns[i].open_at;
            t.conns[i].open_at = 0;
            t.conns[i].peer_at = (t.conns[i].peer_at - shift).max(0);
            out.push(t);
        }
    }
    // The stack under test's host to the default buffers, on every socket.
    let default = crate::stack::TcpOptions::default();
    if s.conns
        .iter()
        .any(|c| (c.tcp.rx_bytes, c.tcp.tx_bytes) != (default.rx_bytes, default.tx_bytes))
    {
        let mut t = s.clone();
        for c in &mut t.conns {
            c.tcp.rx_bytes = default.rx_bytes;
            c.tcp.tx_bytes = default.tx_bytes;
        }
        out.push(t);
    }
    out
}

/// Shrinks `scenario` while it still shows `k`; gives the smallest found
/// and the path to it (the index in [`smaller`] taken at each step, which
/// `--path` replays).
fn shrink(scenario: &Scenario, k: &Key, budget: usize, shared: &Shared) -> (Scenario, Vec<usize>) {
    let mut best = scenario.clone();
    let mut path = Vec::new();
    let mut tries = 0;
    'outer: loop {
        for (i, t) in smaller(&best).into_iter().enumerate() {
            if tries >= budget {
                break 'outer;
            }
            tries += 1;
            if reproduces(&t, k, shared) {
                best = t;
                path.push(i);
                continue 'outer;
            }
        }
        break;
    }
    (best, path)
}

/// The scenario of `seed` after the shrink steps `path`.
#[must_use]
pub fn scenario_at(seed: u64, linux_every: u64, draw: &DrawSettings, path: &[usize]) -> Scenario {
    let mut s = generate(seed, linux_every, draw);
    for i in path {
        let Some(t) = smaller(&s).into_iter().nth(*i) else {
            break;
        };
        s = t;
    }
    s
}

fn print_run(out: &world::Outcome, j: &Judged, p: Pairing) -> String {
    let mut s = String::new();
    let _ = writeln!(s, "--- {} ---", p.name());
    for (i, side) in out.subject.iter().enumerate() {
        let _ = writeln!(
            s,
            "  conn {i}: tx {} want {} rx {} fin {} bad {:?} closed in {:?} aborted in {:?} done at {:?}; peer {:?} ended {}; states {:?}",
            side.tx,
            side.want,
            side.rx,
            side.fin,
            side.bad,
            side.closed_in,
            side.aborted_in,
            side.done_at,
            out.peer.get(i).cloned().flatten(),
            out.peer_ended.get(i).copied().unwrap_or(false),
            side.states
        );
        if let Some((c, sp)) = j.classes.get(i) {
            let _ = writeln!(s, "    {c:?} spoilers {sp:?}");
        }
        if let Some(e) = out.edge.get(i)
            && (e.mss_written > 0
                || e.urgent_marks != [0, 0]
                || e.shift != [(None, None); 2]
                || !e.renege_dropped.is_empty()
                || e.time_wait_syn.is_some()
                || !e.flood.is_empty()
                || e.carried != (0, 0))
        {
            let _ = writeln!(s, "    round 11/12 middlebox {e:?}");
        }
    }
    if !j.notes.is_empty() {
        let _ = writeln!(s, "  notes {:?}", j.notes);
    }
    if let Ok(pat) = std::env::var("DST_DEBUG_DELIVERED") {
        for e in &out.events {
            if let Some(f) = crate::wire::parse(&e.frame) {
                let line = crate::wire::summary(&f);
                if line.contains(&pat) {
                    let _ = writeln!(
                        s,
                        "  DBG {} {:?} sent={} {line}",
                        e.time_us, e.direction, e.sent
                    );
                }
            }
        }
    }
    for (i, u) in out.udp.iter().enumerate() {
        let _ = writeln!(
            s,
            "  udp {i}: got {} (linux {:?}) refused {:?} port-unreachable {}",
            u.got.len(),
            u.linux_count,
            u.refused,
            u.port_unreachable
        );
    }
    for f in &j.findings {
        let _ = writeln!(
            s,
            "  FINDING {:?} {} [{}] {}: {}",
            f.who, f.rule, f.rfc, f.item, f.detail
        );
    }
    s
}

fn print_frames(out: &world::Outcome) -> String {
    let mut lines: Vec<String> = crate::suite::trace(&crate::run::Outcome {
        events: out.events.clone(),
        ..crate::run::Outcome::default()
    });
    if std::env::var_os("DST_DELIVERED").is_some() {
        for e in out.events.iter().filter(|e| !e.sent) {
            let line = crate::wire::parse(&e.frame)
                .map(|f| crate::wire::summary(&f))
                .unwrap_or_default();
            let to = if e.direction == crate::link::Direction::In {
                ">S"
            } else {
                ">P"
            };
            lines.push(format!("{:>10.6} {to} {line}", e.time_us as f64 / 1e6));
        }
    }
    for (t, l) in &out.injected_lines {
        lines.push(format!("{:>10.6} N> {l}", *t as f64 / 1e6));
    }
    lines.into_iter().map(|l| l + "\n").collect()
}

/// Runs the part; gives the printed report and whether Fictionet passed.
#[must_use]
#[allow(
    clippy::too_many_lines,
    clippy::many_single_char_names,
    reason = "a replay of one seed and a run over many, side by side"
)]
pub fn run_all(o: &DstOptions) -> (String, bool) {
    let started = Instant::now();
    let shared = Shared {
        turns: o.turns.clone(),
    };
    let mut text = String::new();
    if o.seeds == 1 {
        // A replay: everything about the one seed.
        let s = scenario_at(o.seed, o.linux_every, &o.draw, &o.path);
        let _ = writeln!(text, "{s}");
        let mut runs = Vec::new();
        for p in sim_pairings(&s) {
            let (out, j) = run_sim(&s, p, &shared);
            text.push_str(&print_run(&out, &j, p));
            if o.verbose {
                text.push_str(&print_frames(&out));
            }
            runs.push((p, j));
        }
        if s.linux
            && let Some(config) = &o.linux
        {
            for subject in [Kind::Ours, Kind::Smol] {
                let mut c = config.clone();
                c.dir = c.dir.join(format!("dst-{}", stack_name(subject)));
                match Vm::boot(&c) {
                    Ok(mut vm) => {
                        let (out, j) = run_linux(&s, subject, &mut vm, &shared);
                        let p = Pairing {
                            subject,
                            peer: PeerKind::Linux,
                        };
                        text.push_str(&print_run(&out, &j, p));
                        if o.verbose {
                            text.push_str(&print_frames(&out));
                        }
                        runs.push((p, j));
                    }
                    Err(e) => {
                        let _ = writeln!(text, "linux guest did not boot: {e}");
                    }
                }
            }
        }
        let classified = classify(&s, &runs);
        let mut summary = Summary::default();
        summary.add(o.seed, &runs, classified);
        summary.seeds = (1, u64::from(s.linux && o.linux.is_some()));
        if o.shrink {
            shrink_all(&mut summary, o, &shared);
        }
        let ok = !summary
            .distinct
            .values()
            .any(|d| d.first.stack == "ours" && d.first.verdict == Verdict::Wrong);
        text.push_str(&render(&summary, o, started));
        return (text, ok);
    }
    let summary = Mutex::new(Summary::default());
    let next = AtomicU64::new(o.seed);
    let end = o.seed + o.seeds;
    std::thread::scope(|scope| {
        for _ in 0..o.threads.max(1) {
            scope.spawn(|| {
                loop {
                    let seed = next.fetch_add(1, Ordering::Relaxed);
                    if seed >= end {
                        break;
                    }
                    let s = generate(seed, o.linux_every, &o.draw);
                    let runs = all_sim(&s, &shared);
                    let classified = classify(&s, &runs);
                    if let Ok(mut sum) = summary.lock() {
                        sum.add(seed, &runs, classified);
                        sum.seeds.0 += 1;
                        sum.lwip_skipped += u64::from(
                            in_process_stacks().iter().any(|k| stack_name(*k) == "lwip")
                                && v6_fragments(&s),
                        );
                    }
                }
            });
        }
    });
    let mut summary = summary.into_inner().unwrap_or_default();
    if let Some(config) = &o.linux {
        linux_runs(&mut summary, o, config, &shared);
    }
    if o.shrink {
        shrink_all(&mut summary, o, &shared);
    }
    let ok = !summary
        .distinct
        .values()
        .any(|d| d.first.stack == "ours" && d.first.verdict == Verdict::Wrong);
    text.push_str(&render(&summary, o, started));
    (text, ok)
}

fn linux_runs(summary: &mut Summary, o: &DstOptions, config: &VmConfig, shared: &Shared) {
    if o.linux_every == 0 {
        return;
    }
    let seeds: Vec<u64> = (o.seed..o.seed + o.seeds)
        .filter(|s| s.is_multiple_of(o.linux_every))
        .collect();
    let results: Mutex<BTreeMap<u64, Vec<(Pairing, Judged)>>> = Mutex::new(BTreeMap::new());
    let jobs = o.linux_jobs.max(1);
    std::thread::scope(|scope| {
        for subject in [Kind::Ours, Kind::Smol] {
            for job in 0..jobs {
                let seeds = &seeds;
                let results = &results;
                scope.spawn(move || {
                    // Each guest has its own folder: guests sharing one
                    // would take each other's sockets.
                    let mut c = config.clone();
                    c.dir = c.dir.join(if jobs == 1 {
                        format!("dst-{}", stack_name(subject))
                    } else {
                        format!("dst-{}-{job}", stack_name(subject))
                    });
                    let mut vm = None;
                    for seed in seeds.iter().skip(job).step_by(jobs) {
                        if o.linux_fresh {
                            vm = None;
                        }
                        if vm.is_none() {
                            vm = Vm::boot(&c).ok();
                        }
                        let Some(guest) = vm.as_mut() else {
                            return;
                        };
                        let s = generate(*seed, o.linux_every, &o.draw);
                        let (_, j) = run_linux(&s, subject, guest, shared);
                        if let Ok(mut r) = results.lock() {
                            r.entry(*seed).or_default().push((
                                Pairing {
                                    subject,
                                    peer: PeerKind::Linux,
                                },
                                j,
                            ));
                        }
                    }
                });
            }
        }
    });
    for (seed, mut runs) in results.into_inner().unwrap_or_default() {
        let s = generate(seed, o.linux_every, &o.draw);
        // Compared with the same seed in-process (the UDP reference counts).
        let sim = all_sim(&s, shared);
        runs.extend(sim);
        let classified: Vec<Classified> = classify(&s, &runs)
            .into_iter()
            .filter(|c| c.pairing.contains("linux"))
            .collect();
        let linux_only: Vec<(Pairing, Judged)> = runs
            .into_iter()
            .filter(|(p, _)| p.peer == PeerKind::Linux)
            .collect();
        summary.add(seed, &linux_only, classified);
        summary.seeds.1 += 1;
    }
}

fn shrink_all(summary: &mut Summary, o: &DstOptions, shared: &Shared) {
    let keys: Vec<Key> = summary
        .distinct
        .iter()
        .filter(|(_, d)| d.first.verdict != Verdict::Allowed && !d.first.pairing.contains("linux"))
        .map(|(k, _)| k.clone())
        .collect();
    for k in keys {
        let Some(d) = summary.distinct.get(&k) else {
            continue;
        };
        let s = generate(d.seed, o.linux_every, &o.draw);
        let (small, path) = shrink(&s, &k, 400, shared);
        if let Some(d) = summary.distinct.get_mut(&k) {
            let path = path
                .iter()
                .map(ToString::to_string)
                .collect::<Vec<_>>()
                .join(",");
            d.shrunk = Some(format!(
                "replay: --part dst --seed {} --seeds 1 --path {path}\n{small}",
                d.seed
            ));
        }
    }
}

fn render(summary: &Summary, o: &DstOptions, started: Instant) -> String {
    let mut t = String::new();
    let _ = writeln!(
        t,
        "\ndst: seeds {}..{} ({} in-process, {} against Linux), {:.1} s",
        o.seed,
        o.seed + o.seeds,
        summary.seeds.0,
        summary.seeds.1,
        started.elapsed().as_secs_f64()
    );
    if summary.lwip_skipped > 0 {
        let _ = writeln!(
            t,
            "  lwIP sat out {} seeds that can make IPv6 fragments (it aborts in ip6_reass, ip6_frag.c:655, seed 77; crashes in ip6_frag, seed 10819)",
            summary.lwip_skipped
        );
    }
    for (p, n) in &summary.runs {
        let failed = summary.ours_failed.get(p).copied().unwrap_or(0);
        let _ = writeln!(
            t,
            "  {p:<12} runs {n:>8}   with a finding on ours {failed:>6}"
        );
    }
    let mut order: Vec<&Distinct> = summary.distinct.values().collect();
    order.sort_by_key(|d| {
        (
            d.first.verdict,
            d.first.stack != "ours",
            d.first.stack,
            std::cmp::Reverse(d.seeds),
        )
    });
    for d in order {
        let c = &d.first;
        let what = match c.verdict {
            Verdict::Wrong => format!("{} wrong", c.stack),
            Verdict::EveryoneFails => format!("every stack under test fails against {}", c.stack),
            Verdict::Allowed => "allowed choice".into(),
            Verdict::Slow => format!(
                "slow with {} as the stack under test, unattributed",
                c.stack
            ),
        };
        let _ = writeln!(
            t,
            "\n{} [{what}] {} ({:?}; {}) on {} seeds; first seed {} on {}: {}",
            match c.verdict {
                Verdict::Allowed => "ALLOWED",
                Verdict::Slow => "SLOW",
                _ => "FINDING",
            },
            c.rule,
            c.level,
            c.rfc,
            d.seeds,
            d.seed,
            c.pairing,
            c.detail
        );
        if o.verbose {
            let _ = writeln!(t, "  seeds: {:?}", d.seed_list);
        }
        if let Some(s) = &d.shrunk {
            let _ = writeln!(t, "  shrunk:\n{}", indent(s));
        }
    }
    t
}

fn indent(s: &str) -> String {
    s.lines().fold(String::new(), |mut out, l| {
        let _ = writeln!(out, "    {l}");
        out
    })
}
