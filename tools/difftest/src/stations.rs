//! Random runs of a host among other stations on its link.
//!
//! The harness is every other station. Some answer for their addresses, some
//! late, some never do; routers advertise while the host tests its IPv6
//! address, and another station may claim that address. The program on the host
//! sends datagrams to them, they send it Echo Requests in fragments with
//! different ECN codepoints or without one of them, and strangers send SYNs from addresses that answer
//! nothing. A seed draws all of it ([`plan`]). Fictionet, smoltcp and Linux go
//! through the same plan, each by itself, and [`judge`] holds each to the RFCs.
//! What goes against an RFC that has no MUST for it is a note, which fails no run,
//! and what the RFCs leave open is counted.

use std::collections::BTreeMap;
use std::fmt::Write as _;
use std::net::IpAddr;
use std::path::PathBuf;
use std::sync::Mutex;

use crate::monitor::Event;
use crate::run::Outcome;
use crate::stack::{HostConfig, Stack};
use crate::suite::{Kind, Turns, trace, write_pcap};
use crate::vm::{Vm, VmConfig};
use host::{Host, InGuest, InProcess};
use judge::Judged;
use plan::{Plan, What};

mod frames;
pub mod host;
pub mod judge;
pub mod plan;

/// What the host and its program did.
#[derive(Debug, Default)]
pub struct Seen {
    /// Every frame, in the order it went.
    pub events: Vec<Event>,
    /// How late the time of a frame may be: a guest and its harness take turns on
    /// a busy machine.
    pub late_us: i64,
    /// What its program says.
    pub program: Program,
}

/// What the program on the host says at the end of a run.
#[derive(Debug, Default)]
pub struct Program {
    /// The items whose datagram the host took from it.
    pub taken: Vec<usize>,
    /// How many errors its IPv6 socket was told; `None` of a host that tells
    /// none.
    pub told: Option<u64>,
}

/// Something that happens in a run.
#[derive(Debug, Clone)]
enum Job {
    /// This frame goes to the host.
    Frame(Vec<u8>),
    /// The program sends the datagram of this item to this station.
    Say(usize, IpAddr),
}

/// The jobs of a run by their time, in microseconds, and of one time in the
/// order they came.
#[derive(Default)]
struct Jobs {
    at: BTreeMap<(i64, usize), Job>,
    count: usize,
}

impl Jobs {
    fn add(&mut self, at: i64, job: Job) {
        self.count += 1;
        self.at.insert((at, self.count), job);
    }
}

/// Takes `host` through `plan`.
pub fn play(plan: &Plan, host: &mut dyn Host) -> Seen {
    let mut jobs = Jobs::default();
    for (at, item) in plan.items.iter().enumerate() {
        if let What::Say(to) = item.what {
            jobs.add(item.at, Job::Say(at, plan.stations[to].address));
        }
        for (when, frame) in plan.frames(at) {
            jobs.add(when, Job::Frame(frame));
        }
    }
    for (when, frame) in plan.pieces() {
        jobs.add(when, Job::Frame(frame));
    }
    for frame in frames::question() {
        jobs.add(plan::TESTED_US, Job::Frame(frame));
    }
    let mut seen = Seen {
        late_us: host.late_us(),
        ..Seen::default()
    };
    let mut is_tested = false;
    let end = plan.end();
    while host.now() < end {
        let next = jobs.at.first_key_value().map_or(end, |(k, _)| k.0);
        // It gives what the host sent first, which may be before `next`.
        for frame in host.run(next.min(end), &mut seen.events) {
            let now = host.now();
            let Some((asked, by)) = frames::asked(&frame) else {
                continue;
            };
            let messages = if asked != IpAddr::V6(plan::HOST_V6) {
                plan.answer(asked, by).into_iter().collect()
            } else if std::mem::replace(&mut is_tested, true) {
                Vec::new()
            } else {
                // The first solicitation of the test (RFC 4862 5.4.2).
                plan.during_test()
            };
            for (after, message) in messages {
                jobs.add(now + after, Job::Frame(message));
            }
        }
        while let Some(job) = (jobs.at.first_entry()).filter(|e| e.key().0 <= host.now()) {
            match job.remove() {
                Job::Frame(frame) => host.hear(frame, &mut seen.events),
                Job::Say(at, to) => host.say(at, to),
            }
        }
    }
    seen.program = host.program();
    seen
}

/// How the part runs.
#[derive(Debug, Clone)]
pub struct StationsOptions {
    /// The seeds.
    pub seeds: std::ops::Range<u64>,
    /// Threads for the stacks of this process.
    pub threads: usize,
    /// Guests at once.
    pub linux_jobs: usize,
    /// The guest, if Linux takes part.
    pub linux: Option<VmConfig>,
    /// Whether the stacks of this process take part.
    pub sim: bool,
    /// Whether every run is printed.
    pub verbose: bool,
    /// Where the captures of failed runs go.
    pub out: PathBuf,
}

/// What stack `who` did in the run of `seed`.
struct Row {
    seed: u64,
    who: &'static str,
    judged: Judged,
    seen: Seen,
}

/// The run of `seed` on the stack of this process that `make` makes.
#[must_use]
pub fn run_one(seed: u64, make: &dyn Fn(&HostConfig) -> Box<dyn Stack>) -> (Seen, Judged) {
    let plan = Plan::draw(seed);
    let mut host = InProcess::new(make(&plan.host()), plan.busy_us);
    let run = play(&plan, &mut host);
    let judged = judge::judge(&plan, &run);
    (run, judged)
}

fn run_linux(seed: u64, config: &VmConfig) -> Result<(Seen, Judged), String> {
    let plan = Plan::draw(seed);
    let mut config = config.clone();
    config.dir = config.dir.join(format!("stations-{seed}"));
    let vm = Vm::boot(&config).map_err(|e| e.to_string())?;
    let mut host = InGuest::new(vm, &plan)?;
    let run = play(&plan, &mut host);
    let judged = judge::judge(&plan, &run);
    drop(host);
    let _ = std::fs::remove_dir_all(&config.dir);
    Ok((run, judged))
}

/// Runs every seed: the report, and whether Fictionet broke no rule.
///
/// # Panics
///
/// When a run does.
#[must_use]
pub fn run_all(options: &StationsOptions) -> (String, bool) {
    let rows: Mutex<Vec<Row>> = Mutex::default();
    let failed: Mutex<Vec<String>> = Mutex::default();
    let add = |seed, who, (seen, judged): (Seen, Judged)| {
        let row = Row {
            seed,
            who,
            judged,
            seen,
        };
        rows.lock().expect("no run panicked").push(row);
    };
    let (sim, linux) = (Mutex::new(options.seeds.clone()), options.seeds.clone());
    let linux = Mutex::new(linux);
    let next = |seeds: &Mutex<std::ops::Range<u64>>| seeds.lock().expect("no run panicked").next();
    std::thread::scope(|scope| {
        for _ in 0..if options.sim {
            options.threads.max(1)
        } else {
            0
        } {
            scope.spawn(|| {
                while let Some(seed) = next(&sim) {
                    for (who, kind) in [("ours", Kind::Ours), ("smol", Kind::Smol)] {
                        let make = |host: &HostConfig| kind.make(host, &Turns::default());
                        add(seed, who, run_one(seed, &make));
                    }
                }
            });
        }
        let Some(config) = &options.linux else {
            return;
        };
        for _ in 0..options.linux_jobs {
            scope.spawn(|| {
                while let Some(seed) = next(&linux) {
                    match run_linux(seed, config) {
                        Ok(row) => add(seed, "linux", row),
                        Err(e) => (failed.lock().expect("no run panicked"))
                            .push(format!("seed {seed} (linux): {e}")),
                    }
                }
            });
        }
    });
    let mut rows = rows.into_inner().expect("no run panicked");
    rows.sort_by_key(|row| (row.seed, row.who));
    let failed = failed.into_inner().expect("no run panicked");
    report(options, &rows, &failed)
}

fn report(options: &StationsOptions, rows: &[Row], failed: &[String]) -> (String, bool) {
    let mut text = String::new();
    for row in rows {
        let Row {
            seed,
            who,
            judged,
            seen,
        } = row;
        if judged.broken.is_empty() && !options.verbose {
            continue;
        }
        let _ = writeln!(
            text,
            "stations seed {seed} ({who}): {:?}",
            Plan::draw(*seed)
        );
        for broken in &judged.broken {
            let _ = writeln!(text, "  FINDING [{who}] {broken}");
        }
        for noted in &judged.noted {
            let _ = writeln!(text, "  note [{who}] {noted}");
        }
        let outcome = Outcome {
            events: seen.events.clone(),
            ..Outcome::default()
        };
        if options.verbose {
            for line in trace(&outcome) {
                let _ = writeln!(text, "    {line}");
            }
            for (what, n) in &judged.counts {
                let _ = writeln!(text, "  {what}: {n:?}");
            }
        }
        if !judged.broken.is_empty() {
            write_pcap(&options.out, &format!("stations-{seed}-{who}"), &outcome);
        }
    }
    let mut ok = failed.is_empty();
    for who in ["ours", "smol", "linux"] {
        let mine: Vec<&Row> = rows.iter().filter(|row| row.who == who).collect();
        if mine.is_empty() {
            continue;
        }
        let bad = mine.iter().filter(|r| !r.judged.broken.is_empty()).count();
        ok &= who != "ours" || bad == 0;
        summary(&mut text, who, &mine, bad);
    }
    for line in failed {
        let _ = writeln!(text, "stations: not run: {line}");
    }
    (text, ok)
}

/// What all runs of `who` gave, of which `bad` broke a rule: how often each note
/// came, with the first seeds, and the counts.
fn summary(text: &mut String, who: &str, mine: &[&Row], bad: usize) {
    let _ = writeln!(
        text,
        "stations ({who}): {} runs, {bad} with a rule broken",
        mine.len()
    );
    let mut notes: BTreeMap<&str, Vec<u64>> = BTreeMap::new();
    for (row, noted) in mine
        .iter()
        .flat_map(|r| r.judged.noted.iter().map(move |n| (r, n)))
    {
        let rule = noted.split(':').next().unwrap_or_default();
        notes.entry(rule).or_default().push(row.seed);
    }
    for (rule, mut seeds) in notes {
        let times = seeds.len();
        seeds.dedup();
        let _ = writeln!(
            text,
            "  note {rule}: {times} times in {} runs, seeds {:?}",
            seeds.len(),
            &seeds[..seeds.len().min(5)]
        );
    }
    let mut all: BTreeMap<&str, Vec<u64>> = BTreeMap::new();
    for (what, n) in mine.iter().flat_map(|r| &r.judged.counts) {
        all.entry(what).or_default().extend(n);
    }
    for (what, mut n) in all {
        n.sort_unstable();
        if let (Some(middle), Some(most)) = (n.get(n.len() / 2), n.last()) {
            let _ = writeln!(
                text,
                "  {what}: {} times, median {middle}, most {most}",
                n.len()
            );
        }
    }
}
