//! `--part router`: Fictionet's router and Linux's get the same packets, and
//! must send the same, but for what `allowed` names.
//!
//! Both stand between two Ethernet links with the same addresses, routes and
//! hosts. `cases` are packets written by hand, one thing a router must do
//! each; `random` draws more from a seed.
#![allow(missing_docs, reason = "used by this part alone")]

pub mod allowed;
mod cases;
mod compare;
mod hosts;
mod machine;
mod packets;
mod random;

use std::collections::BTreeMap;
use std::fmt::Write as _;
use std::io;

use crate::dst::plan::Rng;
use crate::vm::VmConfig;
use cases::Step;
use compare::{Seen, kind, seen, text};
use hosts::{Links, Talk, is_there, talk};
use machine::{Linux, Machine, Ours, Sent};

/// How many packets a seed draws.
const DRAWS: u64 = 200;

/// What to run.
pub struct RouterOptions {
    /// The case with this name alone.
    pub only: Option<String>,
    pub seed: u64,
    pub seeds: u64,
    pub linux_jobs: usize,
    pub verbose: bool,
}

/// What the routers sent differently.
struct Difference {
    /// The case, or the seed and the packet's number.
    name: String,
    given: Vec<u8>,
    linux: Vec<Seen>,
    ours: Vec<Seen>,
}

impl Difference {
    /// The words that differences of one cause share.
    fn sort(&self) -> String {
        let kinds = |all: &[Seen]| -> String {
            let words: Vec<String> = all.iter().map(|one| kind(&self.given, one)).collect();
            if words.is_empty() {
                "nothing".into()
            } else {
                words.join(" + ")
            }
        };
        let (linux, ours) = (kinds(&self.linux), kinds(&self.ours));
        if linux != ours {
            return format!("linux: {linux}\n   ours: {ours}");
        }
        let pairs = self.linux.iter().zip(&self.ours);
        let at: Vec<usize> = pairs
            .flat_map(|((_, a), (_, b))| (0..a.len().min(b.len())).filter(|&at| a[at] != b[at]))
            .take(8)
            .collect();
        format!("both: {linux}\n   but octets {at:?} of the frame differ")
    }

    fn text(&self) -> String {
        let mut out = format!("  {}: given {}\n", self.name, text(&self.given));
        for (who, all) in [("linux", &self.linux), ("ours", &self.ours)] {
            for (port, frame) in all {
                let _ = writeln!(out, "    {who} p{port} {}", text(frame));
            }
        }
        out
    }
}

/// What came out in a case: packets, answers, and requests for hosts that are
/// not there.
fn all_seen(sent: &[Sent]) -> Vec<Seen> {
    let mut all = seen(sent);
    for one in sent {
        let is_answer = match one.frame.get(12..14) {
            Some([8, 6]) => one.frame.get(21) == Some(&2),
            Some([0x86, 0xdd]) => one.frame[20] == 58 && one.frame.get(54) == Some(&136),
            _ => false,
        };
        let is_for_none = matches!(talk(&one.frame), Some(Talk::Asks(ip))
            if (200..=220).contains(&ip[ip.len() - 1]));
        if is_answer | is_for_none {
            all.push((one.port, asked_or_told(&one.frame)));
        }
    }
    all.sort();
    all
}

/// The part of ARP or Neighbor Discovery in `frame` that two routers share:
/// not the padding, nor for a Neighbor Solicitation which of the router's
/// addresses it is from (RFC 4861 section 7.2.2 lets it take any).
fn asked_or_told(frame: &[u8]) -> Vec<u8> {
    match (frame[12], frame.get(54)) {
        (8, _) => frame[..42].to_vec(),
        (_, Some(135)) => [&frame[..14], &frame[38..56], &frame[62..78]].concat(),
        _ => frame.to_vec(),
    }
}

/// `frame` as long as Ethernet makes it.
fn padded(frame: &[u8]) -> Vec<u8> {
    let mut frame = frame.to_vec();
    frame.resize(frame.len().max(60), 0);
    frame
}

fn run_case<M: Machine>(links: &mut Links<M>, steps: &[Step]) -> io::Result<Vec<Sent>> {
    let mut sent = Vec::new();
    links.machine.rest();
    for step in steps {
        match step {
            Step::Give(port, frame) => {
                links.machine.give(*port, &padded(frame));
            }
            Step::Run(ms) => sent.extend(links.run(*ms)),
        }
    }
    sent.extend(links.settle().ok_or_else(stopped)?);
    let is_for_none =
        |one: &Sent| matches!(talk(&one.frame), Some(Talk::Asks(ip)) if !is_there(&ip));
    if steps.len() == 1 && sent.iter().any(is_for_none) {
        // Until it gives up.
        sent.extend(links.run(5000));
        sent.extend(links.settle().ok_or_else(stopped)?);
    }
    Ok(sent)
}

fn stopped() -> io::Error {
    io::Error::other("the router passes no packets on any more")
}

/// The cases on one guest.
fn run_cases(config: &VmConfig, options: &RouterOptions) -> io::Result<(String, Vec<Difference>)> {
    let (mut linux, mut ours) = pair(config, 0)?;
    let mut differences = Vec::new();
    let mut out = format!("router: Linux {}\n", linux.machine.release());
    for (name, steps) in cases::all() {
        if options.only.as_ref().is_some_and(|only| only != name) {
            continue;
        }
        let (theirs, own) = (run_case(&mut linux, &steps)?, run_case(&mut ours, &steps)?);
        let (a, b) = (all_seen(&theirs), all_seen(&own));
        if options.verbose {
            let _ = writeln!(out, "{name}: {}", if a == b { "same" } else { "differs" });
            for (who, all) in [("linux", &theirs), ("ours", &own)] {
                for one in all {
                    let _ = writeln!(
                        out,
                        "    {who} {} p{} {}",
                        one.at_ms,
                        one.port,
                        text(&one.frame)
                    );
                }
            }
        }
        let given = steps.iter().find_map(|step| match step {
            Step::Give(_, frame) => Some(frame.clone()),
            Step::Run(_) => None,
        });
        if a != b {
            differences.push(Difference {
                name: name.to_owned(),
                given: given.unwrap_or_default(),
                linux: a,
                ours: b,
            });
        }
    }
    Ok((out, differences))
}

/// Both routers, with their neighbors' first questions answered.
fn pair(config: &VmConfig, seed: u64) -> io::Result<(Links<Linux>, Links<Ours>)> {
    let mut linux = Links::new(Linux::boot(config)?);
    let mut ours = Links::new(Ours::new(seed as u8));
    // The tests of their link-local addresses end meanwhile.
    linux.run(3000);
    ours.run(3000);
    linux.settle().ok_or_else(stopped)?;
    ours.settle().ok_or_else(stopped)?;
    Ok((linux, ours))
}

/// The random packets of every `jobs`th seed from `first` on, on one guest.
fn run_seeds(
    config: &VmConfig,
    options: &RouterOptions,
    first: u64,
    jobs: u64,
) -> io::Result<Vec<Difference>> {
    let mut differences = Vec::new();
    let (mut linux, mut ours) = pair(config, first)?;
    let mut seed = options.seed + first;
    while seed < options.seed + options.seeds {
        let mut rng = Rng::new(seed);
        for at in 0..DRAWS {
            let (port, given) = random::draw(&mut rng);
            let step = [Step::Give(port, given.clone())];
            let one = |sent: io::Result<Vec<Sent>>| {
                let name = format!("seed {seed} packet {at}: {}", text(&given));
                sent.map(|sent| seen(&sent))
                    .map_err(|error| io::Error::other(format!("{name}: {error}")))
            };
            let theirs = one(run_case(&mut linux, &step))?;
            let own = one(run_case(&mut ours, &step))?;
            if theirs != own {
                differences.push(Difference {
                    name: format!("seed {seed} packet {at}"),
                    given,
                    linux: theirs,
                    ours: own,
                });
            }
        }
        seed += jobs;
    }
    Ok(differences)
}

/// Whether a case has this name.
#[must_use]
pub fn has_case(name: &str) -> bool {
    cases::all().iter().any(|(case, _)| *case == name)
}

/// Runs the cases, then the seeds; gives the report, and whether both routers
/// sent the same everywhere.
#[must_use]
pub fn run_all(options: &RouterOptions, config: &VmConfig) -> (String, bool) {
    let (mut out, mut differences) = match run_cases(config, options) {
        Ok(done) => done,
        Err(error) => return (format!("router: {error}\n"), false),
    };
    let jobs = if options.only.is_some() {
        0
    } else {
        options.linux_jobs as u64
    };
    let mut ok = true;
    std::thread::scope(|scope| {
        let runs: Vec<_> = (0..jobs)
            .map(|first| {
                let config = VmConfig {
                    dir: config.dir.join(first.to_string()),
                    ..config.clone()
                };
                scope.spawn(move || run_seeds(&config, options, first, jobs))
            })
            .collect();
        for run in runs {
            match run.join() {
                Ok(Ok(more)) => differences.extend(more),
                Ok(Err(error)) => {
                    ok = false;
                    let _ = writeln!(out, "router: {error}");
                }
                Err(panic) => std::panic::resume_unwind(panic),
            }
        }
    });
    let mut reasons: BTreeMap<&str, usize> = BTreeMap::new();
    differences.retain(|one| {
        let reason = allowed::why(&padded(&one.given), &one.linux, &one.ours);
        if let Some(reason) = reason {
            *reasons.entry(reason).or_default() += 1;
        }
        reason.is_none()
    });
    for (reason, count) in &reasons {
        let _ = writeln!(out, "{count} times as DEVIATIONS says: {reason}");
    }
    let mut sorts: BTreeMap<String, Vec<&Difference>> = BTreeMap::new();
    for difference in &differences {
        sorts.entry(difference.sort()).or_default().push(difference);
    }
    let mut sorts: Vec<_> = sorts.into_iter().collect();
    sorts.sort_by_key(|(_, all)| std::cmp::Reverse(all.len()));
    for (sort, all) in &sorts {
        let _ = writeln!(out, "{} times {sort}", all.len());
        for difference in all.iter().take(2) {
            out += &difference.text();
        }
    }
    let drawn = if jobs == 0 { 0 } else { options.seeds * DRAWS };
    let _ = writeln!(
        out,
        "router: {drawn} random packets, {} differences of {} sorts",
        differences.len(),
        sorts.len()
    );
    (out, ok && differences.is_empty())
}
