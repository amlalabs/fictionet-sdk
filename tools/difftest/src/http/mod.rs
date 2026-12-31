//! HTTP/1.1: Fictionet's engine beside other servers on the same octets.
//!
//! [`draw`] makes a run from a seed: some requests on one connection, right
//! ones or with something odd or wrong in one, cut into pieces. [`link`] sends it to each
//! server, whose application says in its response what it understood
//! ([`seen`]). [`judge`](mod@judge) holds every server to the ways in which the RFCs let
//! the octets be read ([`reading`]), and names the passage behind every
//! difference between two servers.
//!
//! [`clients`] turns this round: clients that are asked for the same requests
//! ([`ask`]), and a server that answers them.

pub mod answers;
pub mod ask;
pub mod client;
pub mod clients;
pub mod draw;
pub mod engine;
#[cfg(feature = "hyper")]
pub mod hyper;
pub mod judge;
pub mod link;
pub mod odd;
pub mod ours;
pub mod outside;
pub mod passage;
pub mod reading;
pub mod reply;
pub mod report;
pub mod run;
pub mod scgi;
pub mod seen;
pub mod talk;
pub mod tools;
pub mod uri;

use std::panic::AssertUnwindSafe;
use std::path::PathBuf;
use std::sync::Mutex;
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::Duration;

use judge::{Finding, Heard, Verdict, judge};
use link::Link;
use outside::{Kind, Program};
use report::Report;
use run::Run;
use tools::Tool;

/// What `--part http` runs.
#[derive(Clone, Debug)]
pub struct HttpOptions {
    /// The first seed.
    pub seed: u64,
    /// How many seeds.
    pub seeds: u64,
    /// Make the first run of each finding as small as it can be.
    pub shrink: bool,
    /// Print every run.
    pub verbose: bool,
    /// How many seeds run at once.
    pub threads: usize,
    /// The outside servers that take part, with their programs.
    pub programs: Vec<(Kind, PathBuf)>,
    /// The outside clients, with their programs.
    pub tools: Vec<(tools::Kind, PathBuf)>,
}

/// Reads `NAME=PATH`, the way that an option names a program of one of `kinds`.
///
/// # Errors
///
/// When none of them has this name.
pub fn named<K: Copy>(
    value: &str,
    kinds: &[K],
    name: impl Fn(K) -> &'static str,
) -> Result<(K, PathBuf), String> {
    let (wanted, path) = value.split_once('=').ok_or("NAME=PATH names a program")?;
    let kind = kinds.iter().find(|kind| name(**kind) == wanted);
    let kind = kind.ok_or_else(|| format!("no program is named {wanted}"))?;
    Ok((*kind, path.into()))
}

/// A server that takes part.
#[derive(Debug)]
pub enum Peer {
    /// Fictionet's engine.
    Ours,
    /// hyper.
    #[cfg(feature = "hyper")]
    Hyper,
    /// A program of its own.
    Outside(Program),
}

impl Peer {
    /// The name in the report.
    #[must_use]
    pub const fn name(&self) -> &'static str {
        match self {
            Self::Ours => "fictionet",
            #[cfg(feature = "hyper")]
            Self::Hyper => "hyper",
            Self::Outside(program) => program.kind.name(),
        }
    }

    /// The fields that the server does not hand to its application.
    const fn hidden(&self) -> &'static [&'static str] {
        if let Self::Outside(program) = self {
            program.kind.hidden()
        } else {
            &[]
        }
    }

    /// Opens a connection. Fictionet's application answers `late` or not. A
    /// server in another process counts as quiet after `patience`.
    fn link(&self, late: bool, patience: Duration) -> Box<dyn Link> {
        match self {
            Self::Ours => Box::new(ours::Server::new(late)),
            #[cfg(feature = "hyper")]
            Self::Hyper => Box::new(hyper::Server::default()),
            Self::Outside(program) => Box::new(program.connect(patience)),
        }
    }

    /// Sends `run` and judges the answers.
    fn judge(&self, run: &Run, patience: Duration) -> (Heard, Verdict) {
        let heard = caught(|| link::send(&mut *self.link(run.late, patience), run));
        let verdict = judge(run, &heard, self.hidden());
        (heard, verdict)
    }

    /// Like [`Peer::judge`], but a program is asked again before it is
    /// blamed: on a slow machine it can look quiet.
    fn judge_twice(&self, run: &Run) -> (Heard, Verdict) {
        let first = self.judge(run, QUIET);
        if matches!(self, Self::Outside(_)) && first.1.finding.is_some() {
            return self.judge(run, 5 * QUIET);
        }
        first
    }
}

/// What `hear` gives, or that it panicked.
fn caught(hear: impl FnOnce() -> Heard) -> Heard {
    let heard = std::panic::catch_unwind(AssertUnwindSafe(hear));
    heard.unwrap_or_else(|_| Heard {
        panicked: true,
        ..Heard::default()
    })
}

/// After how long a server in another process counts as quiet.
const QUIET: Duration = Duration::from_secs(1);

/// The smallest run found on which `peer` still does what `finding` says, and
/// the finding there.
fn shrink(peer: &Peer, run: &Run, finding: &Finding) -> (Run, Finding) {
    let mut best = (run.clone(), finding.clone());
    let same = |run: Run| {
        let found = peer.judge(&run, QUIET).1.finding?;
        (found.kind() == finding.kind()).then_some((run, found))
    };
    while let Some(smaller) = best.0.smaller().into_iter().find_map(same) {
        best = smaller;
    }
    best
}

/// Does `work` for each seed, on all threads.
fn each_seed(options: &HttpOptions, work: impl Fn(u64) + Sync) {
    let next = AtomicU64::new(options.seed);
    let end = options.seed + options.seeds;
    let one = || Some(next.fetch_add(1, Ordering::Relaxed)).filter(|seed| *seed < end);
    std::thread::scope(|scope| {
        for _ in 0..options.threads.max(1) {
            scope.spawn(|| std::iter::from_fn(one).for_each(&work));
        }
    });
}

/// Runs the seeds on every server and client. Gives the report, and whether
/// Fictionet broke no rule and every difference has its passage.
///
/// # Panics
///
/// When a server in this process does.
#[must_use]
pub fn run_all(options: &HttpOptions) -> (String, bool) {
    let mut peers = vec![
        Peer::Ours,
        #[cfg(feature = "hyper")]
        Peer::Hyper,
    ];
    let programs = options.programs.iter();
    peers.extend(programs.map(|(kind, path)| Peer::Outside(Program::start(*kind, path))));
    let report = Mutex::new(Report::new(&peers));
    each_seed(options, |seed| {
        let run = draw::draw(seed);
        let heard: Vec<(Heard, Verdict)> = peers.iter().map(|p| p.judge_twice(&run)).collect();
        let mut report = report.lock().expect("no thread panicked");
        report.add(seed, &run, &heard, options.verbose);
    });
    let mut report = report.into_inner().expect("no thread panicked");
    if options.shrink {
        report.shrink();
    }
    let (mut text, servers) = report.finish();
    let tools = options.tools.iter();
    let tools: Vec<Tool> = tools.map(|(kind, path)| Tool::new(*kind, path)).collect();
    let (more, clients) = clients::run_all(options, &peers, &tools);
    text.push_str(&more);
    (text, servers && clients)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn the_engine_and_hyper_agree_with_the_rfc() {
        let options = HttpOptions {
            seed: 1,
            seeds: 2000,
            shrink: false,
            verbose: false,
            threads: 4,
            programs: Vec::new(),
            tools: Vec::new(),
        };
        let (text, ok) = run_all(&options);
        assert!(ok, "{text}");
    }
}
