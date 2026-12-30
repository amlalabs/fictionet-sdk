//! What the runs found, by server and passage.

use std::collections::BTreeMap;
use std::fmt::Write;

use super::judge::{Compared, Finding, Heard, Verdict, compare};
use super::passage::Passage;
use super::run::Run;
use super::{Peer, shrink};

/// A finding, how often there was one like it, and its first run.
struct Found {
    count: u64,
    seed: u64,
    run: Run,
    finding: Finding,
}

/// How Fictionet and another server compared.
#[derive(Default)]
struct Pair {
    same: u64,
    /// Runs on which one of the two broke a rule.
    wrong: u64,
    /// The passages that allow a difference, with how often and the first
    /// seed.
    allowed: BTreeMap<Passage, (u64, u64)>,
    /// The seeds of differences without a passage.
    unplaced: Vec<u64>,
}

/// What is odd about a run, and whether that comes after the finding.
type Odd = Option<(bool, &'static str)>;

/// The counts of all runs. The first server is Fictionet's.
pub struct Report<'a> {
    peers: &'a [Peer],
    runs: u64,
    pairs: Vec<Pair>,
    /// By server, passage and what is odd about the request.
    found: BTreeMap<(usize, Passage, Odd), Found>,
    text: String,
    /// The runs of the findings are small enough to show.
    small: bool,
}

impl<'a> Report<'a> {
    /// No runs yet.
    #[must_use]
    pub fn new(peers: &'a [Peer]) -> Self {
        Self {
            peers,
            runs: 0,
            pairs: peers.iter().skip(1).map(|_| Pair::default()).collect(),
            found: BTreeMap::new(),
            text: String::new(),
            small: false,
        }
    }

    /// Counts a run with what each server said to it.
    pub fn add(&mut self, seed: u64, run: &Run, heard: &[(Heard, Verdict)], verbose: bool) {
        self.runs += 1;
        if verbose {
            let _ = write!(self.text, "seed {seed}\n{run}");
            for (peer, (heard, verdict)) in self.peers.iter().zip(heard) {
                let octets = heard.octets.escape_ascii();
                let _ = writeln!(self.text, "  {} < {octets}", peer.name());
                if let Some(finding) = &verdict.finding {
                    let _ = writeln!(self.text, "  {} {}", finding.what, finding.passage);
                }
            }
        }
        for (peer, (_, verdict)) in heard.iter().enumerate() {
            let Some(finding) = &verdict.finding else {
                continue;
            };
            let odd = run.odd.map(|(index, name)| (index > finding.request, name));
            let found = self
                .found
                .entry((peer, finding.passage, odd))
                .or_insert_with(|| Found {
                    count: 0,
                    seed,
                    run: run.clone(),
                    finding: finding.clone(),
                });
            found.count += 1;
        }
        let ours = &heard[0].1;
        for (pair, (_, theirs)) in self.pairs.iter_mut().zip(&heard[1..]) {
            if ours.finding.is_some() || theirs.finding.is_some() {
                pair.wrong += 1;
                continue;
            }
            match compare(ours, theirs) {
                Compared::Same => pair.same += 1,
                Compared::Allowed(passage) => {
                    pair.allowed.entry(passage).or_insert((0, seed)).0 += 1;
                }
                Compared::Unplaced => pair.unplaced.push(seed),
            }
        }
    }

    /// Makes the first run of each finding small.
    pub fn shrink(&mut self) {
        self.small = true;
        let peers = self.peers;
        std::thread::scope(|scope| {
            for ((peer, ..), found) in &mut self.found {
                scope.spawn(move || {
                    (found.run, found.finding) = shrink(&peers[*peer], &found.run, &found.finding);
                });
            }
        });
    }

    /// The text, and whether Fictionet passed.
    #[must_use]
    pub fn finish(self) -> (String, bool) {
        let mut text = self.text;
        let _ = writeln!(text, "http: {} runs", self.runs);
        let mut last = None;
        for ((peer, passage, odd), found) in &self.found {
            if last != Some((peer, passage)) {
                let _ = writeln!(text, "\n{} against {passage}", self.peers[*peer].name());
                last = Some((peer, passage));
            }
            let odd = match odd {
                Some((true, name)) => format!("before {name}"),
                Some((false, name)) => (*name).to_string(),
                None => "nothing odd".to_string(),
            };
            let (count, seed) = (found.count, found.seed);
            let _ = writeln!(text, "  {count} runs with {odd}, first seed {seed}");
            if self.small {
                let Finding { request, what, .. } = &found.finding;
                let _ = writeln!(text, "    request {request}: {what}\n{}", found.run);
            }
        }
        for (peer, pair) in self.peers.iter().skip(1).zip(&self.pairs) {
            let allowed: u64 = pair.allowed.values().map(|(count, _)| count).sum();
            let _ = writeln!(
                text,
                "\nfictionet and {}: {} the same, {allowed} allowed to differ, {} with a rule broken, {} unexplained {:?}",
                peer.name(),
                pair.same,
                pair.wrong,
                pair.unplaced.len(),
                &pair.unplaced[..pair.unplaced.len().min(8)],
            );
            for (passage, (count, seed)) in &pair.allowed {
                let _ = writeln!(text, "  {count} (seed {seed}): {passage}");
            }
        }
        let ours_broke = self.found.keys().any(|(peer, ..)| *peer == 0);
        let ok = !ours_broke && self.pairs.iter().all(|pair| pair.unplaced.is_empty());
        (text, ok)
    }
}
