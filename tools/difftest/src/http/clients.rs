//! Clients that ask servers for whole exchanges: Fictionet's client beside
//! every server, and other clients beside Fictionet's server.

use std::fmt::Write;
use std::panic::{AssertUnwindSafe, catch_unwind};
use std::sync::Mutex;

use super::ask::{self, Ask, Got};
use super::talk::{Talk, check};
use super::tools::Tool;
use super::{HttpOptions, Peer, QUIET, client, each_seed};
use crate::dst::plan::Rng;

/// A client and a server.
enum Pair<'a> {
    /// Fictionet's client.
    Ours(&'a Peer),
    /// Another client, with Fictionet's server.
    Other(&'a Tool),
}

impl Pair<'_> {
    fn name(&self) -> String {
        match self {
            Self::Ours(server) => format!("fictionet's client and {}", server.name()),
            Self::Other(client) => format!("{}'s client and fictionet", client.kind.name()),
        }
    }

    /// Runs the exchange, and says what is wrong with it.
    fn run(&self, seed: u64, asks: &[Ask]) -> Option<(String, Vec<Talk>)> {
        let mut rng = Rng::new(seed);
        let (late, pipelines) = (rng.chance(30), rng.chance(50));
        let piece = rng.pick(&[1, 7, 100, 5000]);
        let exchange = || match self {
            Self::Ours(server) => Ok(ours(server, asks, late, pipelines, piece)),
            Self::Other(client) => client.run(seed, asks, late),
        };
        let hidden = match self {
            Self::Ours(server) => server.hidden(),
            Self::Other(_) => &[],
        };
        let done = catch_unwind(AssertUnwindSafe(exchange));
        match done.unwrap_or_else(|_| Err("a side panicked".into())) {
            Ok((talks, got)) => Some((check(asks, &talks, &got, hidden)?, talks)),
            Err(words) => Some((words, Vec::new())),
        }
    }
}

/// Fictionet's client, which opens connections until each request has its
/// answer or one brings none.
fn ours(
    server: &Peer,
    asks: &[Ask],
    late: bool,
    pipelines: bool,
    piece: usize,
) -> (Vec<Talk>, Vec<Got>) {
    let mut talks = Vec::new();
    let mut got = Vec::new();
    while got.len() < asks.len() {
        let mut link = server.link(late, 5 * QUIET);
        let (some, talk) = client::talk(&mut *link, &asks[got.len()..], pipelines, piece);
        talks.push(talk);
        if some.is_empty() {
            break;
        }
        got.extend(some);
    }
    (talks, got)
}

/// Runs the seeds on every pair. Gives the report, and whether every exchange
/// was right.
///
/// # Panics
///
/// When a thread did outside of an exchange.
#[must_use]
pub fn run_all(options: &HttpOptions, servers: &[Peer], tools: &[Tool]) -> (String, bool) {
    let pairs = servers.iter().map(Pair::Ours);
    let pairs: Vec<Pair<'_>> = pairs.chain(tools.iter().map(Pair::Other)).collect();
    // By pair: how many runs went wrong, and the first of them.
    let wrong = Mutex::new(vec![(0, String::new()); pairs.len()]);
    each_seed(options, |seed| {
        let asks = ask::draw(seed);
        for (index, pair) in pairs.iter().enumerate() {
            let Some((what, talks)) = pair.run(seed, &asks) else {
                continue;
            };
            let (count, text) = &mut wrong.lock().expect("no thread panicked")[index];
            *count += 1;
            if *count <= 3 {
                let _ = writeln!(text, "  seed {seed}: {what}");
                for Talk { sent, heard } in talks {
                    let _ = writeln!(text, "    > {}", sent.escape_ascii());
                    let _ = writeln!(text, "    < {}", heard.octets.escape_ascii());
                }
            }
        }
    });
    let wrong = wrong.into_inner().expect("no thread panicked");
    let mut report = String::new();
    for (pair, (count, text)) in pairs.iter().zip(&wrong) {
        let (name, runs) = (pair.name(), options.seeds);
        let _ = writeln!(report, "\n{name}: {runs} runs, {count} wrong\n{text}");
    }
    (report, wrong.iter().all(|(count, _)| *count == 0))
}
