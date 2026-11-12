//! Runs the explorations of the real code and says whether each found what
//! it should. `cargo xtask explore` runs this.
//!
//! ```text
//! explore [runners | lab-clock]...
//! ```
//!
//! With no names, it runs them all. It prints every report, with the path
//! to anything it found, and fails if any exploration found other than
//! what it expects.

use std::process::ExitCode;

use fictionet_explore::lab_clock::{LabClock, Task};
use fictionet_explore::runners::{Carrier, DatagramRunner, Kind, Runner, StreamRunner};
use fictionet_explore::{Bounds, Expect, Model, explore};

/// Far more than any exploration here needs; reaching it is no verdict.
const BOUNDS: Bounds = Bounds {
    states: 1_000_000,
    depth: 100_000,
};

/// The explorations, by name.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Exploration {
    /// Both runners over the whole family of layers. Every one must hold.
    Runners,
    /// A lab beside a task that spins, which must keep the clock still,
    /// and beside one that sleeps, which must hold.
    LabClock,
}

impl Exploration {
    const ALL: [Exploration; 2] = [Exploration::Runners, Exploration::LabClock];

    fn named(name: &str) -> Option<Exploration> {
        match name {
            "runners" => Some(Exploration::Runners),
            "lab-clock" => Some(Exploration::LabClock),
            _ => None,
        }
    }

    /// Runs it; returns how many of its cases did not find what they should.
    fn run(self) -> usize {
        match self {
            Exploration::Runners => Kind::ALL
                .into_iter()
                .map(|kind| {
                    case::<DatagramRunner>(kind) as usize + case::<StreamRunner>(kind) as usize
                })
                .sum(),
            Exploration::LabClock => {
                let spins = check(
                    "lab clock beside a task that spins (control)",
                    &LabClock { task: Task::Spins },
                    Expect::ClockStill,
                );
                let sleeps = check(
                    "lab clock beside a task that sleeps",
                    &LabClock { task: Task::Sleeps },
                    Expect::Holds,
                );
                !spins as usize + !sleeps as usize
            }
        }
    }
}

/// One runner over one layer, whose peer may send two inputs. Returns
/// whether it did not hold.
fn case<C: Carrier>(kind: Kind) -> bool {
    let name = format!("{} over {kind:?}", C::NAME);
    !check(&name, &Runner::<C>::new(kind, 2), Expect::Holds)
}

/// Explores `model`, prints the report, and says whether it met `expect`.
fn check<M: Model>(name: &str, model: &M, expect: Expect) -> bool {
    let report = explore(model, BOUNDS);
    let met = expect.met_by(&report.verdict);
    let mark = if met { "ok" } else { "FAILED" };
    println!("{mark}: {name}, expected {expect:?}, {report}");
    met
}

fn main() -> ExitCode {
    let names: Vec<String> = std::env::args().skip(1).collect();
    let chosen = if names.is_empty() {
        Exploration::ALL.to_vec()
    } else {
        let mut chosen = Vec::new();
        for name in &names {
            match Exploration::named(name) {
                Some(exploration) => chosen.push(exploration),
                None => {
                    eprintln!("unknown exploration {name}: expected runners or lab-clock");
                    return ExitCode::FAILURE;
                }
            }
        }
        chosen
    };
    let failed: usize = chosen.into_iter().map(Exploration::run).sum();
    if failed == 0 {
        ExitCode::SUCCESS
    } else {
        println!("{failed} exploration(s) did not find what they should");
        ExitCode::FAILURE
    }
}
