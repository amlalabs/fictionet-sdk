//! Runs the explorations of the real code and says whether each found what
//! it should. `cargo xtask explore` runs this.
//!
//! ```text
//! explore [EXPLORATION]...
//! ```
//!
//! `explore --help` lists the explorations. With no names, it runs them
//! all. It prints every report, with how long
//! it took and the path to anything it found, and fails if any exploration
//! found other than what it expects.

use std::collections::HashSet;
use std::fmt::Debug;
use std::process::ExitCode;
use std::sync::OnceLock;
use std::time::{Duration, Instant};

use clap::{Parser, ValueEnum};

use fictionet::stdlib::codec::Side;
use fictionet::world::Mutation;

use fictionet_explore::world_core::{self, Bound, Variant, WorldCore};
use fictionet_explore::{
    After, Bounds, Expect, Model, Report, Verdict, Watch, audit, explore, explore_in_pieces,
    explore_set, prefixes, replay,
};

/// Far more than any exploration here needs; reaching it is no verdict.
const BOUNDS: Bounds = Bounds {
    states: 2_000_000,
    depth: 100_000,
};

/// For the explorations whose closed graphs pass [`BOUNDS`]. The 6 GB the
/// explorer runs in is the bound that holds them: this ceiling is above it.
const LARGE: Bounds = Bounds {
    states: 40_000_000,
    depth: 100_000,
};

/// For the set walk ([`explore_set`]), which keeps a 16-byte fingerprint a
/// state in a set made at its full size: 230 million fingerprints take a
/// table of 2^28 places, 4.3 GB, inside the 6 GB the explorer runs in.
const SET: Bounds = Bounds {
    states: 230_000_000,
    depth: 100_000,
};

/// The explorations, by name: each variant's name in kebab case, such as
/// `world-core`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, ValueEnum)]
enum Exploration {
    /// The world core with each proc's step a free choice among the core's
    /// primitives, which must hold, its cases of a shared node and of a
    /// tree, which must hold, and its ten controls, each of which
    /// must break the property it names.
    WorldCore,
}

impl Exploration {
    /// Runs it; returns how many of its cases did not find what they should.
    fn run(self) -> usize {
        match self {
            Exploration::WorldCore => {
                let core = |variant| WorldCore {
                    variant,
                    bound: match variant {
                        Variant::Holds => Bound::HOLDS,
                        Variant::Reading => Bound::READING,
                        Variant::Without(_) => Bound::MUTATIONS,
                        _ => Bound::CONTROLS,
                    },
                };
                let property = |broken: &world_core::Broken| broken.property();
                let kept = usize::from(!check(
                    "world core with the tree, every rule of the core kept",
                    &core(Variant::Without(Mutation::None)),
                    Expect::Holds,
                ));
                let without: usize = world_core::CONTROLS
                    .into_iter()
                    .map(|(mutation, broken, model)| {
                        let name = format!(
                            "world core with the tree, without the rule {mutation:?} takes out, as {model} (control)"
                        );
                        usize::from(!breaks(
                            &name,
                            &core(Variant::Without(mutation)),
                            broken,
                            property,
                        ))
                    })
                    .sum();
                kept + without
                    + failed([
                        check("world core", &core(Variant::Holds), Expect::Holds),
                        check(
                            "world core with children that read an inbox made in their node",
                            &core(Variant::Reading),
                            Expect::Holds,
                        ),
                        check(
                            "world core with a proc that declares nothing (control)",
                            &core(Variant::Silent),
                            Expect::Deadlock,
                        ),
                        check(
                            "world core with a proc that goes again for nothing (control)",
                            &core(Variant::Spins),
                            Expect::ClockStill,
                        ),
                        check(
                            "world core with a proc that goes again and arms a wake each step (control)",
                            &core(Variant::ArmsAndSpins),
                            Expect::ClockStill,
                        ),
                        check(
                            "world core with a proc that goes again and spawns a child each step (control)",
                            &core(Variant::SpawnsAndSpins),
                            Expect::ClockStill,
                        ),
                        check(
                            "world core with two procs that wait for each other (control)",
                            &core(Variant::Crossed),
                            Expect::Deadlock,
                        ),
                        breaks(
                            "world core under a lab that moves time with procs ready (control)",
                            &core(Variant::HastyLab),
                            world_core::Property::WakeOnce,
                            property,
                        ),
                        breaks(
                            "world core with an allocator that polls (control)",
                            &core(Variant::Polls),
                            world_core::Property::RoomFits,
                            property,
                        ),
                        check(
                            "world core with a wait at a shared node that only a timer frees",
                            &core(Variant::SharedRoom),
                            Expect::Holds,
                        ),
                        check(
                            "world core with small charges passing a wait until it reserves",
                            &core(Variant::SharedTraffic),
                            Expect::Holds,
                        ),
                        breaks(
                            "world core with small charges passing a wait that never reserves (control)",
                            &core(Variant::Starves),
                            world_core::Property::NoStarvation,
                            property,
                        ),
                        audited(
                            "world core with an end let go while a send on it waits for room",
                            &core(Variant::LetsGo),
                            Expect::Holds,
                        ),
                        check(
                            "world core with a tree whose root ends its branch",
                            &core(Variant::Tree),
                            Expect::Holds,
                        ),
                        breaks(
                            "world core with a root that says a twig under it is its branch's (control)",
                            &core(Variant::Strays),
                            world_core::Property::CancelReaches,
                            property,
                        ),
                        breaks(
                            "world core with a branch that notes its end before its twig's (control)",
                            &core(Variant::EndsFirst),
                            world_core::Property::ChildrenFirst,
                            property,
                        ),
                    ])
            }
        }
    }
}

/// Tokens the routing exploration sends from below.
const ROUTE_UP: u8 = 3;
/// Tokens the routing exploration sends from above.
const ROUTE_DOWN: u8 = 2;



/// How many of `met` are false.
fn failed<const N: usize>(met: [bool; N]) -> usize {
    met.into_iter().filter(|met| !met).count()
}




/// The most states one piece of an HTTP/2 stream-rule exploration keeps: at
/// about 15 KiB a state, it fits in the 6 GiB a run may take.
const PIECE: Bounds = Bounds {
    states: 300_000,
    depth: usize::MAX,
};

/// The property a control expects broken, and the test of a violation
/// that says it was that one.
type Breaks<'a, V> = (&'a str, &'a dyn Fn(&V) -> bool);






/// Explores `model`, and how long that took.
fn timed<M: Model>(model: &M) -> (Report<M::Choice, M::Violation>, Duration) {
    let began = Instant::now();
    let report = explore(model, BOUNDS);
    (report, began.elapsed())
}

/// As [`check`], within `bounds`.
fn check_within<M: Model>(name: &str, model: &M, expect: Expect, bounds: Bounds) -> bool {
    if audits_only() {
        return true;
    }
    let began = Instant::now();
    let report = explore(model, bounds);
    let took = began.elapsed();
    let met = expect.met_by(&report.verdict);
    let mark = if met { "ok" } else { "FAILED" };
    println!("{mark}: {name}, expected {expect:?}, in {took:.2?}, {report}");
    met
}

/// Walks every state of `model` within `bounds` with the set walk
/// ([`explore_set`]), prints the report, and says whether it met `expect`.
fn check_set<M: Model>(name: &str, model: &M, expect: Expect, bounds: Bounds) -> bool {
    if audits_only() {
        return true;
    }
    let began = Instant::now();
    let report = explore_set(model, bounds);
    let took = began.elapsed();
    let met = expect.met_by(&report.verdict);
    let mark = if met { "ok" } else { "FAILED" };
    println!("{mark}: {name}, set walk, expected {expect:?}, in {took:.2?}, {report}");
    met
}

/// Explores `model`, prints the report, and says whether it met `expect`.
fn check<M: Model>(name: &str, model: &M, expect: Expect) -> bool {
    if audits_only() {
        return true;
    }
    let (report, took) = timed(model);
    let met = expect.met_by(&report.verdict);
    let mark = if met { "ok" } else { "FAILED" };
    println!("{mark}: {name}, expected {expect:?}, in {took:.2?}, {report}");
    met
}

/// As [`check`], with the key audited: every merge must step alike with
/// the state it merged with ([`audit`]).
fn audited<M: Model>(name: &str, model: &M, expect: Expect) -> bool
where
    M::Choice: PartialEq,
{
    let began = Instant::now();
    let report = audit(model, BOUNDS);
    let took = began.elapsed();
    let met = expect.met_by(&report.verdict);
    let mark = if met { "ok" } else { "FAILED" };
    println!("{mark}: {name}, key audited, expected {expect:?}, in {took:.2?}, {report}");
    met
}

/// Explores `model`, prints the report, and says whether the first thing
/// it found is a state that breaks `property`, which `of` reads from a
/// violation.
fn breaks<M: Model, P: Debug + PartialEq>(
    name: &str,
    model: &M,
    property: P,
    of: impl Fn(&M::Violation) -> P,
) -> bool {
    if audits_only() {
        return true;
    }
    let (report, took) = timed(model);
    let met = matches!(
        &report.verdict,
        Verdict::Violated { violation, .. } if of(violation) == property
    );
    let mark = if met { "ok" } else { "FAILED" };
    println!("{mark}: {name}, expected a state that breaks {property:?}, in {took:.2?}, {report}");
    met
}

/// Explores `model`, prints the report, and says whether it found an
/// execution on which the recurring predicate fails, ending or cycling at
/// a state that still owes every one of `properties`, which `owed` reads
/// from the state its path replays to.
fn owes<M: Model, P: Debug + PartialEq>(
    name: &str,
    model: &M,
    properties: &[P],
    owed: impl Fn(&M::State) -> Vec<P>,
) -> bool {
    if audits_only() {
        return true;
    }
    let (report, took) = timed(model);
    let met = match &report.verdict {
        Verdict::Recurrence { path, .. } => {
            let owed = owed(&replay(model, path));
            properties.iter().all(|property| owed.contains(property))
        }
        _ => false,
    };
    let mark = if met { "ok" } else { "FAILED" };
    println!(
        "{mark}: {name}, expected an execution that never meets {properties:?}, in {took:.2?}, {report}"
    );
    met
}

/// Explores `model`, prints the report, and says whether it found the
/// liveness failure `expect` (a deadlock or a livelock) at a state that
/// still waits on `property`, which `pending` reads from the state its
/// path replays to.
fn stalls<M: Model, P: Copy + Debug + PartialEq>(
    name: &str,
    model: &M,
    expect: Expect,
    property: P,
    pending: impl Fn(&M::State) -> Option<P>,
) -> bool {
    if audits_only() {
        return true;
    }
    let (report, took) = timed(model);
    let path = match &report.verdict {
        Verdict::Deadlock { path } | Verdict::Livelock { path, .. } => Some(path),
        _ => None,
    };
    let met = expect.met_by(&report.verdict)
        && path.is_some_and(|path| pending(&replay(model, path)) == Some(property));
    let mark = if met { "ok" } else { "FAILED" };
    println!(
        "{mark}: {name}, expected {expect:?} waiting on {property:?}, in {took:.2?}, {report}"
    );
    met
}

/// Runs the named explorations, or all of them.
#[derive(Parser)]
struct Args {
    /// Run only audit calls, omitting unaudited baselines and controls.
    #[arg(long)]
    audits_only: bool,
    /// The explorations to run. With none, every one runs.
    #[arg(value_enum)]
    explorations: Vec<Exploration>,
}

static ARGS: OnceLock<Args> = OnceLock::new();

fn audits_only() -> bool {
    ARGS.get().is_some_and(|args| args.audits_only)
}

fn main() -> ExitCode {
    let args = ARGS.get_or_init(Args::parse);
    let explorations = &args.explorations;
    if args.audits_only {
        println!("Running audit calls only; unaudited baselines and controls are omitted.");
    }
    let chosen = if explorations.is_empty() {
        Exploration::value_variants().to_vec()
    } else {
        explorations.clone()
    };
    let failed: usize = chosen.into_iter().map(Exploration::run).sum();
    if failed == 0 {
        ExitCode::SUCCESS
    } else {
        println!("{failed} exploration(s) did not find what they should");
        ExitCode::FAILURE
    }
}
