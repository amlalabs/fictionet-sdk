//! Runs the explorations of the real code and says whether each found what
//! it should. `cargo xtask explore` runs this.
//!
//! ```text
//! explore [arena | runners | lab-clock | world-core | world-edge]...
//! ```
//!
//! With no names, it runs them all. It prints every report, with how long
//! it took and the path to anything it found, and fails if any exploration
//! found other than what it expects.

use std::fmt::Debug;
use std::process::ExitCode;
use std::time::{Duration, Instant};

use fictionet_explore::arena::ArenaCalls;
use fictionet_explore::lab_clock::{LabClock, Task};
use fictionet_explore::runners::{Carrier, DatagramRunner, Kind, Runner, StreamRunner};
use fictionet_explore::world_core::{self, Variant, WorldCore};
use fictionet_explore::datagrams::{self, DatagramRun};
use fictionet_explore::stream::{self, Stream};
use fictionet_explore::world_edge::{self, Adapter, Device, WorldEdge};
use fictionet_explore::{Bounds, Expect, Model, Report, Verdict, explore};

/// Far more than any exploration here needs; reaching it is no verdict.
const BOUNDS: Bounds = Bounds {
    states: 1_000_000,
    depth: 100_000,
};

/// The explorations, by name.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Exploration {
    /// The real arena from empty through every order of seven inserts
    /// and removes, which must hold.
    Arena,
    /// Both runners over the whole family of layers, every one of which
    /// must hold, and over the layer that never declares its timer, which
    /// must be a deadlock.
    Runners,
    /// A lab beside a task that spins, which must keep the clock still,
    /// beside one that waits for nothing, which must be a deadlock, and
    /// beside one that sleeps, which must hold.
    LabClock,
    /// The world core one proc's step at a time, which must hold, and its
    /// five controls, each of which must break the property it names.
    WorldCore,
    /// Two attachments' frames through the lanes, the edge and a world
    /// that may refuse, which must hold, and its two controls.
    WorldEdge,
    /// The stream runner over a connection that may refuse, split, close
    /// and reset, which must hold in three setups, and its five controls.
    Stream,
    /// The datagram runner over a socket that queues and may close, which
    /// must hold.
    Datagrams,
}

impl Exploration {
    const ALL: [Exploration; 7] = [
        Exploration::Arena,
        Exploration::Runners,
        Exploration::LabClock,
        Exploration::WorldCore,
        Exploration::WorldEdge,
        Exploration::Stream,
        Exploration::Datagrams,
    ];

    fn named(name: &str) -> Option<Exploration> {
        match name {
            "arena" => Some(Exploration::Arena),
            "runners" => Some(Exploration::Runners),
            "lab-clock" => Some(Exploration::LabClock),
            "world-core" => Some(Exploration::WorldCore),
            "world-edge" => Some(Exploration::WorldEdge),
            "stream" => Some(Exploration::Stream),
            "datagrams" => Some(Exploration::Datagrams),
            _ => None,
        }
    }

    /// Runs it; returns how many of its cases did not find what they should.
    fn run(self) -> usize {
        match self {
            Exploration::Arena => {
                let met = check(
                    "arena through every order of seven calls",
                    &ArenaCalls { calls: 7 },
                    Expect::Holds,
                );
                usize::from(!met)
            }
            Exploration::Runners => {
                let family: usize = Kind::ALL
                    .into_iter()
                    .map(|kind| both(kind, Expect::Holds))
                    .sum();
                family + both(Kind::Undeclared, Expect::Deadlock)
            }
            Exploration::LabClock => {
                let spins = check(
                    "lab clock beside a task that spins (control)",
                    &LabClock { task: Task::Spins },
                    Expect::ClockStill,
                );
                let hangs = check(
                    "lab clock beside a task that waits for nothing (control)",
                    &LabClock { task: Task::Hangs },
                    Expect::Deadlock,
                );
                let sleeps = check(
                    "lab clock beside a task that sleeps",
                    &LabClock { task: Task::Sleeps },
                    Expect::Holds,
                );
                failed([spins, hangs, sleeps])
            }
            Exploration::WorldCore => {
                let core = |variant| WorldCore { variant };
                let property = |broken: &world_core::Broken| broken.property();
                failed([
                    check("world core", &core(Variant::Holds), Expect::Holds),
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
                ])
            }
            Exploration::WorldEdge => {
                let property = |broken: &world_edge::Broken| broken.property();
                failed([
                    check(
                        "world edge",
                        &WorldEdge::new(Adapter::Edge, Device::Waits),
                        Expect::Holds,
                    ),
                    breaks(
                        "world edge with one shared queue that skips a refused frame (control)",
                        &WorldEdge::new(Adapter::SharedQueue, Device::Waits),
                        world_edge::Property::InOrder,
                        property,
                    ),
                    breaks(
                        "world edge with a device that pulls into a full lane (control)",
                        &WorldEdge::new(Adapter::Edge, Device::Pulls),
                        world_edge::Property::Bounded,
                        property,
                    ),
                ])
            }
            Exploration::Datagrams => {
                let met = check(
                    "the datagram runner",
                    &DatagramRun {
                        setup: datagrams::Setup::base(),
                    },
                    Expect::Holds,
                );
                usize::from(!met)
            }
            Exploration::Stream => {
                let property = |property: &stream::Property| *property;
                failed([
                    check(
                        "the stream runner",
                        &Stream::new(stream::Setup::base()),
                        Expect::Holds,
                    ),
                    check(
                        "the stream runner with memory that runs out",
                        &Stream::new(stream::Setup::memory()),
                        Expect::Holds,
                    ),
                    check(
                        "the stream runner under a stack that speaks on its timer",
                        &Stream::new(stream::Setup::speaks()),
                        Expect::Holds,
                    ),
                    breaks(
                        "the stream runner under a stack that ends before it writes (control)",
                        &Stream::control(stream::Wrong::EndBeforeWrites),
                        stream::Property::EndAfterWrites,
                        property,
                    ),
                    breaks(
                        "the stream runner under a stack that hides its child's wait (control)",
                        &Stream::control(stream::Wrong::HidesChildWait),
                        stream::Property::IdleNeedsQuiet,
                        property,
                    ),
                    check(
                        "the stream runner under a stack whose child has no waiter (control)",
                        &Stream::control(stream::Wrong::ChildNeverWakes),
                        Expect::Deadlock,
                    ),
                    check(
                        "the stream runner with no write limit (control)",
                        &Stream::control(stream::Wrong::NoWriteLimit),
                        Expect::Deadlock,
                    ),
                    breaks(
                        "the stream runner under a stack terminal while it reads (control)",
                        &Stream::control(stream::Wrong::TerminalWhileReading),
                        stream::Property::FinishNeedsInput,
                        property,
                    ),
                ])
            }
        }
    }
}

/// How many of `met` are false.
fn failed<const N: usize>(met: [bool; N]) -> usize {
    met.into_iter().filter(|met| !met).count()
}

/// Both runners over one layer; returns how many did not meet `expect`.
fn both(kind: Kind, expect: Expect) -> usize {
    !case::<DatagramRunner>(kind, expect) as usize + !case::<StreamRunner>(kind, expect) as usize
}

/// One runner over one layer, whose peer may send two inputs. Returns
/// whether it met `expect`.
fn case<C: Carrier>(kind: Kind, expect: Expect) -> bool {
    let name = format!("{} over {kind:?}", C::NAME);
    check(&name, &Runner::<C>::new(kind, 2), expect)
}

/// Explores `model`, and how long that took.
fn timed<M: Model>(model: &M) -> (Report<M::Choice, M::Violation>, Duration) {
    let began = Instant::now();
    let report = explore(model, BOUNDS);
    (report, began.elapsed())
}

/// Explores `model`, prints the report, and says whether it met `expect`.
fn check<M: Model>(name: &str, model: &M, expect: Expect) -> bool {
    let (report, took) = timed(model);
    let met = expect.met_by(&report.verdict);
    let mark = if met { "ok" } else { "FAILED" };
    println!("{mark}: {name}, expected {expect:?}, in {took:.2?}, {report}");
    met
}

/// Explores `model`, prints the report, and says whether the first thing
/// it found is a state that breaks `property`, which `of` reads from a
/// violation.
fn breaks<M: Model, P: Copy + Debug + PartialEq>(
    name: &str,
    model: &M,
    property: P,
    of: impl Fn(&M::Violation) -> P,
) -> bool {
    let (report, took) = timed(model);
    let met = matches!(
        &report.verdict,
        Verdict::Violated { violation, .. } if of(violation) == property
    );
    let mark = if met { "ok" } else { "FAILED" };
    println!("{mark}: {name}, expected a state that breaks {property:?}, in {took:.2?}, {report}");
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
                    eprintln!(
                        "unknown exploration {name}: expected arena, runners, lab-clock, \
                         world-core or world-edge"
                    );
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
