//! Runs the explorations of the real code and says whether each found what
//! it should. `cargo xtask explore` runs this.
//!
//! ```text
//! explore [arena | runners | lab-clock | world-core | world-edge | codec | observer | dissector | dissector-tls]...
//! ```
//!
//! With no names, it runs them all. It prints every report, with how long
//! it took and the path to anything it found, and fails if any exploration
//! found other than what it expects.

use std::fmt::Debug;
use std::process::ExitCode;
use std::time::{Duration, Instant};

use fictionet_explore::arena::ArenaCalls;
use fictionet_explore::codec::{DemuxModel, Reply};
use fictionet_explore::lab_clock::{LabClock, Task};
use fictionet_explore::runners::{Carrier, DatagramRunner, Kind, Runner, StreamRunner};
use fictionet_explore::world_core::{self, Variant, WorldCore};
use fictionet_explore::world_edge::{self, Adapter, Device, WorldEdge};
use fictionet_explore::{Bounds, Expect, Model, Report, Verdict, explore};

/// Far more than any exploration here needs; reaching it is no verdict.
const BOUNDS: Bounds = Bounds {
    states: 2_000_000,
    depth: 100_000,
};

/// The explorations, by name.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Exploration {
    Codec,
    Observer,
    Dissector,
    DissectorTls,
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
}

impl Exploration {
    const ALL: [Exploration; 9] = [
        Exploration::Codec,
        Exploration::Observer,
        Exploration::Dissector,
        Exploration::DissectorTls,
        Exploration::Arena,
        Exploration::Runners,
        Exploration::LabClock,
        Exploration::WorldCore,
        Exploration::WorldEdge,
    ];

    fn named(name: &str) -> Option<Exploration> {
        match name {
            "codec" => Some(Exploration::Codec),
            "observer" => Some(Exploration::Observer),
            "dissector" => Some(Exploration::Dissector),
            "dissector-tls" => Some(Exploration::DissectorTls),
            "arena" => Some(Exploration::Arena),
            "runners" => Some(Exploration::Runners),
            "lab-clock" => Some(Exploration::LabClock),
            "world-core" => Some(Exploration::WorldCore),
            "world-edge" => Some(Exploration::WorldEdge),
            _ => None,
        }
    }

    /// Runs it; returns how many of its cases did not find what they should.
    fn run(self) -> usize {
        match self {
            Exploration::Dissector => dissectors(),
            Exploration::DissectorTls => failed([
                check(
                    "TLS records with early and refused data",
                    &fictionet_explore::dissector_tls::TlsRecords::new(true, 1, true),
                    Expect::Holds,
                ),
                check(
                    "TLS records through two key updates",
                    &fictionet_explore::dissector_tls::TlsRecords::new(false, 2, false),
                    Expect::Holds,
                ),
                breaks(
                    "TLS inner protocol drops gaps (control)",
                    &fictionet_explore::dissector_tls::TlsRecords::new(true, 1, true)
                        .with_adapter(fictionet_explore::dissector_tls::Adapter::DropGaps),
                    fictionet_explore::dissector_tls::Property::NoSilentHole,
                    |violation| *violation,
                ),
                breaks(
                    "TLS inner protocol treats truncated ends as clean (control)",
                    &fictionet_explore::dissector_tls::TlsRecords::new(false, 1, false)
                        .with_adapter(fictionet_explore::dissector_tls::Adapter::CleanEnds),
                    fictionet_explore::dissector_tls::Property::InnerEndClean,
                    |violation| *violation,
                ),
            ]),
            Exploration::Observer => {
                use fictionet_explore::observer::{Capture, Control, Expected, Violation, run};
                let mut failed = 0;
                let mut case = |bytes, segments, waiting, control, expected: Expected| {
                    let began = Instant::now();
                    let report = run(Capture {
                        bytes,
                        segments,
                        packets: 2,
                        waiting,
                        control,
                    });
                    let met = expected.met_by(&report.verdict);
                    failed += usize::from(!met);
                    let mark = if met { "ok" } else { "FAILED" };
                    println!(
                        "{mark}: observer bytes={bytes}, segments={segments}, waiting={waiting}, {control:?}, expected {expected:?}, in {:.2?}, {report}",
                        began.elapsed()
                    );
                };
                for (bytes, segments, waiting) in
                    [(3, 1, 1000), (3, 0, 1000), (4, 2, 1000), (3, 1, 0)]
                {
                    case(bytes, segments, waiting, Control::None, Expected::Holds);
                }
                for (control, expected) in [
                    (
                        Control::RepeatData,
                        Expected::Violated(Violation::Contiguous),
                    ),
                    (
                        Control::EarlyFin,
                        Expected::Violated(Violation::FinIsReached),
                    ),
                    (
                        Control::ForgetHoles,
                        Expected::Violated(Violation::CutShortIncomplete),
                    ),
                    (Control::RepeatEnd, Expected::Violated(Violation::EndOnce)),
                    (
                        Control::OmitEvictionEnds,
                        Expected::Violated(Violation::ClosedAfterEnds),
                    ),
                    (Control::OmitClosed, Expected::Deadlock),
                ] {
                    case(3, 1, 1000, control, expected);
                }
                failed
            }
            Exploration::Codec => (0..=2)
                .map(|initial_held| {
                    [Reply::Item, Reply::Need, Reply::End, Reply::Error]
                        .into_iter()
                        .map(|reply| {
                            usize::from(!check(
                                &format!("demultiplexer with {initial_held} held and {reply:?}"),
                                &DemuxModel {
                                    steps: 4,
                                    initial_held,
                                    reply,
                                },
                                Expect::Holds,
                            ))
                        })
                        .sum::<usize>()
                })
                .sum(),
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
        }
    }
}

/// Runs the passive dissector cases and their wrong public adapters.
fn dissectors() -> usize {
    use fictionet_explore::dissector::{hpack, pairing, stream};
    let mut failures = 0;
    for blocks in [3, 4] {
        failures += usize::from(!check(
            &format!("passive HPACK through {blocks} blocks each way"),
            &hpack::Hpack {
                blocks,
                directions: 2,
                adapter: hpack::Adapter::Correct,
            },
            Expect::Holds,
        ));
    }
    for adapter in [hpack::Adapter::OmitUnread, hpack::Adapter::OmitGap] {
        failures += usize::from(!breaks(
            &format!("passive HPACK {adapter:?} (control)"),
            &hpack::Hpack {
                blocks: 3,
                directions: 1,
                adapter,
            },
            hpack::Violation::InStep,
            |violation| *violation,
        ));
    }
    for prefill in [0, 63] {
        for mask in 0..16 {
            let requests = (0..4)
                .map(|bit| {
                    if mask & (1 << bit) == 0 {
                        pairing::Method::Get
                    } else {
                        pairing::Method::Head
                    }
                })
                .collect();
            failures += usize::from(!check(
                &format!("HTTP pairing methods {mask:04b}, prefill {prefill}"),
                &pairing::Pairing {
                    requests,
                    gaps: 2,
                    prefill,
                    adapter: pairing::Adapter::Correct,
                },
                Expect::Holds,
            ));
        }
    }
    for adapter in [
        pairing::Adapter::OmitRequestGap,
        pairing::Adapter::OmitResponseGap,
    ] {
        failures += usize::from(!breaks(
            &format!("HTTP pairing {adapter:?} (control)"),
            &pairing::Pairing {
                requests: vec![
                    pairing::Method::Head,
                    pairing::Method::Get,
                    pairing::Method::Head,
                ],
                gaps: 1,
                prefill: 0,
                adapter,
            },
            pairing::Violation::FramedByItsRequest,
            |violation| *violation,
        ));
    }
    for kind in [stream::Kind::Stop, stream::Kind::Head, stream::Kind::Close] {
        failures += usize::from(!check(
            &format!("stream framing {kind:?}"),
            &stream::Stream {
                kind,
                adapter: stream::Adapter::Correct,
                property: None,
            },
            Expect::Holds,
        ));
    }
    for (kind, adapter, property) in [
        (
            stream::Kind::Close,
            stream::Adapter::DiscardFin,
            stream::Violation::FinFinishesHeld,
        ),
        (
            stream::Kind::Close,
            stream::Adapter::FinishReset,
            stream::Violation::OthersDiscardHeld,
        ),
        (
            stream::Kind::Stop,
            stream::Adapter::OmitGap,
            stream::Violation::StopsAfterGap,
        ),
        (
            stream::Kind::Stop,
            stream::Adapter::KeepReading,
            stream::Violation::ItemsAreMessages,
        ),
        (
            stream::Kind::Head,
            stream::Adapter::KeepAlignment,
            stream::Violation::ItemsAreMessages,
        ),
        (
            stream::Kind::Head,
            stream::Adapter::KeepBuffer,
            stream::Violation::NoJoinAcrossGap,
        ),
        (
            stream::Kind::Close,
            stream::Adapter::KeepPlacement,
            stream::Violation::PointsOnlyIntoItsPacket,
        ),
        (
            stream::Kind::Head,
            stream::Adapter::LastPacket,
            stream::Violation::PointsOnlyIntoItsPacket,
        ),
        (
            stream::Kind::Close,
            stream::Adapter::OmitEarlyEnd,
            stream::Violation::FinFinishesHeld,
        ),
    ] {
        failures += usize::from(!breaks(
            &format!("stream {kind:?} {adapter:?} (control)"),
            &stream::Stream {
                kind,
                adapter,
                property: Some(property),
            },
            property,
            |violation| *violation,
        ));
    }
    failures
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
                         world-core, world-edge, codec, observer, dissector or dissector-tls"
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
