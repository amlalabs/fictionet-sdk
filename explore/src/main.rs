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

use std::fmt::Debug;
use std::process::ExitCode;
use std::time::{Duration, Instant};

use clap::{Parser, ValueEnum};

use fictionet::stdlib::codec::Side;
use fictionet_explore::arena::ArenaCalls;
use fictionet_explore::lab_clock::{LabClock, Task};
use fictionet_explore::qpack_storage::{
    Boundary, Caller as StorageCaller, Storage, Violation as StorageViolation,
};
use fictionet_explore::qpack_sync::{Feedback, FeedbackViolation, Queue, Synchronization};
use fictionet_explore::qpack_table::{Reservation, TableCalls, Violation as TableViolation};
use fictionet_explore::runners::{Carrier, DatagramRunner, Kind, Runner, StreamRunner};
use fictionet_explore::ssh_channel::{Adjust, Claim, Policy, Violation};
use fictionet_explore::tcp_port_zero_binding::{Allocation, Exhaustion, Preparation};
use fictionet_explore::tcp_port_zero_socket::{SocketLifecycle, Violation as SocketViolation};
use fictionet_explore::websocket_assembly::{self, Assembly, Implementation};
use fictionet_explore::websocket_echo::{self, Echo, Style};
use fictionet_explore::websocket_messages::{self, Caller, Receive};
use fictionet_explore::world_core::{self, Variant, WorldCore};
use fictionet_explore::world_edge::{self, Adapter, Device, WorldEdge};
use fictionet_explore::{Bounds, Expect, Model, Report, Verdict, explore};

/// Far more than any exploration here needs; reaching it is no verdict.
const BOUNDS: Bounds = Bounds {
    states: 1_000_000,
    depth: 100_000,
};

/// The explorations, by name: each variant's name in kebab case, such as
/// `world-core`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, ValueEnum)]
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
    /// TCP port identity, admission, resets, allocation and preparation.
    TcpPortZero,
    /// Receive credit and adjustments on the production SSH channel.
    SshAdjust,
    /// Message decoding, assembly allocation and the test echo handlers.
    Websocket,
    /// QPACK synchronization, feedback ownership and allocated table storage.
    Qpack,
}

impl Exploration {
    /// Runs it; returns how many of its cases did not find what they should.
    fn run(self) -> usize {
        match self {
            Exploration::Qpack => {
                let mut failures = failed([
                    check("QPACK encoder and decoder", &Synchronization, Expect::Holds),
                    check(
                        "QPACK ordered feedback",
                        &Feedback {
                            queue: Queue::Ordered,
                        },
                        Expect::Holds,
                    ),
                    check(
                        "QPACK table storage",
                        &TableCalls {
                            inserts: 6,
                            reservation: Reservation::Full,
                        },
                        Expect::Holds,
                    ),
                ]);
                for (queue, property) in [
                    (Queue::DropAcknowledgments, FeedbackViolation::Accounting),
                    (Queue::Reversed, FeedbackViolation::Accounting),
                    (Queue::Unbounded, FeedbackViolation::PendingBound),
                ] {
                    failures += usize::from(!breaks(
                        &format!("QPACK feedback {queue:?} (control)"),
                        &Feedback { queue },
                        property,
                        Clone::clone,
                    ));
                }
                for reservation in [Reservation::None, Reservation::PayloadOnly] {
                    failures += usize::from(!breaks(
                        &format!("QPACK table {reservation:?} (control)"),
                        &TableCalls {
                            inserts: 6,
                            reservation,
                        },
                        TableViolation::TablePaid,
                        Clone::clone,
                    ));
                }
                for boundary in [Boundary::Empty, Boundary::Bytes, Boundary::Sections] {
                    let calls = if boundary == Boundary::Empty { 3 } else { 2 };
                    failures += usize::from(!check(
                        &format!("QPACK blocked storage {boundary:?}"),
                        &Storage {
                            caller: StorageCaller::Bounded,
                            boundary,
                            calls,
                        },
                        Expect::Holds,
                    ));
                }
                for (caller, boundary, calls, property) in [
                    (
                        StorageCaller::LateReservation,
                        Boundary::Empty,
                        1,
                        StorageViolation::StoragePaid,
                    ),
                    (
                        StorageCaller::UnpaidSlots,
                        Boundary::Empty,
                        1,
                        StorageViolation::StoragePaid,
                    ),
                    (
                        StorageCaller::UnpaidCopy,
                        Boundary::Empty,
                        1,
                        StorageViolation::StoragePaid,
                    ),
                    (
                        StorageCaller::UnboundedBytes,
                        Boundary::Bytes,
                        1,
                        StorageViolation::BodiesBounded,
                    ),
                    (
                        StorageCaller::UnboundedSections,
                        Boundary::Sections,
                        1,
                        StorageViolation::SectionsBounded,
                    ),
                    (
                        StorageCaller::UnboundedStreams,
                        Boundary::Empty,
                        3,
                        StorageViolation::StreamsBounded,
                    ),
                    (
                        StorageCaller::UnboundedOutput,
                        Boundary::Empty,
                        3,
                        StorageViolation::FeedbackBounded,
                    ),
                ] {
                    failures += usize::from(!breaks(
                        &format!("QPACK blocked storage {caller:?} (control)"),
                        &Storage {
                            caller,
                            boundary,
                            calls,
                        },
                        property,
                        Clone::clone,
                    ));
                }
                failures
            }
            Exploration::Websocket => {
                let messages: usize = [Side::Client, Side::Server]
                    .into_iter()
                    .map(|receiver| {
                        let model = |caller| Receive {
                            receiver,
                            frames: 4,
                            limit: 2,
                            caller,
                        };
                        let base = usize::from(!check(
                            &format!("websocket messages received by {receiver:?}"),
                            &model(Caller::Retain),
                            Expect::Holds,
                        ));
                        let controls: usize = [
                            (
                                Caller::RepairFragmentOrder,
                                websocket_messages::Violation::FragmentOrder,
                            ),
                            (
                                Caller::AcceptMalformedControl,
                                websocket_messages::Violation::ControlAtomic,
                            ),
                            (
                                Caller::AcceptShortClose,
                                websocket_messages::Violation::CloseBody,
                            ),
                            (
                                Caller::ExcessiveLimit,
                                websocket_messages::Violation::ChargedBeforeGrowth,
                            ),
                            (
                                Caller::RestartAfterClose,
                                websocket_messages::Violation::DiscardAfterClose,
                            ),
                            (
                                Caller::RestartForRepeatedClose,
                                websocket_messages::Violation::OneReceivedClose,
                            ),
                            (
                                Caller::ResetAfterControl,
                                websocket_messages::Violation::ControlPreservesPartial,
                            ),
                            (
                                Caller::ChargeControl,
                                websocket_messages::Violation::ValidControlAccepted,
                            ),
                        ]
                        .into_iter()
                        .map(|(caller, property)| {
                            usize::from(!breaks(
                                &format!(
                                    "websocket messages {receiver:?} with {caller:?} (control)"
                                ),
                                &model(caller),
                                property,
                                |violation| *violation,
                            ))
                        })
                        .sum();
                        base + controls
                    })
                    .sum();
                let assembly = usize::from(!check(
                    "websocket assembly",
                    &Assembly {
                        implementation: Implementation::Production,
                    },
                    Expect::Holds,
                ));
                let controls: usize = [
                    (
                        Implementation::CopyBeforeAdmission,
                        websocket_assembly::Violation::StepPaid,
                    ),
                    (
                        Implementation::UnclampedGrowth,
                        websocket_assembly::Violation::RetainedPaid,
                    ),
                    (
                        Implementation::ReportLength,
                        websocket_assembly::Violation::HeldTracks,
                    ),
                ]
                .into_iter()
                .map(|(implementation, property)| {
                    usize::from(!breaks(
                        &format!("websocket assembly with {implementation:?} (control)"),
                        &Assembly { implementation },
                        property,
                        |violation| *violation,
                    ))
                })
                .sum();
                let echo: usize = [Style::Plain, Style::Prefixed]
                    .into_iter()
                    .map(|style| {
                        usize::from(!check(
                            &format!("websocket echo {style:?}"),
                            &Echo { steps: 4, style },
                            Expect::Holds,
                        ))
                    })
                    .sum();
                let echo_controls: usize = websocket_echo::controls::EXPECTED
                    .into_iter()
                    .map(|(wrong, property)| {
                        usize::from(!breaks(
                            &format!("websocket echo with {wrong:?} (control)"),
                            &websocket_echo::controls::Control { wrong, property },
                            property,
                            |violation| *violation,
                        ))
                    })
                    .sum();
                messages + assembly + controls + echo + echo_controls
            }
            Exploration::TcpPortZero => failed([
                check("TCP port allocation", &Allocation, Expect::Holds),
                check("TCP ephemeral range exhaustion", &Exhaustion, Expect::Holds),
                check("TCP host preparation", &Preparation, Expect::Holds),
                check(
                    "TCP socket port identity and lifecycle",
                    &SocketLifecycle {
                        nonzero_reset: false,
                    },
                    Expect::Holds,
                ),
                breaks(
                    "TCP socket with a nonzero reset guard (control)",
                    &SocketLifecycle {
                        nonzero_reset: true,
                    },
                    SocketViolation::PassiveResetRestores,
                    Clone::clone,
                ),
            ]),
            Exploration::SshAdjust => {
                let model = |policy, claim| Adjust {
                    window: 64,
                    transfer: 64,
                    policy,
                    claim,
                };
                failed([
                    check(
                        "SSH full window adjustments",
                        &model(Policy::HalfWindow, Claim::AtMost),
                        Expect::Holds,
                    ),
                    breaks(
                        "SSH adjustment bound is attainable",
                        &model(Policy::HalfWindow, Claim::Below),
                        Violation::BoundReached,
                        |violation| *violation,
                    ),
                    breaks(
                        "SSH with an adjustment after every release (control)",
                        &model(Policy::EveryRelease, Claim::AtMost),
                        Violation::Few,
                        |violation| *violation,
                    ),
                ])
            }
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
fn breaks<M: Model, P: Debug + PartialEq>(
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

/// Runs the named explorations, or all of them.
#[derive(Parser)]
struct Args {
    /// The explorations to run. With none, every one runs.
    #[arg(value_enum)]
    explorations: Vec<Exploration>,
}

fn main() -> ExitCode {
    let Args { explorations } = Args::parse();
    let chosen = if explorations.is_empty() {
        Exploration::value_variants().to_vec()
    } else {
        explorations
    };
    let failed: usize = chosen.into_iter().map(Exploration::run).sum();
    if failed == 0 {
        ExitCode::SUCCESS
    } else {
        println!("{failed} exploration(s) did not find what they should");
        ExitCode::FAILURE
    }
}
