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

use fictionet_explore::arena::ArenaCalls;
use fictionet_explore::lab_clock::{LabClock, Task};
use fictionet_explore::runners::{Carrier, DatagramRunner, Kind, Runner, StreamRunner};
use fictionet_explore::ssh_channel::{Adjust, Claim, Policy, Violation};
use fictionet_explore::tcp_port_zero_binding::{Allocation, Exhaustion, Preparation};
use fictionet_explore::tcp_port_zero_socket::{SocketLifecycle, Violation as SocketViolation};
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
    /// Production HTTP/3 critical stream and completion guards.
    QuicHttp3,
    /// Production QUIC version selection and downgrade decisions.
    QuicVersions,
    /// UDP send retirement and urgent completion ordering.
    QuicCompletions,
    /// Receive stream final sizes over every bounded peer ordering.
    QuicFinalSize,
    /// Address token cache removal and wire version binding.
    QuicTokens,
    /// Transport parameter version information against hostile wire input.
    QuicVersionInformation,
    /// Received datagrams obey the advertised wire limit and keep their bytes.
    QuicReceive,
    /// Send descriptor reservation, acknowledgment and disposal ordering.
    QuicSendStorage,
    /// QUIC layer production handoff gate and urgent completions.
    QuicFlight,
    /// Production path credit and whole-segment transmit batch reservations.
    QuicAmplification,
}

impl Exploration {
    /// Runs it; returns how many of its cases did not find what they should.
    fn run(self) -> usize {
        match self {
            Exploration::QuicAmplification => usize::from(!check(
                "QUIC amplification reservations",
                &fictionet_explore::quic_protocol_amplification::Amplification,
                Expect::Holds,
            )),
            Exploration::QuicFlight => {
                use fictionet_explore::quic_flight::{Adapter, LayerFlight, Violation};
                failed([
                    check(
                        "QUIC layer flight",
                        &LayerFlight {
                            adapter: Adapter::Correct,
                        },
                        Expect::Holds,
                    ),
                    breaks(
                        "QUIC reopened handoff gate (control)",
                        &LayerFlight {
                            adapter: Adapter::ReopenGate,
                        },
                        Violation::OneOutstanding,
                        |v| *v,
                    ),
                    check(
                        "QUIC flight completion behind receive credit (control)",
                        &LayerFlight {
                            adapter: Adapter::BehindReceive,
                        },
                        Expect::Deadlock,
                    ),
                ])
            }
            Exploration::QuicSendStorage => {
                use fictionet_explore::quic_send_storage::SendStorage;
                [0, 4, 8, 12]
                    .into_iter()
                    .filter(|&units| {
                        !check(
                            &format!("QUIC send storage with {units} descriptor units"),
                            &SendStorage { units },
                            Expect::Holds,
                        )
                    })
                    .count()
            }
            Exploration::QuicReceive => {
                use fictionet_explore::quic_receive::{Adapter, DatagramReceive, Violation};
                failed([
                    check(
                        "QUIC datagram receive",
                        &DatagramReceive {
                            adapter: Adapter::Correct,
                            no_delivery: false,
                        },
                        Expect::Holds,
                    ),
                    breaks(
                        "QUIC payload-only wire size (control)",
                        &DatagramReceive {
                            adapter: Adapter::PayloadLength,
                            no_delivery: false,
                        },
                        Violation::WireAdmission,
                        |v| *v,
                    ),
                    breaks(
                        "QUIC storage as wire limit (control)",
                        &DatagramReceive {
                            adapter: Adapter::StorageLimit,
                            no_delivery: false,
                        },
                        Violation::WireAdmission,
                        |v| *v,
                    ),
                    breaks(
                        "QUIC datagram delivery reachability",
                        &DatagramReceive {
                            adapter: Adapter::Correct,
                            no_delivery: true,
                        },
                        Violation::NoDelivery,
                        |v| *v,
                    ),
                ])
            }
            Exploration::QuicVersionInformation => {
                use fictionet_explore::quic_protocol_information::{
                    Information, Policy, Violation,
                };
                failed([
                    check(
                        "QUIC version information",
                        &Information {
                            policy: Policy::Production,
                            require_no_acceptance: false,
                        },
                        Expect::Holds,
                    ),
                    breaks(
                        "QUIC unchecked connection version (control)",
                        &Information {
                            policy: Policy::WithoutConnection,
                            require_no_acceptance: false,
                        },
                        Violation::Decision,
                        |v| *v,
                    ),
                    breaks(
                        "QUIC copied version list (control)",
                        &Information {
                            policy: Policy::CopyInput,
                            require_no_acceptance: false,
                        },
                        Violation::PaidStorage,
                        |v| *v,
                    ),
                    breaks(
                        "QUIC version acceptance reachability",
                        &Information {
                            policy: Policy::Production,
                            require_no_acceptance: true,
                        },
                        Violation::NoAcceptance,
                        |v| *v,
                    ),
                ])
            }
            Exploration::QuicFinalSize => {
                use fictionet_explore::quic_protocol::final_size::{FinalSize, Violation};
                failed([
                    check(
                        "QUIC final sizes",
                        &FinalSize {
                            require_no_final: false,
                        },
                        Expect::Holds,
                    ),
                    breaks(
                        "QUIC final size reachability",
                        &FinalSize {
                            require_no_final: true,
                        },
                        Violation::NoFinal,
                        |v| *v,
                    ),
                ])
            }
            Exploration::QuicTokens => {
                use fictionet_explore::quic_storage::{Policy, Tokens, Violation};
                failed([
                    check(
                        "QUIC address tokens",
                        &Tokens {
                            policy: Policy::Production,
                            no_validation: false,
                        },
                        Expect::Holds,
                    ),
                    breaks(
                        "QUIC token client version (control)",
                        &Tokens {
                            policy: Policy::WithoutClientVersion,
                            no_validation: false,
                        },
                        Violation::ClientVersion,
                        |v| *v,
                    ),
                    breaks(
                        "QUIC token removal (control)",
                        &Tokens {
                            policy: Policy::WithoutRemoval,
                            no_validation: false,
                        },
                        Violation::TakenOnce,
                        |v| *v,
                    ),
                    breaks(
                        "QUIC token server version (control)",
                        &Tokens {
                            policy: Policy::WithoutServerVersion,
                            no_validation: false,
                        },
                        Violation::ServerVersion,
                        |v| *v,
                    ),
                    breaks(
                        "QUIC token validation reachability",
                        &Tokens {
                            policy: Policy::Production,
                            no_validation: true,
                        },
                        Violation::NoValidation,
                        |v| *v,
                    ),
                ])
            }
            Exploration::QuicVersions => {
                use fictionet_explore::quic_protocol::{Policy, Versions, Violation};
                failed([
                    check(
                        "QUIC version decisions",
                        &Versions {
                            policy: Policy::Production,
                        },
                        Expect::Holds,
                    ),
                    breaks(
                        "QUIC ignored offer (control)",
                        &Versions {
                            policy: Policy::IgnoreOffer,
                        },
                        Violation::ServerChoosesOffered,
                        |v| *v,
                    ),
                    breaks(
                        "QUIC ignored downgrade (control)",
                        &Versions {
                            policy: Policy::IgnoreDowngrade,
                        },
                        Violation::NoDowngrade,
                        |v| *v,
                    ),
                    breaks(
                        "QUIC judging the negotiated version (control)",
                        &Versions {
                            policy: Policy::JudgeNegotiated,
                        },
                        Violation::NoFalseRefusal,
                        |v| *v,
                    ),
                ])
            }
            Exploration::QuicCompletions => {
                use fictionet_explore::quic_layers::{
                    CompletionAdapter, DatagramCompletions, Violation,
                };
                failed([
                    check(
                        "QUIC UDP completions",
                        &DatagramCompletions {
                            adapter: CompletionAdapter::Correct,
                        },
                        Expect::Holds,
                    ),
                    breaks(
                        "QUIC completion at admission (control)",
                        &DatagramCompletions {
                            adapter: CompletionAdapter::AtAdmission,
                        },
                        Violation::AfterHandoff,
                        |v| *v,
                    ),
                    breaks(
                        "QUIC repeated completion (control)",
                        &DatagramCompletions {
                            adapter: CompletionAdapter::Repeat,
                        },
                        Violation::OnceInOrder,
                        |v| *v,
                    ),
                    check(
                        "QUIC completion behind receive credit (control)",
                        &DatagramCompletions {
                            adapter: CompletionAdapter::BehindReceive,
                        },
                        Expect::Deadlock,
                    ),
                ])
            }
            Exploration::QuicHttp3 => {
                use fictionet_explore::quic_http3::{Adapter, Guards, Violation};
                failed([
                    check(
                        "HTTP/3 guards",
                        &Guards {
                            adapter: Adapter::Production,
                        },
                        Expect::Holds,
                    ),
                    breaks(
                        "HTTP/3 forgotten critical streams (control)",
                        &Guards {
                            adapter: Adapter::ForgetStreams,
                        },
                        Violation::OneOfEach,
                        |v| *v,
                    ),
                    breaks(
                        "HTTP/3 excess completion (control)",
                        &Guards {
                            adapter: Adapter::Overcomplete,
                        },
                        Violation::CompletionOwned,
                        |v| *v,
                    ),
                ])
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
