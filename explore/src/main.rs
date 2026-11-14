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
use fictionet::stdlib::protocols::qpack::{SyncMutation, TableMutation};
use fictionet::world::Mutation;
use fictionet_buf::budget_protocol::WakeMutation;
use fictionet_explore::arena::ArenaCalls;
use fictionet_explore::budget_retry::{self, BudgetRetry, Case, Swap};
use fictionet_explore::budget_wake::{BudgetWake, Case as WakeCase, Owed, Steps};
use fictionet_explore::children::{self, ChildrenOverMux};

use fictionet::stdlib::network::tcp::ConnectionMutation;
use fictionet::stdlib::network::tcp::exploration::Violation as TcpConnectionViolation;
use fictionet::stdlib::network::udp::SocketMutation;
use fictionet::stdlib::network::udp::exploration::Violation as UdpSocketViolation;
use fictionet_explore::datagrams::{self, DatagramRun};
use fictionet_explore::http2_flow;
use fictionet_explore::lab_clock::{LabClock, Task};
use fictionet_explore::qpack_feedback::{Feedback, FeedbackMutation};
use fictionet_explore::qpack_storage::{Caller as StorageCaller, Storage};
use fictionet_explore::qpack_sync::Synchronization;
use fictionet_explore::qpack_table::TableCalls;
use fictionet_explore::route::{
    self, ChainControl, ChainFlaw, Completion, Routing, Sends, SwitchControl, SwitchFlaw, Urgent,
};
use fictionet_explore::runners::{self, Carrier, DatagramRunner, Kind, Runner, StreamRunner};
use fictionet_explore::ssh_channel::{Adjust, Claim, Policy, Violation};
use fictionet_explore::stream::{self, Stream};
use fictionet_explore::tcp_connection::ConnectionCharges;
use fictionet_explore::tcp_port_zero_binding::{
    Allocation, Exhaustion, INSTALLATIONS, Preparation,
};
use fictionet_explore::tcp_port_zero_socket::{SocketLifecycle, Violation as SocketViolation};
use fictionet_explore::udp_socket::SocketCharges;
use fictionet_explore::websocket_assembly::{self, Assembly, Implementation};
use fictionet_explore::websocket_echo::{self, Echo, Style};
use fictionet_explore::websocket_messages::{self, Caller, Receive};
use fictionet_explore::world_core::{self, Bound, Variant, WorldCore};
use fictionet_explore::world_edge::{self, Adapter, Device, WorldEdge};
use fictionet_explore::{
    After, Bounds, Expect, Model, Report, Verdict, Watch, audit, explore, explore_in_pieces,
    explore_set, prefixes, replay,
};
use fictionet_explore::{qpack_feedback, qpack_storage, qpack_sync, qpack_table};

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
    /// The real arena from empty through every order of seven inserts
    /// and removes, which must hold.
    Arena,
    /// Two of a budget's compare-and-swap retries on one count in every
    /// order of their steps, which must hold in each case, and a count
    /// whose compare-exchange is a plain store, which must lose an update.
    BudgetRetry,
    /// The budget's wake protocol with runners on real threads, one atomic
    /// operation at a time in every order, which must hold in each case
    /// and with a spurious compare-exchange failure, and its controls.
    BudgetWake,
    /// Both runners over the whole family of layers, every one of which
    /// must hold, the one that does nothing for its timer included, and
    /// over the layer that never arms its timer, which must lose its
    /// timer's wake under the datagram runner and be a deadlock under the
    /// stream runner.
    Runners,
    /// A lab beside a task that spins, which must keep the clock still,
    /// beside one that waits for nothing, which must be a deadlock, and
    /// beside one that sleeps, which must hold.
    LabClock,
    /// The world core with each proc's step a free choice among the core's
    /// primitives, which must hold, its cases of a shared node and of a
    /// tree, which must hold, and its ten controls, each of which
    /// must break the property it names.
    WorldCore,
    /// Two attachments' frames through the lanes, the edge and a world
    /// that may refuse, which must hold, and its two controls.
    WorldEdge,
    /// The UDP socket proc's charges under every fate of its datagrams, of
    /// its node's room and of forks, which must hold with its key audited,
    /// and a proc that charges after it holds, which must not.
    UdpSocket,
    /// The TCP connection proc's charges under every fate of its segments,
    /// of its node's room and of forks, which must hold with its key
    /// audited, and a proc that charges after it holds, which must not.
    TcpConnection,
    /// TCP port identity, admission, resets, allocation and preparation.
    TcpPortZero,
    /// Receive credit and adjustments on the production SSH channel.
    SshAdjust,
    /// The stream runner over a connection that may refuse, split, close
    /// and reset, which must hold in three setups, and its five controls.
    Stream,
    /// The datagram runner over a socket that queues and may close, which
    /// must hold.
    Datagrams,
    /// The real `Chain`, `Switch` and `Driver` routing tokens between
    /// scripted parts, which must hold, the urgent edge, and their
    /// controls.
    Route,
    /// The real `Children` over a mux in its setups, which must hold, and
    /// its controls.
    Children,
    /// Message decoding, assembly allocation and the test echo handlers.
    Websocket,
    /// QPACK synchronization, feedback ownership and allocated table storage.
    Qpack,
    /// Demultiplexer accounting and scheduling through every order of
    /// eleven owner calls, which must hold, and its three controls.
    Codec,
    /// Ordered bytes, holes and ends through the passive TCP observer in
    /// five setups, which must hold, and its nine controls.
    Observer,
    /// Stream framing and placement, HTTP pairing and passive HPACK
    /// tables, which must hold, and their twenty controls.
    Dissector,
    /// Encrypted records through the passive TLS session, which must
    /// hold, and its eight controls.
    DissectorTls,
    /// Bounded HTTP/2 reader, directional session and detection checks.
    Http2Layer,
    /// RFC 9113's stream rules, on the server layer and on the session,
    /// under a client free to send any frame, and their controls.
    Http2Streams,
    /// RFC 9113's flow control and SETTINGS, on the server layer and on the
    /// session, and their controls.
    Http2FlowRules,
    /// Flow control, stream lifecycle and the end of a connection across
    /// the server layer and its children, and their controls.
    Http2Composition,
    /// The bytes across the switch to HTTP/2, from the preface or through
    /// HTTP/1's `Upgrade: h2c`, and their controls.
    Http2Switch,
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
    /// TLS write cancellation and flush completion on the opened stream.
    TlsWrite,
    /// Deferred TLS application construction and ordered plaintext.
    TlsContract,
    /// The real TLS layer against a rustls client: the live bounds, audited,
    /// the split checked, and the controls.
    TlsLayer,
    /// The TLS layer's large baselines, in two parts.
    TlsLayerBaselines,
    /// STARTTLS parsing, write fence and discarded plaintext through Switch.
    TlsStarttls,
    /// Encrypted DNS application framing and response identity.
    TlsDns,
}

impl Exploration {
    /// Runs it; returns how many of its cases did not find what they should.
    fn run(self) -> usize {
        match self {
            Exploration::TlsDns => {
                use fictionet::stdlib::world::net::dns::encrypted::DnsMutation;
                use fictionet_explore::tls_contract_dns::lifecycle::{
                    Lifecycle, Violation as LifecycleViolation,
                };
                use fictionet_explore::tls_contract_dns::{
                    Adapter, Contract, Mode, StagedDot, Violation,
                };
                let mut failures = usize::from(!check(
                    "DNS driver cancellation and shutdown",
                    &Lifecycle::Holds,
                    Expect::Holds,
                ));
                failures += usize::from(!breaks(
                    "DNS caller retains cancelled query (control)",
                    &Lifecycle::KeepCancelled,
                    LifecycleViolation::Release,
                    |v| *v,
                ));
                failures += usize::from(!audited(
                    "encrypted DNS with independent query encodings",
                    &StagedDot {
                        adapter: Adapter::Correct,
                        mutation: DnsMutation::None,
                    },
                    Expect::Holds,
                ));
                for mode in [Mode::Dot, Mode::HttpOne, Mode::HttpTwo] {
                    let run = if mode == Mode::Dot { audited } else { check };
                    failures += usize::from(!run(
                        &format!("encrypted DNS {mode:?}"),
                        &Contract {
                            mode,
                            adapter: Adapter::Correct,
                            mutation: DnsMutation::None,
                        },
                        Expect::Holds,
                    ));
                }
                for (mode, adapter, expected) in [
                    (
                        Mode::Dot,
                        Adapter::PrematureEstablished,
                        Violation::EstablishedOnly,
                    ),
                    (
                        Mode::HttpTwo,
                        Adapter::WrongIdentity,
                        Violation::ResponseIdentity,
                    ),
                    (Mode::HttpTwo, Adapter::ReverseAnswer, Violation::ByteOrder),
                    (Mode::Dot, Adapter::RequestOrder, Violation::RequestOrder),
                    (
                        Mode::HttpTwo,
                        Adapter::RequestOrder,
                        Violation::RequestOrder,
                    ),
                ] {
                    failures += usize::from(!breaks(
                        &format!("encrypted DNS {mode:?} {adapter:?}"),
                        &Contract {
                            mode,
                            adapter,
                            mutation: DnsMutation::None,
                        },
                        expected,
                        |v| *v,
                    ));
                }
                for (mutation, expected) in [
                    (DnsMutation::KeepAsked, Violation::Progress),
                    (DnsMutation::NewestFirst, Violation::ResponseOrder),
                ] {
                    failures += usize::from(!breaks(
                        &format!("encrypted DNS Dot {mutation:?} (control)"),
                        &Contract {
                            mode: Mode::Dot,
                            adapter: Adapter::Correct,
                            mutation,
                        },
                        expected,
                        |v| *v,
                    ));
                }
                failures
            }
            Exploration::TlsStarttls => {
                use fictionet_explore::tls_starttls::{Part, Property, Starttls};
                let mut failures = 0;
                for part in [Part::Careful, Part::HandsOver, Part::Refuses] {
                    let run = if part == Part::Refuses {
                        audited
                    } else {
                        check
                    };
                    failures += usize::from(!run(
                        &format!("STARTTLS {part:?}"),
                        &Starttls::<false>::new(part),
                        Expect::Holds,
                    ));
                }
                for (part, expected) in [
                    (Part::KeepsParsing, Property::NoPlainPastBoundary),
                    (Part::SwitchesEarly, Property::PlaintextFence),
                ] {
                    failures += usize::from(!breaks(
                        &format!("STARTTLS {part:?} (control)"),
                        &Starttls::<false>::new(part),
                        expected,
                        |v| *v,
                    ));
                }
                for part in [Part::HandsOver, Part::Refuses] {
                    failures += usize::from(!breaks(
                        &format!("STARTTLS inherits old plaintext {part:?} (control)"),
                        &Starttls::<true>::new(part),
                        Property::NoPlaintextReplay,
                        |v| *v,
                    ));
                }
                failures
            }
            Exploration::TlsWrite => {
                use fictionet::stdlib::services::stack::WriteMutation;
                use fictionet_explore::tls_write::{Violation, Writes};
                let writes = |admission, wakes, mutation| Writes {
                    admission,
                    wakes,
                    mutation,
                };
                let mut failures = failed([
                    audited(
                        "opened stream, a stack that takes two bytes a write (Write_base)",
                        &writes(2, true, WriteMutation::None),
                        Expect::Holds,
                    ),
                    audited(
                        "opened stream, a stack that takes one byte a write",
                        &writes(1, true, WriteMutation::None),
                        Expect::Holds,
                    ),
                    breaks(
                        "opened stream with a carrier that loses wakes (control)",
                        &writes(2, false, WriteMutation::None),
                        Violation::NoHang,
                        |v| *v,
                    ),
                ]);
                for (mutation, admission, expected) in [
                    (
                        WriteMutation::ConfirmWhole,
                        1,
                        Violation::ConfirmedIsTheCallers,
                    ),
                    (WriteMutation::SettleAll, 2, Violation::NoDuplicate),
                    (WriteMutation::ForgetWrite, 2, Violation::NoDuplicate),
                    (WriteMutation::LookFirst, 2, Violation::NoHang),
                ] {
                    failures += usize::from(!breaks(
                        &format!("opened stream {mutation:?} (control)"),
                        &writes(admission, true, mutation),
                        expected,
                        |v| *v,
                    ));
                }
                failures
            }
            Exploration::TlsContract => {
                use fictionet_explore::tls_contract_secure::{self, Adapter, Contract, Violation};
                let mut failures = usize::from(!audited(
                    "secure application contract (Secure_base, Secure_live)",
                    &Contract::new(Adapter::Correct),
                    Expect::Holds,
                ));
                for (adapter, expected) in [
                    (Adapter::ReverseBytes, Violation::InOrder),
                    (Adapter::DuplicateData, Violation::ExactlyOnce),
                    (Adapter::WrongProtocol, Violation::NegotiatedValue),
                    (Adapter::PrematureEstablished, Violation::Deferred),
                    (
                        Adapter::ConcealFailure,
                        Violation::NoPlaintextOutsideEstablished,
                    ),
                ] {
                    failures += usize::from(!breaks(
                        &format!("secure application {adapter:?} (control)"),
                        &Contract::new(adapter),
                        expected,
                        |v| *v,
                    ));
                }
                for (adapter, expected) in [
                    (Adapter::DropData, Violation::Progress),
                    (Adapter::DropControl, Violation::ControlProgress),
                    (Adapter::ConcealEstablishment, Violation::FactoryProgress),
                ] {
                    failures += usize::from(!owes(
                        &format!("secure application {adapter:?} (control)"),
                        &Contract::new(adapter),
                        &[expected],
                        tls_contract_secure::owed,
                    ));
                }
                failures += usize::from(!breaks(
                    "secure application with its factory kept after use (control)",
                    &Contract {
                        adapter: Adapter::Correct,
                        keeps_factory: true,
                    },
                    Violation::FactoryOnce,
                    |v| *v,
                ));
                use fictionet_explore::tls_contract_listener as listener;
                failures += usize::from(!check(
                    "TLS listener selection",
                    &listener::Contract {
                        adapter: listener::Adapter::Correct,
                    },
                    Expect::Holds,
                ));
                for (adapter, expected) in [
                    (
                        listener::Adapter::WrongCertificate,
                        listener::Violation::CertificateIsolation,
                    ),
                    (
                        listener::Adapter::WrongProtocols,
                        listener::Violation::ProtocolIsolation,
                    ),
                    (
                        listener::Adapter::RequestedApplication,
                        listener::Violation::NegotiatedApplication,
                    ),
                ] {
                    failures += usize::from(!breaks(
                        &format!("TLS listener {adapter:?} (control)"),
                        &listener::Contract { adapter },
                        expected,
                        |v| *v,
                    ));
                }
                failures
            }
            Exploration::TlsLayerBaselines => {
                use fictionet_explore::tls_layer::{Setup, TlsLayerModel};
                let tls13 = &rustls::version::TLS13;
                let mut failures = 0;
                for version in [&rustls::version::TLS12, tls13] {
                    for (name, setup) in [
                        ("Layer_base", Setup::BASE),
                        ("Layer_repeat_base", Setup::REPEAT),
                    ] {
                        // The handshake part is audited, and the established
                        // part where it fits: the key is the same in both.
                        let handshake = TlsLayerModel::new(version, setup).handshake();
                        failures += usize::from(!audited(
                            &format!(
                                "TLS layer {:?}, {name}, to the established layer",
                                version.version
                            ),
                            &handshake,
                            Expect::Holds,
                        ));
                        let established = handshake.established();
                        let name = format!(
                            "TLS layer {:?}, {name}, from the {} established layers",
                            version.version,
                            established.starts.len()
                        );
                        // TLS 1.2's established parts fit the audit; TLS
                        // 1.3's, millions of states, run unaudited.
                        failures +=
                            usize::from(!if version.version == rustls::ProtocolVersion::TLSv1_2 {
                                audited(&name, &established, Expect::Holds)
                            } else {
                                check_within(&name, &established, Expect::Holds, LARGE)
                            });
                    }
                }
                failures += usize::from(!audited(
                    "TLS layer TLSv1_3, Layer_base with early data",
                    &TlsLayerModel::new(tls13, Setup::EARLY),
                    Expect::Holds,
                ));
                failures
            }
            Exploration::TlsLayer => {
                use fictionet::stdlib::services::tls::TlsMutation;
                use fictionet_explore::tls_layer::{self, LeadsTo, Property, Setup, TlsLayerModel};
                let tls13 = &rustls::version::TLS13;
                let mut failures = 0;
                // The live bounds, with the key audited and the split checked
                // state by state; the large baselines are
                // `tls-layer-baselines`.
                for version in [&rustls::version::TLS12, tls13] {
                    failures += usize::from(!audited(
                        &format!("TLS layer {:?}, Layer_live_base", version.version),
                        &TlsLayerModel::new(version, Setup::LIVE),
                        Expect::Holds,
                    ));
                    if audits_only() {
                        continue;
                    }
                    // The split the large baselines run in, checked state by
                    // state at the bounds whose whole graph closes.
                    let began = Instant::now();
                    let split = tls_layer::split(version, Setup::LIVE);
                    let mark = if split.exact { "ok" } else { "FAILED" };
                    println!(
                        "{mark}: TLS layer {:?}, Layer_live_base, the whole graph's states are the parts' together, in {:.2?}: {split:?}",
                        version.version,
                        began.elapsed()
                    );
                    failures += usize::from(!split.exact);
                }
                for (mutation, setup, property) in [
                    (
                        TlsMutation::LoudAfterClose,
                        Setup::BASE,
                        Property::NoWriteAfterEnd,
                    ),
                    (
                        TlsMutation::AnswerAfterFailure,
                        Setup::BASE,
                        Property::NoWriteAfterEnd,
                    ),
                    (
                        TlsMutation::UncheckedWritten,
                        Setup::REPEAT,
                        Property::Bounded,
                    ),
                    (
                        TlsMutation::UncountedAlert,
                        Setup::BASE,
                        Property::Conservation,
                    ),
                    (
                        TlsMutation::NoFence,
                        Setup::BASE,
                        Property::CreditAfterDelivery,
                    ),
                    (TlsMutation::KeepCredit, Setup::BASE, Property::ExactlyOnce),
                    (
                        TlsMutation::WriteWhileHandshaking,
                        Setup::EARLY,
                        Property::NoWriteBeforeHandshake,
                    ),
                    (
                        TlsMutation::TakeEarlyData,
                        Setup::EARLY,
                        Property::NoReadBeforeHandshake,
                    ),
                    (
                        TlsMutation::EndBeforeDrain,
                        Setup::BASE,
                        Property::EndAfterDrain,
                    ),
                    (TlsMutation::EndAgain, Setup::BASE, Property::OneEnd),
                    (
                        TlsMutation::AbortKeepsOutput,
                        Setup::BASE,
                        Property::ResetStops,
                    ),
                    (
                        TlsMutation::IgnoreWritten,
                        Setup::BASE,
                        Property::FlushedMeansCredited,
                    ),
                ] {
                    failures += usize::from(!breaks(
                        &format!("TLS layer {mutation:?} (control)"),
                        &TlsLayerModel::new(tls13, setup).mutated(mutation),
                        property,
                        |v| *v,
                    ));
                }
                // A write after the end happens once the connection is
                // established, so this control runs through the two parts
                // and must break the rule in the established one.
                let handshake = TlsLayerModel::new(tls13, Setup::BASE)
                    .mutated(TlsMutation::WriteWhileClosing)
                    .handshake();
                failures += usize::from(!check_within(
                    "TLS layer WriteWhileClosing, to the established layer (control)",
                    &handshake,
                    Expect::Holds,
                    LARGE,
                ));
                failures += usize::from(!breaks(
                    "TLS layer WriteWhileClosing, from the established layers (control)",
                    &handshake.established(),
                    Property::NoPlaintextAfterClose,
                    |v| *v,
                ));
                for (mutation, owed) in [
                    (TlsMutation::IgnoreWritten, &[LeadsTo::PendingResolves][..]),
                    (
                        TlsMutation::KeepWrittenAlert,
                        &[LeadsTo::FailureReported, LeadsTo::CloseCompletes][..],
                    ),
                    (
                        TlsMutation::NoReadAfterClose,
                        &[LeadsTo::PlaintextDelivered][..],
                    ),
                ] {
                    failures += usize::from(!owes(
                        &format!("TLS layer {mutation:?} (control)"),
                        &TlsLayerModel::new(tls13, Setup::LIVE)
                            .mutated(mutation)
                            .liveness_only(),
                        owed,
                        tls_layer::owed,
                    ));
                }
                failures
            }
            Exploration::QuicAmplification => usize::from(!audited(
                "QUIC amplification reservations",
                &fictionet_explore::quic_protocol_amplification::Amplification,
                Expect::Holds,
            )),
            Exploration::QuicFlight => {
                use fictionet_explore::quic_flight::{Adapter, LayerFlight, Violation};
                failed([
                    audited(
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
                        let run = if units == 0 { audited } else { check };
                        !run(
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
                    audited(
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
                    FragmentedInformation, Information, Policy, Violation,
                };
                failed([
                    audited(
                        "QUIC version information",
                        &Information {
                            policy: Policy::Production,
                            require_no_acceptance: false,
                        },
                        Expect::Holds,
                    ),
                    audited(
                        "QUIC version information across transport fragments",
                        &FragmentedInformation {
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
                    audited(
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
                    audited(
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
                use fictionet_explore::quic_protocol::{
                    Policy, StagedVersions, Versions, Violation,
                };
                failed([
                    audited(
                        "QUIC version decisions",
                        &Versions {
                            policy: Policy::Production,
                        },
                        Expect::Holds,
                    ),
                    audited(
                        "QUIC version decisions with independent list construction",
                        &StagedVersions {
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
                    audited(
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
                    audited(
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
            Exploration::Http2Layer => http2(),
            Exploration::Http2Streams => http2_streams(),
            Exploration::Http2FlowRules => http2_flow_rules(),
            Exploration::Http2Composition => http2_composition(),
            Exploration::Http2Switch => http2_switch(),
            Exploration::Dissector => dissectors(),
            Exploration::DissectorTls => {
                use fictionet_explore::dissector_tls::{Property, TlsMutation, TlsRecords};
                let mut failures = failed([
                    check(
                        "TLS records with early and refused data",
                        &fictionet_explore::dissector_tls::TlsRecords::new(true, 1, true),
                        Expect::Holds,
                    ),
                    audited(
                        "TLS records through two key updates",
                        &fictionet_explore::dissector_tls::TlsRecords::new(false, 2, false),
                        Expect::Holds,
                    ),
                ]);
                for (name, mutation, early, refused, expected) in [
                    (
                        "TLS retries old nonces",
                        TlsMutation::CheckSeq,
                        false,
                        false,
                        Property::OpenedInOrder,
                    ),
                    (
                        "TLS advances after failed authentication",
                        TlsMutation::KeepSeq,
                        false,
                        false,
                        Property::KeysInStep,
                    ),
                    (
                        "TLS omits application key trial",
                        TlsMutation::AppAtZero,
                        false,
                        false,
                        Property::KeysInStep,
                    ),
                    (
                        "TLS updates the other direction",
                        TlsMutation::UpdateOwn,
                        false,
                        false,
                        Property::KeysInStep,
                    ),
                    (
                        "TLS retains the old sequence after update",
                        TlsMutation::ResetSeq,
                        false,
                        false,
                        Property::KeysInStep,
                    ),
                    (
                        "TLS omits unopened record evidence",
                        TlsMutation::MarkUnopened,
                        true,
                        false,
                        Property::NoSilentHole,
                    ),
                    (
                        "TLS ends a cut record cleanly",
                        TlsMutation::WholeEnd,
                        true,
                        false,
                        Property::InnerEndClean,
                    ),
                    (
                        "TLS forwards refused plaintext",
                        TlsMutation::AppDataOnly,
                        true,
                        true,
                        Property::InnerOnlyAppData,
                    ),
                ] {
                    failures += usize::from(!breaks(
                        name,
                        &TlsRecords::new(early, 1, refused).with_mutation(mutation),
                        expected,
                        |violation| *violation,
                    ));
                }
                failures
            }
            Exploration::Observer => {
                use fictionet_explore::observer::{Capture, Control, Expected, Violation, run};
                let mut failed = 0;
                let mut case = |bytes, segments, waiting, control, expected: Expected| {
                    let capture = Capture {
                        bytes,
                        segments,
                        waiting,
                        control,
                    };
                    if bytes == 3 && segments == 1 && waiting == 0 && control == Control::None {
                        failed += usize::from(!audited(
                            "observer, three bytes, one held segment, waiting limit zero",
                            &capture,
                            Expect::Holds,
                        ));
                        return;
                    }
                    if audits_only() {
                        return;
                    }
                    let began = Instant::now();
                    let report = run(capture);
                    let met = expected.met_by(&report.verdict);
                    failed += usize::from(!met);
                    let mark = if met { "ok" } else { "FAILED" };
                    println!(
                        "{mark}: observer bytes={bytes}, segments={segments}, waiting={waiting}, {control:?}, expected {expected:?}, in {:.2?}, {report}",
                        began.elapsed()
                    );
                };
                for (bytes, segments, waiting) in [
                    (3, 1, 1000),
                    (3, 0, 1000),
                    (3, 2, 1000),
                    (4, 2, 1000),
                    (3, 1, 0),
                ] {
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
                    (
                        Control::OmitClosed,
                        Expected::Violated(Violation::EventuallyClosed),
                    ),
                    (
                        Control::ForgetDroppedHoles,
                        Expected::Violated(Violation::CutShortIncomplete),
                    ),
                    (
                        Control::ForgetReplacedHoles,
                        Expected::Violated(Violation::CutShortIncomplete),
                    ),
                    (
                        Control::SendCommand,
                        Expected::Violated(Violation::NeverSends),
                    ),
                ] {
                    case(
                        3,
                        if control == Control::ForgetDroppedHoles {
                            0
                        } else {
                            2
                        },
                        if control == Control::OmitEvictionEnds {
                            0
                        } else {
                            1000
                        },
                        control,
                        expected,
                    );
                }
                failed
            }
            Exploration::Codec => {
                use fictionet_explore::codec::{CALLS, Control, Violation, run};
                if audits_only() {
                    println!("Codec awaits a bounded breadth-first key audit.");
                    return 0;
                }
                [
                    (Control::Correct, None),
                    (Control::AdmitUnchargedFactory, Some(Violation::BudgetKept)),
                    (Control::ForgetExcess, Some(Violation::BudgetKept)),
                    (Control::BlameUnchanged, Some(Violation::BudgetKept)),
                ]
                .into_iter()
                .filter(|&(control, expected)| {
                    let began = Instant::now();
                    let report = run(control);
                    let met = match (&report.verdict, expected) {
                        (Verdict::HoldsToDepth { depth }, None) => *depth == CALLS,
                        (Verdict::Violated { violation, .. }, Some(expected)) => {
                            *violation == expected
                        }
                        _ => false,
                    };
                    let mark = if met { "ok" } else { "FAILED" };
                    println!(
                        "{mark}: demultiplexer through every order of {CALLS} owner calls, \
                         {control:?}, expected {expected:?}, in {:.2?}, {report}",
                        began.elapsed()
                    );
                    !met
                })
                .count()
            }
            Exploration::Qpack => {
                let mut failures = failed([
                    check(
                        "QPACK encoder and decoder",
                        &Synchronization {
                            mutation: SyncMutation::None,
                        },
                        Expect::Holds,
                    ),
                    audited(
                        "QPACK server feedback",
                        &Feedback {
                            mutation: FeedbackMutation::None,
                        },
                        Expect::Holds,
                    ),
                    check(
                        "QPACK table storage",
                        &TableCalls {
                            mutation: TableMutation::None,
                        },
                        Expect::Holds,
                    ),
                ]);
                for (mutation, property) in qpack_sync::SYNC_CONTROLS {
                    failures += usize::from(!breaks(
                        &format!("QPACK synchronization {mutation:?} (control)"),
                        &Synchronization { mutation },
                        property,
                        Clone::clone,
                    ));
                }
                for (mutation, property) in qpack_feedback::CONTROLS {
                    failures += usize::from(!breaks(
                        &format!("QPACK feedback {mutation:?} (control)"),
                        &Feedback { mutation },
                        property,
                        Clone::clone,
                    ));
                }
                for (mutation, property) in qpack_table::CONTROLS {
                    failures += usize::from(!breaks(
                        &format!("QPACK table {mutation:?} (control)"),
                        &TableCalls { mutation },
                        property,
                        Clone::clone,
                    ));
                }
                failures += usize::from(!check(
                    "QPACK blocked storage",
                    &Storage {
                        caller: StorageCaller::Bounded,
                    },
                    Expect::Holds,
                ));
                for (caller, property) in qpack_storage::CONTROLS {
                    failures += usize::from(!breaks(
                        &format!("QPACK blocked storage {caller:?} (control)"),
                        &Storage { caller },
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
                let assembly = usize::from(!audited(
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
            Exploration::UdpSocket => failed([
                audited(
                    "UDP socket proc charges",
                    &SocketCharges { mutation: None, case: fictionet::stdlib::network::udp::exploration::Case::Traffic },
                    Expect::Holds,
                ),
                breaks(
                    "UDP socket proc that charges after it holds (control)",
                    &SocketCharges {
                        mutation: Some(SocketMutation::ChargesAfter),
                        case: fictionet::stdlib::network::udp::exploration::Case::Traffic,
                    },
                    true,
                    |violation| matches!(violation, UdpSocketViolation::Uncovered { .. }),
                ),
                audited(
                    "UDP socket waiting with an expired timer",
                    &SocketCharges { mutation: None, case: fictionet::stdlib::network::udp::exploration::Case::WaitingTimer },
                    Expect::Holds,
                ),
                breaks(
                    "UDP socket waiting with an expired timer (control)",
                    &SocketCharges { mutation: Some(SocketMutation::WakePast), case: fictionet::stdlib::network::udp::exploration::Case::WaitingTimer },
                    true,
                    |violation| matches!(violation, UdpSocketViolation::PastWake),
                ),
                audited(
                    "UDP socket broken with blocked output",
                    &SocketCharges { mutation: None, case: fictionet::stdlib::network::udp::exploration::Case::BrokenTimer },
                    Expect::Holds,
                ),
                breaks(
                    "UDP socket broken with blocked output (control)",
                    &SocketCharges { mutation: Some(SocketMutation::RetryBroken), case: fictionet::stdlib::network::udp::exploration::Case::BrokenTimer },
                    true,
                    |violation| matches!(violation, UdpSocketViolation::BusyWhenBroken),
                ),
            ]),
            Exploration::TcpConnection => failed([
                audited(
                    "TCP connection proc charges",
                    &ConnectionCharges { mutation: None },
                    Expect::Holds,
                ),
                breaks(
                    "TCP connection proc that charges after it holds (control)",
                    &ConnectionCharges {
                        mutation: Some(ConnectionMutation::ChargesAfter),
                    },
                    true,
                    |violation| matches!(violation, TcpConnectionViolation::Uncovered { .. }),
                ),
                breaks(
                    "TCP connection proc that leaves segments paid by the network (control)",
                    &ConnectionCharges {
                        mutation: Some(ConnectionMutation::NoRepay),
                    },
                    true,
                    |violation| matches!(violation, TcpConnectionViolation::Unpaid { .. }),
                ),
            ]),
            Exploration::TcpPortZero => failed([
                check("TCP port allocation", &Allocation, Expect::Holds),
                check("TCP ephemeral range exhaustion", &Exhaustion, Expect::Holds),
                check(
                    "TCP host preparation",
                    &Preparation {
                        installations: INSTALLATIONS,
                    },
                    Expect::Holds,
                ),
                audited(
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
                    audited(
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
            Exploration::Stream => {
                use fictionet::stdlib::services::stack::StreamMutation;
                let property = |property: &stream::Property| *property;
                let parts = failed([
                    audited(
                        "the stream runner",
                        &Stream::new(stream::Setup::base()),
                        Expect::Holds,
                    ),
                    audited(
                        "the stream runner with memory that runs out",
                        &Stream::new(stream::Setup::memory()),
                        Expect::Holds,
                    ),
                    audited(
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
                    audited(
                        "the stream runner under a stack whose child has no waiter (control)",
                        &Stream::control(stream::Wrong::ChildNeverWakes),
                        Expect::Deadlock,
                    ),
                    audited(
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
                    audited(
                        "the stream runner under a stack that rearms its timer forever (control)",
                        &Stream::control(stream::Wrong::RearmsForever),
                        Expect::Eventually,
                    ),
                ]);
                let mutations: usize = [
                    (
                        StreamMutation::ReadWhileHeld,
                        stream::Property::ReadOnlyWhenTaken,
                    ),
                    (StreamMutation::KeepReported, stream::Property::WrittenOnce),
                    (StreamMutation::DropPartial, stream::Property::InputKept),
                    (
                        StreamMutation::KeepWriteClock,
                        stream::Property::StallNeedsNoProgress,
                    ),
                    (
                        StreamMutation::KeepIdleOnRead,
                        stream::Property::IdleNeedsQuiet,
                    ),
                    (
                        StreamMutation::KeepIdleOnWrite,
                        stream::Property::IdleNeedsQuiet,
                    ),
                    (
                        StreamMutation::KeepIdleWhileBusy,
                        stream::Property::IdleNeedsQuiet,
                    ),
                    (
                        StreamMutation::OmitReset,
                        stream::Property::ResetHeardOnBreak,
                    ),
                ]
                .into_iter()
                .map(|(mutation, expected)| {
                    usize::from(!breaks(
                        &format!("the stream runner with {mutation:?} (control)"),
                        &Stream::control(stream::Wrong::Runner(mutation)),
                        expected,
                        property,
                    ))
                })
                .sum();
                parts + mutations
            }
            Exploration::Datagrams => {
                use fictionet::stdlib::services::stack::DatagramMutation;
                let base = audited(
                    "the datagram runner",
                    &DatagramRun::new(datagrams::Setup::base()),
                    Expect::Holds,
                );
                let mutations: usize = [
                    (
                        DatagramMutation::EndOnRefusal,
                        datagrams::Property::ReturnHasReason,
                    ),
                    (
                        DatagramMutation::SendAfterEnd,
                        datagrams::Property::NothingAfterEnd,
                    ),
                    (
                        DatagramMutation::ReceiveWhileHeld,
                        datagrams::Property::InOrderOnce,
                    ),
                    (DatagramMutation::DropSend, datagrams::Property::SentInOrder),
                    (
                        DatagramMutation::EndBeforeSettled,
                        datagrams::Property::CloseFlushes,
                    ),
                    (DatagramMutation::KeepClosed, datagrams::Property::CloseEnds),
                    (
                        DatagramMutation::KeepIdleOnReceive,
                        datagrams::Property::IdleNeedsQuiet,
                    ),
                ]
                .into_iter()
                .map(|(mutation, property)| {
                    usize::from(!breaks(
                        &format!("the datagram runner with {mutation:?} (control)"),
                        &DatagramRun::control(datagrams::Wrong::Runner(mutation)),
                        property,
                        |property| *property,
                    ))
                })
                .sum();
                usize::from(!base)
                    + mutations
                    + usize::from(!breaks(
                        "the datagram runner recreating its conversation (control)",
                        &DatagramRun::control(datagrams::Wrong::FreshConversation),
                        datagrams::Property::InOrderOnce,
                        |property| *property,
                    ))
                    + failed([
                        check(
                            "the datagram runner ignoring deadlines (control)",
                            &DatagramRun::control(datagrams::Wrong::Runner(
                                DatagramMutation::IgnoreDeadline,
                            )),
                            Expect::Deadlock,
                        ),
                        check(
                            "the datagram runner under a stack that rearms its timer forever (control)",
                            &DatagramRun::control(datagrams::Wrong::RearmsForever),
                            Expect::Recurrence,
                        ),
                    ])
            }
            Exploration::Arena => {
                let met = audited(
                    "arena through every order of seven calls",
                    &ArenaCalls { calls: 7 },
                    Expect::Holds,
                );
                usize::from(!met)
            }
            Exploration::BudgetRetry => {
                let cases = Case::ALL.into_iter().flat_map(|case| {
                    [Swap::CompareExchange, Swap::SpuriousOnce].map(|swap| {
                        let run = if case == Case::Needs && swap == Swap::CompareExchange {
                            audited
                        } else {
                            check
                        };
                        run(
                            &format!("two budget retries on one count, {case:?}, {swap:?}"),
                            &BudgetRetry { case, swap },
                            Expect::Holds,
                        )
                    })
                });
                let controls = [Case::BothFit, Case::OneFits].map(|case| {
                    breaks(
                        &format!("two budget retries over a blind store, {case:?} (control)"),
                        &BudgetRetry {
                            case,
                            swap: Swap::BlindStore,
                        },
                        budget_retry::Property::NoLostUpdate,
                        budget_retry::Violation::property,
                    )
                });
                cases.chain(controls).filter(|met| !met).count()
            }
            Exploration::BudgetWake => {
                let wake = |case, mutation, spurious| BudgetWake {
                    case,
                    mutation,
                    spurious,
                    steps: Steps::Reduced,
                };
                // The protocol as it ships, on a count whose weak
                // compare-exchange never fails spuriously and on one where
                // it fails once. The graph walk keeps about 240 bytes a
                // state. A runner whose need passes the limit waits and
                // tries again on every release that meets a smaller need,
                // in every order with the others, so the cases of three
                // runners twice and of four runners pass the 6 GB the
                // explorer runs in on it. They take the set walk, which
                // checks every state and every dead end, and finds a cycle
                // that closes on its path: here the clock, the releases,
                // follows from the key, so every cycle keeps it still and
                // is found.
                // FourRunnersTwice with a spurious failure is not run.
                let cases = WakeCase::ALL.into_iter().flat_map(|case| {
                    let spurious: &[bool] = if case == WakeCase::FourRunnersTwice {
                        &[false]
                    } else {
                        &[false, true]
                    };
                    spurious.iter().map(move |&spurious| {
                        if case == WakeCase::TakerAndReleaser && !spurious {
                            return audited(
                                &format!(
                                    "the budget's wake, {case:?}, a spurious failure {spurious}"
                                ),
                                &wake(case, WakeMutation::None, spurious),
                                Expect::Holds,
                            );
                        }
                        let name =
                            format!("the budget's wake, {case:?}, a spurious failure {spurious}");
                        let model = wake(case, WakeMutation::None, spurious);
                        match case {
                            WakeCase::FourRunners
                            | WakeCase::ThreeRunnersTwice
                            | WakeCase::FourRunnersTwice => {
                                check_set(&name, &model, Expect::HoldsBySet, SET)
                            }
                            _ => check_within(&name, &model, Expect::Holds, LARGE),
                        }
                    })
                });
                // The set walk reaches the same states as the graph walk.
                let same_states = audits_only()
                    || {
                        let model = wake(WakeCase::ThreeRunners, WakeMutation::None, true);
                        let (graph, set) = (explore(&model, LARGE), explore_set(&model, LARGE));
                        let met = matches!(graph.verdict, Verdict::Holds)
                            && matches!(set.verdict, Verdict::HoldsBySet)
                            && graph.states == set.states
                            && graph.transitions == set.transitions;
                        let mark = if met { "ok" } else { "FAILED" };
                        println!(
                            "{mark}: the budget's wake, ThreeRunners, a spurious failure true, the set walk and the graph walk see {} and {} states, {} and {} transitions",
                            set.states, graph.states, set.transitions, graph.transitions
                        );
                        met
                    };
                // The reduction's verdict checked against every operation
                // as a step of its own, on every state.
                let every = check_within(
                    "the budget's wake, ThreeRunners, every operation a step",
                    &BudgetWake {
                        steps: Steps::Every,
                        ..wake(WakeCase::ThreeRunners, WakeMutation::None, false)
                    },
                    Expect::Holds,
                    LARGE,
                );
                let lost_wake = |name: &str, case, mutation| {
                    let model = wake(case, mutation, false);
                    stalls(name, &model, Expect::Deadlock, Owed::LostWake, |state| {
                        model.owed(state)
                    })
                };
                let controls = [
                    lost_wake(
                        "the budget's wake without the last try, TakerAndReleaser (control)",
                        WakeCase::TakerAndReleaser,
                        WakeMutation::NoLastTry,
                    ),
                    lost_wake(
                        "the budget's wake ignoring a wake since the mark, ThreeRunners (control)",
                        WakeCase::ThreeRunners,
                        WakeMutation::NoWokenMark,
                    ),
                    check(
                        "the budget's wake waking an asker at once, TwoRunners (control)",
                        &wake(WakeCase::TwoRunners, WakeMutation::WakesAtOnce, false),
                        Expect::ClockStill,
                    ),
                    check_set(
                        "the budget's wake waking an asker at once, TwoRunners, on the set walk (control)",
                        &wake(WakeCase::TwoRunners, WakeMutation::WakesAtOnce, false),
                        Expect::ClockStill,
                        LARGE,
                    ),
                ];
                // The reduction drops orders that cannot differ, and with
                // them no place a run can stop.
                let same_endings = audits_only()
                    || {
                        let began = Instant::now();
                        let endings = |steps| {
                            BudgetWake {
                                steps,
                                ..wake(WakeCase::ThreeRunners, WakeMutation::None, false)
                            }
                            .endings(LARGE.states)
                        };
                        let (every, reduced) = (endings(Steps::Every), endings(Steps::Reduced));
                        let met = every.is_some() && every == reduced;
                        let mark = if met { "ok" } else { "FAILED" };
                        let count =
                            |endings: &Option<HashSet<_>>| endings.as_ref().map(HashSet::len);
                        println!(
                            "{mark}: the budget's wake, ThreeRunners, the same endings with every operation a step ({:?}) and with the reduction ({:?}), in {:.2?}",
                            count(&every),
                            count(&reduced),
                            began.elapsed()
                        );
                        met
                    };
                cases
                    .chain(controls)
                    .chain([same_states, every, same_endings])
                    .filter(|met| !met)
                    .count()
            }
            Exploration::Runners => {
                let family: usize = Kind::ALL
                    .into_iter()
                    .map(|kind| both(kind, Expect::Holds))
                    .sum();
                // A layer that never declares its timer: the datagram
                // runner's idle limit ends the run with the timer overdue,
                // and the stream runner, with no limits, stalls.
                let undeclared = breaks(
                    &format!(
                        "{} over {:?} (control)",
                        DatagramRunner::NAME,
                        Kind::Undeclared
                    ),
                    &Runner::<DatagramRunner>::new(Kind::Undeclared, 2),
                    runners::Violation::TimerWakeLost,
                    |violation| *violation,
                );
                family
                    + usize::from(!undeclared)
                    + usize::from(!case::<StreamRunner>(Kind::Undeclared, Expect::Deadlock))
                    + both(Kind::RearmsForever, Expect::Recurrence)
            }
            Exploration::LabClock => {
                let spins = audited(
                    "lab clock beside a task that spins (control)",
                    &LabClock { task: Task::Spins },
                    Expect::ClockStill,
                );
                let hangs = check(
                    "lab clock beside a task that waits for nothing (control)",
                    &LabClock { task: Task::Hangs },
                    Expect::Deadlock,
                );
                let sleeps = audited(
                    "lab clock beside a task that sleeps",
                    &LabClock { task: Task::Sleeps },
                    Expect::Holds,
                );
                // Without the driver ending the stack this is a cycle with the
                // clock still.
                let claims = check(
                    "lab clock beside a stack whose layer claims a change for nothing, which the driver ends (control)",
                    &LabClock { task: Task::Claims },
                    Expect::Holds,
                );
                failed([spins, hangs, sleeps, claims])
            }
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
                    + world_buffers()
            }
            Exploration::WorldEdge => {
                use fictionet::stdlib::world::net::attachment_exploration::{Control, Violation};
                use fictionet_explore::attachments::Attachments;
                let property = |broken: &world_edge::Broken| broken.property();
                failed([
                    audited(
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
                    check("native attachment packet conservation", &Attachments(Control::Correct), Expect::Holds),
                    breaks("an attachment forwarder loses a packet (control)",
                        &Attachments(Control::LosesPacket), Violation::Conservation, |broken| *broken),
                    breaks("attachment retirement forgets its sender (control)",
                        &Attachments(Control::ForgetsSender), Violation::Attribution, |broken| *broken),
                ])
            }
            Exploration::Route => {
                let property = |broken: &route::Broken| broken.property();
                let chain = |flaw| Routing::<ChainControl> {
                    up: ROUTE_UP,
                    down: ROUTE_DOWN,
                    flaw,
                    sends: Sends::Keep,
                };
                let switch = |flaw| Routing::<SwitchControl> {
                    up: ROUTE_UP,
                    down: ROUTE_DOWN,
                    flaw,
                    sends: Sends::Keep,
                };
                failed([
                    check(
                        "route, three tokens up and two down",
                        &Routing::real(ROUTE_UP, ROUTE_DOWN),
                        Expect::Holds,
                    ),
                    breaks(
                        "route with a part that drops what the switch refuses (control)",
                        &chain(ChainFlaw::DropsBlocked),
                        route::Property::UpConserved,
                        property,
                    ),
                    breaks(
                        "route with a part that keeps the whole of what the switch took part of (control)",
                        &chain(ChainFlaw::KeepsWhole),
                        route::Property::UpConserved,
                        property,
                    ),
                    breaks(
                        "route with a part that counts a refusal as progress (control)",
                        &chain(ChainFlaw::BlockedMoves),
                        route::Property::RunEnds,
                        property,
                    ),
                    breaks(
                        "route with a switch that lets new input pass the leftovers (control)",
                        &switch(SwitchFlaw::NewFirst),
                        route::Property::UpConserved,
                        property,
                    ),
                    breaks(
                        "route with a switch that puts a rest behind the leftovers (control)",
                        &switch(SwitchFlaw::RestLast),
                        route::Property::UpConserved,
                        property,
                    ),
                    breaks(
                        "route with a switch that drops the handover's commands (control)",
                        &switch(SwitchFlaw::DropsCommands),
                        route::Property::DownConserved,
                        property,
                    ),
                    breaks(
                        "route with a switch that keeps running the first part (control)",
                        &switch(SwitchFlaw::KeepsFirst),
                        route::Property::HandoverOnce,
                        property,
                    ),
                    breaks(
                        "route with a carrier side that drops the rest it hands back (control)",
                        &Routing {
                            sends: Sends::DropRest,
                            ..Routing::real(ROUTE_UP, ROUTE_DOWN)
                        },
                        route::Property::UpConserved,
                        property,
                    ),
                    audited(
                        "urgent edge",
                        &Urgent {
                            completion: Completion::Bypass,
                        },
                        Expect::Holds,
                    ),
                    stalls(
                        "urgent edge with parts that hand the completion behind their data (control)",
                        &Urgent {
                            completion: Completion::Behind,
                        },
                        Expect::Deadlock,
                        route::UrgentProperty::UrgentProgress,
                        |state| state.pending(),
                    ),
                ])
            }
            Exploration::Children => {
                let property = |broken: &children::Broken| broken.property();
                let mut met: Vec<bool> = children::Setup::ALL
                    .into_iter()
                    .map(|setup| {
                        let run = if matches!(
                            setup,
                            children::Setup::Queue | children::Setup::RefuseFull
                        ) {
                            audited
                        } else {
                            check
                        };
                        run(
                            &format!("children over a mux, {setup:?}"),
                            &ChildrenOverMux::holds(setup),
                            Expect::Holds,
                        )
                    })
                    .collect();
                for (name, variant, broken) in [
                    (
                        "a mux blind to generations",
                        children::Variant::GenerationBlindMux,
                        children::Property::NoStaleDelivery,
                    ),
                    (
                        "results keyed by slot",
                        children::Variant::SlotKeyedResults,
                        children::Property::NoStaleDelivery,
                    ),
                    (
                        "writes that say they cost nothing",
                        children::Variant::FreeWrites,
                        children::Property::CommandCredit,
                    ),
                    (
                        "data that says it costs nothing, past credit",
                        children::Variant::FreeData,
                        children::Property::EventCredit,
                    ),
                    (
                        "a runtime that polls cancelled work",
                        children::Variant::PollsCancelled,
                        children::Property::NoCancelledPoll,
                    ),
                    (
                        "a runtime that forgets cancelled jobs",
                        children::Variant::ForgetsCancelledJobs,
                        children::Property::BoundedJobs,
                    ),
                ] {
                    met.push(breaks(
                        &format!("children over a mux with {name} (control)"),
                        &ChildrenOverMux::control(variant),
                        broken,
                        property,
                    ));
                }
                for (name, variant, pending) in [
                    (
                        "a runner deaf to credit",
                        children::Variant::DeafToCredit,
                        children::Property::CommandsGo,
                    ),
                    (
                        "a runner deaf to room in the queue",
                        children::Variant::DeafToRoom,
                        children::Property::CommandsGo,
                    ),
                    (
                        "a runner deaf to released payload",
                        children::Variant::DeafToReleases,
                        children::Property::CreditReturns,
                    ),
                    (
                        "unmarked completions",
                        children::Variant::UnmarkedCompletions,
                        children::Property::CompletionProgress,
                    ),
                    (
                        "a child's memory held for good",
                        children::Variant::MemoryHeldForGood,
                        children::Property::ConnectionProgress,
                    ),
                ] {
                    let model = ChildrenOverMux::control(variant);
                    met.push(stalls(
                        &format!("children over a mux with {name} (control)"),
                        &model,
                        Expect::Deadlock,
                        pending,
                        |state| model.unmet(state).contains(&pending).then_some(pending),
                    ));
                }
                use fictionet_explore::child_memory::{Case, Memory, Property};
                use fictionet::stdlib::layer::ChildrenControl;
                for case in [Case::Opening, Case::Visit, Case::Event, Case::Impossible] {
                    met.push(check(
                        &format!("children memory, {case:?}"),
                        &Memory { case, control: ChildrenControl::Correct },
                        Expect::Holds,
                    ));
                }
                for (case, control, property) in [
                    (Case::Opening, ChildrenControl::ChangesRefusalCause, Property::CauseMatches),
                    (Case::Visit, ChildrenControl::ClosesOnMemory, Property::MemoryClosesNothing),
                    (Case::Visit, ChildrenControl::SharesRefusalView, Property::OwnView),
                    (Case::Visit, ChildrenControl::ForgetsVisitWait, Property::ReleaseWakes),
                    (Case::Event, ChildrenControl::ForgetsEventWait, Property::ReleaseWakes),
                ] {
                    met.push(breaks(
                        &format!("children memory, {control:?} (control)"),
                        &Memory { case, control }, property, |broken| *broken,
                    ));
                }
                met.into_iter().filter(|met| !met).count()
            }
        }
    }
}

/// Tokens the routing exploration sends from below.
const ROUTE_UP: u8 = 3;
/// Tokens the routing exploration sends from above.
const ROUTE_DOWN: u8 = 2;

/// Runs the passive dissector cases and their production mutations.
fn dissectors() -> usize {
    use fictionet_explore::dissector::{hpack, pairing, stream};
    let mut failures = 0;
    for blocks in [3, 4] {
        failures += usize::from(!check(
            &format!("passive HPACK through {blocks} blocks each way"),
            &hpack::Hpack {
                blocks,
                directions: 2,
                mutation: hpack::Mutation::Correct,
            },
            Expect::Holds,
        ));
    }
    for mutation in [
        hpack::Mutation::StrictSure,
        hpack::Mutation::ForgetUnsure,
        hpack::Mutation::CapUnsure,
        hpack::Mutation::UnknownNameForgets,
        hpack::Mutation::GapStops,
    ] {
        failures += usize::from(!breaks(
            &format!("passive HPACK {mutation:?} (control)"),
            &hpack::Hpack {
                blocks: 4,
                directions: 1,
                mutation,
            },
            hpack::Violation::InStep,
            |violation| *violation,
        ));
    }
    for (prefill, capacity) in [(0, 1), (0, 2), (0, 64), (63, 64)] {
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
            let run = if prefill == 0 && capacity == 64 && mask == 0 {
                audited
            } else {
                check
            };
            failures += usize::from(!run(
                &format!(
                    "HTTP pairing methods {mask:04b}, a queue of {capacity}, prefill {prefill}"
                ),
                &pairing::Pairing {
                    requests,
                    gaps: 2,
                    prefill,
                    capacity,
                    mutation: pairing::Mutation::Correct,
                },
                Expect::Holds,
            ));
        }
    }
    for mutation in [
        pairing::Mutation::MarkRequestGap,
        pairing::Mutation::ForgetOnResponseGap,
        pairing::Mutation::NoHeadForgets,
        pairing::Mutation::MarkFull,
        pairing::Mutation::Sticky,
        pairing::Mutation::PopEach,
    ] {
        let property = if mutation == pairing::Mutation::PopEach {
            pairing::Violation::PairedWithoutLoss
        } else {
            pairing::Violation::FramedByItsRequest
        };
        failures += usize::from(!breaks(
            &format!("HTTP pairing {mutation:?} (control)"),
            &Watch {
                model: &pairing::Pairing {
                    requests: vec![
                        pairing::Method::Head,
                        pairing::Method::Get,
                        pairing::Method::Head,
                    ],
                    gaps: 1,
                    prefill: 0,
                    capacity: if mutation == pairing::Mutation::MarkFull {
                        1
                    } else {
                        2
                    },
                    mutation,
                },
                property,
            },
            property,
            |violation| *violation,
        ));
    }
    for kind in [stream::Kind::Stop, stream::Kind::Head, stream::Kind::Close] {
        failures += usize::from(!check(
            &format!("stream framing {kind:?}"),
            &stream::Stream {
                kind,
                mutation: stream::Mutation::Correct,
            },
            Expect::Holds,
        ));
    }
    for (kind, mutation, property) in [
        (
            stream::Kind::Close,
            stream::Mutation::DiscardFin,
            stream::Violation::FinFinishesHeld,
        ),
        (
            stream::Kind::Close,
            stream::Mutation::FinishReset,
            stream::Violation::OthersDiscardHeld,
        ),
        (
            stream::Kind::Head,
            stream::Mutation::FinishReset,
            stream::Violation::OthersDiscardHeld,
        ),
        (
            stream::Kind::Stop,
            stream::Mutation::OmitGap,
            stream::Violation::StopsAfterGap,
        ),
        (
            stream::Kind::Stop,
            stream::Mutation::KeepReading,
            stream::Violation::ItemsAreMessages,
        ),
        (
            stream::Kind::Head,
            stream::Mutation::KeepAlignment,
            stream::Violation::ItemsAreMessages,
        ),
        (
            stream::Kind::Head,
            stream::Mutation::KeepBuffer,
            stream::Violation::NoJoinAcrossGap,
        ),
        (
            stream::Kind::Close,
            stream::Mutation::KeepPlacement,
            stream::Violation::PointsOnlyIntoItsPacket,
        ),
        (
            stream::Kind::Head,
            stream::Mutation::LastPacket,
            stream::Violation::PointsOnlyIntoItsPacket,
        ),
        (
            stream::Kind::Close,
            stream::Mutation::OmitEarlyEnd,
            stream::Violation::FinFinishesHeld,
        ),
    ] {
        failures += usize::from(!breaks(
            &format!("stream {kind:?} {mutation:?} (control)"),
            &Watch {
                model: &stream::Stream { kind, mutation },
                property,
            },
            property,
            |violation| *violation,
        ));
    }
    failures
}

/// Runs the HTTP/2 frame reader under every fragmentation, and its wrong
/// callers.
fn http2() -> usize {
    use http2_flow::{Frames, Policy};

    let mut failures = 0;
    failures += usize::from(!audited(
        "HTTP/2 fragmented frame envelopes",
        &Frames {
            policy: Policy::Preserve,
        },
        Expect::Holds,
    ));
    for (policy, expected) in [
        (Policy::Restart, http2_flow::Violation::SettingsOrder),
        (
            Policy::Undersized,
            http2_flow::Violation::ErrorClassification,
        ),
    ] {
        failures += usize::from(!breaks(
            &format!("HTTP/2 frame reader {policy:?} (control)"),
            &Frames { policy },
            expected,
            |violation| *violation,
        ));
    }
    failures
}

/// How many of `met` are false.
/// The world's buffer table under two holders, and its three wrong
/// holders; returns how many did not give their verdict.
fn world_buffers() -> usize {
    use fictionet_explore::world_core::buffers::{Broken, Buffers, Property, Wrong};
    let table = |wrong| Buffers { wrong, steps: 7 };
    let property = |broken: &Broken| broken.property;
    failed([
        check_within(
            "world buffers: every order of seven calls on the buffer table by two holders",
            &table(Wrong::None),
            Expect::Holds,
            LARGE,
        ),
        breaks(
            "world buffers with a holder that lets the old payer go before it pays (control)",
            &table(Wrong::ReleasesFirst),
            Property::Paid,
            property,
        ),
        breaks(
            "world buffers with a holder that keeps a piece it did not admit (control)",
            &table(Wrong::KeepsUnadmitted),
            Property::OnePayer,
            property,
        ),
        breaks(
            "world buffers with an owner that returns credit at hand-off and again at release (control)",
            &table(Wrong::CreditTwice),
            Property::CreditOnce,
            property,
        ),
    ])
}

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
    if matches!(kind, Kind::ArmsNow | Kind::Ignores) {
        audited(&name, &Runner::<C>::new(kind, 2), expect)
    } else {
        check(&name, &Runner::<C>::new(kind, 2), expect)
    }
}

/// RFC 9113's stream rules on `Http2` and `Session`, and their controls.
fn http2_streams() -> usize {
    use fictionet::stdlib::protocols::http2::{HeaderBlocksControl as Blocks, SessionControl};
    use fictionet::stdlib::web::httpd::Http2Control as Control;
    use fictionet_explore::http2_layer_streams::{Found, H2Streams, Setup};
    use fictionet_explore::http2_session_streams::SessionStreams;
    use fictionet_explore::http2_stream_rules::Rule;

    let mut failures = 0;
    let controls = [
        (
            Control::ForgetsResetsAfterASecond,
            false,
            Rule::ServerResetDiscarded,
        ),
        (Control::ResetListOfOne, false, Rule::ServerResetDiscarded),
        (Control::RemembersClosedResets, false, Rule::LowerIdHeaders),
        (Control::ResetsAfterEvery431, false, Rule::HeaderListSize),
        (
            Control::JudgesResetStreams,
            false,
            Rule::ServerResetDiscarded,
        ),
        (Control::OpensEvenStreams, false, Rule::EvenHeaders),
        (Control::OpensBelowLastStream, false, Rule::LowerIdHeaders),
        (Control::LeavesLastStream, false, Rule::GoawayCovers),
        (Control::TakesAfterRemoteEnd, false, Rule::HalfClosedRemote),
        (Control::TakesIdleFrames, false, Rule::IdleFrames),
        (
            Control::FailsUpdatesOnClosedStreams,
            false,
            Rule::ClosedAfterEnd,
        ),
        (Control::AdmitsPastTheLimit, false, Rule::Concurrency),
        (
            Control::HeaderBlocks(Blocks::TakesInterleaved),
            false,
            Rule::Interleave,
        ),
        (
            Control::HeaderBlocks(Blocks::StartsBlockOnContinuation),
            false,
            Rule::ContWithoutBlock,
        ),
        (
            Control::HeaderBlocks(Blocks::TakesUndecodable),
            false,
            Rule::Compression,
        ),
        (
            Control::HeaderBlocks(Blocks::SkipsDiscardedBlocks),
            true,
            Rule::BlocksDecoded,
        ),
        (
            Control::IgnoresMalformedPriority,
            false,
            Rule::PriorityMalformed,
        ),
        (
            Control::FailsPriorityOnIdleStreams,
            false,
            Rule::PriorityAnyState,
        ),
        (
            Control::TakesSelfDependentHeaders,
            false,
            Rule::SelfDependentHeaders,
        ),
        (Control::IgnoresPushPromise, false, Rule::PushRefused),
        (Control::TakesTrailersWithoutEnd, false, Rule::TrailersEnd),
        (Control::AnswersResetWithReset, false, Rule::NoRstForRst),
    ];
    // Each control's rule breaks within three frames of the base
    // configuration, a space small enough to explore whole.
    for (control, decodable_only, rule) in controls {
        failures += usize::from(!breaks(
            &format!("HTTP/2 stream rules on Http2 with {control:?} (control)"),
            &H2Streams {
                setup: Setup::Base,
                control,
                decodable_only,
                frames: Some(3),
                refines: false,
            },
            Some(rule),
            |broken| broken.breaks(rule).then_some(rule),
        ));
    }
    // Admitting a stream while draining takes a stream open across the
    // drain, or the connection closes at once: two streams at a time.
    failures += usize::from(!breaks(
        "HTTP/2 stream rules on Http2 with AdmitsWhileDraining (control)",
        &H2Streams {
            setup: Setup::Two,
            control: Control::AdmitsWhileDraining,
            decodable_only: false,
            frames: Some(3),
            refines: false,
        },
        Some(Rule::GoawayRefuses),
        |broken| {
            broken
                .breaks(Rule::GoawayRefuses)
                .then_some(Rule::GoawayRefuses)
        },
    ));
    // A GOAWAY that grows takes four frames: a stream, a drain, a refused
    // stream that raises the last stream, and a second drain: the base
    // configuration's four frames, explored in pieces.
    failures += usize::from(!in_pieces(
        "HTTP/2 stream rules on Http2 with GoawayGrows (control)",
        &H2Streams {
            setup: Setup::Base,
            control: Control::GoawayGrows,
            decodable_only: false,
            frames: None,
            refines: false,
        },
        vec![Vec::new()],
        PIECE,
        Some(("GoawayNeverGrows", &|found: &Found| {
            found.breaks(Rule::GoawayNeverGrows)
        })),
    ));
    failures += usize::from(!check(
        "HTTP/2 stream rules on Session",
        &SessionStreams {
            control: SessionControl::Correct,
            decodable_only: false,
        },
        Expect::Holds,
    ));
    let controls = [
        (
            SessionControl::JudgesPushAtBlockEnd,
            false,
            Rule::PushRefused,
        ),
        (
            SessionControl::JudgesResetStreams,
            false,
            Rule::ServerResetDiscarded,
        ),
        (SessionControl::TakesAfterEnd, false, Rule::HalfClosedRemote),
        (
            SessionControl::HeaderBlocks(Blocks::TakesInterleaved),
            false,
            Rule::Interleave,
        ),
        (
            SessionControl::HeaderBlocks(Blocks::SkipsDiscardedBlocks),
            true,
            Rule::BlocksDecoded,
        ),
        (
            SessionControl::TakesTrailersWithoutEnd,
            false,
            Rule::TrailersEnd,
        ),
        (
            SessionControl::TakesSelfDependentHeaders,
            false,
            Rule::SelfDependentHeaders,
        ),
        (
            SessionControl::HeaderBlocks(Blocks::StartsBlockOnContinuation),
            false,
            Rule::ContWithoutBlock,
        ),
        (
            SessionControl::HeaderBlocks(Blocks::TakesUndecodable),
            false,
            Rule::Compression,
        ),
        (
            SessionControl::IgnoresMalformedPriority,
            false,
            Rule::PriorityMalformed,
        ),
        (
            SessionControl::FailsPriorityOnIdleStreams,
            false,
            Rule::PriorityAnyState,
        ),
    ];
    for (control, decodable_only, rule) in controls {
        failures += usize::from(!breaks(
            &format!("HTTP/2 stream rules on Session with {control:?} (control)"),
            &SessionStreams {
                control,
                decodable_only,
            },
            Some(rule),
            |broken| broken.breaks(rule).then_some(rule),
        ));
    }
    // A run of CONTINUATION past the server's promised count: every rule
    // and the promise hold, and with the count's check dropped the promise
    // breaks.
    let run = |control| H2Streams {
        setup: Setup::Run,
        control,
        decodable_only: false,
        frames: None,
        refines: true,
    };
    failures += usize::from(!audited(
        "HTTP/2 stream rules on Http2, a run of CONTINUATION",
        &run(Control::Correct),
        Expect::Holds,
    ));
    failures += usize::from(!breaks(
        "HTTP/2 stream rules on Http2 with TakesEveryContinuation (control)",
        &run(Control::TakesEveryContinuation),
        true,
        |found| *found == Found::ContinuationRun,
    ));
    // Each base configuration is larger than one exploration may hold in
    // the memory a run may take, so it is explored in pieces that together
    // cover it.
    for setup in [Setup::Base, Setup::H2c, Setup::Two, Setup::Cont] {
        failures += usize::from(!in_pieces(
            &format!("HTTP/2 stream rules on Http2, {setup:?}"),
            &H2Streams {
                setup,
                control: Control::Correct,
                decodable_only: false,
                frames: None,
                refines: true,
            },
            vec![Vec::new()],
            PIECE,
            None,
        ));
    }
    failures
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

/// Explores `model` in pieces from `starts` ([`explore_in_pieces`]), each
/// within `bounds`, prints the summary, and says whether every piece holds
/// (`breaks` is `None`) or the first piece that does not reaches a state
/// whose violation `breaks` accepts, as one exploration of the whole
/// would, depth first, had it the memory.
fn in_pieces<M: Model>(
    name: &str,
    model: &M,
    starts: Vec<Vec<M::Choice>>,
    bounds: Bounds,
    breaks: Option<Breaks<'_, M::Violation>>,
) -> bool {
    if audits_only() {
        return true;
    }
    let began = Instant::now();
    let pieces = explore_in_pieces(model, starts, bounds);
    let took = began.elapsed();
    let met = match (&pieces.found, &breaks) {
        (None, None) => true,
        (Some((_, report)), Some((_, breaks))) => matches!(
            &report.verdict,
            Verdict::Violated { violation, .. } if breaks(violation)
        ),
        _ => false,
    };
    let mark = if met { "ok" } else { "FAILED" };
    let expected = match breaks {
        None => "every piece holds".to_string(),
        Some((property, _)) => format!("a state that breaks {property}"),
    };
    print!("{mark}: {name}, expected {expected}, in {took:.2?}, {pieces}");
    if pieces.found.is_some() {
        println!();
    }
    met
}
/// RFC 9113's flow control and SETTINGS on `Http2` and `Session`, and their
/// controls.
fn http2_flow_rules() -> usize {
    use fictionet::stdlib::protocols::http2::SessionControl as S;
    use fictionet::stdlib::web::httpd::Http2Control as C;
    use fictionet_explore::http2_flow_rules::Rule;
    use fictionet_explore::http2_layer_flow::{
        self as layer, Direction::*, Owed, SettingsRule, Start, Violation,
    };
    use fictionet_explore::http2_session as session;

    let mut failures = 0;

    // Http2Rfc_base: its alphabet with the values the peer chooses small,
    // five client frames, explored once from each path of its first two
    // choices; the same frames at full scale, four client frames, once from
    // each first choice; and the receive windows at their edges.
    let small = layer::rfc::small(5, C::Correct, Rule::ALL);
    failures += usize::from(!in_pieces(
        "Http2 flow and SETTINGS rules, small values, five client frames, from the paths of \
         the first two choices",
        &small,
        prefixes(&small, 2),
        LARGE,
        None,
    ));
    let base = layer::rfc::base(4, C::Correct, Rule::ALL);
    failures += usize::from(!in_pieces(
        "Http2 flow and SETTINGS rules, four client frames, from each first choice",
        &base,
        prefixes(&base, 1),
        BOUNDS,
        None,
    ));
    failures += usize::from(!audited(
        "Http2 receive windows at their edges",
        &layer::rfc::windows(C::Correct, Rule::ALL),
        Expect::Holds,
    ));
    // Each control on the alphabet with as many client frames as the
    // shortest break takes, or on the window edges. A connection error
    // breaks its GOAWAY rule in whichever direction it comes.
    use Rule as R;
    let (i, o) = (Some(ClientToServer), Some(ServerToClient));
    for (control, direction, rule, frames) in [
        (C::MovesEndedResponses, o, R::SettingsApplied, Some(4)),
        (
            C::KeepsWindowsOnInitialChange,
            o,
            R::SettingsApplied,
            Some(3),
        ),
        (C::CountsPayloadOnly, i, R::DataDebits, Some(3)),
        (C::UncountsDataOnClosedStreams, i, R::DataDebits, Some(3)),
        (C::TakesPastConnectionWindow, i, R::ConnExcess, None),
        (C::TakesPastStreamWindow, i, R::StreamExcessRefused, None),
        (C::JudgesDataBySendWindow, i, R::NoFalseFlowError, Some(3)),
        (C::RefusesAwaitedAck, i, R::AckHandling, Some(2)),
        (C::ActsBeforeSettings, i, R::FirstFrameSettings, Some(1)),
        (C::ActsBeforeSettings, o, R::FirstFrameSettings, Some(1)),
        (C::SendsPastStreamWindow, o, R::SendWithinWindows, Some(3)),
        (C::IgnoresZeroIncrement, o, R::WindowUpdateZero, Some(3)),
        (C::TakesIdleFrames, o, R::WindowUpdateIdle, Some(2)),
        (
            C::TakesConnectionCreditPastMaximum,
            o,
            R::ConnWindowUpdate,
            Some(2),
        ),
        (
            C::TakesStreamCreditPastMaximum,
            o,
            R::StreamWindowUpdate,
            Some(3),
        ),
        (C::AcksBeforeApplying, o, R::SettingsAcked, Some(1)),
        (C::TakesMalformedSettings, o, R::SettingsFrame, Some(1)),
        (C::FailsWithoutGoaway, None, R::ConnErrorGoaway, Some(1)),
    ] {
        let rules = std::slice::from_ref(rule_static(rule));
        let model = match frames {
            Some(frames) => layer::rfc::small(frames, control, rules),
            None => layer::rfc::windows(control, rules),
        };
        let model = layer::Connection {
            only: direction,
            ..model
        };
        failures += usize::from(!breaks(
            &format!("Http2 {control:?}, {frames:?} client frames (control)"),
            &model,
            (direction, rule),
            |violation| match *violation {
                Violation::Rfc(found, rule) => (direction.map(|_| found), rule),
                Violation::Settings(_) => (None, Rule::BoundCovers),
            },
        ));
    }

    // Settings_base and Settings_h2c_base, with their liveness.
    for start in [Start::PriorKnowledge, Start::Upgraded { initial: 1 }] {
        failures += usize::from(!check(
            &format!("Http2 SETTINGS and their deadline, {start:?}"),
            &layer::settings::base(start, C::Correct, Rule::ALL, SettingsRule::ALL),
            Expect::Holds,
        ));
    }
    let settings =
        |control| layer::settings::base(Start::PriorKnowledge, control, &[], SettingsRule::ALL);
    for (control, rule) in [
        (C::IgnoresUnexpectedAck, SettingsRule::UnexpectedAckFails),
        (C::KeepsDeadlineAfterAck, SettingsRule::NoTimeoutAfterAck),
        (C::AcksBeforeApplying, SettingsRule::AckOnlyApplied),
        (
            C::AcksFirstSettingsOnly {
                acknowledged: false,
            },
            SettingsRule::AckEach,
        ),
    ] {
        failures += usize::from(!breaks(
            &format!("Http2 SETTINGS {control:?} (control)"),
            &settings(control),
            Violation::Settings(rule),
            |violation| *violation,
        ));
    }
    failures += usize::from(!breaks(
        "Http2 SETTINGS ActsBeforeSettings (control)",
        &layer::settings::base(
            Start::PriorKnowledge,
            C::ActsBeforeSettings,
            &[Rule::FirstFrameSettings],
            &[],
        ),
        Rule::FirstFrameSettings,
        |violation| match violation {
            Violation::Rfc(_, rule) => *rule,
            Violation::Settings(_) => Rule::BoundCovers,
        },
    ));
    let unacked = settings(C::SetsNoDeadline);
    failures += usize::from(!stalls(
        "Http2 SETTINGS SetsNoDeadline (control)",
        &unacked,
        Expect::Deadlock,
        Owed::UnackedTimesOut,
        |state| unacked.owed(state),
    ));

    // SessionRfc_base: too large to explore whole in the memory one run
    // may take, so it is explored once from each path of its first two
    // steps, which together cover it.
    let direction = session::Direction {
        steps: 6,
        control: S::Correct,
        rules: session::RULES,
    };
    failures += usize::from(!in_pieces(
        "Session flow and SETTINGS rules, six steps, from the paths of the first two steps",
        &direction,
        prefixes(&direction, 2),
        BOUNDS,
        None,
    ));
    // Each control with as many steps as the shortest break takes.
    for (control, rule, steps) in [
        (S::AckSettlesNewest, Rule::AckHandling, 3),
        (S::TakesPastConnectionWindow, Rule::ConnExcess, 6),
        (
            S::TakesConnectionCreditPastMaximum,
            Rule::ConnWindowUpdate,
            1,
        ),
        (S::CountsPayloadOnly, Rule::DataDebits, 2),
        (S::JudgesDataByLatestWindow, Rule::NoFalseFlowError, 3),
        (S::CountsFromLatestInitial, Rule::BoundCovers, 2),
        (S::JudgesCreditByLargestWindow, Rule::StreamWindowUpdate, 3),
        (S::JudgesInitialByLargestWindow, Rule::SettingsApplied, 4),
        (S::MovesEndedStreams, Rule::SettingsApplied, 4),
        (S::StopsOnStreamErrors, Rule::WindowUpdateZero, 2),
        (S::StopsOnStreamOverflow, Rule::StreamWindowUpdate, 2),
    ] {
        failures += usize::from(!breaks(
            &format!("Session {control:?}, {steps} steps (control)"),
            &session::Direction {
                steps,
                control,
                rules: std::slice::from_ref(rule_static(rule)),
            },
            rule,
            |violation| *violation,
        ));
    }
    failures
}

/// `rule`, as the one rule a control checks.
fn rule_static(
    rule: fictionet_explore::http2_flow_rules::Rule,
) -> &'static fictionet_explore::http2_flow_rules::Rule {
    use fictionet_explore::http2_flow_rules::Rule;
    Rule::ALL
        .iter()
        .find(|r| **r == rule)
        .expect("every rule is in the list of all")
}

/// `Http2` with its children: flow control, lifecycle and refusal, and
/// their controls.
fn http2_composition() -> usize {
    use fictionet::stdlib::web::httpd::Http2Control as Control;
    use fictionet_explore::http2_goaway_rules::Rule;
    use fictionet_explore::http2_refusal::{self as refusal, Choice as R, Refusal, Violation};

    let mut failures = 0;

    // Http2Refusal_base: a budget of four squeezes, six moves.
    let refusals = Refusal {
        steps: 6,
        room: 4 * refusal::SQUEEZE,
        squeeze: refusal::SQUEEZE,
        control: Control::Correct,
        only: None,
    };
    // Each control checks its configuration's one property, from the first
    // move whose part of the exploration breaks it.
    let whole = |stream| R::Headers {
        stream,
        begun: false,
    };
    let begun = R::Headers {
        stream: 1,
        begun: true,
    };
    for (control, first, violation) in [
        (
            Control::QueuesWhileClosing,
            whole(3),
            Violation::Rfc(Rule::TerminalLast),
        ),
        (
            Control::KeepsNoPlaceForGoaway,
            whole(1),
            Violation::GoawayFits,
        ),
        (
            Control::DropsTakenFramesPayload,
            whole(1),
            Violation::Rfc(Rule::WholeFrames),
        ),
        (
            Control::EndingGoawayGrows,
            begun,
            Violation::Rfc(Rule::LastNeverGrows),
        ),
        (
            Control::PaysNoLastWords,
            whole(1),
            Violation::Rfc(Rule::RefusalSaysGoaway),
        ),
        (
            Control::RecordsLastAtBegin,
            whole(1),
            Violation::Rfc(Rule::LastCoversActed),
        ),
        (
            Control::LeavesStreamsOnClose,
            whole(1),
            Violation::Rfc(Rule::NoStreamCarriedOn),
        ),
        (
            Control::ReadsWhileClosing,
            begun,
            Violation::Rfc(Rule::NothingAfterEnd),
        ),
    ] {
        failures += usize::from(!breaks(
            &format!("Http2 refusals {control:?}, first {first:?} (control)"),
            &After {
                model: &Refusal {
                    control,
                    only: Some(violation),
                    ..refusals.clone()
                },
                prefix: vec![first],
            },
            violation,
            |violation| *violation,
        ));
    }
    // The base exploration, split by its first move. Its parts are larger
    // than the default bound; together they keep about 420 bytes a state.
    failures += usize::from(!in_pieces(
        "Http2 refusals, from each first move",
        &refusals,
        prefixes(&refusals, 1),
        LARGE,
        None,
    ));
    failures += http2_layer_children();
    failures
}

/// `Http2` under `Children`: flow control and the streams' lifecycle, and
/// their controls. The lifecycle's base exploration is split by its first
/// three moves, each part within the ceiling; each control checks its
/// configuration's one property.
fn http2_layer_children() -> usize {
    use fictionet::stdlib::layer::ChildrenControl;
    use fictionet::stdlib::web::httpd::Http2Control as Control;
    use fictionet_explore::http2_layer_children::{
        Check, Flow, FlowSetup, KidDone, LifeChoice, Lifecycle, Liveness, Property,
    };

    let mut failures = 0;
    let flow = |setup, control, only| Flow {
        setup,
        extra: 2,
        control,
        only,
    };
    for setup in [
        FlowSetup::Base,
        FlowSetup::Stalled,
        FlowSetup::Sibling,
        FlowSetup::Reset,
    ] {
        let run = if setup == FlowSetup::Stalled {
            audited
        } else {
            check
        };
        failures += usize::from(!run(
            &format!("Http2 flow across children {setup:?}"),
            &flow(setup, Control::Correct, None),
            Expect::Holds,
        ));
    }
    for (control, setup, property) in [
        (
            Control::ReleasesHeldCredit,
            FlowSetup::Reset,
            Property::ReleasedOnlyFreed,
        ),
        (
            Control::ReleasesUnreadCredit,
            FlowSetup::Base,
            Property::NothingHeld,
        ),
        (
            Control::TakesConnectionCreditPastMaximum,
            FlowSetup::Base,
            Property::SendWindowsBounded,
        ),
        (
            Control::SendsPastStreamWindow,
            FlowSetup::Base,
            Property::ServerSpendsWithinWindows,
        ),
        (
            Control::GrantsPastQueued,
            FlowSetup::Base,
            Property::ChildWithinGrant,
        ),
        (
            Control::GrantsUnrecorded,
            FlowSetup::Base,
            Property::CreditAgrees,
        ),
    ] {
        failures += usize::from(!breaks(
            &format!("Http2 flow across children {control:?}, {setup:?} (control)"),
            &flow(setup, control, Some(Check::Safety(property))),
            property,
            |property| *property,
        ));
    }
    for (control, setup, liveness) in [
        (
            Control::MovesWholeEvents,
            FlowSetup::Base,
            Liveness::BodyReachesChild,
        ),
        (
            Control::HoldsUpgradeBody,
            FlowSetup::Stalled,
            Liveness::RequestsEnd,
        ),
        (
            Control::ReleasesUnreadCredit,
            FlowSetup::Sibling,
            Liveness::RequestsEnd,
        ),
        (
            Control::NoReleaseOnGrant,
            FlowSetup::Base,
            Liveness::RequestsEnd,
        ),
        (
            Control::NoReleaseOnEnd,
            FlowSetup::Reset,
            Liveness::RequestsEnd,
        ),
    ] {
        let model = flow(setup, control, Some(Check::Liveness(liveness)));
        failures += usize::from(!stalls(
            &format!("Http2 flow across children {control:?}, {setup:?} (control)"),
            &model,
            Expect::Deadlock,
            liveness,
            |state| model.owed(state),
        ));
    }

    let lifecycle = |control, children, only| Lifecycle {
        ids: vec![1, 3, 5],
        streams: 2,
        frames: 4,
        refusable: vec![1],
        control,
        children,
        only,
    };
    let base = lifecycle(Control::Correct, ChildrenControl::Correct, None);
    failures += usize::from(!in_pieces(
        "Http2 stream lifecycle, from the paths of the first three moves",
        &base,
        prefixes(&base, 3),
        BOUNDS,
        None,
    ));
    // A GOAWAY grows only after a drain that leaves a stream open, a
    // refused stream, and the answer to the shutdown's PING: the control
    // explores from a stream open and the PING written.
    let pinged = vec![
        LifeChoice::Headers(1, false),
        LifeChoice::Shutdown,
        LifeChoice::Flush,
    ];
    for (control, children, property, prefix) in [
        (
            Control::LeavesLastStream,
            ChildrenControl::Correct,
            Property::LegalTransitions,
            vec![],
        ),
        (
            Control::AdmitsWhileDraining,
            ChildrenControl::Correct,
            Property::NoStreamPastGoaway,
            vec![],
        ),
        (
            Control::GoawayGrows,
            ChildrenControl::Correct,
            Property::GoawayNeverGrows,
            pinged,
        ),
        (
            Control::ClosesDrainingAtOnce,
            ChildrenControl::Correct,
            Property::InFlightFinish,
            vec![],
        ),
        (
            Control::KeepsClientResetStreams,
            ChildrenControl::Correct,
            Property::NoFrameAfterReset,
            vec![],
        ),
        (
            Control::KeepsEndedStreamsSlot,
            ChildrenControl::Correct,
            Property::SlotsMatchStreams,
            vec![],
        ),
        (
            Control::Correct,
            ChildrenControl::HandsClosedOn,
            Property::ChildRetiresWithStream,
            vec![],
        ),
        (
            Control::Correct,
            ChildrenControl::KeepsWorkOfClosed,
            Property::NoWorkAfterRetire,
            vec![],
        ),
    ] {
        failures += usize::from(!breaks(
            &format!("Http2 stream lifecycle {control:?} {children:?}, first {prefix:?} (control)"),
            &After {
                model: &lifecycle(control, children, Some(Check::Safety(property))),
                prefix,
            },
            property,
            |property| *property,
        ));
    }
    // A stream must end once its END_STREAM is written: the control
    // explores from a request whose answer is made and written.
    let keeps = lifecycle(
        Control::KeepsWrittenStreams,
        ChildrenControl::Correct,
        Some(Check::Liveness(Liveness::StreamsEnd)),
    );
    let mut written = After {
        model: &keeps,
        prefix: vec![LifeChoice::Headers(1, true)],
    };
    let mut firsts = Vec::new();
    written.choices(&written.start(), &mut firsts);
    let made = firsts
        .into_iter()
        .find(|choice| matches!(choice, LifeChoice::Done(_, KidDone::Made)))
        .expect("the request's work is out");
    written.prefix.extend([made, LifeChoice::Flush]);
    failures += usize::from(!stalls(
        &format!(
            "Http2 stream lifecycle KeepsWrittenStreams, first {:?} (control)",
            written.prefix
        ),
        &written,
        Expect::Deadlock,
        Liveness::StreamsEnd,
        |state| keeps.owed(state),
    ));
    failures
}

/// The switch to HTTP/2, and its controls.
fn http2_switch() -> usize {
    use fictionet::stdlib::layer::SwitchControl;
    use fictionet::stdlib::web::httpd::{DetectControl, Http1Control};
    use fictionet_explore::http2_switch::{Bytes, Control, Liveness, Mode, Property, ROOMY, SMALL};
    let base = |mode, room| Bytes {
        mode,
        room,
        control: Control::Correct,
    };
    let mut failures = failed([
        check(
            "the switch with prior knowledge",
            &base(Mode::PriorKnowledge, SMALL),
            Expect::Holds,
        ),
        check(
            "the switch through h2c, more than HTTP/1 holds",
            &base(Mode::H2c, SMALL),
            Expect::Holds,
        ),
        check(
            "the switch through h2c, all within HTTP/1's room",
            &base(Mode::H2c, ROOMY),
            Expect::Holds,
        ),
        audited(
            "the switch to HTTP/1",
            &base(Mode::Http1, SMALL),
            Expect::Holds,
        ),
    ]);
    for (name, model, property) in [
        (
            "Detect leaves the deciding byte in the rest (control)",
            Bytes {
                control: Control::Detect(DetectControl::LeaveDecidingByte),
                ..base(Mode::PriorKnowledge, SMALL)
            },
            Property::H2GetsTheRest,
        ),
        (
            "Detect leaves the deciding byte in the rest, HTTP/1 chosen (control)",
            Bytes {
                control: Control::Detect(DetectControl::LeaveDecidingByte),
                ..base(Mode::Http1, SMALL)
            },
            Property::H1GetsTheInput,
        ),
        (
            "Detect's handover drops the first bytes (control)",
            Bytes {
                control: Control::Detect(DetectControl::DropFirstBytes),
                ..base(Mode::PriorKnowledge, SMALL)
            },
            Property::H2GetsTheRest,
        ),
        (
            "the switch lets newer input pass its leftovers (control)",
            Bytes {
                control: Control::Switch(SwitchControl::NewerFirst),
                ..base(Mode::PriorKnowledge, SMALL)
            },
            Property::H2GetsTheRest,
        ),
        (
            "hand_on drops the decoder's unread bytes (control)",
            Bytes {
                control: Control::Http1(Http1Control::DropUnread),
                ..base(Mode::H2c, SMALL)
            },
            Property::H2GetsTheRest,
        ),
        (
            "hand_on puts the client's end before the bytes (control)",
            Bytes {
                control: Control::Http1(Http1Control::EndBeforeBytes),
                ..base(Mode::H2c, ROOMY)
            },
            Property::H2EndLast,
        ),
    ] {
        failures += usize::from(!breaks(name, &model, property, |property| *property));
    }
    let dropping = Bytes {
        control: Control::Http1(Http1Control::DropWhenStagingFull),
        ..base(Mode::H2c, SMALL)
    };
    // In `Switch<Http1, Upgraded>` the `101`'s end, `hand_on` and the
    // handover come in one `advance`, so no input reaches HTTP/1's staging
    // for its successor. Dropping input there changes nothing that can
    // happen: the exploration with the rule broken holds, on as many states
    // as the one without.
    failures += usize::from(!check(
        "HTTP/1 drops input while its staging is full, which no input reaches",
        &dropping,
        Expect::Holds,
    ));
    let endless = Bytes {
        control: Control::Http1(Http1Control::DropEnd),
        ..base(Mode::H2c, ROOMY)
    };
    failures += usize::from(!stalls(
        "hand_on leaves out the client's end (control)",
        &endless,
        Expect::Deadlock,
        Liveness::H2GetsAll,
        |state| endless.owed(state),
    ));
    // The detector alone, under every byte partition of its first bytes.
    use fictionet_explore::http2_detect::{self, Detection, Input};
    for input in [Input::PriorKnowledge, Input::Http1, Input::Truncated] {
        failures += usize::from(!check(
            &format!("the detector under every partition of {input:?}"),
            &Detection {
                input,
                control: DetectControl::Correct,
            },
            Expect::Holds,
        ));
        let broken = [
            DetectControl::DropFirstBytes,
            DetectControl::LeaveDecidingByte,
        ];
        for control in broken {
            if input == Input::Truncated && control == DetectControl::LeaveDecidingByte {
                // Nothing decides, so no byte is left behind.
                continue;
            }
            failures += usize::from(!breaks(
                &format!("the detector under every partition of {input:?}, {control:?} (control)"),
                &Detection { input, control },
                http2_detect::Property::ConservesInput,
                |property| *property,
            ));
        }
    }
    failures
}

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
