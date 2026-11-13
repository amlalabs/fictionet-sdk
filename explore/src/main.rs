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
use fictionet::stdlib::protocols::qpack::{SyncMutation, TableMutation};
use fictionet_explore::arena::ArenaCalls;
use fictionet_explore::children::{self, ChildrenOverMux};
use fictionet_explore::codec::{DemuxModel, Reply};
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
use fictionet_explore::runners::{Carrier, DatagramRunner, Kind, Runner, StreamRunner};
use fictionet_explore::ssh_channel::{Adjust, Claim, Policy, Violation};
use fictionet_explore::stream::{self, Stream};
use fictionet_explore::tcp_port_zero_binding::{Allocation, Exhaustion, Preparation};
use fictionet_explore::tcp_port_zero_socket::{SocketLifecycle, Violation as SocketViolation};
use fictionet_explore::websocket_assembly::{self, Assembly, Implementation};
use fictionet_explore::websocket_echo::{self, Echo, Style};
use fictionet_explore::websocket_messages::{self, Caller, Receive};
use fictionet_explore::world_core::{self, Variant, WorldCore};
use fictionet_explore::world_edge::{self, Adapter, Device, WorldEdge};
use fictionet_explore::{Bounds, Expect, Model, Report, Verdict, audit, explore, replay};
use fictionet_explore::{qpack_feedback, qpack_storage, qpack_sync, qpack_table};

/// Far more than any exploration here needs; reaching it is no verdict.
const BOUNDS: Bounds = Bounds {
    states: 2_000_000,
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
    /// must hold, the one that does nothing for its timer included, and
    /// over the layer that never arms its timer, which must be a deadlock.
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
    /// Demultiplexer accounting and scheduling, which must hold.
    Codec,
    /// Ordered bytes, holes and ends through the passive TCP observer,
    /// which must hold, and its six controls.
    Observer,
    /// Stream framing and placement, HTTP pairing and passive HPACK
    /// tables, which must hold, and their wrong public adapters.
    Dissector,
    /// Encrypted records through the passive TLS session, which must
    /// hold, and its two controls.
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
    /// The real TLS layer against a rustls client.
    TlsLayer,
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
                use fictionet_explore::tls_contract_dns::{Adapter, Contract, Mode, Violation};
                let mut failures = 0;
                for mode in [Mode::Dot, Mode::HttpOne, Mode::HttpTwo] {
                    failures += usize::from(!check(
                        &format!("encrypted DNS {mode:?}"),
                        &Contract {
                            mode,
                            adapter: Adapter::Correct,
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
                        &Contract { mode, adapter },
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
                    failures += usize::from(!check(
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
                use fictionet_explore::tls_write::{Violation, Writes};
                failed([
                    check(
                        "opened stream with partial admission",
                        &Writes {
                            admission: 1,
                            wakes: true,
                        },
                        Expect::Holds,
                    ),
                    check(
                        "opened stream with whole admission",
                        &Writes {
                            admission: 2,
                            wakes: true,
                        },
                        Expect::Holds,
                    ),
                    breaks(
                        "opened stream with a carrier that loses wakes (control)",
                        &Writes {
                            admission: 2,
                            wakes: false,
                        },
                        Violation::NoHang,
                        |v| *v,
                    ),
                ])
            }
            Exploration::TlsContract => {
                use fictionet_explore::tls_contract_secure::{Adapter, Contract, Violation};
                let mut failures = usize::from(!check(
                    "secure application contract",
                    &Contract {
                        adapter: Adapter::Correct,
                    },
                    Expect::Holds,
                ));
                for (adapter, expected) in [
                    (Adapter::ReverseBytes, Violation::InOrder),
                    (Adapter::DuplicateData, Violation::ExactlyOnce),
                    (Adapter::DropData, Violation::Progress),
                    (Adapter::WrongProtocol, Violation::NegotiatedValue),
                    (Adapter::DropControl, Violation::ControlProgress),
                    (Adapter::PrematureEstablished, Violation::Deferred),
                    (
                        Adapter::ConcealFailure,
                        Violation::NoPlaintextOutsideEstablished,
                    ),
                    (Adapter::ConcealEstablishment, Violation::FactoryProgress),
                ] {
                    failures += usize::from(!breaks(
                        &format!("secure application {adapter:?} (control)"),
                        &Contract { adapter },
                        expected,
                        |v| *v,
                    ));
                }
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
            Exploration::TlsLayer => {
                use fictionet_explore::tls_layer::{
                    Consumer, HandshakeProperty, Property, TlsFailureSchedules,
                    TlsHandshakeSchedules, TlsLayerSchedules,
                };
                let mut failures = usize::from(!check(
                    "TLS handshake failure and late selection",
                    &TlsHandshakeSchedules::default(),
                    Expect::Holds,
                ));
                for version in [&rustls::version::TLS12, &rustls::version::TLS13] {
                    failures += usize::from(!check(
                        &format!("TLS fatal record {:?}", version.version),
                        &TlsFailureSchedules::new(version),
                        Expect::Holds,
                    ));
                    failures += usize::from(!check(
                        &format!("TLS layer {:?}", version.version),
                        &TlsLayerSchedules::new(version),
                        Expect::Holds,
                    ));
                }
                for (consumer, property) in [
                    (Consumer::DuplicateCompletion, Property::ExactlyOnce),
                    (Consumer::DropPlaintext, Property::PlaintextDelivered),
                    (Consumer::PrematureCarrier, Property::CreditAfterDelivery),
                    (Consumer::RepeatEnd, Property::OneEnd),
                    (
                        Consumer::AcceptClosingWrite,
                        Property::NoPlaintextAfterClose,
                    ),
                    (Consumer::DropCompletion, Property::FlushedMeansCredited),
                    (Consumer::EndBeforeDrain, Property::EndAfterDrainInv),
                    (Consumer::WriteAfterEnd, Property::NoWriteAfterEnd),
                    (Consumer::WriteAfterReset, Property::ResetStops),
                    (Consumer::UntrackedWrite, Property::Conservation),
                    (Consumer::SuppressWritten, Property::PendingResolves),
                ] {
                    failures += usize::from(!breaks(
                        &format!("TLS layer {consumer:?} (control)"),
                        &TlsLayerSchedules::new(&rustls::version::TLS13).with_consumer(consumer),
                        property,
                        |v| *v,
                    ));
                }
                for (consumer, property) in [
                    (
                        Consumer::AcceptEarlyWrite,
                        HandshakeProperty::NoWriteBeforeHandshake,
                    ),
                    (
                        Consumer::EarlyPlaintext,
                        HandshakeProperty::NoReadBeforeHandshake,
                    ),
                    (Consumer::IgnoreExcessCompletion, HandshakeProperty::Bounded),
                    (
                        Consumer::LateAnswer,
                        HandshakeProperty::Boundary(Property::NoWriteAfterEnd),
                    ),
                ] {
                    failures += usize::from(!breaks(
                        &format!("TLS handshake {consumer:?} (control)"),
                        &TlsHandshakeSchedules::default().with_consumer(consumer),
                        property,
                        |v| *v,
                    ));
                }
                for (consumer, property) in [
                    (Consumer::DropCiphertext, HandshakeProperty::FailureReported),
                    (Consumer::DropEnd, HandshakeProperty::CloseCompletes),
                ] {
                    failures += usize::from(!breaks(
                        &format!("TLS failure {consumer:?} (control)"),
                        &TlsFailureSchedules::new(&rustls::version::TLS13).with_consumer(consumer),
                        property,
                        |v| *v,
                    ));
                }
                failures
            }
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
            Exploration::Http2Layer => http2(),
            Exploration::Http2Streams => http2_streams(),
            Exploration::Http2FlowRules => http2_flow_rules(),
            Exploration::Http2Composition => http2_composition(),
            Exploration::Http2Switch => http2_switch(),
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
            Exploration::Qpack => {
                let mut failures = failed([
                    check(
                        "QPACK encoder and decoder",
                        &Synchronization {
                            mutation: SyncMutation::None,
                        },
                        Expect::Holds,
                    ),
                    check(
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
                    breaks(
                        "the stream runner under a stack that hides its child's wait (control)",
                        &Stream::control(stream::Wrong::HidesChildWait),
                        stream::Property::IdleNeedsQuiet,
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
                        StreamMutation::IdleWhileMemory,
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
                parts
                    + mutations
                    + usize::from(!audited(
                        "the stream runner ignoring starvation (control)",
                        &Stream::control(stream::Wrong::Runner(StreamMutation::IgnoreStarvation)),
                        Expect::Deadlock,
                    ))
            }
            Exploration::Datagrams => {
                use fictionet::stdlib::services::stack::DatagramMutation;
                let base = check(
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
                            "the datagram runner ignoring close (control)",
                            &DatagramRun::control(datagrams::Wrong::Runner(
                                DatagramMutation::KeepClosed,
                            )),
                            Expect::Deadlock,
                        ),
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
                family
                    + both(Kind::Undeclared, Expect::Deadlock)
                    + both(Kind::RearmsForever, Expect::Recurrence)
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
                    check(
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
                        check(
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
                met.into_iter().filter(|met| !met).count()
            }
        }
    }
}

/// Tokens the routing exploration sends from below.
const ROUTE_UP: u8 = 3;
/// Tokens the routing exploration sends from above.
const ROUTE_DOWN: u8 = 2;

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

/// Runs the HTTP/2 frame reader under every fragmentation, and its wrong
/// callers.
fn http2() -> usize {
    use http2_flow::{Frames, Policy};

    let mut failures = 0;
    failures += usize::from(!check(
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

/// RFC 9113's stream rules on `Http2` and `Session`, and their controls.
fn http2_streams() -> usize {
    use fictionet::stdlib::protocols::http2::{HeaderBlocksControl as Blocks, SessionControl};
    use fictionet::stdlib::web::httpd::Http2Control as Control;
    use fictionet_explore::http2_layer_streams::{H2Streams, Setup};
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
                prefix: Vec::new(),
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
            prefix: Vec::new(),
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
            prefix: Vec::new(),
            frames: None,
            refines: false,
        },
        Some(Rule::GoawayNeverGrows),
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
                prefix: Vec::new(),
                frames: None,
                refines: true,
            },
            None,
        ));
    }
    failures
}

/// The most states one piece of an HTTP/2 stream-rule exploration keeps: at
/// about 15 KiB a state, it fits in the 6 GiB a run may take.
const PIECE: usize = 300_000;

/// Explores `model` in pieces ([`H2Streams::explore_in_pieces`]), prints
/// the summary, and says whether every piece holds (`rule` is `None`) or
/// the first piece that does not reaches a state that breaks `rule`, as one
/// exploration of the whole would, depth first, had it the memory.
fn in_pieces(
    name: &str,
    model: &fictionet_explore::http2_layer_streams::H2Streams,
    rule: Option<fictionet_explore::http2_stream_rules::Rule>,
) -> bool {
    let began = Instant::now();
    let pieces = model.explore_in_pieces(PIECE);
    let took = began.elapsed();
    let counts = format!(
        "{} pieces, prefixes of up to {} moves, {} states, {} transitions",
        pieces.runs, pieces.deepest, pieces.states, pieces.transitions
    );
    let (met, found) = match (&pieces.found, rule) {
        (None, None) => (true, "holds".to_string()),
        (None, Some(_)) => (false, "holds".to_string()),
        (Some((prefix, report)), rule) => {
            let met = rule.is_some_and(|rule| {
                matches!(
                    &report.verdict,
                    Verdict::Violated { violation, .. } if violation.breaks(rule)
                )
            });
            (met, format!("after {prefix:?}: {report}"))
        }
    };
    let mark = if met { "ok" } else { "FAILED" };
    let expected = match rule {
        None => "every piece holds".to_string(),
        Some(rule) => format!("a state that breaks {rule:?}"),
    };
    println!("{mark}: {name}, expected {expected}, in {took:.2?}, {counts}, {found}");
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

    // Http2Rfc's alphabet with three client frames, every first choice
    // explored on its own, and the receive windows at their edges.
    failures += usize::from(!check(
        "Http2 flow and SETTINGS rules, three client frames",
        &layer::rfc::base(3, C::Correct, Rule::ALL),
        Expect::Holds,
    ));
    failures += usize::from(!check(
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
            Some(frames) => layer::rfc::base(frames, control, rules),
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
    let began = Instant::now();
    let (mut states, mut transitions, mut splits) = (0, 0, 0);
    let mut held = true;
    for prefix in session::prefixes(&direction, 2) {
        let model = session::AfterPrefix {
            model: &direction,
            prefix,
        };
        let report = explore(&model, BOUNDS);
        states += report.states;
        transitions += report.transitions;
        splits += 1;
        if !matches!(report.verdict, Verdict::Holds) {
            println!(
                "FAILED: Session flow and SETTINGS rules after {:?}, expected Holds, {report}",
                model.prefix
            );
            held = false;
        }
    }
    let mark = if held { "ok" } else { "FAILED" };
    println!(
        "{mark}: Session flow and SETTINGS rules, six steps, expected Holds, in {:.2?}, \
         {splits} explorations from the paths of the first two steps: {states} states, \
         {transitions} transitions",
        began.elapsed()
    );
    failures += usize::from(!held);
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
        prefix: Vec::new(),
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
            &Refusal {
                control,
                prefix: vec![first],
                only: Some(violation),
                ..refusals.clone()
            },
            violation,
            |violation| *violation,
        ));
    }
    failures += http2_layer_children();
    // Split by the first two moves: each part finishes in its memory.
    for prefix in refusals.splits(2) {
        failures += usize::from(!check(
            &format!("Http2 refusals, first {prefix:?}"),
            &Refusal {
                prefix,
                ..refusals.clone()
            },
            Expect::Holds,
        ));
    }
    failures
}

/// `Http2` under `Children`: flow control and the streams' lifecycle, and
/// their controls. Each exploration of a base configuration is split by
/// its first move, each part within the ceiling; each control checks its
/// configuration's one property.
fn http2_layer_children() -> usize {
    use fictionet::stdlib::layer::ChildrenControl;
    use fictionet::stdlib::web::httpd::Http2Control as Control;
    use fictionet_explore::http2_layer_children::{
        Check, Flow, FlowSetup, Lifecycle, Liveness, Prefixed, Property,
    };

    let mut failures = 0;
    let flow = |setup, control, only| Flow {
        setup,
        extra: 2,
        control,
        only,
        prefix: Vec::new(),
    };
    for setup in [FlowSetup::Base, FlowSetup::Stalled, FlowSetup::Sibling, FlowSetup::Reset] {
        for split in flow(setup, Control::Correct, None).splits(1) {
            failures += usize::from(!check(
                &format!("Http2 flow across children {setup:?}, first {:?}", split.prefix),
                &split,
                Expect::Holds,
            ));
        }
    }
    for (control, setup, property) in [
        (Control::ReleasesHeldCredit, FlowSetup::Reset, Property::ReleasedOnlyFreed),
        (Control::ReleasesUnreadCredit, FlowSetup::Base, Property::NothingHeld),
        (Control::TakesConnectionCreditPastMaximum, FlowSetup::Base, Property::SendWindowsBounded),
        (Control::SendsPastStreamWindow, FlowSetup::Base, Property::ServerSpendsWithinWindows),
        (Control::GrantsPastQueued, FlowSetup::Base, Property::ChildWithinGrant),
        (Control::GrantsUnrecorded, FlowSetup::Base, Property::CreditAgrees),
    ] {
        failures += usize::from(!breaks(
            &format!("Http2 flow across children {control:?}, {setup:?} (control)"),
            &flow(setup, control, Some(Check::Safety(property))),
            property,
            |property| *property,
        ));
    }
    for (control, setup, liveness) in [
        (Control::MovesWholeEvents, FlowSetup::Base, Liveness::BodyReachesChild),
        (Control::HoldsUpgradeBody, FlowSetup::Stalled, Liveness::RequestsEnd),
        (Control::ReleasesUnreadCredit, FlowSetup::Sibling, Liveness::RequestsEnd),
        (Control::NoReleaseOnGrant, FlowSetup::Base, Liveness::RequestsEnd),
        (Control::NoReleaseOnEnd, FlowSetup::Reset, Liveness::RequestsEnd),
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
        prefix: Vec::new(),
    };
    for split in lifecycle(Control::Correct, ChildrenControl::Correct, None).splits(1) {
        failures += usize::from(!check(
            &format!("Http2 stream lifecycle, first {:?}", split.prefix),
            &split,
            Expect::Holds,
        ));
    }
    for (control, children, property) in [
        (Control::LeavesLastStream, ChildrenControl::Correct, Property::LegalTransitions),
        (Control::AdmitsWhileDraining, ChildrenControl::Correct, Property::NoStreamPastGoaway),
        (Control::GoawayGrows, ChildrenControl::Correct, Property::GoawayNeverGrows),
        (Control::ClosesDrainingAtOnce, ChildrenControl::Correct, Property::InFlightFinish),
        (Control::KeepsClientResetStreams, ChildrenControl::Correct, Property::NoFrameAfterReset),
        (Control::KeepsEndedStreamsSlot, ChildrenControl::Correct, Property::SlotsMatchStreams),
        (Control::Correct, ChildrenControl::HandsClosedOn, Property::ChildRetiresWithStream),
        (Control::Correct, ChildrenControl::KeepsWorkOfClosed, Property::NoWorkAfterRetire),
    ] {
        failures += usize::from(!breaks(
            &format!("Http2 stream lifecycle {control:?} {children:?} (control)"),
            &lifecycle(control, children, Some(Check::Safety(property))),
            property,
            |property| *property,
        ));
    }
    let written = lifecycle(
        Control::KeepsWrittenStreams,
        ChildrenControl::Correct,
        Some(Check::Liveness(Liveness::StreamsEnd)),
    );
    failures += usize::from(!stalls(
        "Http2 stream lifecycle KeepsWrittenStreams (control)",
        &written,
        Expect::Deadlock,
        Liveness::StreamsEnd,
        |state| written.owed(state),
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
        check(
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

/// The most states an exploration keeps, while a [`Ceiling`] is held.
static CEILING: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);

/// A lower state ceiling for the explorations run while it is held, for
/// those whose states are large: reaching it is no verdict, and it keeps
/// a run within its memory.
struct Ceiling;

impl Ceiling {
    fn states(states: usize) -> Ceiling {
        CEILING.store(states, std::sync::atomic::Ordering::Relaxed);
        Ceiling
    }
}

impl Drop for Ceiling {
    fn drop(&mut self) {
        CEILING.store(0, std::sync::atomic::Ordering::Relaxed);
    }
}

/// Explores `model`, and how long that took.
fn timed<M: Model>(model: &M) -> (Report<M::Choice, M::Violation>, Duration) {
    let began = Instant::now();
    let ceiling = CEILING.load(std::sync::atomic::Ordering::Relaxed);
    let bounds = if ceiling == 0 {
        BOUNDS
    } else {
        Bounds {
            states: ceiling,
            ..BOUNDS
        }
    };
    let report = explore(model, bounds);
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
    let (report, took) = timed(model);
    let met = matches!(
        &report.verdict,
        Verdict::Violated { violation, .. } if of(violation) == property
    );
    let mark = if met { "ok" } else { "FAILED" };
    println!("{mark}: {name}, expected a state that breaks {property:?}, in {took:.2?}, {report}");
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
