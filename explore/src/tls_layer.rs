//! The production TLS layer, `TlsLayer`, as the `Driver` runs it, against a
//! real rustls client, under every order in which the peer, the
//! application above, the world picking the config, the clock, and the
//! carrier below may act.
//!
//! The peer is a rustls client. It sends its hello and the rest of its
//! handshake as the server's bytes reach it, then application data,
//! `close_notify`, a key update, a record it corrupts, the end of its
//! stream or a reset. The application writes, ends and resets, and may
//! drop a write the layer refused. The world takes the hello work and
//! answers with the config, a config with no version in common with the
//! client, or no config. The clock may pass the handshake deadline. The
//! carrier takes the layer's output a byte at a time or whole, and reports
//! what it took written, which is when the client gets it. In one setup it
//! also reports a byte it never took. Any time, the environment may go
//! quiet: from then on only the driver acts.
//!
//! The driver's moves are what the stack runner does: run the layer, offer
//! the peer's input (whole, or its first byte), move output to the carrier,
//! report completions, and hand events up. A choice that changes nothing
//! is a stutter: it is not offered again until something else changes.
//!
//! The key is the state the code holds: the layer's own fields and what
//! rustls holds of the connection, through the layer's explore snapshot;
//! the client's rustls state; what the driver holds; and the environment's
//! counters. Contents are numbered by their place in each stream, so a key
//! does not record the order things happened in.
//!
//! [`check`] states the old `Layer.tla` invariants on every state. The
//! four leads-to properties (`PendingResolves`, `CloseCompletes`,
//! `FailureReported`, `PlaintextDelivered`) are each a predicate that must
//! recur ([`owed`]): each `P ~> Q` here has `P` stable until `Q`, so it
//! holds exactly when `~P \/ Q` holds infinitely often, and at every state
//! where an execution ends. The driver's moves are the fair group.

use std::io::{Read, Write};
use std::sync::{Arc, Mutex};
use std::time::{Duration, UNIX_EPOCH};

use fictionet::stdlib::layer::{
    Admit, Budget, Chunk, Driver, DriverError, StreamCommand, StreamEvent,
};
use fictionet::stdlib::protocols::x509;
use fictionet::stdlib::services::tls::{
    self, Handshake, Negotiation, TlsHeld, TlsMutation, TlsSnapshot,
};
use fictionet::stdlib::services::ca::Ca;
use fictionet::time::Instant;
use fictionet::{Seed, SeededEntropy};

use crate::{Model, StateKey};

/// The handshake deadline the layer is given.
const DEADLINE: Duration = Duration::from_secs(1);

/// The plaintext bytes one write or one peer record carries.
const RECORD: usize = 2;

/// How far an exploration goes: the old model's constants.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Setup {
    /// How many times the peer may act (`MaxInputs`), its handshake
    /// included.
    pub inputs: u8,
    /// How many commands the application may give (`MaxCmds`).
    pub commands: u8,
    /// The carrier may report one byte it never took (`CarrierRepeats`).
    pub lies: bool,
    /// The config takes early data, and the client resumes a session
    /// and sends a record of early data with its hello (TLS 1.3).
    pub early_data: bool,
}

impl Setup {
    /// `Layer_base.cfg`: four peer inputs and three commands.
    pub const BASE: Setup = Setup {
        inputs: 4,
        commands: 3,
        lies: false,
        early_data: false,
    };
    /// `Layer_live_base.cfg`: three peer inputs and two commands.
    pub const LIVE: Setup = Setup {
        inputs: 3,
        commands: 2,
        lies: false,
        early_data: false,
    };
    /// `Layer_repeat_base.cfg`: a carrier that reports a byte it never
    /// took, once.
    pub const REPEAT: Setup = Setup {
        inputs: 4,
        commands: 3,
        lies: true,
        early_data: false,
    };
    /// The `Layer_base.cfg` bounds, with a config that takes early data
    /// and a client that sends some (`RustlsHoldsEarlyData`).
    pub const EARLY: Setup = Setup {
        inputs: 4,
        commands: 3,
        lies: false,
        early_data: true,
    };
}

/// The real layer against a rustls client, with one rule broken or none.
pub struct TlsLayerModel {
    version: &'static rustls::SupportedProtocolVersion,
    setup: Setup,
    mutation: Option<TlsMutation>,
    /// The config the world answers with.
    config: Arc<rustls::ServerConfig>,
    /// A config with no protocol version in common with the client.
    incompatible: Arc<rustls::ServerConfig>,
    client: Arc<rustls::ClientConfig>,
}

/// The date the run states read.
fn date() -> std::time::SystemTime {
    UNIX_EPOCH + Duration::from_secs(1_800_000_000)
}

impl TlsLayerModel {
    /// The layer as it is, for the client speaking `version`.
    pub fn new(version: &'static rustls::SupportedProtocolVersion, setup: Setup) -> Self {
        let material = Arc::new(Mutex::new(None));
        let result = material.clone();
        fictionet::block_on(fictionet::lab(Seed::from_u64(93), move |cx| async move {
            let ca = Ca::new(&cx, "Exploration CA").unwrap();
            let mut roots = rustls::RootCertStore::empty();
            roots.add(ca.cert_der()).unwrap();
            let certificate = ca
                .issue(
                    &cx,
                    &["layer.example"],
                    x509::Validity {
                        not_before: x509::Time::from_unix(1_700_000_000).unwrap(),
                        not_after: x509::Time::from_unix(2_000_000_000).unwrap(),
                    },
                )
                .unwrap()
                .certified_key();
            *result.lock().unwrap() = Some((certificate, roots));
            Ok(())
        }))
        .unwrap();
        let (certificate, roots) = material.lock().unwrap().take().unwrap();
        let other = if version == &rustls::version::TLS13 {
            &rustls::version::TLS12
        } else {
            &rustls::version::TLS13
        };
        let mut config = tls::Selected {
            certificate: certificate.clone(),
            alpn: Vec::new(),
        }
        .rustls_config()
        .unwrap();
        if setup.early_data {
            config.max_early_data_size = 1 << 14;
        }
        let incompatible = tls::config_builder()
            .with_protocol_versions(&[other])
            .unwrap()
            .with_no_client_auth()
            .with_single_cert(certificate.chain.clone(), certificate.key.clone_key())
            .unwrap();
        let mut client = tls::client_config_builder()
            .with_protocol_versions(&[version])
            .unwrap()
            .with_root_certificates(roots)
            .with_no_client_auth();
        client.enable_early_data = setup.early_data;
        Self {
            version,
            setup,
            mutation: None,
            config: Arc::new(config),
            incompatible: Arc::new(incompatible),
            client: Arc::new(client),
        }
    }

    /// Runs a whole handshake between a client and a server of these
    /// configs and run states, so that the client holds a session it can
    /// resume and send early data on.
    fn resume(&self, client_state: &mut rustls::RunState, server_state: &mut rustls::RunState) {
        let mut client = rustls::ClientConnection::new(
            self.client.clone(),
            "layer.example".try_into().unwrap(),
            client_state,
        )
        .unwrap();
        let mut server = rustls::ServerConnection::new(self.config.clone(), server_state).unwrap();
        for _ in 0..8 {
            let mut bytes = client_output(&mut client);
            server.read_tls(&mut bytes.as_slice()).unwrap();
            server.process_new_packets(server_state).unwrap();
            bytes.clear();
            while server.wants_write() {
                server.write_tls(&mut bytes).unwrap();
            }
            let mut rest = bytes.as_slice();
            while !rest.is_empty() {
                client.read_tls(&mut rest).unwrap();
                client.process_new_packets(client_state).unwrap();
            }
        }
        assert!(!client.is_handshaking() && !server.is_handshaking());
    }

    /// The same, with `mutation` broken in the layer.
    pub fn mutated(mut self, mutation: TlsMutation) -> Self {
        self.mutation = Some(mutation);
        self
    }
}

/// What the peer does next.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Peer {
    /// Sends what its handshake has ready.
    Flush,
    /// Sends a record of application data.
    Data,
    /// Sends `close_notify`.
    CloseNotify,
    /// Updates its keys (TLS 1.3).
    KeyUpdate,
    /// Sends its next record with its last byte flipped.
    Corrupt,
    /// Ends its stream.
    End,
    /// Resets the connection.
    Reset,
}

/// How the world answers the hello.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Answer {
    /// The config.
    Config,
    /// A config with no protocol version in common with the client.
    Incompatible,
    /// No config: the name is refused.
    Reject,
}

/// One thing the environment or the driver does.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Choice {
    Peer(Peer),
    /// The application writes a record's worth.
    Write,
    /// The application ends its side.
    End,
    /// The application resets the connection.
    Reset,
    /// The application offers its refused command again.
    Retry,
    /// The application drops its refused write.
    Cancel,
    /// The world takes the hello work.
    TakeWork,
    Answer(Answer),
    /// The clock passes the handshake deadline.
    Timeout,
    /// The carrier reports a byte it never took.
    Lie,
    /// The peer, the application, the world and the clock do nothing more.
    Quiet,
    /// The driver runs the layer.
    Run,
    /// The driver offers the peer's input.
    Deliver,
    /// The driver offers the first byte of the peer's input.
    DeliverFirst,
    /// The carrier takes one byte of the output, or the end or a reset.
    TakeByte,
    /// The carrier takes all the output it is offered.
    TakeAll,
    /// The carrier reports what it took written.
    Report,
    /// The driver hands the layer's events up.
    Up,
}

impl Choice {
    /// The driver's moves: the fair group.
    fn driver(self) -> bool {
        matches!(
            self,
            Choice::Run
                | Choice::Deliver
                | Choice::DeliverFirst
                | Choice::TakeByte
                | Choice::TakeAll
                | Choice::Report
                | Choice::Up
        )
    }

    /// The choice's bit in a set of choices.
    fn bit(self) -> u32 {
        let index = match self {
            Choice::Peer(Peer::Flush) => 0,
            Choice::Peer(Peer::Data) => 1,
            Choice::Peer(Peer::CloseNotify) => 2,
            Choice::Peer(Peer::KeyUpdate) => 3,
            Choice::Peer(Peer::Corrupt) => 4,
            Choice::Peer(Peer::End) => 5,
            Choice::Peer(Peer::Reset) => 6,
            Choice::Write => 7,
            Choice::End => 8,
            Choice::Reset => 9,
            Choice::Retry => 10,
            Choice::Cancel => 11,
            Choice::TakeWork => 12,
            Choice::Answer(Answer::Config) => 13,
            Choice::Answer(Answer::Incompatible) => 14,
            Choice::Answer(Answer::Reject) => 15,
            Choice::Timeout => 16,
            Choice::Lie => 17,
            Choice::Quiet => 18,
            Choice::Run => 19,
            Choice::Deliver => 20,
            Choice::DeliverFirst => 21,
            Choice::TakeByte => 22,
            Choice::TakeAll => 23,
            Choice::Report => 24,
            Choice::Up => 25,
        };
        1 << index
    }
}

/// What the peer offered that the layer has not taken.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
enum Input {
    Bytes {
        bytes: Vec<u8>,
        /// The plaintext the bytes carry, which the layer owes upward once
        /// it took them all.
        plaintext: u64,
        /// The first byte went on its own.
        split: bool,
    },
    Ended,
    Reset,
}

/// The application's command the layer refused, held to offer again.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
enum Command {
    Write(Vec<u8>),
    End,
    Reset,
}

/// The carrier below.
#[derive(Clone, Debug, Default, PartialEq, Eq, Hash)]
struct Carrier {
    /// Taken and not yet reported.
    unreported: Vec<u8>,
    reported: u64,
    /// Dropped because the carrier had ended or was reset.
    dropped: u64,
    ended: bool,
    reset: bool,
    ends: u8,
    lied: bool,
}

/// The environment's own state, apart from the code's.
#[derive(Clone, Debug, Default, PartialEq, Eq, Hash)]
struct World {
    quiet: bool,
    picking: bool,
    timed_out: bool,
    input: Option<Input>,
    inputs: u8,
    /// Plaintext bytes the peer sent.
    peer_sent: u64,
    /// The peer sends no more application data: it closed, corrupted its
    /// stream, ended or reset.
    peer_closed: bool,
    /// The peer does nothing more.
    peer_gone: bool,
    /// Plaintext of the records the layer took whole.
    owed: u64,
    client_received: u64,
    client_failed: bool,
    command: Option<Command>,
    commands: u8,
    /// Plaintext bytes the layer took from the application.
    accepted: u64,
    /// Plaintext bytes reported written to the application.
    acked: u64,
    /// Plaintext bytes taken and never reported, because of a reset.
    lost: u64,
    /// Plaintext bytes handed up to the application.
    delivered: u64,
    end_taken: bool,
    reset: bool,
    carrier: Carrier,
    /// The layer returned its error.
    stopped: bool,
    violation: Option<Property>,
    /// Choices known to change nothing until something else changes, one
    /// bit each ([`Choice::bit`]): a step that changes nothing is a
    /// stutter. A run is one at once, since the driver runs the layer
    /// until nothing moves.
    stale: u32,
}

/// The real layer, the client, and what the environment holds.
pub struct State {
    driver: Driver<tls::TlsLayer>,
    client: rustls::ClientConnection,
    /// The client's randomness, time and sessions.
    client_state: rustls::RunState,
    pick: Option<tls::Pick>,
    world: World,
}

/// What two states must share to be one.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Key {
    layer: TlsSnapshot,
    client: rustls::explore::Snapshot,
    held: Option<TlsHeld>,
    world: World,
}

impl StateKey for State {
    type Key = Key;
    type Clock = Instant;

    fn key(&self) -> Key {
        Key {
            layer: self.driver.layer().snapshot(self.driver.now()),
            client: self.client.snapshot(),
            held: self.driver.held_command().map(TlsHeld::command),
            world: self.world.clone(),
        }
    }

    fn clock(&self) -> Instant {
        self.driver.now()
    }
}

/// The invariants of the old `Layer.tla`, by its names, and the order of
/// the plaintext each way.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Property {
    /// Every ciphertext byte counted as emitted is reported, taken and not
    /// reported, held by the layer or the driver, or dropped by a closed
    /// carrier.
    Conservation,
    /// Completions never pass what was emitted.
    Bounded,
    /// Each plaintext byte taken is reported written once, lost to a
    /// reset, or still owed.
    ExactlyOnce,
    /// A write is reported only once the client got its ciphertext.
    CreditAfterDelivery,
    NoWriteBeforeHandshake,
    NoReadBeforeHandshake,
    NoPlaintextAfterClose,
    NoWriteAfterEnd,
    /// The end reaches the carrier only after every byte before it was
    /// reported.
    EndAfterDrain,
    OneEnd,
    /// After a reset nothing is written and nothing credited.
    ResetStops,
    /// With nothing out and nothing pending, no write waits for credit.
    FlushedMeansCredited,
    /// Plaintext arrives in order, each way.
    InOrder,
    /// The layer kept a deadline that was due, or reported one once
    /// terminal.
    DeadlineRule,
}

/// A leads-to property still owed.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum LeadsTo {
    /// A write taken is eventually reported written, or the layer returns
    /// its error.
    PendingResolves,
    /// Once the layer closes, the carrier ends or is reset, or the layer
    /// returns its error.
    CloseCompletes,
    /// A failure is returned, unless a reset comes first.
    FailureReported,
    /// Plaintext of the records the layer took reaches the application,
    /// unless the connection failed or was reset.
    PlaintextDelivered,
}

/// The plaintext byte at `offset` of a stream.
fn byte(offset: u64) -> u8 {
    (offset % 251) as u8
}

/// `len` bytes of a stream from `offset`.
fn stream(offset: u64, len: usize) -> Vec<u8> {
    (offset..offset + len as u64).map(byte).collect()
}

fn client_output(client: &mut rustls::ClientConnection) -> Vec<u8> {
    let mut bytes = Vec::new();
    while client.wants_write() {
        client.write_tls(&mut bytes).unwrap();
    }
    bytes
}

/// The safety properties, checked on every state.
pub fn check(state: &State) -> Result<(), Property> {
    let world = &state.world;
    if let Some(property) = world.violation {
        return Err(property);
    }
    let layer = state.driver.layer().snapshot(state.driver.now());
    let (emitted, completed) = layer.ciphertext();
    if completed > emitted {
        return Err(Property::Bounded);
    }
    let held = |command: Option<&TlsHeld>| match command {
        Some(TlsHeld::Bytes(bytes)) => bytes.len() as u64,
        _ => 0,
    };
    let carrier = &world.carrier;
    if !layer.reset()
        && !carrier.lied
        && emitted
            != carrier.reported
                + carrier.unreported.len() as u64
                + held(layer.below())
                + held(state.driver.held_command().map(TlsHeld::command).as_ref())
                + carrier.dropped
    {
        return Err(Property::Conservation);
    }
    if world.accepted != world.acked + world.lost + layer.plaintext_pending() + layer.credit() {
        return Err(Property::ExactlyOnce);
    }
    if world.acked > world.client_received {
        return Err(Property::CreditAfterDelivery);
    }
    if carrier.ends > 1 {
        return Err(Property::OneEnd);
    }
    if layer.reset()
        && (!matches!(layer.below(), None | Some(TlsHeld::Reset))
            || layer.credit() != 0
            || layer.plaintext_pending() != 0)
    {
        return Err(Property::ResetStops);
    }
    if !layer.reset()
        && !state.driver.holds_output()
        && carrier.unreported.is_empty()
        && !state.driver.layer().output_pending()
        && layer.plaintext_pending() != 0
    {
        return Err(Property::FlushedMeansCredited);
    }
    Ok(())
}

/// The leads-to properties whose `~P \/ Q` is false in `state`.
pub fn owed(state: &State) -> Vec<LeadsTo> {
    let world = &state.world;
    let layer = state.driver.layer().snapshot(state.driver.now());
    let failed = matches!(state.driver.layer().handshake(), Handshake::Failed);
    let mut owed = Vec::new();
    if !world.stopped && world.accepted != world.acked + world.lost {
        owed.push(LeadsTo::PendingResolves);
    }
    if layer.closing() && !world.carrier.ended && !world.carrier.reset && !world.stopped {
        owed.push(LeadsTo::CloseCompletes);
    }
    if layer.failed() && !world.stopped && !layer.reset() {
        owed.push(LeadsTo::FailureReported);
    }
    if world.delivered < world.owed && !failed && !world.stopped {
        owed.push(LeadsTo::PlaintextDelivered);
    }
    owed
}

impl State {
    fn violate(&mut self, property: Property) {
        self.world.violation.get_or_insert(property);
    }

    /// What the layer owes the application and holds as credit, for the
    /// reset that drops both.
    fn owing(&self) -> (bool, u64) {
        let layer = self.driver.layer().snapshot(self.driver.now());
        (
            layer.reset(),
            layer.plaintext_pending() + layer.credit(),
        )
    }

    /// Counts what a reset dropped: what was owed before it.
    fn reset_drops(&mut self, before: (bool, u64)) {
        if !before.0 && self.owing().0 {
            self.world.lost += before.1;
        }
    }

    fn offer(&mut self) {
        let Some(command) = self.world.command.take() else {
            return;
        };
        let handshaking = self.driver.layer().is_handshaking();
        let before = self.owing();
        let offered = match &command {
            Command::Write(bytes) => StreamCommand::Write(Chunk::unpaid(bytes.clone())),
            Command::End => StreamCommand::End,
            Command::Reset => StreamCommand::Reset,
        };
        let admitted = match self.driver.command(offered) {
            Ok(admitted) => admitted,
            Err(_) => {
                self.world.stopped = true;
                return;
            }
        };
        let taken = match (&command, &admitted) {
            (Command::Write(bytes), Admit::Taken) => bytes.len(),
            (Command::Write(bytes), Admit::Partial(StreamCommand::Write(rest))) => {
                bytes.len() - rest.len()
            }
            _ => 0,
        };
        if taken != 0 {
            if handshaking {
                self.violate(Property::NoWriteBeforeHandshake);
            }
            if self.world.end_taken {
                self.violate(Property::NoPlaintextAfterClose);
            }
            self.world.accepted += taken as u64;
        }
        match (command, admitted) {
            (Command::End, Admit::Taken) => self.world.end_taken = true,
            (Command::Reset, Admit::Taken) => self.world.reset = true,
            (Command::Write(bytes), Admit::Partial(_)) => {
                self.world.command = Some(Command::Write(bytes[taken..].to_vec()));
            }
            (command, Admit::Blocked(_)) => self.world.command = Some(command),
            _ => {}
        }
        self.reset_drops(before);
    }

    fn peer(&mut self, peer: Peer) {
        let world = &mut self.world;
        world.inputs += 1;
        let input = match peer {
            Peer::Flush => Input::Bytes {
                bytes: client_output(&mut self.client),
                plaintext: 0,
                split: false,
            },
            Peer::Data => {
                let data = stream(world.peer_sent, RECORD);
                self.client.writer().write_all(&data).unwrap();
                world.peer_sent += RECORD as u64;
                Input::Bytes {
                    bytes: client_output(&mut self.client),
                    plaintext: RECORD as u64,
                    split: false,
                }
            }
            Peer::CloseNotify => {
                assert!(self.client.send_close_notify());
                world.peer_closed = true;
                Input::Bytes {
                    bytes: client_output(&mut self.client),
                    plaintext: 0,
                    split: false,
                }
            }
            Peer::KeyUpdate => {
                self.client.refresh_traffic_keys().unwrap();
                Input::Bytes {
                    bytes: client_output(&mut self.client),
                    plaintext: 0,
                    split: false,
                }
            }
            Peer::Corrupt => {
                if !self.client.wants_write() {
                    self.client.writer().write_all(&[0, 0]).unwrap();
                }
                let mut bytes = client_output(&mut self.client);
                *bytes.last_mut().unwrap() ^= 1;
                world.peer_closed = true;
                Input::Bytes {
                    bytes,
                    plaintext: 0,
                    split: false,
                }
            }
            Peer::End => {
                world.peer_closed = true;
                world.peer_gone = true;
                Input::Ended
            }
            Peer::Reset => {
                world.peer_closed = true;
                world.peer_gone = true;
                // A reset from the peer resets the connection the carrier
                // writes on too.
                world.carrier.reset = true;
                Input::Reset
            }
        };
        self.world.input = Some(input);
    }

    fn deliver(&mut self, first: bool) {
        let Some(input) = self.world.input.take() else {
            return;
        };
        let before = self.owing();
        let plaintext = match &input {
            Input::Bytes { plaintext, .. } => *plaintext,
            _ => 0,
        };
        let (event, rest) = match &input {
            Input::Bytes { bytes, .. } if first => {
                let rest = Input::Bytes {
                    bytes: bytes[1..].to_vec(),
                    plaintext,
                    split: true,
                };
                (StreamEvent::Data(Chunk::unpaid(bytes[..1].to_vec())), Some(rest))
            }
            Input::Bytes { bytes, .. } => (StreamEvent::Data(Chunk::unpaid(bytes.clone())), None),
            Input::Ended => (StreamEvent::Ended, None),
            Input::Reset => (StreamEvent::Reset, None),
        };
        let admitted = match self.driver.deliver(event) {
            Ok(admitted) => admitted,
            Err(_) => {
                self.world.stopped = true;
                return;
            }
        };
        match admitted {
            Admit::Taken => match rest {
                Some(rest) => self.world.input = Some(rest),
                None => self.world.owed += plaintext,
            },
            Admit::Partial(StreamEvent::Data(left)) => {
                let mut left = left.to_vec();
                if let Some(Input::Bytes { bytes, .. }) = &rest {
                    left.extend_from_slice(bytes);
                }
                self.world.input = Some(Input::Bytes {
                    bytes: left,
                    plaintext,
                    split: true,
                });
            }
            Admit::Partial(_) => unreachable!("only bytes are split"),
            Admit::Blocked(_) => self.world.input = Some(input),
            // The layer reads no more: the rest is dropped.
            Admit::Closed(_) => {}
        }
        self.reset_drops(before);
    }

    /// Moves the driver's output to the carrier, which takes a byte or all.
    fn below(&mut self, all: bool) {
        let world = &mut self.world;
        let mut violation = None;
        self.driver.send_below(|command| {
            let carrier = &mut world.carrier;
            if carrier.ended || carrier.reset {
                match &command {
                    StreamCommand::Write(bytes) => {
                        carrier.dropped += bytes.len() as u64;
                        if carrier.ended {
                            violation.get_or_insert(Property::NoWriteAfterEnd);
                        }
                    }
                    StreamCommand::End => carrier.ends += 1,
                    _ => {}
                }
                return Admit::Closed(command);
            }
            match command {
                StreamCommand::Write(mut bytes) => {
                    if all || bytes.len() == 1 {
                        carrier.unreported.extend_from_slice(&bytes);
                        Admit::Taken
                    } else {
                        carrier.unreported.extend_from_slice(&bytes[..1]);
                        bytes.advance(1);
                        Admit::Partial(StreamCommand::Write(bytes))
                    }
                }
                StreamCommand::End => {
                    if !carrier.unreported.is_empty() {
                        violation.get_or_insert(Property::EndAfterDrain);
                    }
                    carrier.ended = true;
                    carrier.ends += 1;
                    Admit::Taken
                }
                StreamCommand::Reset => {
                    carrier.reset = true;
                    Admit::Taken
                }
                StreamCommand::ResetSend(never) | StreamCommand::StopReceive(never) => {
                    match never {}
                }
            }
        });
        if let Some(property) = violation {
            self.violate(property);
        }
    }

    /// The carrier reports what it took, and the client gets it.
    fn report(&mut self) {
        let bytes = std::mem::take(&mut self.world.carrier.unreported);
        let n = bytes.len() as u64;
        match self.driver.deliver(StreamEvent::Written(n)) {
            Ok(Admit::Taken) => self.world.carrier.reported += n,
            // After a reset the bytes were never reported: the connection
            // was reset under them.
            Ok(_) => {
                self.world.carrier.dropped += n;
                return;
            }
            Err(_) => {
                self.world.carrier.reported += n;
                self.world.stopped = true;
            }
        }
        if self.world.client_failed {
            return;
        }
        let mut rest = bytes.as_slice();
        while !rest.is_empty() && !self.world.client_failed {
            let failed = match self.client.read_tls(&mut rest) {
                Ok(0) | Err(_) => true,
                Ok(_) => self.client.process_new_packets(&mut self.client_state).is_err(),
            };
            // What the client decrypted before it failed is still its.
            self.client_reads();
            self.world.client_failed = failed;
        }
    }

    /// Takes what the client decrypted.
    fn client_reads(&mut self) {
        let mut received = Vec::new();
        // It stops at what it has (WouldBlock), at the end of the stream,
        // or at the error that failed it; what it read is kept either way.
        let _ = self.client.reader().read_to_end(&mut received);
        if received != stream(self.world.client_received, received.len()) {
            self.violate(Property::InOrder);
        }
        self.world.client_received += received.len() as u64;
    }

    /// Hands the layer's events to the application, which takes them all.
    fn up(&mut self) {
        let handshaking = self.driver.layer().is_handshaking();
        let world = &mut self.world;
        let mut violation = None;
        self.driver.send_above(|event| {
            match &event {
                StreamEvent::Data(data) => {
                    if handshaking {
                        violation.get_or_insert(Property::NoReadBeforeHandshake);
                    }
                    if data.as_ref() != stream(world.delivered, data.len()).as_slice() {
                        violation.get_or_insert(Property::InOrder);
                    }
                    world.delivered += data.len() as u64;
                }
                StreamEvent::Written(n) => world.acked += n,
                StreamEvent::Ended | StreamEvent::Reset => {}
                StreamEvent::ReceiveReset(never) | StreamEvent::SendStopped(never) => match *never {},
            }
            Admit::Taken
        });
        if let Some(property) = violation {
            self.violate(property);
        }
    }
}

impl Model for TlsLayerModel {
    type State = State;
    type Choice = Choice;
    type Violation = Property;

    fn start(&self) -> State {
        // Each side's run state draws its randomness from its own seed, so
        // every start is the same start.
        let mut client_state = tls::run_state_from(
            &SeededEntropy::new(Seed::from_u64(46)),
            Instant::ZERO,
            date(),
        );
        let mut server_state = tls::run_state_from(
            &SeededEntropy::new(Seed::from_u64(47)),
            Instant::ZERO,
            date(),
        );
        server_state.server_sessions = Box::new(tls::session_store(&Budget::unlimited()).unwrap());
        let mut world = World::default();
        if self.setup.early_data {
            client_state.client_sessions =
                Box::new(tls::client_session_store(&Budget::unlimited()).unwrap());
            self.resume(&mut client_state, &mut server_state);
        }
        let mut client = rustls::ClientConnection::new(
            self.client.clone(),
            "layer.example".try_into().unwrap(),
            &mut client_state,
        )
        .unwrap();
        if self.setup.early_data {
            let data = stream(0, RECORD);
            let mut early = client.early_data().expect("the session allows early data");
            early.write_all(&data).unwrap();
            world.peer_sent = RECORD as u64;
        }
        let layer = tls::TlsLayer::new(self.config.clone(), server_state)
            .handshake_by(Instant::ZERO + DEADLINE)
            .mutate(self.mutation);
        let driver = Driver::new(
            layer,
            Arc::new(SeededEntropy::new(Seed::from_u64(48))),
            Budget::unlimited(),
            Instant::ZERO,
        );
        State {
            driver,
            client,
            client_state,
            pick: None,
            world,
        }
    }

    fn choices(&self, state: &State, out: &mut Vec<Choice>) {
        let world = &state.world;
        // An error ends the run: the runner drives the layer no more.
        if world.violation.is_some() || world.stopped {
            return;
        }
        if !world.quiet {
            let peer = world.input.is_none() && world.inputs < self.setup.inputs && !world.peer_gone;
            if peer {
                if state.client.wants_write() && !world.peer_closed {
                    out.push(Choice::Peer(Peer::Flush));
                }
                if !state.client.is_handshaking() && !world.peer_closed {
                    out.push(Choice::Peer(Peer::Data));
                    if self.version == &rustls::version::TLS13 {
                        out.push(Choice::Peer(Peer::KeyUpdate));
                    }
                }
                if !world.peer_closed {
                    out.push(Choice::Peer(Peer::CloseNotify));
                    // A record to corrupt: what the handshake has ready, or
                    // application data once it is done.
                    if state.client.wants_write() || !state.client.is_handshaking() {
                        out.push(Choice::Peer(Peer::Corrupt));
                    }
                }
                out.extend([Choice::Peer(Peer::End), Choice::Peer(Peer::Reset)]);
            }
            match &world.command {
                None if world.commands < self.setup.commands => {
                    out.extend([Choice::Write, Choice::End, Choice::Reset]);
                }
                None => {}
                Some(command) => {
                    out.push(Choice::Retry);
                    if matches!(command, Command::Write(_)) {
                        out.push(Choice::Cancel);
                    }
                }
            }
            if state.pick.is_some() {
                out.extend([
                    Choice::Answer(Answer::Config),
                    Choice::Answer(Answer::Incompatible),
                    Choice::Answer(Answer::Reject),
                ]);
            } else if !world.picking {
                out.push(Choice::TakeWork);
            }
            if !world.timed_out {
                out.push(Choice::Timeout);
            }
            if self.setup.lies && !world.carrier.lied {
                out.push(Choice::Lie);
            }
            out.push(Choice::Quiet);
        }
        out.push(Choice::Run);
        if let Some(input) = &world.input {
            out.push(Choice::Deliver);
            if matches!(input, Input::Bytes { bytes, split: false, .. } if bytes.len() > 1) {
                out.push(Choice::DeliverFirst);
            }
        }
        let layer = state.driver.layer().snapshot(state.driver.now());
        // The carrier splits a command once, at its first byte, as the
        // peer's input is split once: what the driver holds is the rest of
        // one already split.
        if state.driver.holds_output() {
            out.push(Choice::TakeAll);
        } else if layer.below().is_some() {
            out.extend([Choice::TakeByte, Choice::TakeAll]);
        }
        if !world.carrier.unreported.is_empty() {
            out.push(Choice::Report);
        }
        if layer.events_waiting() {
            out.push(Choice::Up);
        }
        out.retain(|choice| world.stale & choice.bit() == 0);
    }

    fn apply(&self, state: &mut State, choice: Choice) {
        let before = state.key();
        match choice {
            Choice::Peer(peer) => state.peer(peer),
            Choice::Write => {
                state.world.commands += 1;
                let data = stream(state.world.accepted, RECORD);
                state.world.command = Some(Command::Write(data));
                state.offer();
            }
            Choice::End => {
                state.world.commands += 1;
                state.world.command = Some(Command::End);
                state.offer();
            }
            Choice::Reset => {
                state.world.commands += 1;
                state.world.command = Some(Command::Reset);
                state.offer();
            }
            Choice::Retry => state.offer(),
            Choice::Cancel => state.world.command = None,
            Choice::TakeWork => {
                state.world.picking = true;
                state.pick = state.driver.take_work();
                if state.pick.is_none() {
                    state.world.picking = false;
                }
            }
            Choice::Answer(answer) => {
                state.pick = None;
                let config = match answer {
                    Answer::Config => Some(self.config.clone().into()),
                    Answer::Incompatible => Some(self.incompatible.clone().into()),
                    Answer::Reject => None,
                };
                if state.driver.complete(config).is_err() {
                    state.world.stopped = true;
                }
            }
            Choice::Timeout => {
                state.world.timed_out = true;
                state.driver.set_now(Instant::ZERO + DEADLINE);
            }
            Choice::Lie => {
                state.world.carrier.lied = true;
                if state.driver.deliver(StreamEvent::Written(1)).is_err() {
                    state.world.stopped = true;
                }
            }
            Choice::Quiet => state.world.quiet = true,
            Choice::Run => match state.driver.run() {
                Ok(_) => {}
                Err(DriverError::Layer(_)) => state.world.stopped = true,
                Err(DriverError::Timer { .. }) => state.violate(Property::DeadlineRule),
            },
            Choice::Deliver => state.deliver(false),
            Choice::DeliverFirst => state.deliver(true),
            Choice::TakeByte => state.below(false),
            Choice::TakeAll => state.below(true),
            Choice::Report => state.report(),
            Choice::Up => state.up(),
        }
        let quiescent = choice == Choice::Run && !state.driver.exhausted();
        if state.key() == before {
            state.world.stale |= choice.bit();
        } else {
            state.world.stale = if quiescent { Choice::Run.bit() } else { 0 };
        }
    }

    fn check(&self, state: &State) -> Result<(), Property> {
        check(state)
    }

    fn settled(&self, _: &State) -> bool {
        true
    }

    fn recurring(&self, state: &State) -> bool {
        owed(state).is_empty()
    }

    fn fair_choice(&self, _: &State, choice: &Choice) -> bool {
        choice.driver()
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{Bounds, explore};

    #[test]
    fn probe() {
        let model = TlsLayerModel::new(&rustls::version::TLS13, Setup::LIVE);
        let began = std::time::Instant::now();
        for _ in 0..50 {
            drop(model.start());
        }
        eprintln!("start: {:?}", began.elapsed() / 50);
        let path = [
            Choice::Peer(Peer::Flush),
            Choice::Deliver,
            Choice::Run,
            Choice::TakeWork,
            Choice::Answer(Answer::Config),
            Choice::Run,
            Choice::TakeAll,
            Choice::Report,
            Choice::Peer(Peer::Flush),
            Choice::Deliver,
            Choice::Run,
            Choice::TakeAll,
            Choice::Report,
            Choice::Write,
            Choice::Run,
            Choice::TakeAll,
            Choice::Report,
            Choice::Up,
        ];
        let began = std::time::Instant::now();
        let mut state = model.start();
        for choice in path {
            let one = std::time::Instant::now();
            model.apply(&mut state, choice);
            let applied = one.elapsed();
            let one = std::time::Instant::now();
            let _ = state.key();
            eprintln!("{choice:?}: {applied:?}, key {:?}", one.elapsed());
        }
        eprintln!("path: {:?}, {:?}", began.elapsed(), check(&state));
        let states = std::env::var("PROBE_STATES").map_or(2_000, |s| s.parse().unwrap());
        for version in [&rustls::version::TLS13, &rustls::version::TLS12] {
            let began = std::time::Instant::now();
            let setup = match std::env::var("PROBE_SETUP").as_deref() {
                Ok("base") => Setup::BASE,
                Ok("repeat") => Setup::REPEAT,
                Ok("early") => Setup::EARLY,
                _ => Setup::LIVE,
            };
            let model = TlsLayerModel::new(version, setup);
            let report = explore(&model, Bounds { states, depth: 10_000 });
            eprintln!("{:?} {:?}: {report}", version.version, began.elapsed());
            if let crate::Verdict::Violated { path, .. } | crate::Verdict::Recurrence { path, .. } = &report.verdict {
                let mut state = model.start();
                for choice in path {
                    model.apply(&mut state, *choice);
                    let layer = state.driver.layer().snapshot(state.driver.now());
                    eprintln!(
                        "{choice:?}: {:?} owed {:?} pending {} credit {} cipher {:?} handshaking {} failed {}",
                        state.world,
                        owed(&state),
                        layer.plaintext_pending(),
                        layer.credit(),
                        layer.ciphertext(),
                        state.driver.layer().is_handshaking(),
                        layer.failed()
                    );
                }
                break;
            }
        }
    }
}
