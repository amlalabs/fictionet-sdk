//! Bounded schedules through the production TLS layer and a rustls client.
//!
//! The complete choice path is the key: neither TLS endpoint is cloned or
//! summarized. Each branch rebuilds both endpoints with fresh seeded entropy.

use std::io::{Read, Write};
use std::sync::{Arc, Mutex};
use std::time::{Duration, UNIX_EPOCH};

use fictionet::Seed;
use fictionet::stdlib::layer::{
    Admit, Audit, Budget, ByteStream, Chunk, Env, Harness, Held, Layer, StreamCommand, StreamEvent,
};
use fictionet::stdlib::protocols::x509;
use fictionet::stdlib::services::{ca::Ca, tls};

use crate::{Model, StateKey};

/// Deliberately wrong consumers and a carrier using the public interface.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Consumer {
    Correct,
    DuplicateCompletion,
    DropPlaintext,
    PrematureCarrier,
    RepeatEnd,
    AcceptEarlyWrite,
    AcceptClosingWrite,
    IgnoreExcessCompletion,
    DropCompletion,
    DropCiphertext,
    EarlyPlaintext,
    EndBeforeDrain,
    WriteAfterEnd,
    WriteAfterReset,
    LateAnswer,
    UntrackedWrite,
    SuppressWritten,
    DropEnd,
}

/// Four environment turns, followed by a complete drain of both directions.
pub struct TlsLayerSchedules {
    certificate: Arc<tls::CertifiedKey>,
    roots: rustls::RootCertStore,
    consumer: Consumer,
    version: &'static rustls::SupportedProtocolVersion,
}

impl TlsLayerSchedules {
    pub fn new(version: &'static rustls::SupportedProtocolVersion) -> Self {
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
        Self {
            certificate,
            roots,
            consumer: Consumer::Correct,
            version,
        }
    }

    pub fn with_consumer(mut self, consumer: Consumer) -> Self {
        self.consumer = consumer;
        self
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Choice {
    Write,
    PeerWrite,
    PeerClose,
    KeyUpdate,
    TakeByte,
    TakeRest,
    Read,
    Close,
    Reset,
    Finish,
}

pub struct State {
    harness: Harness<Observed>,
    client: rustls::ClientConnection,
    /// The client's randomness, time and sessions.
    client_state: rustls::RunState,
    path: Vec<Choice>,
    accepted: Vec<u8>,
    received: Vec<u8>,
    peer_sent: Vec<u8>,
    delivered: Vec<u8>,
    credited: u64,
    transferred: u64,
    closed: bool,
    peer_closed: bool,
    reset: bool,
    finished: bool,
    violation: Option<Property>,
}

/// Observes the public boundary without changing the production layer's calls.
struct Observed {
    inner: tls::TlsLayer,
    emitted: u64,
    completed: u64,
    ends: usize,
    reset: bool,
    violation: Option<Property>,
    consumer: Consumer,
    repeat_end: bool,
    wire: Vec<u8>,
    closing: bool,
    injected: bool,
}

impl Observed {
    fn new(inner: tls::TlsLayer, consumer: Consumer) -> Self {
        Self {
            inner,
            emitted: 0,
            completed: 0,
            ends: 0,
            reset: false,
            violation: None,
            consumer,
            repeat_end: false,
            wire: Vec::new(),
            closing: false,
            injected: false,
        }
    }
    fn event(&mut self, event: Option<StreamEvent>) -> Option<StreamEvent> {
        if self.reset && matches!(event, Some(StreamEvent::Written(_) | StreamEvent::Data(_))) {
            self.violation = Some(Property::ResetStops);
        }
        event
    }
}

impl std::ops::Deref for Observed {
    type Target = tls::TlsLayer;
    fn deref(&self) -> &Self::Target {
        &self.inner
    }
}
impl std::ops::DerefMut for Observed {
    fn deref_mut(&mut self) -> &mut Self::Target {
        &mut self.inner
    }
}
impl Audit for Observed {
    fn audit(&self, held: &mut Held) {
        self.inner.audit(held);
    }
}
impl Layer for Observed {
    type Lower = ByteStream;
    type Upper = ByteStream;
    type Report = ();
    type Timer = ();
    type Work = tls::Pick;
    type Done = Option<tls::SelectedConfig>;
    type Error = tls::HandshakeError;

    fn on_event(
        &mut self,
        env: &mut Env<'_, ()>,
        event: StreamEvent,
    ) -> Result<Admit<StreamEvent>, Self::Error> {
        let written = if let StreamEvent::Written(n) = &event {
            *n
        } else {
            0
        };
        if self.consumer == Consumer::IgnoreExcessCompletion
            && written > self.emitted - self.completed
        {
            return Ok(Admit::Taken);
        }
        if self.consumer == Consumer::SuppressWritten && written != 0 {
            self.completed += written;
            return Ok(Admit::Taken);
        }
        if self.consumer == Consumer::UntrackedWrite && self.injected {
            self.completed += written;
            return Ok(Admit::Taken);
        }
        let reset = matches!(event, StreamEvent::Reset);
        let result = self.inner.on_event(env, event)?;
        if matches!(result, Admit::Taken) {
            self.completed += written;
            self.reset |= reset;
            if self.consumer == Consumer::UntrackedWrite
                && written != 0
                && !self.inner.output_pending()
                && !self.injected
            {
                self.injected = true;
                self.repeat_end = true;
            }
        }
        Ok(result)
    }
    fn on_command(
        &mut self,
        env: &mut Env<'_, ()>,
        command: StreamCommand,
    ) -> Result<Admit<StreamCommand>, Self::Error> {
        let reset = matches!(command, StreamCommand::Reset);
        if matches!(command, StreamCommand::Write(_))
            && ((self.consumer == Consumer::AcceptEarlyWrite && self.inner.is_handshaking())
                || (self.consumer == Consumer::AcceptClosingWrite && self.closing))
        {
            return Ok(Admit::Taken);
        }
        let closing = matches!(command, StreamCommand::End);
        let result = self.inner.on_command(env, command)?;
        if matches!(result, Admit::Taken) {
            self.reset |= reset;
            self.closing |= closing;
            if reset && self.consumer == Consumer::WriteAfterReset {
                self.repeat_end = true;
            }
        }
        Ok(result)
    }
    fn take_command(&mut self, env: &mut Env<'_, ()>) -> Option<StreamCommand> {
        let command = if std::mem::take(&mut self.repeat_end) {
            Some(if self.consumer == Consumer::RepeatEnd {
                StreamCommand::End
            } else {
                StreamCommand::Write(Chunk::unpaid(vec![1]))
            })
        } else {
            let command = self.inner.take_command(env);
            self.repeat_end =
                matches!(self.consumer, Consumer::RepeatEnd | Consumer::WriteAfterEnd)
                    && matches!(command, Some(StreamCommand::End));
            command
        };
        let command = match (self.consumer, command) {
            (Consumer::DropCiphertext, Some(StreamCommand::Write(_))) => None,
            (Consumer::DropEnd, Some(StreamCommand::End)) => None,
            (Consumer::EndBeforeDrain, Some(StreamCommand::Write(_))) => Some(StreamCommand::End),
            (_, command) => command,
        };
        match &command {
            Some(StreamCommand::Write(bytes)) => {
                if !self.inner.output_pending() {
                    self.violation = Some(Property::Conservation);
                }
                if self.ends != 0 {
                    self.violation = Some(Property::NoWriteAfterEnd);
                }
                if self.reset {
                    self.violation = Some(Property::ResetStops);
                }
                self.emitted += bytes.len() as u64;
                self.wire.extend_from_slice(bytes);
            }
            Some(StreamCommand::End) => {
                self.ends += 1;
                if self.ends > 1 {
                    self.violation = Some(Property::OneEnd);
                }
                if self.completed != self.emitted || self.inner.output_pending() {
                    self.violation = Some(Property::EndAfterDrainInv);
                }
            }
            _ => {}
        }
        command
    }
    fn take_event(&mut self) -> Option<StreamEvent> {
        if self.consumer == Consumer::EarlyPlaintext
            && self.inner.is_handshaking()
            && !self.injected
        {
            self.injected = true;
            return Some(StreamEvent::Data(Chunk::unpaid(vec![1])));
        }
        let event = self.inner.take_event();
        self.event(event)
    }
    fn take_urgent(&mut self) -> Option<StreamEvent> {
        let event = self.inner.take_urgent();
        self.event(event)
    }
    fn advance(&mut self, env: &mut Env<'_, ()>) -> Result<bool, Self::Error> {
        self.inner.advance(env)
    }
    fn on_done(&mut self, env: &mut Env<'_, ()>, done: Self::Done) -> Result<(), Self::Error> {
        use tls::Negotiation;
        if self.consumer == Consumer::LateAnswer
            && matches!(self.inner.handshake(), tls::Handshake::Failed)
        {
            self.repeat_end = true;
        }
        self.inner.on_done(env, done)
    }
    fn on_timer(&mut self, env: &mut Env<'_, ()>, timer: ()) -> Result<bool, Self::Error> {
        self.inner.on_timer(env, timer)
    }
    fn deadline(&self) -> Option<(fictionet::time::Instant, ())> {
        self.inner.deadline()
    }
    fn take_work(&mut self) -> Option<tls::Pick> {
        self.inner.take_work()
    }
    fn is_terminal(&self) -> bool {
        self.inner.is_terminal()
    }
}

/// The path prevents merging opaque TLS states; observations detect a replay
/// that follows that path but produces a different protocol result.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct ReplayKey<C> {
    path: Vec<C>,
    wire: Vec<u8>,
    completed: u64,
    ends: usize,
    received: Vec<u8>,
    delivered: Vec<u8>,
    credited: u64,
}

impl State {
    fn replay_key<C: Clone>(&self, path: &[C]) -> ReplayKey<C> {
        ReplayKey {
            path: path.to_vec(),
            wire: self.harness.layer().wire.clone(),
            completed: self.harness.layer().completed,
            ends: self.harness.layer().ends,
            received: self.received.clone(),
            delivered: self.delivered.clone(),
            credited: self.credited,
        }
    }
}

impl StateKey for State {
    type Key = ReplayKey<Choice>;
    type Clock = ();
    fn key(&self) -> Self::Key {
        self.replay_key(&self.path)
    }
    fn clock(&self) {}
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Property {
    ExactlyOnce,
    CreditAfterDelivery,
    OrderedPlaintext,
    PlaintextDelivered,
    FlushedMeansCredited,
    NoPlaintextAfterClose,
    NoWriteAfterEnd,
    ResetStops,
    CloseCompletes,
    OneEnd,
    EndAfterDrainInv,
    Conservation,
    PendingResolves,
}

impl State {
    fn receive_ciphertext(&mut self) {
        if self.harness.layer().violation.is_some() {
            return;
        }
        let bytes = self.harness.take_output();
        self.transferred += bytes.len() as u64;
        let mut rest = bytes.as_slice();
        while !rest.is_empty() {
            assert!(self.client.read_tls(&mut rest).unwrap() > 0);
            self.client
                .process_new_packets(&mut self.client_state)
                .unwrap();
        }
        if let Err(error) = self.client.reader().read_to_end(&mut self.received) {
            assert_eq!(error.kind(), std::io::ErrorKind::WouldBlock);
        }
    }

    fn read(&mut self, consumer: Consumer) {
        self.harness.driver().send_above(|event| {
            match event {
                StreamEvent::Written(n) => {
                    if consumer != Consumer::DropCompletion {
                        self.credited += n;
                    }
                    if consumer == Consumer::DuplicateCompletion {
                        self.credited += n;
                    }
                }
                StreamEvent::Data(bytes) if consumer != Consumer::DropPlaintext => {
                    self.delivered.extend_from_slice(&bytes);
                }
                _ => {}
            }
            Admit::Taken
        });
    }

    fn drain(&mut self, consumer: Consumer) {
        self.harness.allow_all().unwrap();
        loop {
            self.receive_ciphertext();
            self.read(consumer);
            let before = (self.delivered.len(), self.harness.unread());
            self.harness.settle().unwrap();
            self.read(consumer);
            if before == (self.delivered.len(), self.harness.unread()) {
                break;
            }
        }
        self.receive_ciphertext();
    }
}

fn client_output(client: &mut rustls::ClientConnection) -> Vec<u8> {
    let mut bytes = Vec::new();
    while client.wants_write() {
        client.write_tls(&mut bytes).unwrap();
    }
    bytes
}

impl TlsLayerSchedules {
    fn initialize(&self, connected: bool) -> (State, Arc<rustls::ServerConfig>) {
        let result = Arc::new(Mutex::new(None));
        let output = result.clone();
        let certificate = self.certificate.clone();
        let roots = self.roots.clone();
        let version = self.version;
        let consumer = self.consumer;
        fictionet::block_on(fictionet::lab(Seed::from_u64(47), move |cx| async move {
            let date = UNIX_EPOCH + Duration::from_secs(1_800_000_000);
            let config = Arc::new(
                tls::Selected {
                    certificate,
                    alpn: Vec::new(),
                }
                .rustls_config()
                .unwrap(),
            );
            let client_config = tls::client_config_builder()
                .with_protocol_versions(&[version])
                .unwrap()
                .with_root_certificates(roots)
                .with_no_client_auth();
            let mut client_state = tls::run_state(&cx, date);
            let mut client = rustls::ClientConnection::new(
                Arc::new(client_config),
                "layer.example".try_into().unwrap(),
                &mut client_state,
            )
            .unwrap();
            let mut server_state = tls::run_state(&cx, date);
            server_state.server_sessions =
                Box::new(tls::session_store(&Budget::unlimited()).unwrap());
            let mut harness = Harness::new(
                Seed::from_u64(47),
                Observed::new(
                    tls::TlsLayer::new(config.clone(), server_state)
                        .handshake_by(fictionet::time::Instant::ZERO + Duration::from_secs(1)),
                    Consumer::Correct,
                ),
            );
            harness.push(&client_output(&mut client)).unwrap();
            assert!(harness.work().is_some());
            if connected {
                harness.complete(Some(config.clone().into())).unwrap();
            }
            let mut state = State {
                harness,
                client,
                client_state,
                path: Vec::new(),
                accepted: Vec::new(),
                received: Vec::new(),
                peer_sent: Vec::new(),
                delivered: Vec::new(),
                credited: 0,
                transferred: 0,
                closed: false,
                peer_closed: false,
                reset: false,
                finished: false,
                violation: None,
            };
            for _ in 0..if connected { 8 } else { 0 } {
                state.receive_ciphertext();
                state
                    .harness
                    .push(&client_output(&mut state.client))
                    .unwrap();
                if !state.client.is_handshaking()
                    && !state.harness.layer().is_handshaking()
                    && !state.harness.layer().output_pending()
                {
                    break;
                }
            }
            if connected {
                assert!(!state.harness.layer().is_handshaking());
                state.receive_ciphertext();
            }
            state.harness.withhold();
            state.harness.driver().layer_mut().consumer = consumer;
            *output.lock().unwrap() = Some((state, config));
            Ok(())
        }))
        .unwrap();
        result.lock().unwrap().take().unwrap()
    }
}

impl Model for TlsLayerSchedules {
    type State = State;
    type Choice = Choice;
    type Violation = Property;

    fn start(&self) -> State {
        self.initialize(true).0
    }

    fn choices(&self, state: &State, out: &mut Vec<Choice>) {
        if state.finished {
            return;
        }
        if state.path.len() == 4 || state.reset {
            out.push(Choice::Finish);
            return;
        }
        out.extend([Choice::Write, Choice::Read]);
        if !state.peer_closed {
            out.extend([Choice::PeerWrite, Choice::PeerClose]);
            if self.version == &rustls::version::TLS13 {
                out.push(Choice::KeyUpdate);
            }
        }
        if state.harness.layer().output_pending() {
            out.extend([Choice::TakeByte, Choice::TakeRest]);
        }
        if !state.closed {
            out.extend([Choice::Close, Choice::Reset]);
        }
    }

    fn apply(&self, state: &mut State, choice: Choice) {
        state.path.push(choice);
        match choice {
            Choice::Write => {
                let bytes = vec![state.path.len() as u8, 128];
                let admitted = state
                    .harness
                    .driver()
                    .command(StreamCommand::Write(Chunk::unpaid(bytes.clone())))
                    .unwrap();
                if matches!(admitted, Admit::Taken) {
                    if state.closed {
                        state.violation = Some(Property::NoPlaintextAfterClose);
                    }
                    state.accepted.extend(bytes);
                }
                state.harness.settle().unwrap();
                if self.consumer == Consumer::PrematureCarrier
                    && let Some(StreamCommand::Write(bytes)) = state.harness.driver().take_command()
                {
                    assert!(matches!(
                        state
                            .harness
                            .driver()
                            .deliver(StreamEvent::Written(bytes.len() as u64))
                            .unwrap(),
                        Admit::Taken
                    ));
                    state.read(self.consumer);
                }
            }
            Choice::PeerWrite => {
                let bytes = [state.path.len() as u8, 255];
                state.client.writer().write_all(&bytes).unwrap();
                state.peer_sent.extend_from_slice(&bytes);
                let wire = client_output(&mut state.client);
                // Every peer record crosses a header boundary.
                state.harness.push(&wire[..1]).unwrap();
                state.harness.push(&wire[1..]).unwrap();
            }
            Choice::PeerClose => {
                assert!(state.client.send_close_notify());
                state.peer_closed = true;
                state
                    .harness
                    .push(&client_output(&mut state.client))
                    .unwrap();
            }
            Choice::KeyUpdate => {
                state.client.refresh_traffic_keys().unwrap();
                state
                    .harness
                    .push(&client_output(&mut state.client))
                    .unwrap();
            }
            Choice::TakeByte => {
                state.harness.allow(1).unwrap();
                state.receive_ciphertext();
            }
            Choice::TakeRest => {
                state.harness.allow_all().unwrap();
                state.receive_ciphertext();
                state.harness.withhold();
            }
            Choice::Read => {
                state.read(self.consumer);
                state.harness.settle().unwrap();
            }
            Choice::Close => {
                let admitted = state.harness.driver().command(StreamCommand::End).unwrap();
                state.closed = matches!(admitted, Admit::Taken);
                state.harness.settle().unwrap();
            }
            Choice::Reset => {
                assert!(matches!(
                    state
                        .harness
                        .driver()
                        .command(StreamCommand::Reset)
                        .unwrap(),
                    Admit::Taken
                ));
                state.harness.settle().unwrap();
                state.reset = true;
            }
            Choice::Finish => {
                if !state.reset {
                    state.drain(self.consumer);
                }
                state.finished = true;
            }
        }
    }

    fn check(&self, state: &State) -> Result<(), Property> {
        let observed = state.harness.layer();
        if let Some(property) = observed.violation {
            return Err(property);
        }
        if !state.reset
            && (observed.completed > observed.emitted
                || (!observed.output_pending() && observed.completed != observed.emitted))
        {
            return Err(Property::Conservation);
        }
        if let Some(property) = state.violation {
            return Err(property);
        }
        if state.credited > state.accepted.len() as u64 {
            return Err(Property::ExactlyOnce);
        }
        if state.credited > state.received.len() as u64 {
            return Err(Property::CreditAfterDelivery);
        }
        if observed.completed != state.transferred + state.harness.output().len() as u64 {
            return Err(Property::Conservation);
        }
        if !state.accepted.starts_with(&state.received)
            || !state.peer_sent.starts_with(&state.delivered)
        {
            return Err(Property::OrderedPlaintext);
        }
        if state.harness.ended() && state.harness.layer().output_pending() {
            return Err(Property::NoWriteAfterEnd);
        }
        if state.finished && !state.reset {
            if state.credited != state.accepted.len() as u64 && observed.output_pending() {
                return Err(Property::PendingResolves);
            }
            if state.credited != state.accepted.len() as u64 || state.received != state.accepted {
                return Err(Property::FlushedMeansCredited);
            }
            if state.delivered != state.peer_sent {
                return Err(Property::PlaintextDelivered);
            }
            if state.closed && !state.harness.ended() {
                return Err(Property::CloseCompletes);
            }
        }
        Ok(())
    }

    fn settled(&self, state: &State) -> bool {
        state.finished
    }
}

/// A pending certificate selection, its deadline and its eventual answer.
pub struct TlsHandshakeSchedules {
    material: TlsLayerSchedules,
}

impl Default for TlsHandshakeSchedules {
    fn default() -> Self {
        Self {
            material: TlsLayerSchedules::new(&rustls::version::TLS13),
        }
    }
}

impl TlsHandshakeSchedules {
    pub fn with_consumer(mut self, consumer: Consumer) -> Self {
        self.material.consumer = consumer;
        self
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum HandshakeChoice {
    Answer,
    Reject,
    Timeout,
    Write,
    TakeByte,
    TakeFailure,
    Overreport,
    EarlyData,
    Finish,
}

pub struct HandshakeState {
    stream: State,
    config: Arc<rustls::ServerConfig>,
    path: Vec<HandshakeChoice>,
    answered: bool,
    failed: bool,
    reported: bool,
    finished: bool,
    violation: Option<HandshakeProperty>,
    now: fictionet::time::Instant,
}

impl StateKey for HandshakeState {
    type Key = ReplayKey<HandshakeChoice>;
    type Clock = fictionet::time::Instant;
    fn key(&self) -> Self::Key {
        self.stream.replay_key(&self.path)
    }
    fn clock(&self) -> Self::Clock {
        self.now
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum HandshakeProperty {
    Boundary(Property),
    NoWriteBeforeHandshake,
    NoReadBeforeHandshake,
    FailureStaysFailed,
    FailureReported,
    CloseCompletes,
    LateAnswerStaysQuiet,
    Bounded,
}

impl Model for TlsHandshakeSchedules {
    type State = HandshakeState;
    type Choice = HandshakeChoice;
    type Violation = HandshakeProperty;

    fn start(&self) -> HandshakeState {
        let (stream, config) = self.material.initialize(false);
        HandshakeState {
            stream,
            config,
            path: Vec::new(),
            answered: false,
            failed: false,
            reported: false,
            finished: false,
            violation: None,
            now: fictionet::time::Instant::ZERO,
        }
    }

    fn choices(&self, state: &HandshakeState, out: &mut Vec<HandshakeChoice>) {
        if state.finished {
            return;
        }
        if state.path.len() == 3 {
            out.push(HandshakeChoice::Finish);
            return;
        }
        if !state.answered {
            out.extend([HandshakeChoice::Answer, HandshakeChoice::Reject]);
        }
        if !state.failed {
            out.push(HandshakeChoice::Timeout);
            out.push(HandshakeChoice::EarlyData);
        }
        out.extend([HandshakeChoice::Write, HandshakeChoice::Overreport]);
        if state.stream.harness.layer().output_pending() {
            out.push(HandshakeChoice::TakeByte);
        }
        if state.stream.harness.layer().failure().is_some() {
            out.push(HandshakeChoice::TakeFailure);
        }
    }

    fn apply(&self, state: &mut HandshakeState, choice: HandshakeChoice) {
        use tls::Negotiation;
        state.path.push(choice);
        let h = &mut state.stream.harness;
        match choice {
            HandshakeChoice::Answer | HandshakeChoice::Reject => {
                let pending = h.layer().output_pending();
                let emitted = h.layer().emitted;
                let config =
                    (choice == HandshakeChoice::Answer).then(|| state.config.clone().into());
                if h.complete(config).is_err() {
                    state.reported = true;
                }
                if state.failed
                    && ((!pending && h.layer().output_pending()) || emitted != h.layer().emitted)
                {
                    state.violation = Some(HandshakeProperty::LateAnswerStaysQuiet);
                }
                state.answered = true;
            }
            HandshakeChoice::Timeout => {
                if h.advance(Duration::from_secs(1)).is_err() {
                    state.reported = true;
                }
            }
            HandshakeChoice::Write => {
                if matches!(
                    h.driver()
                        .command(StreamCommand::Write(Chunk::unpaid(vec![1, 2])))
                        .unwrap(),
                    Admit::Taken | Admit::Partial(_)
                ) {
                    state.violation = Some(HandshakeProperty::NoWriteBeforeHandshake);
                }
            }
            HandshakeChoice::TakeByte => {
                if h.allow(1).is_err() {
                    state.reported = true;
                }
            }
            HandshakeChoice::TakeFailure => {
                if h.driver().layer_mut().take_failure().is_some() {
                    state.reported = true;
                }
            }
            HandshakeChoice::Overreport => {
                if h.driver().deliver(StreamEvent::Written(u64::MAX)).is_ok() {
                    state.violation = Some(HandshakeProperty::Bounded);
                }
            }
            HandshakeChoice::EarlyData => {
                if h.push(&[23, 3, 3, 0, 2, 1, 2]).is_err() {
                    state.reported = true;
                }
            }
            HandshakeChoice::Finish => {
                if !state.failed && h.advance(Duration::from_secs(1)).is_err() {
                    state.reported = true;
                }
                if h.allow_all().is_err() {
                    state.reported = true;
                }
                state.finished = true;
            }
        }
        state.failed |= matches!(h.layer().handshake(), tls::Handshake::Failed);
        state.now = h.driver().now();
        h.driver().send_above(|event| {
            if matches!(event, StreamEvent::Data(_)) {
                state.violation = Some(HandshakeProperty::NoReadBeforeHandshake);
            }
            Admit::Taken
        });
    }

    fn check(&self, state: &HandshakeState) -> Result<(), HandshakeProperty> {
        use tls::Negotiation;
        if let Some(property) = state.stream.harness.layer().violation {
            return Err(HandshakeProperty::Boundary(property));
        }
        if let Some(property) = state.violation {
            return Err(property);
        }
        if state.failed
            && !matches!(
                state.stream.harness.layer().handshake(),
                tls::Handshake::Failed
            )
        {
            return Err(HandshakeProperty::FailureStaysFailed);
        }
        if state.finished {
            if !state.reported {
                return Err(HandshakeProperty::FailureReported);
            }
            if !state.stream.harness.ended() {
                return Err(HandshakeProperty::CloseCompletes);
            }
        }
        Ok(())
    }
    fn settled(&self, state: &HandshakeState) -> bool {
        state.finished
    }
}

/// A corrupted authenticated record before or after the server's close.
pub struct TlsFailureSchedules {
    material: TlsLayerSchedules,
}

impl TlsFailureSchedules {
    pub fn new(version: &'static rustls::SupportedProtocolVersion) -> Self {
        Self {
            material: TlsLayerSchedules::new(version),
        }
    }
    pub fn with_consumer(mut self, consumer: Consumer) -> Self {
        self.material.consumer = consumer;
        self
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum FailureChoice {
    Close,
    Corrupt,
    TakeByte,
    Drain,
    Finish,
}

pub struct FailureState {
    stream: State,
    path: Vec<FailureChoice>,
    corrupted: bool,
    reported: bool,
    finished: bool,
}

impl StateKey for FailureState {
    type Key = ReplayKey<FailureChoice>;
    type Clock = ();
    fn key(&self) -> Self::Key {
        self.stream.replay_key(&self.path)
    }
    fn clock(&self) {}
}

impl FailureState {
    fn corrupt(&mut self) {
        self.stream.client.writer().write_all(&[7, 8]).unwrap();
        let mut wire = client_output(&mut self.stream.client);
        *wire.last_mut().unwrap() ^= 1;
        self.reported |= self.stream.harness.push(&wire).is_err();
        self.corrupted = true;
    }
    fn drain(&mut self) {
        self.reported |= self.stream.harness.allow_all().is_err();
        let mut wire = self.stream.harness.take_output();
        while !wire.is_empty() {
            let n = self.stream.client.read_tls(&mut wire.as_slice()).unwrap();
            wire.drain(..n);
            if self
                .stream
                .client
                .process_new_packets(&mut self.stream.client_state)
                .is_err()
            {
                break;
            }
        }
        self.stream.read(Consumer::Correct);
        self.reported |= self.stream.harness.settle().is_err();
    }
}

impl Model for TlsFailureSchedules {
    type State = FailureState;
    type Choice = FailureChoice;
    type Violation = HandshakeProperty;
    fn start(&self) -> FailureState {
        FailureState {
            stream: self.material.initialize(true).0,
            path: Vec::new(),
            corrupted: false,
            reported: false,
            finished: false,
        }
    }
    fn choices(&self, state: &FailureState, out: &mut Vec<FailureChoice>) {
        if state.finished {
            return;
        }
        if state.path.len() == 3 {
            out.push(FailureChoice::Finish);
            return;
        }
        if !state.corrupted {
            out.push(FailureChoice::Corrupt);
        }
        out.extend([FailureChoice::Close, FailureChoice::Drain]);
        if state.stream.harness.layer().output_pending() {
            out.push(FailureChoice::TakeByte);
        }
    }
    fn apply(&self, state: &mut FailureState, choice: FailureChoice) {
        state.path.push(choice);
        match choice {
            FailureChoice::Close => {
                drop(
                    state
                        .stream
                        .harness
                        .driver()
                        .command(StreamCommand::End)
                        .unwrap(),
                );
                state.reported |= state.stream.harness.settle().is_err();
            }
            FailureChoice::Corrupt => state.corrupt(),
            FailureChoice::TakeByte => {
                state.reported |= state.stream.harness.allow(1).is_err();
            }
            FailureChoice::Drain => state.drain(),
            FailureChoice::Finish => {
                if !state.corrupted {
                    state.corrupt();
                }
                state.drain();
                state.finished = true;
            }
        }
    }
    fn check(&self, state: &FailureState) -> Result<(), HandshakeProperty> {
        use tls::Negotiation;
        if let Some(property) = state.stream.harness.layer().violation {
            return Err(HandshakeProperty::Boundary(property));
        }
        if state.reported
            && !matches!(
                state.stream.harness.layer().handshake(),
                tls::Handshake::Failed
            )
        {
            return Err(HandshakeProperty::FailureStaysFailed);
        }
        if !state.stream.delivered.is_empty() {
            return Err(HandshakeProperty::NoReadBeforeHandshake);
        }
        if state.finished {
            if !state.reported {
                return Err(HandshakeProperty::FailureReported);
            }
            if !state.stream.harness.ended() {
                return Err(HandshakeProperty::CloseCompletes);
            }
        }
        Ok(())
    }
    fn settled(&self, state: &FailureState) -> bool {
        state.finished
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{Bounds, Verdict, explore};

    #[test]
    fn tls_layer_schedules_preserve_streams_and_completions() {
        for version in [&rustls::version::TLS12, &rustls::version::TLS13] {
            let report = explore(
                &TlsLayerSchedules::new(version),
                Bounds {
                    states: 10_000,
                    depth: 6,
                },
            );
            eprintln!("{version:?}: {report}");
            assert!(matches!(report.verdict, Verdict::Holds), "{report}");
        }
    }

    #[test]
    fn wrong_tls_consumers_break_the_named_property() {
        for (consumer, expected) in [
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
            let model = TlsLayerSchedules::new(&rustls::version::TLS13).with_consumer(consumer);
            let report = explore(
                &model,
                Bounds {
                    states: 10_000,
                    depth: 6,
                },
            );
            eprintln!("{consumer:?}: {report}");
            assert!(
                matches!(report.verdict, Verdict::Violated { violation, .. } if violation == expected),
                "{report}"
            );
        }
    }

    #[test]
    fn tls_handshake_failures_drain_and_stay_failed() {
        let report = explore(
            &TlsHandshakeSchedules::default(),
            Bounds {
                states: 10_000,
                depth: 5,
            },
        );
        eprintln!("handshake: {report}");
        assert!(matches!(report.verdict, Verdict::Holds), "{report}");
    }

    #[test]
    fn tls_fatal_records_respect_close_and_report_failure() {
        for version in [&rustls::version::TLS12, &rustls::version::TLS13] {
            let report = explore(
                &TlsFailureSchedules::new(version),
                Bounds {
                    states: 10_000,
                    depth: 5,
                },
            );
            eprintln!("fatal records {version:?}: {report}");
            assert!(matches!(report.verdict, Verdict::Holds), "{report}");
        }
    }

    #[test]
    fn wrong_tls_handshake_adapters_break_the_named_property() {
        for (consumer, expected) in [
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
            let report = explore(
                &TlsHandshakeSchedules::default().with_consumer(consumer),
                Bounds {
                    states: 10_000,
                    depth: 5,
                },
            );
            eprintln!("{consumer:?}: {report}");
            assert!(
                matches!(report.verdict, Verdict::Violated { violation, .. } if violation == expected),
                "{report}"
            );
        }
        let report = explore(
            &TlsFailureSchedules::new(&rustls::version::TLS13)
                .with_consumer(Consumer::DropCiphertext),
            Bounds {
                states: 10_000,
                depth: 5,
            },
        );
        eprintln!("dropped alert: {report}");
        assert!(
            matches!(
                report.verdict,
                Verdict::Violated {
                    violation: HandshakeProperty::FailureReported,
                    ..
                }
            ),
            "{report}"
        );
        let report = explore(
            &TlsFailureSchedules::new(&rustls::version::TLS13).with_consumer(Consumer::DropEnd),
            Bounds {
                states: 10_000,
                depth: 5,
            },
        );
        eprintln!("dropped end: {report}");
        assert!(
            matches!(
                report.verdict,
                Verdict::Violated {
                    violation: HandshakeProperty::CloseCompletes,
                    ..
                }
            ),
            "{report}"
        );
    }
}
