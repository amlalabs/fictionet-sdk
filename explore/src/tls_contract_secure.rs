//! Deferred application construction through the production secure layer,
//! as the old `Secure.tla` checked it.
//!
//! The environment replaces negotiation through its public trait and
//! schedules early bytes, completion, failure, a transport notification and
//! application backpressure independently; each harness call runs the stack
//! until nothing moves. The key is the state the code holds: the secure
//! layer's snapshot, the replacement negotiation's fields and the
//! application's observations. The leads-to properties are a recurring
//! predicate ([`owed`]): the application releasing its backpressure is the
//! fair choice, and the environment may go quiet at any point.

use crate::{Model, StateKey};
use fictionet::Seed;
use fictionet::stdlib::layer::{
    Admit, ByteStream, Env, Harness, Layer, Side, StreamCommand, StreamEvent, Top,
};
use fictionet::stdlib::services::tls::{Handshake, Negotiation, Secure, SecureSnapshot, TlsHeld};
use fictionet_buf::Audit;
use std::collections::VecDeque;
use std::convert::Infallible;
use std::sync::{Arc, Mutex};

/// Swappable public components used to check the observation contract.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Audit)]
pub enum Adapter {
    Correct,
    ReverseBytes,
    DropData,
    WrongProtocol,
    DropControl,
    DuplicateData,
    PrematureEstablished,
    ConcealFailure,
    ConcealEstablishment,
}

/// Negotiation metadata and lifecycle supplied by the environment.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash, Audit)]
pub enum Phase {
    #[default]
    Pending,
    Established(bool),
    Failed,
}

/// Inputs independently scheduled around negotiation and backpressure.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Choice {
    Bytes,
    Establish(bool),
    Fail,
    Release,
    Control(Control),
    /// The peer, the negotiation and the transport do nothing more.
    Quiet,
}

/// Transport notifications survive a failed negotiation after construction.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Audit)]
pub enum Control {
    Ended,
    Reset,
    Written,
}

/// The property that a replacement or application broke.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Violation {
    Deferred,
    FactoryOnce,
    FactoryProgress,
    NegotiatedValue,
    NoPlaintextOutsideEstablished,
    InOrder,
    ExactlyOnce,
    Progress,
    ControlProgress,
}

#[derive(Clone, Debug, Default, PartialEq, Eq, Hash)]
struct Seen {
    phase: Phase,
    ready: bool,
    builds: Vec<Phase>,
    received: Vec<u8>,
    controls: Vec<Control>,
    bad_delivery: bool,
    early_build: bool,
}

#[derive(Audit)]
struct Transport {
    phase: Phase,
    established: Option<bool>,
    events: VecDeque<StreamEvent>,
    adapter: Adapter,
}

impl Negotiation for Transport {
    fn handshake(&self) -> Handshake<'_> {
        let reported = match (self.adapter, self.phase) {
            (Adapter::PrematureEstablished, Phase::Pending) => Phase::Established(false),
            (Adapter::ConcealFailure, Phase::Failed) => {
                self.established.map_or(Phase::Failed, Phase::Established)
            }
            (Adapter::ConcealEstablishment, Phase::Established(_)) => Phase::Pending,
            _ => self.phase,
        };
        match reported {
            Phase::Pending => Handshake::Pending,
            Phase::Failed => Handshake::Failed,
            Phase::Established(protocol) => Handshake::Established {
                server_name: Some("selected.example"),
                alpn: protocol.then_some(b"dns".as_slice()),
            },
        }
    }
}

impl Layer for Transport {
    type Lower = ByteStream;
    type Upper = ByteStream;
    type Report = ();
    type Timer = Infallible;
    type Work = Infallible;
    type Done = Phase;
    type Error = Infallible;

    fn on_event(
        &mut self,
        _: &mut Env<'_, (), Infallible>,
        event: StreamEvent,
    ) -> Result<Admit<StreamEvent>, Infallible> {
        if self.adapter == Adapter::DuplicateData
            && let StreamEvent::Data(bytes) = &event
        {
            self.events.push_back(StreamEvent::Data(bytes.clone()));
        }
        self.events.push_back(event);
        Ok(Admit::Taken)
    }
    fn on_command(
        &mut self,
        _: &mut Env<'_, (), Infallible>,
        command: StreamCommand,
    ) -> Result<Admit<StreamCommand>, Infallible> {
        Ok(Admit::Blocked(command))
    }
    fn on_done(&mut self, _: &mut Env<'_, (), Infallible>, phase: Phase) -> Result<(), Infallible> {
        self.phase = phase;
        if let Phase::Established(protocol) = phase {
            self.established = Some(protocol);
        }
        Ok(())
    }
    fn take_command(&mut self, _: &mut Env<'_, (), Infallible>) -> Option<StreamCommand> {
        None
    }
    fn take_event(&mut self) -> Option<StreamEvent> {
        let event = self.events.pop_front()?;
        if self.adapter == Adapter::DropControl && !matches!(event, StreamEvent::Data(_)) {
            return None;
        }
        Some(event)
    }
}

#[derive(Audit)]
struct Application {
    #[audit(skip)]
    seen: Arc<Mutex<Seen>>,
    adapter: Adapter,
}

impl Layer for Application {
    type Lower = ByteStream;
    type Upper = Top;
    type Report = ();
    type Timer = Infallible;
    type Work = Infallible;
    type Done = Infallible;
    type Error = Infallible;

    fn on_event(
        &mut self,
        _: &mut Env<'_, (), Infallible>,
        event: StreamEvent,
    ) -> Result<Admit<StreamEvent>, Infallible> {
        let mut seen = self.seen.lock().unwrap();
        if !seen.ready {
            return Ok(Admit::Blocked(event));
        }
        match event {
            StreamEvent::Data(bytes) => {
                seen.bad_delivery |= !matches!(seen.phase, Phase::Established(_));
                match self.adapter {
                    Adapter::DropData => {}
                    Adapter::ReverseBytes => seen.received.extend(bytes.iter().rev()),
                    _ => seen.received.extend_from_slice(&bytes),
                }
            }
            StreamEvent::Ended => seen.controls.push(Control::Ended),
            StreamEvent::Reset => seen.controls.push(Control::Reset),
            StreamEvent::Written(_) => seen.controls.push(Control::Written),
        }
        Ok(Admit::Taken)
    }
    fn on_command(
        &mut self,
        _: &mut Env<'_, (), Infallible>,
        command: Infallible,
    ) -> Result<Admit<Infallible>, Infallible> {
        match command {}
    }
    fn take_command(&mut self, _: &mut Env<'_, (), Infallible>) -> Option<StreamCommand> {
        None
    }
    fn take_event(&mut self) -> Option<Infallible> {
        None
    }
}

type Factory = Box<dyn FnOnce(&Transport) -> Option<Application>>;
type Stack = Secure<Application, Factory, Transport>;

/// How many chunks the peer sends (`Bound`).
const CHUNKS: usize = 3;
/// The bytes of one chunk.
const CHUNK: usize = 2;

/// A live production stack and its environment observations.
pub struct State {
    harness: Harness<Stack>,
    seen: Arc<Mutex<Seen>>,
    /// The protocol the negotiation settled on, once it did.
    negotiated: Option<bool>,
    input: Vec<u8>,
    control: Option<Control>,
    /// The peer, the negotiation and the transport do nothing more.
    quiet: bool,
}

/// What two states must share to be one: the stack's own state, the
/// replacement negotiation's, and the application's observations.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Key {
    secure: SecureSnapshot,
    transport: (Phase, Option<bool>, Vec<TlsHeld>),
    seen: Seen,
    negotiated: Option<bool>,
    unread: usize,
    input: usize,
    control: Option<Control>,
    quiet: bool,
}

impl StateKey for State {
    type Key = Key;
    type Clock = u8;
    fn key(&self) -> Key {
        let secure = self.harness.layer();
        let transport = secure.tls();
        Key {
            secure: secure.snapshot(),
            transport: (
                transport.phase,
                transport.established,
                transport.events.iter().map(TlsHeld::event).collect(),
            ),
            seen: self.seen.lock().unwrap().clone(),
            negotiated: self.negotiated,
            unread: self.harness.unread(),
            input: self.input.len(),
            control: self.control,
            quiet: self.quiet,
        }
    }
    fn clock(&self) -> u8 {
        0
    }
}

/// Three chunks, one establishment, optional failure and one control, with
/// a component replaced, or the factory kept after it is used.
pub struct Contract {
    pub adapter: Adapter,
    pub keeps_factory: bool,
}

impl Contract {
    /// The secure layer as it is, with `adapter` in place.
    pub fn new(adapter: Adapter) -> Self {
        Self {
            adapter,
            keeps_factory: false,
        }
    }
}

/// A factory that records what it was built from.
fn factory(seen: &Arc<Mutex<Seen>>, adapter: Adapter) -> Factory {
    let seen = seen.clone();
    Box::new(move |tls| {
        {
            let mut seen = seen.lock().unwrap();
            seen.early_build |= !matches!(seen.phase, Phase::Established(_));
        }
        let negotiated = match tls.handshake() {
            Handshake::Established { alpn, .. } => Phase::Established(alpn.is_some()),
            Handshake::Pending => Phase::Pending,
            Handshake::Failed => Phase::Failed,
        };
        seen.lock()
            .unwrap()
            .builds
            .push(if adapter == Adapter::WrongProtocol {
                match negotiated {
                    Phase::Established(p) => Phase::Established(!p),
                    other => other,
                }
            } else {
                negotiated
            });
        Some(Application { seen, adapter })
    })
}

/// The safety properties of the old `Secure.tla`, on every state.
pub fn check(state: &State) -> Result<(), Violation> {
    let seen = state.seen.lock().unwrap();
    if seen.early_build {
        return Err(Violation::Deferred);
    }
    if seen
        .builds
        .iter()
        .any(|p| !matches!(p, Phase::Established(_)))
    {
        return Err(Violation::Deferred);
    }
    if seen.builds.len() > 1 {
        return Err(Violation::FactoryOnce);
    }
    if let Some(actual) = seen.builds.first()
        && Some(*actual) != state.negotiated.map(Phase::Established)
    {
        return Err(Violation::NegotiatedValue);
    }
    if seen.bad_delivery {
        return Err(Violation::NoPlaintextOutsideEstablished);
    }
    if seen
        .received
        .iter()
        .enumerate()
        .any(|(i, byte)| seen.received[..i].contains(byte))
    {
        return Err(Violation::ExactlyOnce);
    }
    if !state.input.starts_with(&seen.received) {
        return Err(Violation::InOrder);
    }
    Ok(())
}

/// The leads-to properties of the old `Secure_live.cfg` still owed in
/// `state`: each `P ~> Q` there has `P` stable until `Q`, so it holds when
/// `~P \/ Q` recurs.
pub fn owed(state: &State) -> Vec<Violation> {
    let seen = state.seen.lock().unwrap();
    let established = matches!(seen.phase, Phase::Established(_));
    let mut owed = Vec::new();
    if established && seen.received != state.input {
        owed.push(Violation::Progress);
    }
    if established && seen.builds.is_empty() {
        owed.push(Violation::FactoryProgress);
    }
    if let Some(control) = state.control
        && seen.controls != [control]
    {
        owed.push(Violation::ControlProgress);
    }
    owed
}

impl Model for Contract {
    type State = State;
    type Choice = Choice;
    type Violation = Violation;

    fn start(&self) -> State {
        let seen = Arc::new(Mutex::new(Seen::default()));
        let transport = Transport {
            phase: Phase::Pending,
            established: None,
            events: VecDeque::new(),
            adapter: self.adapter,
        };
        let mut secure = Secure::new(transport, factory(&seen, self.adapter));
        if self.keeps_factory {
            secure = secure.keep_factory(factory(&seen, self.adapter));
        }
        State {
            harness: Harness::new(Seed::from_u64(17), secure),
            seen,
            negotiated: None,
            input: Vec::new(),
            control: None,
            quiet: false,
        }
    }

    fn choices(&self, state: &State, out: &mut Vec<Choice>) {
        let seen = state.seen.lock().unwrap();
        // The application takes its input in the end: the fair choice.
        if !seen.ready {
            out.push(Choice::Release);
        }
        if state.quiet {
            return;
        }
        if state.input.len() < CHUNKS * CHUNK && seen.phase != Phase::Failed {
            out.push(Choice::Bytes);
        }
        match seen.phase {
            Phase::Pending => out.extend([
                Choice::Establish(false),
                Choice::Establish(true),
                Choice::Fail,
            ]),
            Phase::Established(_) => out.push(Choice::Fail),
            Phase::Failed => {}
        }
        if !seen.builds.is_empty() && state.control.is_none() {
            out.extend([Control::Ended, Control::Reset, Control::Written].map(Choice::Control));
        }
        out.push(Choice::Quiet);
    }

    fn apply(&self, state: &mut State, choice: Choice) {
        match choice {
            Choice::Bytes => {
                let offset = state.input.len() as u8;
                let bytes = [offset, offset + 1];
                state.input.extend(bytes);
                state.harness.push(&bytes).unwrap();
            }
            Choice::Establish(protocol) => {
                state.negotiated = Some(protocol);
                state.seen.lock().unwrap().phase = Phase::Established(protocol);
                state
                    .harness
                    .complete(Side::Lower(Phase::Established(protocol)))
                    .unwrap();
            }
            Choice::Fail => {
                state.seen.lock().unwrap().phase = Phase::Failed;
                state.harness.complete(Side::Lower(Phase::Failed)).unwrap();
            }
            Choice::Release => {
                state.seen.lock().unwrap().ready = true;
                state.harness.settle().unwrap();
            }
            Choice::Control(control) => {
                state.control = Some(control);
                let event = match control {
                    Control::Ended => StreamEvent::Ended,
                    Control::Reset => StreamEvent::Reset,
                    Control::Written => StreamEvent::Written(7),
                };
                assert!(matches!(
                    state.harness.driver().deliver(event).unwrap(),
                    Admit::Taken
                ));
                state.harness.settle().unwrap();
            }
            Choice::Quiet => state.quiet = true,
        }
    }

    fn check(&self, state: &State) -> Result<(), Violation> {
        check(state)
    }

    fn settled(&self, _: &State) -> bool {
        true
    }

    fn recurring(&self, state: &State) -> bool {
        owed(state).is_empty()
    }

    fn fair_choice(&self, _: &State, choice: &Choice) -> bool {
        *choice == Choice::Release
    }
}
