//! Deferred application construction through the production secure layer.
//!
//! The environment replaces negotiation through its public trait and schedules
//! early bytes, completion, failure and application backpressure independently.
//! Each harness call drains runnable work. Terminal checks therefore establish
//! bounded progress after backpressure is released, not unbounded fairness.

use crate::{Model, StateKey};
use fictionet::Seed;
use fictionet::stdlib::layer::{
    Admit, ByteStream, Env, Harness, Layer, Side, StreamCommand, StreamEvent, Top,
};
use fictionet::stdlib::services::tls::{Handshake, Negotiation, Secure};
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
    Finish,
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

/// A live production stack and its environment observations.
pub struct State {
    harness: Harness<Stack>,
    seen: Arc<Mutex<Seen>>,
    history: Vec<Choice>,
    input: Vec<u8>,
    control: Option<Control>,
    finished: bool,
}

/// Replay preserves the full schedule and independently observed behavior.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Key {
    history: Vec<Choice>,
    seen: Seen,
    unread: usize,
}

impl StateKey for State {
    type Key = Key;
    type Clock = u8;
    fn key(&self) -> Key {
        Key {
            history: self.history.clone(),
            seen: self.seen.lock().unwrap().clone(),
            unread: self.harness.unread(),
        }
    }
    fn clock(&self) -> u8 {
        0
    }
}

/// Two distinct chunks, one establishment, optional failure and one control.
pub struct Contract {
    pub adapter: Adapter,
}

impl Model for Contract {
    type State = State;
    type Choice = Choice;
    type Violation = Violation;

    fn start(&self) -> State {
        let seen = Arc::new(Mutex::new(Seen::default()));
        let factory_seen = seen.clone();
        let adapter = self.adapter;
        let factory: Factory = Box::new(move |tls| {
            {
                let mut seen = factory_seen.lock().unwrap();
                seen.early_build |= !matches!(seen.phase, Phase::Established(_));
            }
            let negotiated = match tls.handshake() {
                Handshake::Established { alpn, .. } => Phase::Established(alpn.is_some()),
                Handshake::Pending => Phase::Pending,
                Handshake::Failed => Phase::Failed,
            };
            factory_seen
                .lock()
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
            Some(Application {
                seen: factory_seen,
                adapter,
            })
        });
        let transport = Transport {
            phase: Phase::Pending,
            established: None,
            events: VecDeque::new(),
            adapter,
        };
        State {
            harness: Harness::new(Seed::from_u64(17), Secure::new(transport, factory)),
            seen,
            history: Vec::new(),
            input: Vec::new(),
            control: None,
            finished: false,
        }
    }

    fn choices(&self, state: &State, out: &mut Vec<Choice>) {
        if state.finished {
            return;
        }
        let seen = state.seen.lock().unwrap();
        if state.input.len() < 4 && seen.phase != Phase::Failed {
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
        if !seen.ready {
            out.push(Choice::Release);
        }
        if !seen.builds.is_empty() && state.control.is_none() {
            out.extend([Control::Ended, Control::Reset, Control::Written].map(Choice::Control));
        }
        if seen.ready
            && seen.phase != Phase::Pending
            && (state.input.len() == 4 || seen.phase == Phase::Failed)
            && (seen.builds.is_empty() || state.control.is_some())
        {
            out.push(Choice::Finish);
        }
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
            Choice::Finish => {
                state.harness.settle().unwrap();
                state.finished = true;
            }
        }
        state.history.push(choice);
    }

    fn check(&self, state: &State) -> Result<(), Violation> {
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
        if let Some(actual) = seen.builds.first() {
            let expected = state.history.iter().find_map(|c| match c {
                Choice::Establish(p) => Some(Phase::Established(*p)),
                _ => None,
            });
            if Some(*actual) != expected {
                return Err(Violation::NegotiatedValue);
            }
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
        if state.finished {
            if matches!(seen.phase, Phase::Established(_)) {
                if seen.builds.len() != 1 {
                    return Err(Violation::FactoryProgress);
                }
                if seen.received != state.input {
                    return Err(Violation::Progress);
                }
            }
            if let Some(control) = state.control
                && seen.controls != [control]
            {
                return Err(Violation::ControlProgress);
            }
        }
        Ok(())
    }
    fn settled(&self, state: &State) -> bool {
        state.finished
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{Bounds, Verdict, explore};

    #[test]
    fn secure_defers_and_drains_under_every_schedule() {
        let report = explore(
            &Contract {
                adapter: Adapter::Correct,
            },
            Bounds {
                states: 100_000,
                depth: 12,
            },
        );
        assert!(matches!(report.verdict, Verdict::Holds), "{report}");
    }

    #[test]
    fn wrong_public_components_break_their_contracts() {
        for (adapter, expected) in [
            (Adapter::ReverseBytes, Violation::InOrder),
            (Adapter::DuplicateData, Violation::ExactlyOnce),
            (Adapter::PrematureEstablished, Violation::Deferred),
            (
                Adapter::ConcealFailure,
                Violation::NoPlaintextOutsideEstablished,
            ),
            (Adapter::ConcealEstablishment, Violation::FactoryProgress),
            (Adapter::DropData, Violation::Progress),
            (Adapter::WrongProtocol, Violation::NegotiatedValue),
            (Adapter::DropControl, Violation::ControlProgress),
        ] {
            let report = explore(
                &Contract { adapter },
                Bounds {
                    states: 100_000,
                    depth: 12,
                },
            );
            assert!(
                matches!(report.verdict, Verdict::Violated { ref violation, .. } if *violation == expected),
                "{report}"
            );
        }
    }
}
