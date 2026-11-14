//! Fragmentation and handoff on the production version detector.
//!
//! This covers the detector's part of the switch contract. It does not
//! claim to cover HTTP/1 upgrade staging or either successor's parsing.

use std::time::Duration;

use fictionet::stdlib::layer::{
    Admit, Budget, Chunk, Discard, Env, Handoff, Layer, ScopeSource, Side, StreamEvent, Timetable,
};
use fictionet::stdlib::protocols::http2::PREFACE;
use fictionet::stdlib::web::httpd::{
    Body, Detect, DetectKey, Exchange, Handler, Http1, MakeVersion, Reply, Responder,
};
use fictionet::time::Instant;
use fictionet::{Seed, SeededEntropy};

use crate::{Model, StateKey};

/// Factories carry no mutable state. Successors are dropped at handoff:
/// their parsing is outside this exploration's claim.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Servers;

struct Empty;

impl Handler for Empty {
    fn call(&self, _: fictionet::stdlib::web::Request, _: &mut Exchange<'_>) -> Reply {
        Reply::Now(fictionet::stdlib::web::Response::new(Body::empty()))
    }
}

impl MakeVersion for Servers {
    fn http1(
        self,
    ) -> fictionet::stdlib::layer::Switch<Http1, fictionet::stdlib::web::httpd::Upgraded> {
        Http1::new(Empty).upgradable()
    }

    fn http2(self) -> fictionet::stdlib::web::httpd::Http2Server {
        Responder::new(Empty).http2(&ScopeSource::default())
    }
}

/// The peer's first bytes, including a mismatch after a shared prefix.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Input {
    PriorKnowledge,
    Http1,
    Truncated,
}

impl Input {
    fn bytes(self) -> Vec<u8> {
        match self {
            Self::PriorKnowledge => [PREFACE.as_slice(), b"following bytes"].concat(),
            Self::Http1 => b"PRI / HTTP/1.1\r\n".to_vec(),
            Self::Truncated => PREFACE[..3].to_vec(),
        }
    }

    fn deciding(self) -> usize {
        match self {
            Self::PriorKnowledge => PREFACE.len(),
            Self::Http1 => 5,
            Self::Truncated => usize::MAX,
        }
    }
}

/// Wrong adapters use the same returned admission and handoff values.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Adapter {
    Correct,
    DropsPrefix,
    RepeatsDecidingByte,
}

impl Adapter {
    fn handover(
        self,
        detector: &mut Detect<Servers>,
    ) -> Option<
        fictionet::stdlib::layer::Handover<
            fictionet::stdlib::web::httpd::Versions,
            fictionet::stdlib::layer::ByteStream,
            fictionet::stdlib::layer::Top,
        >,
    > {
        let mut handoff = detector.handover()?;
        if self == Self::DropsPrefix {
            handoff
                .below
                .retain(|event| !matches!(event, StreamEvent::Data(_)));
        }
        Some(handoff)
    }
}

/// Bytes cannot disappear or appear at the handoff boundary.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Property {
    ConservesInput,
    SelectsVersion,
    EndLast,
    Completes,
}

/// The peer's delivery sizes range over every remaining prefix.
pub struct Detection {
    pub input: Input,
    pub adapter: Adapter,
}

pub struct State {
    detector: Detect<Servers>,
    /// The detector's timers, which a driver would keep.
    timers: Timetable<()>,
    budget: Budget,
    sent: usize,
    remaining: Vec<u8>,
    peer_ended: bool,
    handed: bool,
    violation: Option<Property>,
}

/// Every detector field, its armed deadline, its budget, and every piece
/// held by the peer. The clock never moves, so the deadline is its time.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Key {
    detector: DetectKey<Servers>,
    deadline: Option<Instant>,
    used: usize,
    limit: usize,
    sent: usize,
    remaining: Vec<u8>,
    peer_ended: bool,
    handed: bool,
    violation: Option<Property>,
}

impl StateKey for State {
    type Key = Key;
    type Clock = u8;

    fn key(&self) -> Key {
        Key {
            detector: self.detector.exploration_key(),
            deadline: self.timers.get(&()),
            used: self.budget.used(),
            limit: self.budget.limit(),
            sent: self.sent,
            remaining: self.remaining.clone(),
            peer_ended: self.peer_ended,
            handed: self.handed,
            violation: self.violation,
        }
    }

    fn clock(&self) -> u8 {
        0
    }
}

#[derive(Clone, Copy, Debug)]
pub enum Choice {
    Send(usize),
    End,
    Handoff,
}

impl Model for Detection {
    type State = State;
    type Choice = Choice;
    type Violation = Property;

    fn start(&self) -> State {
        State {
            detector: Detect::with(Duration::from_secs(10), Servers),
            timers: Timetable::new(),
            budget: Budget::unlimited(),
            sent: 0,
            remaining: Vec::new(),
            peer_ended: false,
            handed: false,
            violation: None,
        }
    }

    fn choices(&self, state: &State, out: &mut Vec<Choice>) {
        if state.handed {
            return;
        }
        if state.sent >= self.input.deciding() || state.peer_ended {
            out.push(Choice::Handoff);
        } else if state.sent == self.input.bytes().len() {
            out.push(Choice::End);
        } else {
            out.extend((1..=self.input.bytes().len() - state.sent).map(Choice::Send));
        }
    }

    fn apply(&self, state: &mut State, choice: Choice) {
        let entropy = SeededEntropy::new(Seed::from_u64(0));
        let mut discard = Discard;
        let mut env = Env::new(
            Instant::ZERO,
            &entropy,
            &state.budget,
            &mut discard,
            &mut state.timers,
        );
        match choice {
            Choice::Send(n) => {
                let input = self.input.bytes();
                let bytes = input[state.sent..state.sent + n].to_vec();
                state.sent += n;
                match state
                    .detector
                    .on_event(&mut env, StreamEvent::Data(Chunk::unpaid(bytes)))
                    .unwrap()
                {
                    Admit::Taken => {}
                    Admit::Partial(StreamEvent::Data(rest)) => state.remaining = rest.to_vec(),
                    _ => state.violation = Some(Property::Completes),
                }
                if self.adapter == Adapter::RepeatsDecidingByte
                    && state.sent >= self.input.deciding()
                {
                    state.remaining.insert(0, input[self.input.deciding() - 1]);
                }
            }
            Choice::End => {
                state.peer_ended = true;
                if !matches!(
                    state
                        .detector
                        .on_event(&mut env, StreamEvent::Ended)
                        .unwrap(),
                    Admit::Taken
                ) {
                    state.violation = Some(Property::Completes);
                }
            }
            Choice::Handoff => {
                state.handed = true;
                let Some(handoff) = self.adapter.handover(&mut state.detector) else {
                    state.violation = Some(Property::Completes);
                    return;
                };
                if matches!(handoff.next, Side::Upper(_)) != (self.input == Input::PriorKnowledge) {
                    state.violation = Some(Property::SelectsVersion);
                    return;
                }
                let mut bytes = Vec::new();
                let mut ended = false;
                for event in handoff.below {
                    match event {
                        StreamEvent::Data(data) => {
                            if ended {
                                state.violation = Some(Property::EndLast);
                                return;
                            }
                            bytes.extend_from_slice(&data);
                        }
                        StreamEvent::Ended => ended = true,
                        _ => {
                            state.violation = Some(Property::ConservesInput);
                            return;
                        }
                    }
                }
                bytes.extend_from_slice(&state.remaining);
                if bytes != self.input.bytes()[..state.sent] {
                    state.violation = Some(Property::ConservesInput);
                } else if ended != state.peer_ended {
                    state.violation = Some(Property::EndLast);
                }
            }
        }
    }

    fn check(&self, state: &State) -> Result<(), Property> {
        state.violation.map_or(Ok(()), Err)
    }

    fn settled(&self, state: &State) -> bool {
        state.handed
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{Bounds, Verdict, explore, replay};

    #[test]
    fn every_fragmentation_preserves_the_handoff_and_wrong_adapters_do_not() {
        for input in [Input::PriorKnowledge, Input::Http1, Input::Truncated] {
            for adapter in [
                Adapter::Correct,
                Adapter::DropsPrefix,
                Adapter::RepeatsDecidingByte,
            ] {
                if input == Input::Truncated && adapter == Adapter::RepeatsDecidingByte {
                    continue;
                }
                let model = Detection { input, adapter };
                let report = explore(
                    &model,
                    Bounds {
                        states: 10_000,
                        depth: 100,
                    },
                );
                match adapter {
                    Adapter::Correct => {
                        assert!(matches!(report.verdict, Verdict::Holds), "{report}")
                    }
                    _ => {
                        let Verdict::Violated { path, violation } = &report.verdict else {
                            panic!("{report}");
                        };
                        assert_eq!(*violation, Property::ConservesInput, "{report}");
                        assert_eq!(
                            model.check(&replay(&model, path)),
                            Err(Property::ConservesInput)
                        );
                    }
                }
            }
        }
    }
}
