//! Fragmentation and handoff on the production version detector alone:
//! every way the peer may cut its first bytes, one byte at a time if it
//! likes, up to the version decision and the handover.
//!
//! [`http2_switch`](crate::http2_switch) runs the whole composition with
//! pieces of the message; this runs the detector under every byte
//! partition.

use std::time::Duration;

<<<<<<< HEAD
use fictionet::stdlib::layer::{Admit, Budget, Chunk, Discard, Env, Handoff, Layer, ScopeSource};
use fictionet::stdlib::layer::{Side, StreamEvent};
=======
use fictionet::stdlib::layer::{
    Admit, Budget, Chunk, Discard, Env, Handoff, Layer, ScopeSource, Side, StreamEvent, Timetable,
};
>>>>>>> main
use fictionet::stdlib::protocols::http2::PREFACE;
use fictionet::stdlib::web::httpd::{
    Body, Detect, DetectControl, DetectKey, Exchange, Handler, Http1, MakeVersion, Reply, Responder,
};
use fictionet::time::Instant;
use fictionet::{Seed, SeededEntropy};

use crate::{Model, StateKey};

/// Factories carry no mutable state. Successors are dropped at handoff:
/// [`http2_switch`](crate::http2_switch) follows the bytes into them.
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
    /// The detector's rule broken, if any.
    pub control: DetectControl,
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
<<<<<<< HEAD
    budget: fictionet_buf::BudgetKey,
    storage: fictionet_buf::StorageKey,
=======
    deadline: Option<Instant>,
    used: usize,
    limit: usize,
>>>>>>> main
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
        let mut storage = fictionet_buf::Exploration::default();
        let budget = storage.budget(&self.budget);
        let detector = self.detector.exploration_key(Instant::ZERO, &mut storage);
        Key {
<<<<<<< HEAD
            detector,
            budget,
            storage: storage.finish(),
=======
            detector: self.detector.exploration_key(),
            deadline: self.timers.get(&()),
            used: self.budget.used(),
            limit: self.budget.limit(),
>>>>>>> main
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
        let mut detector = Detect::with(Duration::from_secs(10), Servers);
        detector.exploration_control(self.control);
        State {
<<<<<<< HEAD
            detector,
=======
            detector: Detect::with(Duration::from_secs(10), Servers),
            timers: Timetable::new(),
>>>>>>> main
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
                let Some(handoff) = state.detector.handover() else {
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
    fn every_fragmentation_preserves_the_handoff_and_broken_rules_do_not() {
        for input in [Input::PriorKnowledge, Input::Http1, Input::Truncated] {
            for control in [
                DetectControl::Correct,
                DetectControl::DropFirstBytes,
                DetectControl::LeaveDecidingByte,
            ] {
                if input == Input::Truncated && control == DetectControl::LeaveDecidingByte {
                    // Nothing decides, so no byte is left behind.
                    continue;
                }
                let model = Detection { input, control };
                let report = explore(
                    &model,
                    Bounds {
                        states: 10_000,
                        depth: 100,
                    },
                );
                println!("{input:?} {control:?}: {report}");
                if control == DetectControl::Correct {
                    assert!(matches!(report.verdict, Verdict::Holds), "{report}");
                } else {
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
