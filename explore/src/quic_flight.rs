//! Prepared datagrams pass through the production QUIC handoff gate.
//! Completion delivery uses the production datagram port's urgency rule,
//! while the upper receiver grants no ordinary receive credit.

use std::net::SocketAddr;

use fictionet::stdlib::layer::{DatagramEvent, Datagrams, Port};
use fictionet::stdlib::services::quic::{FlightProbe, FlightSnapshot};

use crate::{Model, StateKey};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Adapter {
    Correct,
    ReopenGate,
    BehindReceive,
}

pub struct LayerFlight {
    pub adapter: Adapter,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Choice {
    Prepare,
    Handoff,
    Retire,
    Complete,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Violation {
    OneOutstanding,
    Ownership,
    CompletionUrgent,
}

pub struct State {
    gate: FlightProbe,
    made: u8,
    handed: u8,
    retired: u8,
    completed: u8,
    bad_handoff: bool,
    blocked: bool,
    waited: bool,
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Key {
    gate: FlightSnapshot,
    made: u8,
    handed: u8,
    retired: u8,
    completed: u8,
    bad_handoff: bool,
    blocked: bool,
    waited: bool,
}

impl StateKey for State {
    type Key = Key;
    type Clock = u8;
    fn key(&self) -> Key {
        Key {
            gate: self.gate.snapshot(),
            made: self.made,
            handed: self.handed,
            retired: self.retired,
            completed: self.completed,
            bad_handoff: self.bad_handoff,
            blocked: self.blocked,
            waited: self.waited,
        }
    }
    fn clock(&self) -> u8 {
        0
    }
}

impl Model for LayerFlight {
    type State = State;
    type Choice = Choice;
    type Violation = Violation;

    fn start(&self) -> State {
        State {
            gate: FlightProbe::default(),
            made: 0,
            handed: 0,
            retired: 0,
            completed: 0,
            bad_handoff: false,
            blocked: false,
            waited: false,
        }
    }

    fn choices(&self, s: &State, out: &mut Vec<Choice>) {
        let gate = s.gate.snapshot();
        if gate.prepared.is_none() && s.made < 4 {
            out.push(Choice::Prepare);
        }
        if gate.prepared.is_some() && !s.blocked {
            out.push(Choice::Handoff);
        }
        if s.retired < s.handed {
            out.push(Choice::Retire);
        }
        if s.completed < s.retired && !s.waited {
            out.push(Choice::Complete);
        }
    }

    fn apply(&self, s: &mut State, choice: Choice) {
        match choice {
            Choice::Prepare => {
                s.gate.prepare(s.made, "192.0.2.2:4433".parse().unwrap());
                s.made += 1;
                s.blocked = false;
            }
            Choice::Handoff => {
                if self.adapter == Adapter::ReopenGate && s.gate.snapshot().outstanding {
                    // A wrong carrier returns ownership before retirement,
                    // reopening the gate for another prepared datagram.
                    s.gate.complete(1).unwrap();
                }
                let before = s.gate.snapshot();
                if let Some(datagram) = s.gate.take() {
                    s.bad_handoff |=
                        datagram.payload() != [s.handed] || !datagram.wants_completion();
                    s.handed += 1;
                } else {
                    s.bad_handoff |= !before.outstanding || s.gate.snapshot() != before;
                    s.blocked = true;
                }
            }
            Choice::Retire => {
                s.retired += 1;
            }
            Choice::Complete => {
                let completion = DatagramEvent::Sent(1);
                if self.adapter != Adapter::BehindReceive
                    && Datagrams::<SocketAddr>::urgent(&completion)
                {
                    s.gate.complete(1).unwrap();
                    s.completed += 1;
                    s.blocked = false;
                } else {
                    s.waited = true;
                }
            }
        }
    }

    fn check(&self, s: &State) -> Result<(), Violation> {
        if s.handed - s.completed > 1 {
            return Err(Violation::OneOutstanding);
        }
        if s.bad_handoff
            || s.completed > s.retired
            || s.retired > s.handed
            || s.made != s.handed + u8::from(s.gate.snapshot().prepared.is_some())
        {
            return Err(Violation::Ownership);
        }
        if !Datagrams::<SocketAddr>::urgent(&DatagramEvent::Sent(1)) {
            return Err(Violation::CompletionUrgent);
        }
        Ok(())
    }

    fn settled(&self, s: &State) -> bool {
        s.handed == s.completed
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{Bounds, Verdict, explore};

    #[test]
    fn one_flight_keeps_ownership_until_urgent_completion() {
        for adapter in [
            Adapter::Correct,
            Adapter::ReopenGate,
            Adapter::BehindReceive,
        ] {
            let report = explore(
                &LayerFlight { adapter },
                Bounds {
                    states: 10_000,
                    depth: 100,
                },
            );
            assert!(
                match adapter {
                    Adapter::Correct => matches!(report.verdict, Verdict::Holds),
                    Adapter::ReopenGate => matches!(
                        report.verdict,
                        Verdict::Violated {
                            violation: Violation::OneOutstanding,
                            ..
                        }
                    ),
                    Adapter::BehindReceive => matches!(report.verdict, Verdict::Deadlock { .. }),
                },
                "{adapter:?}: {report}"
            );
        }
    }
}
