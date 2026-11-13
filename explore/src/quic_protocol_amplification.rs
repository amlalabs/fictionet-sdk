//! Whole-segment reservations used by the production transmit loop.
//!
//! The path's actual credit and the transmit loop's actual batch are the key.
//! The peer may supply any cumulative receipt up to four units, validate its
//! address, request any next segment up to four units, shrink a reservation,
//! and transmit any positive amount within the batch. Sent totals stop at
//! twenty-four units, matching the finite domain of the replaced model.

use quinn_proto::amplification::{Batch, Credit};

use crate::{Model, StateKey};

pub struct Amplification;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Choice {
    Receive(u64),
    Reserve(usize),
    Clip(usize),
    Transmit(usize),
    Validate,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq, Hash)]
pub enum Violation {
    WithinCredit,
    Refines,
    RefusalChangedState,
}

pub struct State {
    credit: Credit,
    batch: Batch,
    now: u64,
    violation: Option<Violation>,
}

#[derive(Clone, Debug, Eq, PartialEq, Hash)]
pub struct Key {
    credit: Credit,
    batch: Batch,
    violation: Option<Violation>,
}

impl StateKey for State {
    type Key = Key;
    type Clock = u64;

    fn key(&self) -> Key {
        Key {
            credit: self.credit.clone(),
            batch: self.batch.clone(),
            violation: self.violation,
        }
    }

    fn clock(&self) -> u64 {
        self.now
    }
}

impl Model for Amplification {
    type State = State;
    type Choice = Choice;
    type Violation = Violation;

    fn start(&self) -> State {
        let credit = Credit::default();
        let batch = credit.batch();
        State {
            credit,
            batch,
            now: 0,
            violation: None,
        }
    }

    fn choices(&self, state: &State, out: &mut Vec<Choice>) {
        let pending = state.batch.capacity();
        if pending == 0 {
            for received in state.credit.received() + 1..=4 {
                out.push(Choice::Receive(received - state.credit.received()));
            }
            if !state.credit.validated() {
                out.push(Choice::Validate);
            }
        }
        if pending < 12 {
            out.extend((1..=4).map(Choice::Reserve));
        }
        for size in 1..=pending {
            if state.credit.sent() + size as u64 <= 24 {
                out.push(Choice::Transmit(size));
            }
        }
        out.extend((0..pending).map(Choice::Clip));
    }

    fn apply(&self, state: &mut State, choice: Choice) {
        state.now += 1;
        match choice {
            Choice::Receive(bytes) => {
                let received = state.credit.received();
                state.credit.receive(bytes);
                if state.credit.received() != received + bytes {
                    state.violation = Some(Violation::Refines);
                }
                state.batch = state.credit.batch();
            }
            Choice::Validate => {
                state.credit.validate();
                if !state.credit.validated() {
                    state.violation = Some(Violation::Refines);
                }
                state.batch = state.credit.batch();
            }
            Choice::Reserve(bytes) => {
                let before = state.batch.clone();
                let expected = state.credit.validated()
                    || u128::from(state.credit.sent())
                        + state.batch.capacity() as u128
                        + bytes as u128
                        <= 3 * u128::from(state.credit.received());
                if state.batch.reserve(bytes) != expected
                    || (expected && state.batch.capacity() != before.capacity() + bytes)
                {
                    state.violation = Some(Violation::Refines);
                } else if !expected && state.batch != before {
                    state.violation = Some(Violation::RefusalChangedState);
                }
            }
            Choice::Clip(bytes) => {
                state.batch.clip(bytes);
                if state.batch.capacity() != bytes {
                    state.violation = Some(Violation::Refines);
                }
            }
            Choice::Transmit(bytes) => {
                let before = state.credit.sent();
                let batch = std::mem::replace(&mut state.batch, state.credit.batch());
                state.credit.transmit(batch, bytes);
                if state.credit.sent() != before + bytes as u64 {
                    state.violation = Some(Violation::Refines);
                }
                state.batch = state.credit.batch();
            }
        }
    }

    fn check(&self, state: &State) -> Result<(), Violation> {
        if let Some(violation) = state.violation {
            return Err(violation);
        }
        if !state.credit.validated()
            && u128::from(state.credit.sent()) + state.batch.capacity() as u128
                > 3 * u128::from(state.credit.received())
        {
            return Err(Violation::WithinCredit);
        }
        Ok(())
    }

    fn settled(&self, _: &State) -> bool {
        true
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{Bounds, Verdict, explore};

    #[test]
    fn reservations_include_all_pending_whole_segments() {
        let report = explore(
            &Amplification,
            Bounds {
                states: 10_000,
                depth: 1_000,
            },
        );
        assert!(matches!(report.verdict, Verdict::Holds), "{report}");
    }
}
