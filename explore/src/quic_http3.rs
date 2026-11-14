//! Bounded calls to the production HTTP/3 uniqueness and completion guards.
//!
//! These checks cover two properties of the critical stream model. Closing
//! critical streams and connection storage admission still need whole layer
//! exploration, so that model remains in place.

use crate::{Model, StateKey};
use fictionet::stdlib::web::httpd::http3_explore::{Completion, Kind, Streams};

/// A transport adapter's handling of completions and critical stream identity.
#[derive(Clone, Copy, Debug)]
pub enum Adapter {
    /// Preserve the connection's guard and forward the actual completion.
    Production,
    /// A wrong caller discards critical stream identity between admissions.
    ForgetStreams,
    /// A wrong transport reports more bytes than the guard accepted.
    Overcomplete,
}

/// Every ordering of four admissions and completion reports.
pub struct Guards {
    /// The adapter used by the caller.
    pub adapter: Adapter,
}

/// Complete production guard state and the observer's accounting.
pub struct State {
    streams: Streams,
    completion: Completion,
    calls: u8,
    accepted: [u8; 3],
    completed: u64,
}

/// The state held by both production guards and their caller.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Key {
    streams: [bool; 3],
    flight: u64,
    calls: u8,
    accepted: [u8; 3],
    completed: u64,
}

impl StateKey for State {
    type Key = Key;
    type Clock = u8;

    fn key(&self) -> Key {
        Key {
            streams: self.streams.key(),
            flight: self.completion.key(),
            calls: self.calls,
            accepted: self.accepted,
            completed: self.completed,
        }
    }

    fn clock(&self) -> u8 {
        0
    }
}

/// An arbitrary critical stream opening or lower transport completion.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Choice {
    /// Open one of the three critical stream kinds.
    Open(Kind),
    /// Report a byte count, including counts larger than the flight.
    Complete(u64),
}

/// The property rejected by the checker.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Violation {
    /// At most one stream of each critical kind may be accepted.
    OneOfEach,
    /// Completed bytes must belong to the outstanding flight.
    CompletionOwned,
}

impl Model for Guards {
    type State = State;
    type Choice = Choice;
    type Violation = Violation;

    fn start(&self) -> State {
        State {
            streams: Streams::default(),
            completion: Completion::new(2),
            calls: 0,
            accepted: [0; 3],
            completed: 0,
        }
    }

    fn choices(&self, state: &State, out: &mut Vec<Choice>) {
        if state.calls == 4 {
            return;
        }
        out.extend([Kind::Control, Kind::Encoder, Kind::Decoder].map(Choice::Open));
        out.extend((0..=3).map(Choice::Complete));
    }

    fn apply(&self, state: &mut State, choice: Choice) {
        state.calls += 1;
        match choice {
            Choice::Open(kind) => {
                if matches!(self.adapter, Adapter::ForgetStreams) {
                    state.streams = Streams::default();
                }
                if state.streams.accept(kind) == Ok(true) {
                    let index = match kind {
                        Kind::Control => 0,
                        Kind::Encoder => 1,
                        Kind::Decoder => 2,
                    };
                    state.accepted[index] += 1;
                }
            }
            Choice::Complete(bytes) => {
                let reported = match self.adapter {
                    Adapter::Overcomplete => bytes.min(state.completion.key()),
                    _ => bytes,
                };
                if state.completion.complete(reported).is_some() {
                    state.completed += bytes;
                }
            }
        }
    }

    fn check(&self, state: &State) -> Result<(), Violation> {
        if state.accepted.iter().any(|&count| count > 1) {
            return Err(Violation::OneOfEach);
        }
        if state.completed + state.completion.key() != 2 {
            return Err(Violation::CompletionOwned);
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
    use crate::{Bounds, Verdict, explore, replay};

    #[test]
    fn production_guards_hold_and_wrong_callers_break_the_named_properties() {
        for (adapter, expected) in [
            (Adapter::Production, None),
            (Adapter::ForgetStreams, Some(Violation::OneOfEach)),
            (Adapter::Overcomplete, Some(Violation::CompletionOwned)),
        ] {
            let model = Guards { adapter };
            let report = explore(
                &model,
                Bounds {
                    states: 10_000,
                    depth: 8,
                },
            );
            match (report.verdict, expected) {
                (Verdict::Holds, None) => (),
                (Verdict::Violated { path, violation }, Some(expected)) => {
                    assert_eq!(violation, expected);
                    assert_eq!(model.check(&replay(&model, &path)), Err(expected));
                }
                (verdict, _) => panic!("unexpected verdict: {verdict:?}"),
            }
        }
    }
}
