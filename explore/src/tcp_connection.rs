//! The TCP connection proc's charges, under every order of what its
//! network does to its segments, of its node's room, and of forks. The lab
//! is fictionet's ([`fictionet::stdlib::network::tcp::exploration`]); this
//! is the explorer's view of it, keyed by its world read relative to its
//! clock.

use fictionet::stdlib::network::tcp::ConnectionMutation;
use fictionet::stdlib::network::tcp::exploration::{Lab, LabState, Move, Net, Part, Violation};
use fictionet::time::Instant;

use crate::world::Snapshot;
use crate::{Model, StateKey};

/// The two sides of one connection, a talker and an echo, with the rule
/// `mutation` takes out of their procs, if any.
pub struct ConnectionCharges {
    /// The rule taken out, for a control.
    pub mutation: Option<ConnectionMutation>,
}

/// One state: the lab's world.
pub struct State(LabState);

impl StateKey for State {
    type Key = Snapshot<Net, Part>;
    type Clock = Instant;

    fn key(&self) -> Snapshot<Net, Part> {
        Snapshot::of(&self.0.world)
    }

    fn clock(&self) -> Instant {
        self.0.world.now()
    }
}

impl ConnectionCharges {
    fn lab(&self) -> Lab {
        Lab {
            mutation: self.mutation,
        }
    }
}

impl Model for ConnectionCharges {
    type State = State;
    type Choice = Move;
    type Violation = Violation;

    fn start(&self) -> State {
        State(self.lab().start())
    }

    fn choices(&self, state: &State, out: &mut Vec<Move>) {
        self.lab().moves(&state.0, out);
    }

    fn apply(&self, state: &mut State, choice: Move) {
        self.lab().apply(&mut state.0, choice);
    }

    fn check(&self, state: &State) -> Result<(), Violation> {
        self.lab().check(&state.0)
    }

    /// Any state is a place to stop: the sides wait for segments.
    fn settled(&self, _: &State) -> bool {
        true
    }

    fn copy(&self, state: &State) -> Option<State> {
        Some(State(state.0.fork()))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A copy, which the explorer and the audit go on from, steps as the
    /// state replayed from the start, on the first states of the
    /// connection proc's world.
    #[test]
    fn a_copy_steps_as_the_state_it_was_taken_from() {
        let compared = crate::copies_step_alike(&ConnectionCharges { mutation: None }, 2_000)
            .expect("a copy steps apart");
        assert!(compared > 0, "some state was copied");
    }
}
