//! The UDP socket proc's charges, under every order of what its network
//! does to its datagrams, of its node's room, and of forks. The lab is
//! fictionet's ([`fictionet::stdlib::network::udp::exploration`]); this is
//! the explorer's view of it, keyed by its world read relative to its
//! clock.

use fictionet::stdlib::network::udp::SocketMutation;
use fictionet::stdlib::network::udp::exploration::{
    Case, Lab, LabState, Move, Net, Part, Violation,
};
use fictionet::time::Instant;

use crate::world::Snapshot;
use crate::{Model, StateKey};

/// Two socket procs, a talker and an echo, with the rule `mutation` takes
/// out of them, if any.
pub struct SocketCharges {
    /// The rule taken out, for a control.
    pub mutation: Option<SocketMutation>,
    /// The production traffic or scheduling boundary.
    pub case: Case,
}

/// One state: the lab's world.
pub struct State(LabState);

impl StateKey for State {
    type Key = (Snapshot<Net, Part>, Option<Violation>);
    type Clock = Instant;

    fn key(&self) -> Self::Key {
        (Snapshot::of(&self.0.world), self.0.scheduling_fault())
    }

    fn clock(&self) -> Instant {
        self.0.world.now()
    }
}

impl SocketCharges {
    fn lab(&self) -> Lab {
        Lab {
            mutation: self.mutation,
            case: self.case,
        }
    }
}

impl Model for SocketCharges {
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

    /// Any state is a place to stop: the sockets wait for datagrams.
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
    /// state replayed from the start, on the first states of the socket
    /// proc's world.
    #[test]
    fn a_copy_steps_as_the_state_it_was_taken_from() {
        let compared = crate::copies_step_alike(
            &SocketCharges {
                mutation: None,
                case: Case::Traffic,
            },
            2_000,
        )
        .expect("a copy steps apart");
        assert!(compared > 0, "some state was copied");
    }

    #[test]
    fn real_socket_timer_controls_find_the_missing_scheduling_rules() {
        use crate::{Bounds, Verdict, explore};
        for (case, mutation, expected) in [
            (Case::WaitingTimer, SocketMutation::WakePast, Violation::PastWake),
            (Case::BrokenTimer, SocketMutation::RetryBroken, Violation::BusyWhenBroken),
        ] {
            let bounds = Bounds { states: 10_000, depth: 32 };
            let baseline = SocketCharges { mutation: None, case };
            let report = explore(&baseline, bounds);
            assert!(matches!(report.verdict, Verdict::Holds), "{case:?}: {report}");
            let model = SocketCharges { mutation: Some(mutation), case };
            let report = explore(&model, bounds);
            let Verdict::Violated { path, violation } = &report.verdict else {
                panic!("{case:?}: {report}");
            };
            assert_eq!(*violation, expected);
            assert_eq!(model.check(&crate::replay(&model, path)), Err(expected));
        }
    }
}
