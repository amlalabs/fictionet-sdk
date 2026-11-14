//! The UDP socket proc's charges, under every order of what its network
//! does to its datagrams, of its node's room, and of forks. The lab is
//! fictionet's ([`fictionet::stdlib::network::udp::exploration`]); this is
//! the explorer's view of it, keyed by its world read relative to its
//! clock.

use fictionet::stdlib::network::udp::SocketMutation;
use fictionet::stdlib::network::udp::exploration::{Lab, LabState, Move, Net, Part, Violation};
use fictionet::time::Instant;
use fictionet_buf::Fork;

use crate::world::Snapshot;
use crate::{Model, StateKey};

/// Two socket procs, a talker and an echo, with the rule `mutation` takes
/// out of them, if any.
pub struct SocketCharges {
    /// The rule taken out, for a control.
    pub mutation: Option<SocketMutation>,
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

impl SocketCharges {
    fn lab(&self) -> Lab {
        Lab {
            mutation: self.mutation,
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
        Some(State(LabState {
            world: state.0.world.fork(),
        }))
    }
}
