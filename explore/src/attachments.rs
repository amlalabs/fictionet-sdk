//! Native sandbox filters in the production fabric. Keys retain the complete
//! owner path, including steps, so the private routing and retirement state
//! is never collapsed into an incomplete observation.

use crate::{Model, StateKey};
use fictionet::stdlib::world::net::attachment_exploration::{Control, Lab, Move, Violation};

pub struct Attachments(pub Control);
pub struct State {
    lab: Lab,
    path: Vec<Move>,
}
impl StateKey for State {
    type Key = Vec<Move>;
    type Clock = ();
    fn key(&self) -> Self::Key {
        self.path.clone()
    }
    fn clock(&self) {}
}
impl Model for Attachments {
    type State = State;
    type Choice = Move;
    type Violation = Violation;
    fn start(&self) -> State {
        State {
            lab: Lab::new(self.0),
            path: Vec::new(),
        }
    }
    fn choices(&self, state: &State, out: &mut Vec<Move>) {
        state.lab.moves(out);
    }
    fn apply(&self, state: &mut State, next: Move) {
        state.path.push(next);
        state.lab.apply(next);
    }
    fn check(&self, state: &State) -> Result<(), Violation> {
        state.lab.check()
    }
    fn settled(&self, state: &State) -> bool {
        state.lab.settled()
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{Bounds, Verdict, explore};

    #[test]
    fn actual_filters_conserve_packets_and_retire_their_attachments() {
        let report = explore(
            &Attachments(Control::Correct),
            Bounds {
                states: 1_000_000,
                depth: 32,
            },
        );
        assert!(matches!(report.verdict, Verdict::Holds), "{report}");
    }

    #[test]
    fn wrong_attachment_holders_break_the_account_and_attribution() {
        for (control, expected) in [(Control::LosesPacket, Violation::Conservation),
            (Control::ForgetsSender, Violation::Attribution)] {
            let model = Attachments(control);
            let report = explore(&model, Bounds { states: 1_000_000, depth: 32 });
            let Verdict::Violated { path, violation } = &report.verdict else {
                panic!("{control:?}: {report}");
            };
            assert_eq!(*violation, expected);
            assert_eq!(model.check(&crate::replay(&model, path)), Err(expected));
        }
    }
}
