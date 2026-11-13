//! The real `Children` (`stdlib::layer::children`) over a mux, with tiny
//! scripted children, a mux that grants credit and resets, and work run by
//! a runtime: the connection of `explore/src/children.rs`. The input
//! chooses one of the exploration's eleven setups, then each move of the
//! mux, the children, the runtime and the budget.
//!
//! The properties are the exploration's (`fictionet_explore::children`),
//! which replaced the `layer` area's `Children` TLA+ model: among them a
//! result never reaches a later child in the same slot
//! (`NoStaleDelivery`), commands and events stay within the credit given
//! (`CommandCredit`, `EventCredit`), a cancelled job is never polled
//! (`NoCancelledPoll`), jobs stay bounded (`BoundedJobs`), and commands go
//! when there is credit and room (`CommandsGo`).

use fictionet_explore::Model as _;
use fictionet_explore::children::{self, ChildrenOverMux, Setup};

use crate::explored::{Run, pick};
use crate::input::Input;
use crate::seed::Seed;
use crate::spec::Spec;

/// The most moves one input makes.
const STEPS: usize = 64;

/// A run of one setup, once the input chose it.
pub struct State {
    setup: Option<(ChildrenOverMux, Run<children::Connection>)>,
}

#[derive(Clone, Debug)]
pub enum Choice {
    /// The setup the run explores.
    Setup(usize),
    /// A move in it.
    Move(children::Choice),
}

/// The specification.
pub struct ChildrenSpec;

impl Spec for ChildrenSpec {
    type State = State;
    type Choice = Choice;
    type Key = Option<(usize, children::Key)>;

    fn start(&self) -> State {
        State { setup: None }
    }

    fn choices(&self, state: &State, out: &mut Vec<Choice>) {
        match &state.setup {
            None => out.extend((0..Setup::ALL.len()).map(Choice::Setup)),
            Some((model, run)) if run.steps < STEPS => {
                let mut moves = Vec::new();
                model.choices(&run.state, &mut moves);
                out.extend(moves.into_iter().map(Choice::Move));
            }
            Some(_) => {}
        }
    }

    fn decode(&self, state: &State, input: &mut Input<'_>) -> Option<Choice> {
        match &state.setup {
            None if input.is_empty() => None,
            None => Some(Choice::Setup(input.below(Setup::ALL.len()))),
            Some((model, run)) => pick(model, run, STEPS, input).map(Choice::Move),
        }
    }

    fn apply(&self, state: &mut State, choice: Choice) {
        match choice {
            Choice::Setup(at) => {
                let model = ChildrenOverMux::holds(Setup::ALL[at]);
                let run = Run {
                    state: model.start(),
                    steps: 0,
                };
                state.setup = Some((model, run));
            }
            Choice::Move(choice) => {
                if let Some((model, run)) = &mut state.setup {
                    run.steps += 1;
                    model.apply(&mut run.state, choice);
                }
            }
        }
    }

    // The exploration's properties. Each record below breaks the one it
    // names.
    //
    // CommandCredit, a command sent with no credit taken for it:
    // mutant: src/stdlib/layer/children.rs:1227 `kid.credit -= prefix.credit();` -> `kid.credit -= 0;`
    // input: seed-6
    // EventCredit, more credit given back than the events taken cost:
    // mutant: src/stdlib/layer/children.rs:1186 `kid.owed += cost;` -> `kid.owed += cost + 1;`
    // input: seed-1
    // InOrder, the rest of an event put behind the next one:
    // mutant: src/stdlib/layer/children.rs:1194 `kid.inbox.push_front((rest, retained))` -> `kid.inbox.push_back((rest, retained))`
    // input: seed-6
    fn check(&self, state: &State) -> Result<(), String> {
        match &state.setup {
            Some((model, run)) => model.check(&run.state).map_err(|v| format!("{v:?}")),
            None => Ok(()),
        }
    }

    fn key(&self, state: &State) -> Self::Key {
        use fictionet_explore::StateKey as _;
        state.setup.as_ref().map(|(model, run)| {
            let at = Setup::ALL
                .iter()
                .position(|s| *s == model.setup)
                .expect("one of the setups");
            (at, run.state.key())
        })
    }

    fn clock(&self, state: &State) -> u64 {
        use crate::explored::Ticks as _;
        use fictionet_explore::StateKey as _;
        state
            .setup
            .as_ref()
            .map_or(0, |(_, run)| run.state.clock().ticks())
    }

    fn settled(&self, state: &State) -> bool {
        state
            .setup
            .as_ref()
            .is_none_or(|(model, run)| model.settled(&run.state))
    }
}

/// Inputs that reach every check: one per setup, each move the choice at
/// its index among those offered.
pub fn seeds() -> Vec<Vec<u8>> {
    let mut seeds = vec![Vec::new()];
    for setup in 0..Setup::ALL.len() as u16 {
        let mut s = Seed::new();
        s.u16(setup);
        for step in 0..48u16 {
            s.u16(step.wrapping_mul(5).wrapping_add(setup));
        }
        seeds.push(s.take());
    }
    seeds
}

pub fn run(data: &[u8]) {
    crate::spec::run(&ChildrenSpec, data);
}
