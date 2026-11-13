//! The real routing combinators, `Chain`, `Switch` and the `Driver`
//! (`stdlib::layer`), carrying tokens between tiny scripted parts: the
//! stack `Chain<L, Switch<A, B>>` of `explore/src/route.rs`, three tokens
//! sent from below and two from above, where `A` may use tokens, pass them
//! either way and hand over what it holds to `B`, every part takes as much
//! as the room it was given, and an input may close. The input chooses
//! each move of the owner and the parts.
//!
//! The properties are the exploration's (`fictionet_explore::route`),
//! which replaced the `layer` area's routing TLA+ models:
//!
//! * **UpConserved, DownConserved.** Every token sent is in exactly one
//!   place: the owner's queue, a part, the stack between parts, the other
//!   side's output, used by `A`, or dropped by an input that closed; and
//!   what each side has taken, and what each part holds, is in the order
//!   the tokens were sent.
//! * **HandoverOnce.** `A` hands over at most once.
//! * **RunEnds.** A run of the driver ends because nothing moved: with a
//!   handful of tokens, a run that uses its whole allowance of steps is
//!   going round.

use fictionet_explore::route;

use crate::explored::{Explored, Run};
use crate::input::Input;
use crate::seed::Seed;
use crate::spec::Spec;

/// The tokens sent from below and from above, as the exploration sends
/// them, and the most moves one input makes.
const UP: u8 = 3;
const DOWN: u8 = 2;
const STEPS: usize = 64;

type Model = route::Routing<route::Real>;

fn model() -> Explored<Model> {
    Explored {
        model: route::Routing::real(UP, DOWN),
        steps: STEPS,
    }
}

/// The specification.
pub struct Routing;

impl Spec for Routing {
    type State = Run<<Model as fictionet_explore::Model>::State>;
    type Choice = route::Choice;
    type Key = route::Key;

    fn start(&self) -> Self::State {
        model().start()
    }

    fn choices(&self, state: &Self::State, out: &mut Vec<route::Choice>) {
        model().choices(state, out);
    }

    fn decode(&self, state: &Self::State, input: &mut Input<'_>) -> Option<route::Choice> {
        model().decode(state, input)
    }

    fn apply(&self, state: &mut Self::State, choice: route::Choice) {
        model().apply(state, choice);
    }

    // The exploration's properties. Each record below breaks the one it
    // names.
    //
    // UpConserved, a token the switch refuses dropped by the chain:
    // mutant: src/stdlib/layer/chain.rs:108 `*slot = Some(item);` -> `drop(item);`
    // input: seed-1
    // UpConserved, a rest put behind the switch's other leftovers:
    // mutant: src/stdlib/layer/switch.rs:149 `queue.push_front(rest);` -> `queue.push_back(rest);`
    // input: seed-1
    // HandoverOnce, the first part kept after it handed over:
    // mutant: src/stdlib/layer/switch.rs:272 `self.phase = Phase::Then(next);` -> `drop(next);`
    // input: seed-1
    // RunEnds, a refusal counted as a move:
    // mutant: src/stdlib/layer/chain.rs:109 `false` -> `true`
    // input: seed-1
    fn check(&self, state: &Self::State) -> Result<(), String> {
        model().check(state)
    }

    fn key(&self, state: &Self::State) -> route::Key {
        model().key(state)
    }

    fn settled(&self, state: &Self::State) -> bool {
        model().settled(state)
    }
}

/// Inputs that reach every check: each picks the choice at its index
/// among those offered, so a run of one byte value takes the same move
/// in every state.
pub fn seeds() -> Vec<Vec<u8>> {
    let mut seeds = vec![Vec::new()];
    for first in 0..6u16 {
        let mut s = Seed::new();
        for step in 0..40u16 {
            s.u16(first.wrapping_mul(7).wrapping_add(step.wrapping_mul(first + 3)));
        }
        seeds.push(s.take());
    }
    seeds
}

pub fn run(data: &[u8]) {
    crate::spec::run(&Routing, data);
}
