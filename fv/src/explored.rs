//! A model of `fictionet-explore` as a [`Spec`]: the explorations that
//! replaced the TLA+ models drive the real code with scripted parts and
//! check its properties on every state, and the same model, under the fuzz
//! driver, is driven by the input. Each step of the input picks one of the
//! choices the model offers in the state it is in, so the input spells
//! exactly the explorer's runs, of any length up to a bound.

use fictionet_explore::{Model, StateKey};

use crate::input::Input;
use crate::spec::Spec;

/// A model's clock as the number [`Spec::clock`] reads.
pub trait Ticks {
    fn ticks(self) -> u64;
}

impl Ticks for () {
    fn ticks(self) -> u64 {
        0
    }
}

impl Ticks for fictionet::time::Instant {
    fn ticks(self) -> u64 {
        u64::try_from(self.since_start().as_micros()).unwrap_or(u64::MAX)
    }
}

/// A model run: its state, and the steps taken.
pub struct Run<S> {
    pub state: S,
    pub steps: usize,
}

/// One of `model`'s choices in `state`, as the input picks it: `None` when
/// the input ends, the bound is reached, or the model offers nothing.
pub fn pick<M: Model>(
    model: &M,
    run: &Run<M::State>,
    steps: usize,
    input: &mut Input<'_>,
) -> Option<M::Choice> {
    if input.is_empty() || run.steps >= steps {
        return None;
    }
    let mut choices = Vec::new();
    model.choices(&run.state, &mut choices);
    if choices.is_empty() {
        return None;
    }
    let at = input.below(choices.len());
    Some(choices.swap_remove(at))
}

/// The spec of one model, at most `steps` steps long.
pub struct Explored<M> {
    pub model: M,
    pub steps: usize,
}

impl<M> Spec for Explored<M>
where
    M: Model,
    M::Violation: std::fmt::Debug,
    <M::State as StateKey>::Clock: Ticks,
{
    type State = Run<M::State>;
    type Choice = M::Choice;
    type Key = <M::State as StateKey>::Key;

    fn start(&self) -> Run<M::State> {
        Run {
            state: self.model.start(),
            steps: 0,
        }
    }

    fn choices(&self, run: &Run<M::State>, out: &mut Vec<M::Choice>) {
        if run.steps < self.steps {
            self.model.choices(&run.state, out);
        }
    }

    fn decode(&self, run: &Run<M::State>, input: &mut Input<'_>) -> Option<M::Choice> {
        pick(&self.model, run, self.steps, input)
    }

    fn apply(&self, run: &mut Run<M::State>, choice: M::Choice) {
        run.steps += 1;
        self.model.apply(&mut run.state, choice);
    }

    fn check(&self, run: &Run<M::State>) -> Result<(), String> {
        self.model.check(&run.state).map_err(|v| format!("{v:?}"))
    }

    fn key(&self, run: &Run<M::State>) -> Self::Key {
        run.state.key()
    }

    fn clock(&self, run: &Run<M::State>) -> u64 {
        run.state.clock().ticks()
    }

    fn settled(&self, run: &Run<M::State>) -> bool {
        self.model.settled(&run.state)
    }
}
