//! One specification per area, with three drivers.
//!
//! A [`Spec`] is a transition system over the real code: where it starts,
//! what its environment may do next, what one choice does, and what must
//! hold after every step. The same spec runs three ways:
//!
//! - as a fuzz target, by [`run`]: each choice decoded from the input's
//!   bytes, with the check after every step. This is what the binary
//!   proofs are about: halting with status 0 on every input proves the
//!   check after every step of every sequence the input can spell.
//! - under the explorer, by the `fv` example of `fictionet-explore`
//!   (`explore/examples/fv.rs`): every choice in every
//!   state, within bounds, through `fictionet_explore::Model`, with
//!   liveness read from the state graph.
//! - under QEMU, by `cargo xtask fv`, the fuzz target built for riscv64.
//!
//! So a property is written once, in [`Spec::check`], and each driver
//! reads it.

use crate::input::Input;

/// Why a property failed: the check's own text in the binaries that are
/// proved, which format nothing at run time, and that text with the values
/// it names under the `reasons` feature, which the explorer and libFuzzer
/// builds turn on.
#[cfg(not(feature = "reasons"))]
pub type Why = &'static str;
/// Why a property failed, formatted with the values it names.
#[cfg(feature = "reasons")]
pub type Why = String;

/// The specification of one area.
pub trait Spec {
    /// The real code's state, with whatever reference model the check
    /// compares it with.
    type State;
    /// One thing the environment may do.
    type Choice: Clone + std::fmt::Debug;
    /// What the explorer compares states by: equal for two states that
    /// behave the same from here on.
    type Key: Clone + Eq + std::hash::Hash + std::fmt::Debug;

    /// A fresh start. The same choices from it reach the same state.
    fn start(&self) -> Self::State;

    /// What the environment may do in `state`, written to `out`, which is
    /// empty. The explorer tries each. Keep it small: the explorer's state
    /// space grows with it.
    fn choices(&self, state: &Self::State, out: &mut Vec<Self::Choice>);

    /// The next choice spelled by the input, or `None` when the input
    /// ends. Every input must decode, and every choice the explorer can
    /// make must be spelled by some input, so that the fuzz target covers
    /// the explorer's space and more.
    fn decode(&self, state: &Self::State, input: &mut Input<'_>) -> Option<Self::Choice>;

    /// Does `choice` to `state`.
    fn apply(&self, state: &mut Self::State, choice: Self::Choice);

    /// The properties that hold in every state, with the reason one fails.
    fn check(&self, state: &Self::State) -> Result<(), Why>;

    /// What must hold at the end of a run, once what was left to do is
    /// done: the fuzz driver calls it when the input ends. The explorer
    /// reads liveness from its state graph instead.
    fn finish(&self, state: &mut Self::State) -> Result<(), Why> {
        let _ = state;
        Ok(())
    }

    /// The state's key, for the explorer.
    fn key(&self, state: &Self::State) -> Self::Key;

    /// The state's clock, for the explorer's check that time moves. A spec
    /// with no clock keeps the default.
    fn clock(&self, state: &Self::State) -> u64 {
        let _ = state;
        0
    }

    /// Whether `state` is an acceptable place to stop.
    fn settled(&self, state: &Self::State) -> bool {
        let _ = state;
        true
    }

    /// What every execution must eventually reach, for the explorer:
    /// `Model::eventually`'s rule in `fictionet_explore`. None by default.
    fn eventually(&self, state: &Self::State) -> bool {
        let _ = state;
        true
    }

    /// What must hold infinitely often on every fair infinite execution
    /// and at the end of every finite one: `Model::recurring`'s rule.
    fn recurring(&self, state: &Self::State) -> bool {
        let _ = state;
        true
    }

    /// The choices of the one weakly fair group: `Model::fair_choice`'s
    /// rule. None by default.
    fn fair_choice(&self, state: &Self::State, choice: &Self::Choice) -> bool {
        let _ = (state, choice);
        false
    }
}

/// Stops the run on a broken property. In the proved build the reason is
/// the panic's payload as it is, with nothing formatted.
fn broken(why: Why) -> ! {
    #[cfg(feature = "reasons")]
    panic!("{why}");
    #[cfg(not(feature = "reasons"))]
    std::panic::panic_any(why)
}

/// The fuzz driver: decodes choices from `data`, applies each, and checks
/// after every one. A broken property panics with its reason.
pub fn run<S: Spec>(spec: &S, data: &[u8]) {
    let mut input = Input::new(data);
    let mut state = spec.start();
    if let Err(why) = spec.check(&state) {
        broken(why);
    }
    while let Some(choice) = spec.decode(&state, &mut input) {
        spec.apply(&mut state, choice);
        if let Err(why) = spec.check(&state) {
            broken(why);
        }
    }
    if let Err(why) = spec.finish(&mut state) {
        broken(why);
    }
}
