//! Specifications for the world step trial: the step guarantee, the wake
//! request contract and the ordering of `Instant`. The contracts that use
//! them sit on `World::step` in `src/world/mod.rs` and `Env::wake_at` in
//! `src/world/env.rs`. `verification/verus/world.md` says how far
//! it reaches.

use vstd::prelude::*;

use super::World;
use super::env::NotAfterNow;
use crate::time::Instant;

verus! {
    /// `Poll` as the world's proofs see it: its two variants, `Ready` with
    /// a value and `Pending`, as vstd states `Option` and `Result`. A step
    /// returns one, and `World::step_one` matches on it. Nothing about
    /// `Poll`'s methods is stated: the world's code matches on it and
    /// calls none of them.
    #[verifier::external_type_specification]
    #[verifier::accept_recursive_types(T)]
    pub struct ExPoll<T>(std::task::Poll<T>);

    impl<S, P> World<S, P> {
        /// What every call on the world keeps.
        pub open(super) spec fn kept(&self) -> bool {
            self.core.procs.paired()
        }

        /// When the world next has work, as `deadline` gives it: now if a
        /// proc is ready, otherwise the earliest wake time.
        pub open(super) spec fn deadline_spec(&self) -> Option<Instant> {
            if self.core.ready@.len() > 0 {
                Some(self.core.now)
            } else {
                self.core.first_wake_spec()
            }
        }
    }

    /// A settled step leaves no ready proc and no due deadline.
    pub open(super) spec fn step_guarantee<S, P>(world: &World<S, P>, now: Instant) -> bool {
        world.core.ready@.len() == 0 && match world.deadline_spec() {
            None => true,
            Some(at) => at.at() > now.at(),
        }
    }

    /// Two instants at the same time are the same instant.
    pub(super) proof fn instants_equal()
        ensures forall|a: Instant, b: Instant| #[trigger] a.at() == #[trigger] b.at() ==> a == b,
    {
        Instant::ordered();
        reveal(vstd::laws_eq::obeys_concrete_eq);
        assert forall|a: Instant, b: Instant| #[trigger] a.at() == #[trigger] b.at() implies a == b by {
            assert(vstd::std_specs::cmp::PartialEqSpec::eq_spec(&a, &b));
        }
    }

    /// A refused wake keeps the current wake; acceptance keeps the earliest.
    pub open(super) spec fn wake_request(
        now: Instant,
        before: Option<Instant>,
        at: Instant,
        after: Option<Instant>,
        result: Result<(), NotAfterNow>,
    ) -> bool {
        result.is_ok() == (at.at() > now.at())
            && after == if at.at() <= now.at() {
                before
            } else {
                match before {
                    None => Some(at),
                    Some(earlier) => Some(if earlier.at() < at.at() { earlier } else { at }),
                }
            }
            && match result {
                Ok(()) => true,
                Err(error) => error.at == at && error.now == now,
            }
    }
}
