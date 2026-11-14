//! Verus views of an `Env` for the contracts in `src/world/env.rs` and on
//! `Step` in `src/world/step.rs`: the time of the step and the wake
//! declared so far, which `wake_at`'s contract (`wake_request`, in
//! `world.rs`) is stated over, what the env holds, and where it lands.

use vstd::prelude::*;

use super::{Core, Declared, Env, Fifo, LinkEnd, Misstep, ProcId, SPAWNED};
use crate::time::Instant;

verus! {
    impl<'w, S, P> Env<'w, S, P> {
        /// The time of the step: the world's time.
        pub open(super) spec fn time(&self) -> Instant {
            self.core.now
        }

        /// The earliest wake time the step has asked for.
        pub open(super) spec fn declared_wake(&self) -> Option<Instant> {
            self.declared.wake
        }

        /// What the env holds now: its core, state, spawned procs and
        /// declarations.
        pub open(super) spec fn reached(&self) -> (Core, S, Fifo<(ProcId, P), SPAWNED>, Declared) {
            (*self.core, *self.state, *self.spawned, *self.declared)
        }

        /// What a call on the env leaves as it was: whose step it is, the
        /// node it charges, whether it is a cancel, the time, the procs
        /// spawned so far, and the world's state.
        pub open(super) spec fn framed(&self, after: &Self) -> bool {
            &&& after.me == self.me
            &&& after.budget == self.budget
            &&& after.cancelling == self.cancelling
            &&& after.time() == self.time()
            &&& *after.spawned == *self.spawned
            &&& *after.state == *self.state
        }

        /// Whether the step's proc may use `end`.
        pub open(super) spec fn may_use(&self, end: LinkEnd) -> bool {
            self.core.uses(self.me, end)
        }

        /// A call that changed nothing: the env is framed, and its core and
        /// declarations are as they were.
        pub open(super) spec fn unmoved(&self, after: &Self) -> bool {
            &&& self.framed(after)
            &&& *after.core == *self.core
            &&& *after.declared == *self.declared
        }

        /// A call that broke a rule of the env: it changed nothing in the
        /// core, and the step's declarations note `misstep`, unless the
        /// step broke a rule before, whose misstep they keep.
        pub open(super) spec fn misstepped(&self, after: &Self, misstep: Misstep) -> bool {
            &&& self.framed(after)
            &&& *after.core == *self.core
            &&& *after.declared == (Declared {
                misstep: Some(match self.declared.misstep { Some(first) => first, None => misstep }),
                ..*self.declared
            })
        }

        /// What the env keeps through a step: its core keeps what every
        /// call on the core keeps.
        pub open(super) spec fn kept(&self) -> bool {
            self.core.kept()
        }

        /// Where what the env reaches lands once the env is gone: the
        /// values its core, state, spawned procs and declarations end
        /// with in the places the env was made from. A step that keeps
        /// this leaves the env holding the places it was made with.
        #[verifier::prophetic]
        pub open(super) spec fn landing(&self) -> (Core, S, Fifo<(ProcId, P), SPAWNED>, Declared) {
            (*final(self.core), *final(self.state), *final(self.spawned), *final(self.declared))
        }

        /// An env that is gone has left in its places what it reached, and
        /// it kept its core exactly when that core keeps what every call
        /// on the core keeps.
        pub broadcast proof fn resolved(env: Env<'w, S, P>)
            ensures
                #[trigger] has_resolved(env) ==> env.landing() == env.reached(),
                env.kept() == env.reached().0.kept(),
        {
        }
    }
}
