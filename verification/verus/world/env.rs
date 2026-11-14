//! Verus views of an `Env` for the contracts in `src/world/env.rs`: the
//! time of the step and the wake declared so far, which `wake_at`'s
//! contract (`wake_request`, in `world.rs`) is stated over.

use vstd::prelude::*;

use super::Env;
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
    }
}
