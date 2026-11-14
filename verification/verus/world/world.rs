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
    /// A successful step leaves no ready proc and no due deadline.
    pub(super) open spec fn step_guarantee<S, P>(world: &World<S, P>, now: Instant) -> bool {
        world.core.ready.is_empty() && match world.deadline() {
            None => true,
            Some(at) => at.at() > now.at(),
        }
    }

    /// A refused wake keeps the current wake; acceptance keeps the earliest.
    pub(super) open spec fn wake_request(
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
