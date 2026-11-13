//! What the explorations of the world core share: a world as a state's
//! key.

use std::fmt;
use std::hash::{Hash, Hasher};

use fictionet::world::{Rebase, World};
use fictionet_buf::Fork;

/// A copy of a world read by its [`Basis`](fictionet::world::Basis): times
/// relative to its clock and ids relative to what they name
/// ([`World::rebased`]), kept as part of a state's key. Two worlds are one
/// state when their copies are equal by the world's own derives: the same
/// state, the same procs, the same core, at the same times from now.
pub struct Snapshot<S, P>(World<S, P>);

impl<S: Fork + Rebase, P: Fork + Rebase> Snapshot<S, P> {
    /// A copy of `world`, read by its basis.
    pub fn of(world: &World<S, P>) -> Snapshot<S, P> {
        Snapshot(world.rebased())
    }

    /// A copy of `world`, and `extra`, what a checker keeps beside it,
    /// read by the same basis, so their times and ids agree.
    pub fn with<X: Rebase>(world: &World<S, P>, extra: X) -> (Snapshot<S, P>, X) {
        let (world, extra) = world.rebased_with(extra);
        (Snapshot(world), extra)
    }
}

impl<S: Fork, P: Fork> Clone for Snapshot<S, P> {
    fn clone(&self) -> Snapshot<S, P> {
        Snapshot(self.0.fork())
    }
}

impl<S: PartialEq, P: PartialEq> PartialEq for Snapshot<S, P> {
    fn eq(&self, other: &Snapshot<S, P>) -> bool {
        self.0 == other.0
    }
}

impl<S: Eq, P: Eq> Eq for Snapshot<S, P> {}

impl<S: Hash, P: Hash> Hash for Snapshot<S, P> {
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.0.hash(state);
    }
}

/// How many procs the world runs, which is what a report needs to say of
/// it; its clock reads zero.
impl<S, P> fmt::Debug for Snapshot<S, P> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("World")
            .field("live", &self.0.live())
            .finish()
    }
}
