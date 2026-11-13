//! What the explorations of the world core share: a world as a state's
//! key.

use std::fmt;
use std::hash::{Hash, Hasher};

use fictionet::world::World;
use fictionet_buf::Fork;

/// A copy of a world, kept as part of a state's key. Two worlds are one
/// state when they are equal by the world's own derives: the same state,
/// the same procs, the same core. A key copies the world with its fork.
pub struct Snapshot<S, P>(World<S, P>);

impl<S: Fork, P: Fork> Snapshot<S, P> {
    /// A copy of `world`.
    pub fn of(world: &World<S, P>) -> Snapshot<S, P> {
        Snapshot(world.fork())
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

/// A world's time and how many procs it runs, which is what a report
/// needs to say of it.
impl<S, P> fmt::Debug for Snapshot<S, P> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("World")
            .field("now", &self.0.now())
            .field("live", &self.0.live())
            .finish()
    }
}
