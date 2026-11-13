//! Asks: requests a world makes of the outside, and their replies.

use std::collections::{BTreeMap, VecDeque};
use std::fmt;
use std::hash::{Hash, Hasher};
use std::marker::PhantomData;

use fictionet_buf::{Audit, Fork, Held};

use super::ProcId;

/// A kind of request that world code makes of the outside, such as a
/// fetch from the real internet or a model call, with the type of its
/// reply.
///
/// A proc asks with [`Env::ask`](super::Env::ask) and reads the reply
/// with [`Env::reply`](super::Env::reply). The adapter that runs the
/// world takes the asks of each type it serves with
/// [`World::ask`](super::World::ask), does the work, and gives the reply
/// with [`World::answer`](super::World::answer). The world never looks
/// inside either.
///
/// Only an opaque world asks. A request out of the world has one reply
/// coming, to the world that made it, and a fork could not split it.
pub trait Ask: Audit + 'static {
    /// What the outside gives back.
    type Reply: Audit + 'static;
}

/// The name of one ask of type `A`, from [`Env::ask`](super::Env::ask).
pub struct AskId<A> {
    pub(super) number: u64,
    of: PhantomData<fn() -> A>,
}

impl<A> AskId<A> {
    pub(super) fn new(number: u64) -> AskId<A> {
        AskId {
            number,
            of: PhantomData,
        }
    }
}

impl<A> Clone for AskId<A> {
    fn clone(&self) -> AskId<A> {
        *self
    }
}

impl<A> Copy for AskId<A> {}

impl<A> PartialEq for AskId<A> {
    fn eq(&self, other: &AskId<A>) -> bool {
        self.number == other.number
    }
}

impl<A> Eq for AskId<A> {}

impl<A> Hash for AskId<A> {
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.number.hash(state);
    }
}

impl<A> fmt::Debug for AskId<A> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_tuple("AskId").field(&self.number).finish()
    }
}

/// An ask id holds nothing.
impl<A> Audit for AskId<A> {
    fn audit(&self, _: &mut Held) {}
}

/// An ask id forks to itself.
impl<A> Fork for AskId<A> {
    fn fork(&self) -> AskId<A> {
        *self
    }
}

/// The asks of one type: those the adapter has not taken yet, in the
/// order they were made, and the replies their procs have not read.
pub(super) struct Queue<A: Ask> {
    pub(super) waiting: VecDeque<(u64, A)>,
    pub(super) replies: BTreeMap<u64, A::Reply>,
}

impl<A: Ask> Queue<A> {
    pub(super) fn new() -> Queue<A> {
        Queue {
            waiting: VecDeque::new(),
            replies: BTreeMap::new(),
        }
    }
}

/// The queue holds what its asks and replies hold.
impl<A: Ask> Audit for Queue<A> {
    fn audit(&self, held: &mut Held) {
        for (_, ask) in &self.waiting {
            ask.audit(held);
        }
        for reply in self.replies.values() {
            reply.audit(held);
        }
    }
}

/// What the core keeps of an ask until its proc reads the reply.
#[derive(Fork)]
pub(super) struct Asked {
    /// The proc that asked.
    pub(super) by: ProcId,
    /// Whether the reply has come.
    pub(super) answered: bool,
    /// Whether the proc waits for it.
    pub(super) waited: bool,
}
