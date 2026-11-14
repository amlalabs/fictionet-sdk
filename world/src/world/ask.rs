//! Asks: requests a world makes of the outside.

use fictionet_buf::{Audit, Fork, Id, Keys};

use super::ProcId;

#[cfg(all(verus_keep_ghost, any(verus_world, verus_budget)))]
use vstd::prelude::*;

/// The name of a request a proc makes of the outside, such as a fetch
/// from the real internet or a model call, from
/// [`Env::ask`](super::Env::ask).
///
/// The core keeps only the plain half of an ask: its id, the proc that
/// asked, and whether the answer has come. The request and the answer
/// are the author's, in the world's state: a proc puts the request there
/// with the id, the world's owner takes it with
/// [`World::state_mut`](super::World::state_mut), does the work, puts
/// the answer back, and calls [`World::answer`](super::World::answer),
/// which readies the proc. The proc learns the answer has come from
/// [`Env::answered`](super::Env::answered).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Audit, Fork)]
#[cfg_attr(all(verus_keep_ghost, any(verus_world, verus_budget)), verus_verify)]
pub struct AskId(pub(super) Id<Asked>);

impl AskId {
    /// The id an ask that made nothing returns: it names no ask, and
    /// never will ([`Id::detached`]), so it reads as answered.
    pub(super) fn detached() -> AskId {
        AskId(Id::detached())
    }
}

/// What the core keeps of an ask until its proc learns it was answered.
#[derive(Clone, Copy, Fork, PartialEq, Eq, Hash)]
#[cfg_attr(all(verus_keep_ghost, any(verus_world, verus_budget)), verus_verify)]
pub(super) struct Asked {
    /// The proc that asked.
    pub(super) by: ProcId,
    /// Whether the answer has come.
    pub(super) answered: bool,
    /// Whether the proc waits for it.
    pub(super) waited: bool,
}

/// An ask is found by the proc that asked: `by` is the one copy of whose
/// it is.
#[cfg_attr(all(verus_keep_ghost, any(verus_world, verus_budget)), verus_verify)]
impl Keys for Asked {
    type Key = ProcId;
    type Keys = [Option<ProcId>; 1];

    #[cfg(verus_keep_ghost)]
    verus! {
        closed spec fn spec_keys(&self) -> Self::Keys {
            [Some(self.by)]
        }
    }

    fn keys(&self) -> Self::Keys {
        [Some(self.by)]
    }
}
