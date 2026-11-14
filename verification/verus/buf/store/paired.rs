//! Verus specifications for the paired arena. The contracts sit on the
//! methods in `buf/src/store/paired.rs`. A paired arena keeps its two
//! arenas shaped alike (`Arena::shaped_alike`): the same slots, at the
//! same generations, full or empty alike, with the same free list. So a
//! value put in lands at the same id in both, and the rest of a live
//! keyed part is always there.

use vstd::prelude::*;

use super::super::Keys;
use super::PairedArena;
use crate::{Arena, Id};

verus! {
    impl<K: Keys, R, const N: usize> PairedArena<K, R, N> {
        /// The keyed parts, as an arena.
        pub open(super) spec fn keyed_arena(&self) -> Arena<K, N> {
            self.keyed.arena()
        }

        /// The rests, as an arena.
        pub open(super) spec fn rest_arena(&self) -> Arena<R, N> {
            self.rest
        }

        /// The rest of the value `id` names, if it is here.
        pub open spec fn rest_at(&self, id: Id<K>) -> Option<R> {
            self.rest_arena().resolve(crate::arena::id_of::<R>((id.slot_index(), id.slot_generation())))
        }

        /// Both arenas are valid and shaped alike, and the keyed one's
        /// index holds exactly the pairs its values name.
        pub open(super) spec fn paired(&self) -> bool {
            &&& self.keyed.arena().valid()
            &&& self.keyed.indexed()
            &&& self.rest.valid()
            &&& self.keyed.arena().shaped_alike(self.rest)
        }

        /// A paired arena's keyed arena is valid.
        pub proof fn paired_valid(&self)
            requires self.paired(),
            ensures self.keyed_arena().valid(), self.rest_arena().valid(),
        {}
    }

    /// Every id other than `id` names, in the other arena, a slot or a
    /// generation other than `at`'s, which names `id`'s.
    pub(super) proof fn others_apart<K, R>(id: Id<K>, at: Id<R>)
        requires at.slot_index() == id.slot_index(), at.slot_generation() == id.slot_generation(),
        ensures forall|other: Id<K>| other != id ==> ({
            let named = #[trigger] crate::arena::id_of::<R>((other.slot_index(), other.slot_generation()));
            named.slot_index() != at.slot_index() || named.slot_generation() != at.slot_generation()
        }),
    {
        assert forall|other: Id<K>| other != id implies ({
            let named = #[trigger] crate::arena::id_of::<R>((other.slot_index(), other.slot_generation()));
            named.slot_index() != at.slot_index() || named.slot_generation() != at.slot_generation()
        }) by {
            crate::arena::id_of_names::<K>((other.slot_index(), other.slot_generation()), other);
            crate::arena::id_of_names::<K>((id.slot_index(), id.slot_generation()), id);
            crate::arena::id_fits(other);
            crate::arena::id_of_names::<R>((other.slot_index(), other.slot_generation()), at);
        }
    }

    /// The other arena's id for the same slot and generation names it.
    pub(super) proof fn rest_names<K, R>(id: Id<K>, other: Id<R>)
        requires other.slot_index() == id.slot_index(), other.slot_generation() == id.slot_generation(),
        ensures other == crate::arena::id_of::<R>((id.slot_index(), id.slot_generation())),
    {
        broadcast use crate::arena::id_of_names;
        assert(crate::arena::id_of::<R>((other.slot_index(), other.slot_generation())) == other);
    }
}
