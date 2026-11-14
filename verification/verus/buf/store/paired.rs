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
            rest_in(self.rest_arena(), id)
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

        /// The rest of a value is here exactly when its keyed part is.
        pub proof fn both_parts(&self, id: Id<K>)
            requires self.paired(),
            ensures self.rest_at(id) is Some <==> self.keyed_arena().resolve(id) is Some,
        {
            let at = crate::arena::id_of::<R>((id.slot_index(), id.slot_generation()));
            crate::arena::id_fits(id);
            crate::arena::id_of_names::<R>((id.slot_index(), id.slot_generation()), at);
            self.keyed_arena().resolves_alike(self.rest, id, at);
        }
    }

    /// The rest an arena of rests holds at the slot and generation of `id`.
    pub open spec fn rest_in<K, R, const N: usize>(rests: Arena<R, N>, id: Id<K>) -> Option<R> {
        rests.resolve(crate::arena::id_of::<R>((id.slot_index(), id.slot_generation())))
    }

    /// One call of `change` with `id` and `keyed` may turn the rest
    /// `before` into `after`.
    #[verifier::prophetic]
    pub open spec fn changed_by<K, R, F: Fn(Id<K>, &K, &mut R)>(
        change: F, id: Id<K>, keyed: K, before: R, after: R,
    ) -> bool {
        exists|rest: &mut R| *rest == before && *final(rest) == after
            && #[trigger] call_ensures(change, (id, &keyed, rest), ())
    }

    /// The ids of `ids` that a walk with the items `left` still to give has
    /// passed: those before the last `left.len()`.
    pub open spec fn walked<K, V>(ids: Seq<Id<K>>, left: Seq<V>) -> Seq<Id<K>> {
        ids.take(ids.len() - left.len())
    }

    /// A walk that gives its next item has passed that item's id too, and
    /// what it still gives is the rest of `ids`.
    pub proof fn walk_step<'a, K>(ids: Seq<Id<K>>, was: Seq<(Id<K>, &'a K)>, now: Seq<(Id<K>, &'a K)>)
        requires walked(ids, was) + super::super::indexed::verus_proofs::found_ids(was) == ids,
            was.len() > 0, now == was.drop_first(),
        ensures walked(ids, now) == walked(ids, was).push(was[0].0),
            walked(ids, now) + super::super::indexed::verus_proofs::found_ids(now) == ids,
            ids[walked(ids, was).len() as int] == was[0].0,
    {
        let found = super::super::indexed::verus_proofs::found_ids(was);
        assert(ids.len() == walked(ids, was).len() + found.len());
        assert(ids[walked(ids, was).len() as int] == found[0]);
        assert(walked(ids, now) =~= walked(ids, was).push(was[0].0));
        assert(walked(ids, now) + super::super::indexed::verus_proofs::found_ids(now) =~= ids);
    }

    /// Where `ids` repeats no id, a walk has not yet passed the id of the
    /// next item it gives.
    pub proof fn not_walked<'a, K>(ids: Seq<Id<K>>, was: Seq<(Id<K>, &'a K)>)
        requires walked(ids, was) + super::super::indexed::verus_proofs::found_ids(was) == ids,
            was.len() > 0, ids.no_duplicates(),
        ensures !walked(ids, was).contains(was[0].0),
    {
        let passed = walked(ids, was);
        let at = passed.len() as int;
        assert(ids[at] == was[0].0);
        assert forall|j: int| 0 <= j < at implies #[trigger] passed[j] != was[0].0 by {
            assert(passed[j] == ids[j]);
        }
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
