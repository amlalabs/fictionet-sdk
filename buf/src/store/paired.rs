//! [`PairedArena`]: an arena of values in two parts, a keyed part found by
//! the keys it names and a rest that changes in place.

use std::fmt;
use std::hash::{Hash, Hasher};

use super::{FIXED_PLACES, IndexedArena, Keys};
use crate::{Arena, Audit, Fork, Held, Id};

#[cfg(all(verus_keep_ghost, verus_arena))]
use vstd::prelude::*;
#[cfg(all(verus_keep_ghost, verus_arena))]
use vstd::std_specs::iter::IteratorSpec;

// A change in place to one arena keeps the two shaped alike, and an id's
// index fits the other arena's.
#[cfg(all(verus_keep_ghost, verus_arena))]
verus! {
    broadcast use crate::arena::same_alike, crate::arena::same_alike_second,
        crate::arena::updated_alike, crate::arena::updated_alike_second,
        crate::arena::id_of_names, crate::arena::id_fits;
}

/// An arena whose values come in two parts: a keyed part, kept in an
/// [`IndexedArena`] and found by the keys it names, and a rest, kept in a
/// plain [`Arena`], which names no key. Both parts of a value sit at the
/// same id.
///
/// The rest changes in place through [`rest_mut`](Self::rest_mut), with no
/// index work, and the keyed part changes only through
/// [`replace`](Self::replace). A value goes in and comes out through one
/// call that puts in, or takes out, both parts, so the two arenas take the
/// same calls in the same order and hold the same ids.
#[cfg_attr(all(verus_keep_ghost, verus_arena), verus_verify)]
pub struct PairedArena<K: Keys, R, const N: usize = FIXED_PLACES> {
    keyed: IndexedArena<K, N>,
    rest: Arena<R, N>,
}

/// The id of the rest of the value `id` names: the same slot and
/// generation, in the other arena.
#[cfg_attr(all(verus_keep_ghost, verus_arena), verus_verify)]
#[cfg_attr(all(verus_keep_ghost, verus_arena), verus_spec(result =>
    ensures result.slot_index() == id.slot_index(), result.slot_generation() == id.slot_generation()
))]
fn rest_of<K, R>(id: Id<K>) -> Id<R> {
    #[cfg(all(verus_keep_ghost, verus_arena))]
    proof! { crate::arena::id_fits(id); }
    Id::new(id.index() as u32, id.generation())
}

#[cfg_attr(all(verus_keep_ghost, verus_arena), verus_verify)]
impl<K: Keys, R, const N: usize> PairedArena<K, R, N> {
    /// An arena with nothing in it.
    #[cfg_attr(all(verus_keep_ghost, verus_arena), verus_spec(result =>
        ensures result.paired(), result.keyed_arena().empty_storage(),
            result.keyed_arena().has_room(), result.rest_arena().empty_storage(),
            result.keyed_arena().slot_view().len() == 0, result.rest_arena().slot_view().len() == 0
    ))]
    pub const fn new() -> Self {
        let made = PairedArena {
            keyed: IndexedArena::new(),
            rest: Arena::new(),
        };
        #[cfg(all(verus_keep_ghost, verus_arena))]
        proof! { made.keyed.arena().empty_alike(made.rest); }
        made
    }

    /// Puts in a value of two parts, and returns its id.
    #[cfg_attr(all(verus_keep_ghost, verus_arena), verus_spec(result =>
        requires old(self).paired(), old(self).keyed_arena().has_room(),
            super::indexed::verus_proofs::ordered::<K::Key>(),
        ensures final(self).paired(),
            old(self).keyed_arena().inserted(final(self).keyed_arena(), result, keyed),
            final(self).keyed_arena().values() == old(self).keyed_arena().values().insert(
                (result.slot_index(), result.slot_generation()), keyed),
            final(self).keyed_arena().resolve(result) == Some(keyed),
            final(self).rest_at(result) == Some(rest),
            final(self).keyed_arena().stored_live() == old(self).keyed_arena().stored_live() + 1,
            forall|id: Id<K>| old(self).keyed_arena().retired(id) ==> final(self).keyed_arena().retired(id),
            forall|id: Id<K>| old(self).keyed_arena().resolve(id).is_some() ==>
                id.slot_index() != result.slot_index(),
            forall|id: Id<K>| id.slot_index() != result.slot_index() ==>
                final(self).keyed_arena().resolve(id) == old(self).keyed_arena().resolve(id)
                && final(self).rest_at(id) == old(self).rest_at(id)
    ))]
    pub fn insert(&mut self, keyed: K, rest: R) -> Id<K> {
        #[cfg(all(verus_keep_ghost, verus_arena))]
        proof! { self.keyed.arena().room_alike(self.rest); }
        let id = self.keyed.insert(keyed);
        let other = self.rest.insert(rest);
        #[cfg(all(verus_keep_ghost, verus_arena))]
        proof! {
            old(self).keyed.arena().inserted_alike(self.keyed.arena(), id, keyed,
                old(self).rest, self.rest, other, rest);
            verus_proofs::rest_names(id, other);
            crate::arena::ids_concrete::<R>();
        }
        debug_assert!(
            other == rest_of(id),
            "the two parts of a paired arena sit at the same id"
        );
        id
    }

    /// Takes out both parts of the value `id` names, if it is still here.
    #[cfg_attr(all(verus_keep_ghost, verus_arena), verus_spec(result =>
        requires old(self).paired(), super::indexed::verus_proofs::ordered::<K::Key>(),
        ensures final(self).paired(),
            result.is_some() == old(self).keyed_arena().resolve(id).is_some(),
            result.is_some() ==> Some(result.unwrap().0) == old(self).keyed_arena().resolve(id)
                && Some(result.unwrap().1) == old(self).rest_at(id),
            final(self).keyed_arena().values() == old(self).keyed_arena().values().remove(
                (id.slot_index(), id.slot_generation())),
            final(self).keyed_arena().resolve(id).is_none(), final(self).rest_at(id).is_none(),
            result.is_some() ==> final(self).keyed_arena().stored_live() + 1 == old(self).keyed_arena().stored_live(),
            result.is_none() ==> final(self).keyed_arena().stored_live() == old(self).keyed_arena().stored_live(),
            result.is_some() ==> final(self).keyed_arena().retired(id),
            forall|other: Id<K>| old(self).keyed_arena().retired(other) ==> final(self).keyed_arena().retired(other),
            forall|other: Id<K>| other.slot_index() != id.slot_index() ==>
                final(self).keyed_arena().resolve(other) == old(self).keyed_arena().resolve(other)
                && final(self).rest_at(other) == old(self).rest_at(other)
    ))]
    pub fn remove(&mut self, id: Id<K>) -> Option<(K, R)> {
        let Some(keyed) = self.keyed.remove(id) else {
            #[cfg(all(verus_keep_ghost, verus_arena))]
            proof! {
                old(self).keyed.arena().removed_nothing_alike(self.keyed.arena(), id, self.rest);
                let at = crate::arena::id_of::<R>((id.slot_index(), id.slot_generation()));
                crate::arena::id_fits(id);
                crate::arena::id_of_names::<R>((id.slot_index(), id.slot_generation()), at);
                old(self).keyed.arena().resolves_alike(self.rest, id, at);
            }
            return None;
        };
        let at = rest_of(id);
        #[cfg(all(verus_keep_ghost, verus_arena))]
        proof! {
            old(self).keyed.arena().resolves_alike(self.rest, id, at);
            verus_proofs::rest_names(id, at);
        }
        let rest = self
            .rest
            .remove(at)
            .expect("the two parts of a paired arena sit at the same id");
        #[cfg(all(verus_keep_ghost, verus_arena))]
        proof! {
            old(self).keyed.arena().removed_alike(self.keyed.arena(), id, keyed,
                old(self).rest, self.rest, at, rest);
        }
        Some((keyed, rest))
    }

    /// The keyed part of the value `id` names, if it is still here.
    #[cfg_attr(all(verus_keep_ghost, verus_arena), verus_spec(result =>
        ensures result.is_some() == self.keyed_arena().resolve(id).is_some(),
            result.is_some() ==> *result.unwrap() == self.keyed_arena().resolve(id).unwrap()
    ))]
    pub fn get(&self, id: Id<K>) -> Option<&K> {
        self.keyed.get(id)
    }

    /// The rest of the value `id` names, if it is still here.
    #[cfg_attr(all(verus_keep_ghost, verus_arena), verus_spec(result =>
        ensures result.is_some() == self.rest_at(id).is_some(),
            result.is_some() ==> *result.unwrap() == self.rest_at(id).unwrap()
    ))]
    pub fn rest(&self, id: Id<K>) -> Option<&R> {
        let at = rest_of(id);
        #[cfg(all(verus_keep_ghost, verus_arena))]
        proof! { verus_proofs::rest_names(id, at); }
        self.rest.get(at)
    }

    /// The rest of the value `id` names, to change in place.
    #[cfg_attr(all(verus_keep_ghost, verus_arena), verus_spec(result =>
        ensures result.is_some() == old(self).rest_at(id).is_some(),
            result.is_none() ==> final(self).rest_at(id) == old(self).rest_at(id),
            result.is_some() ==> *result.unwrap() == old(self).rest_at(id).unwrap()
                && final(self).rest_at(id) == Some(*final(result.unwrap())),
            final(self).keyed_arena() == old(self).keyed_arena(),
            old(self).paired() ==> final(self).paired(),
            forall|other: Id<K>| other != id ==>
                final(self).rest_at(other) == old(self).rest_at(other)
    ))]
    pub fn rest_mut(&mut self, id: Id<K>) -> Option<&mut R> {
        let at = rest_of(id);
        #[cfg(all(verus_keep_ghost, verus_arena))]
        proof! { verus_proofs::rest_names(id, at); verus_proofs::others_apart(id, at); }
        self.rest.get_mut(at)
    }

    /// Both parts of the value `id` names, the rest to change in place.
    #[cfg_attr(all(verus_keep_ghost, verus_arena), verus_spec(result =>
        ensures result.is_some() == (old(self).keyed_arena().resolve(id).is_some()
                && old(self).rest_at(id).is_some()),
            result.is_some() ==> *result.unwrap().0 == old(self).keyed_arena().resolve(id).unwrap()
                && *result.unwrap().1 == old(self).rest_at(id).unwrap()
                && final(self).rest_at(id) == Some(*final(result.unwrap().1)),
            result.is_none() ==> final(self).rest_at(id) == old(self).rest_at(id),
            final(self).keyed_arena() == old(self).keyed_arena(),
            old(self).paired() ==> final(self).paired(),
            forall|other: Id<K>| other != id ==>
                final(self).rest_at(other) == old(self).rest_at(other)
    ))]
    pub fn parts_mut(&mut self, id: Id<K>) -> Option<(&K, &mut R)> {
        let keyed = self.keyed.get(id)?;
        let at = rest_of(id);
        #[cfg(all(verus_keep_ghost, verus_arena))]
        proof! { verus_proofs::rest_names(id, at); verus_proofs::others_apart(id, at); }
        let rest = self.rest.get_mut(at)?;
        Some((keyed, rest))
    }

    /// Puts `keyed` in place of the keyed part of the value `id` names,
    /// as [`IndexedArena::replace`] does, and returns the old keyed part.
    #[cfg_attr(all(verus_keep_ghost, verus_arena), verus_spec(result =>
        requires old(self).paired(), super::indexed::verus_proofs::ordered::<K::Key>(),
            vstd::laws_eq::obeys_concrete_eq::<K::Keys>(),
        ensures final(self).paired(), result == old(self).keyed_arena().resolve(id),
            result.is_some() ==> final(self).keyed_arena().values() == old(self).keyed_arena().values().insert(
                (id.slot_index(), id.slot_generation()), keyed),
            result.is_some() ==> final(self).keyed_arena().resolve(id) == Some(keyed),
            result.is_none() ==> final(self).keyed_arena().values() == old(self).keyed_arena().values(),
            final(self).keyed_arena().stored_live() == old(self).keyed_arena().stored_live(),
            forall|other: Id<K>| old(self).keyed_arena().retired(other) ==> final(self).keyed_arena().retired(other),
            forall|other: Id<K>| other.slot_index() != id.slot_index() ==>
                final(self).keyed_arena().resolve(other) == old(self).keyed_arena().resolve(other),
            forall|other: Id<K>| final(self).rest_at(other) == old(self).rest_at(other)
    ))]
    pub fn replace(&mut self, id: Id<K>, keyed: K) -> Option<K> {
        self.keyed.replace(id, keyed)
    }

    /// Every value here, with its id, in index order.
    #[cfg_attr(all(verus_keep_ghost, verus_arena), verifier::external)]
    pub fn iter(&self) -> impl Iterator<Item = (Id<K>, &K, &R)> {
        let rest = &self.rest;
        self.keyed.iter().map(move |(id, keyed)| {
            let other = rest
                .get(rest_of(id))
                .expect("the two parts of a paired arena sit at the same id");
            (id, keyed, other)
        })
    }

    /// Every value whose keyed part names `key`, in id order.
    #[cfg_attr(all(verus_keep_ghost, verus_arena), verus_spec(result =>
        requires self.paired(), super::indexed::verus_proofs::ordered::<K::Key>(),
        ensures vstd::std_specs::iter::IteratorSpec::obeys_prophetic_iter_laws(&result),
            vstd::std_specs::iter::IteratorSpec::decrease(&result).is_some(),
            super::indexed::verus_proofs::found_ids(vstd::std_specs::iter::IteratorSpec::remaining(&result))
                == super::indexed::verus_proofs::named_ids(self.keyed_arena(), key)
    ))]
    pub fn matching(&self, key: K::Key) -> impl Iterator<Item = (Id<K>, &K)> {
        self.keyed.matching(key)
    }

    /// Calls `change` once with each value whose keyed part names `key`, in
    /// id order, with its rest to change in place. The keys stay as they
    /// are, so no list of the values is made first.
    #[cfg_attr(all(verus_keep_ghost, verus_arena), verus_spec(
        requires old(self).paired(), super::indexed::verus_proofs::ordered::<K::Key>(),
            forall|id: Id<K>, keyed: &K, rest: &mut R| #[trigger] change.requires((id, keyed, rest)),
        ensures final(self).paired(),
            final(self).keyed_arena() == old(self).keyed_arena(),
            forall|id: Id<K>| #[trigger] final(self).rest_at(id) != old(self).rest_at(id) ==>
                super::indexed::verus_proofs::named_ids(old(self).keyed_arena(), key).contains(id),
            forall|id: Id<K>| #[trigger] super::indexed::verus_proofs::named_ids(old(self).keyed_arena(), key).contains(id) ==>
                verus_proofs::changed_by(change, id, old(self).keyed_arena().resolve(id).unwrap(),
                    old(self).rest_at(id).unwrap(), final(self).rest_at(id).unwrap()),
    ))]
    pub fn change_matching(&mut self, key: K::Key, change: impl Fn(Id<K>, &K, &mut R)) {
        #[cfg(all(verus_keep_ghost, verus_arena))]
        let before = verus_exec_expr!(Ghost(*self));
        #[cfg(all(verus_keep_ghost, verus_arena))]
        let ids = verus_exec_expr!(Ghost(super::indexed::verus_proofs::named_ids(before@.keyed_arena(), key)));
        let rest = &mut self.rest;
        let mut found = self.keyed.matching(key);
        #[cfg(all(verus_keep_ghost, verus_arena))]
        let mut was = verus_exec_expr!(Ghost(found));
        #[cfg_attr(all(verus_keep_ghost, verus_arena), verus_spec(
            invariant
                super::indexed::verus_proofs::ordered::<K::Key>(), before@.paired(),
                ids@ == super::indexed::verus_proofs::named_ids(before@.keyed_arena(), key),
                forall|id: Id<K>, keyed: &K, rest: &mut R| #[trigger] change.requires((id, keyed, rest)),
                IteratorSpec::obeys_prophetic_iter_laws(&found), IteratorSpec::decrease(&found).is_some(),
                super::indexed::verus_proofs::resolved(before@.keyed_arena(), IteratorSpec::remaining(&found)),
                verus_proofs::walked(ids@, IteratorSpec::remaining(&found)) + super::indexed::verus_proofs::found_ids(IteratorSpec::remaining(&found)) == ids@,
                rest.valid(), before@.keyed_arena().shaped_alike(*rest),
                forall|id: Id<K>| #[trigger] verus_proofs::rest_in(*rest, id) != before@.rest_at(id) ==>
                    verus_proofs::walked(ids@, IteratorSpec::remaining(&found)).contains(id),
                forall|id: Id<K>| #[trigger] verus_proofs::walked(ids@, IteratorSpec::remaining(&found)).contains(id) ==>
                    verus_proofs::changed_by(change, id, before@.keyed_arena().resolve(id).unwrap(),
                        before@.rest_at(id).unwrap(), verus_proofs::rest_in(*rest, id).unwrap()),
            invariant_except_break was@ == found,
            ensures IteratorSpec::remaining(&found).len() == 0,
            decreases IteratorSpec::decrease(&found).unwrap(),
        ))]
        while let Some((id, keyed)) = found.next() {
            let at = rest_of(id);
            #[cfg(all(verus_keep_ghost, verus_arena))]
            proof! {
                verus_proofs::rest_names(id, at);
                verus_proofs::others_apart(id, at);
                verus_proofs::walk_step(ids@, IteratorSpec::remaining(&was@), IteratorSpec::remaining(&found));
                before@.paired_valid();
                super::indexed::verus_proofs::named_ids_live(before@.keyed_arena(), key);
                verus_proofs::not_walked(ids@, IteratorSpec::remaining(&was@));
                before@.keyed_arena().resolves_alike(*rest, id, at);
            }
            #[cfg(all(verus_keep_ghost, verus_arena))]
            let held = verus_exec_expr!(Ghost(*rest));
            let other = rest
                .get_mut(at)
                .expect("the two parts of a paired arena sit at the same id");
            change(id, keyed, other);
            #[cfg(all(verus_keep_ghost, verus_arena))]
            proof! {
                assert(verus_proofs::changed_by(change, id, *keyed, before@.rest_at(id).unwrap(),
                    verus_proofs::rest_in(*rest, id).unwrap()));
                assert forall|other: Id<K>| other != id implies
                    #[trigger] verus_proofs::rest_in(*rest, other) == verus_proofs::rest_in(held@, other) by {}
                assert(before@.keyed_arena().resolve(id) == Some(*keyed));
                assert forall|done: Id<K>| #[trigger] verus_proofs::walked(ids@, IteratorSpec::remaining(&found)).contains(done)
                    implies verus_proofs::changed_by(change, done, before@.keyed_arena().resolve(done).unwrap(),
                        before@.rest_at(done).unwrap(), verus_proofs::rest_in(*rest, done).unwrap()) by {
                    if done != id {
                        assert(verus_proofs::walked(ids@, IteratorSpec::remaining(&was@)).contains(done));
                    }
                }
            }
            #[cfg(all(verus_keep_ghost, verus_arena))]
            {
                was = verus_exec_expr!(Ghost(found));
            }
        }
        #[cfg(all(verus_keep_ghost, verus_arena))]
        proof! { assert(verus_proofs::walked(ids@, IteratorSpec::remaining(&found)) =~= ids@); }
    }

    /// The least key any keyed part names, with the value of least id
    /// that names it, as [`IndexedArena::first`] gives it.
    #[cfg_attr(all(verus_keep_ghost, verus_arena), verus_spec(result =>
        requires self.paired(), super::indexed::verus_proofs::ordered::<K::Key>(),
        ensures super::indexed::verus_proofs::first_found(self.keyed_arena(), result)
    ))]
    pub fn first(&self) -> Option<(K::Key, Id<K>, &K)> {
        self.keyed.first()
    }

    /// How many values are here.
    #[cfg_attr(all(verus_keep_ghost, verus_arena), verus_spec(result =>
        ensures result == self.keyed_arena().stored_live()
    ))]
    pub fn len(&self) -> usize {
        self.keyed.len()
    }

    /// Whether [`insert`](Self::insert) has nowhere to put a value, as
    /// [`Arena::is_full`] says.
    #[cfg_attr(all(verus_keep_ghost, verus_arena), verus_spec(result =>
        ensures result == !self.keyed_arena().has_room()
    ))]
    pub fn is_full(&self) -> bool {
        self.keyed.is_full()
    }

    /// Whether no value is here.
    #[cfg_attr(all(verus_keep_ghost, verus_arena), verus_spec(result =>
        ensures result == (self.keyed_arena().stored_live() == 0)
    ))]
    pub fn is_empty(&self) -> bool {
        self.keyed.is_empty()
    }

    /// The generation of the value in slot `index`, as
    /// [`Arena::live_generation`] gives it.
    #[cfg_attr(all(verus_keep_ghost, verus_arena), verus_spec(result =>
        ensures result == self.keyed_arena().generation_at(index)
    ))]
    pub fn live_generation(&self, index: usize) -> Option<u32> {
        self.keyed.live_generation(index)
    }

    /// Sets every generation to zero in both parts, as
    /// [`Arena::renumber`] does.
    #[cfg_attr(all(verus_keep_ghost, verus_arena), verifier::external)]
    pub fn renumber(&mut self) {
        self.keyed.renumber();
        self.rest.renumber();
    }
}

impl<K: Keys, R, const N: usize> Default for PairedArena<K, R, N> {
    fn default() -> Self {
        Self::new()
    }
}

impl<K: Keys + PartialEq, R: PartialEq, const N: usize> PartialEq for PairedArena<K, R, N> {
    fn eq(&self, other: &Self) -> bool {
        self.keyed == other.keyed && self.rest == other.rest
    }
}

impl<K: Keys + Eq, R: Eq, const N: usize> Eq for PairedArena<K, R, N> {}

impl<K: Keys + Hash, R: Hash, const N: usize> Hash for PairedArena<K, R, N> {
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.keyed.hash(state);
        self.rest.hash(state);
    }
}

impl<K: Keys + fmt::Debug, R: fmt::Debug, const N: usize> fmt::Debug for PairedArena<K, R, N> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("PairedArena")
            .field("keyed", &self.keyed)
            .field("rest", &self.rest)
            .finish()
    }
}

/// A fork forks both parts, at the same ids.
impl<K: Keys + Fork, R: Fork, const N: usize> Fork for PairedArena<K, R, N> {
    fn fork(&self) -> Self {
        PairedArena {
            keyed: self.keyed.fork(),
            rest: self.rest.fork(),
        }
    }
}

/// It holds what both parts hold.
impl<K: Keys + Audit, R: Audit, const N: usize> Audit for PairedArena<K, R, N> {
    fn audit(&self, held: &mut Held) {
        self.keyed.audit(held);
        self.rest.audit(held);
    }
}

#[cfg(test)]
mod tests;

#[cfg(all(verus_keep_ghost, verus_arena))]
#[path = "../../../verification/verus/buf/store/paired.rs"]
mod verus_proofs;
