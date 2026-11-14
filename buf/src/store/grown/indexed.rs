//! The indexed containers in their tree form: the values, and beside them
//! a set of (key, id) pairs that every insert, remove, change, fork and
//! renumbering puts right, so a lookup by key is a walk of the set.

use std::cmp::Ordering;
use std::collections::BTreeSet;
use std::fmt;
use std::hash::{Hash, Hasher};
use std::ops::{Bound, RangeBounds};

use super::super::FIXED_PLACES;
use super::super::indexed::{Keys, Places, owned};
use crate::{Arena, Audit, Fork, Held, Id, Table};

#[cfg(all(verus_keep_ghost, verus_arena))]
use vstd::prelude::*;

/// Whether one of `keys` places holds `key`.
#[cfg_attr(all(verus_keep_ghost, verus_arena), verus_verify)]
#[cfg_attr(all(verus_keep_ghost, verus_arena), verus_spec(result =>
    requires vstd::laws_eq::obeys_concrete_eq::<K>(),
    ensures result == verus_proofs::named(*keys, key, keys.spec_count() as int)
))]
fn names<K: Copy + PartialEq>(keys: &impl Places<K>, key: K) -> bool {
    #[cfg_attr(all(verus_keep_ghost, verus_arena), verus_spec(progress =>
        invariant vstd::laws_eq::obeys_concrete_eq::<K>(),
            !verus_proofs::named(*keys, key, progress.index@ as int),
    ))]
    for at in 0..keys.count() {
        #[cfg(all(verus_keep_ghost, verus_arena))]
        proof! { verus_proofs::concrete_options::<K>(); }
        if keys.place(at) == Some(key) {
            return true;
        }
    }
    false
}

/// A place in the set of pairs: below every id under a key, at one, or
/// above every one, so that a range of keys is a range of pairs. The set
/// holds only `At` pairs; `Low` and `High` are bounds of a range.
/// Its comparisons are the derived ones, written out for Verus.
#[derive(Clone, Copy)]
#[cfg_attr(all(verus_keep_ghost, verus_arena), verus_verify)]
enum Edge<I> {
    Low,
    At(I),
    High,
}

#[cfg_attr(all(verus_keep_ghost, verus_arena), verus_verify)]
impl<I: PartialEq> PartialEq for Edge<I> {
    fn eq(&self, other: &Edge<I>) -> bool {
        match (self, other) {
            (Edge::Low, Edge::Low) | (Edge::High, Edge::High) => true,
            (Edge::At(this), Edge::At(that)) => this == that,
            _ => false,
        }
    }
}

#[cfg_attr(all(verus_keep_ghost, verus_arena), verus_verify)]
impl<I: Eq> Eq for Edge<I> {}

#[cfg_attr(all(verus_keep_ghost, verus_arena), verus_verify)]
impl<I: Ord> PartialOrd for Edge<I> {
    fn partial_cmp(&self, other: &Edge<I>) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

#[cfg_attr(all(verus_keep_ghost, verus_arena), verus_verify)]
impl<I: Ord> Ord for Edge<I> {
    fn cmp(&self, other: &Edge<I>) -> Ordering {
        match (self, other) {
            (Edge::At(this), Edge::At(that)) => this.cmp(that),
            (Edge::Low, Edge::Low) | (Edge::High, Edge::High) => Ordering::Equal,
            (Edge::Low, _) | (Edge::At(_), Edge::High) => Ordering::Less,
            (Edge::High, _) | (Edge::At(_), Edge::Low) => Ordering::Greater,
        }
    }
}

/// The pairs of key and id.
#[cfg_attr(all(verus_keep_ghost, verus_arena), verus_verify)]
struct Index<K, I> {
    pairs: BTreeSet<(K, Edge<I>)>,
}

#[cfg_attr(all(verus_keep_ghost, verus_arena), verus_verify)]
impl<K: Ord + Copy, I: Ord + Copy> Index<K, I> {
    #[cfg_attr(all(verus_keep_ghost, verus_arena), verus_spec(result =>
        ensures result.only_at(), result.held() == Set::<(K, I)>::empty()
    ))]
    const fn new() -> Self {
        #[cfg(all(verus_keep_ghost, verus_arena))]
        proof! { verus_proofs::nothing_held::<K, I>(); }
        Index {
            pairs: BTreeSet::new(),
        }
    }

    #[cfg_attr(all(verus_keep_ghost, verus_arena), verus_spec(
        requires verus_proofs::ordered_pairs::<K, I>(), old(self).only_at(),
        ensures final(self).only_at(),
            final(self).held() == old(self).held() + verus_proofs::keyed(keys, id, keys.spec_count() as int)
    ))]
    fn add(&mut self, keys: impl Places<K>, id: I) {
        #[cfg_attr(all(verus_keep_ghost, verus_arena), verus_spec(progress =>
            invariant verus_proofs::ordered_pairs::<K, I>(), self.only_at(),
                self.held() == old(self).held() + verus_proofs::keyed(keys, id, progress.index@ as int),
        ))]
        for at in 0..keys.count() {
            #[cfg(all(verus_keep_ghost, verus_arena))]
            let before = verus_exec_expr!(Ghost(self.pairs@));
            if let Some(key) = keys.place(at) {
                self.pairs.insert((key, Edge::At(id)));
            }
            #[cfg(all(verus_keep_ghost, verus_arena))]
            proof! { verus_proofs::keyed_step(keys, id, at as int, old(self).held(), before@, self.pairs@, true); }
        }
    }

    #[cfg_attr(all(verus_keep_ghost, verus_arena), verus_spec(
        requires verus_proofs::ordered_pairs::<K, I>(), old(self).only_at(),
        ensures final(self).only_at(),
            final(self).held() == old(self).held() - verus_proofs::keyed(keys, id, keys.spec_count() as int)
    ))]
    fn remove(&mut self, keys: impl Places<K>, id: I) {
        #[cfg_attr(all(verus_keep_ghost, verus_arena), verus_spec(progress =>
            invariant verus_proofs::ordered_pairs::<K, I>(), self.only_at(),
                self.held() == old(self).held() - verus_proofs::keyed(keys, id, progress.index@ as int),
        ))]
        for at in 0..keys.count() {
            #[cfg(all(verus_keep_ghost, verus_arena))]
            let before = verus_exec_expr!(Ghost(self.pairs@));
            if let Some(key) = keys.place(at) {
                self.pairs.remove(&(key, Edge::At(id)));
            }
            #[cfg(all(verus_keep_ghost, verus_arena))]
            proof! { verus_proofs::keyed_step(keys, id, at as int, old(self).held(), before@, self.pairs@, false); }
        }
    }

    /// Moves `id` from the keys it named `before` to those it names
    /// `after`: out from under each key it no longer names, and in under
    /// each it names anew. A value names few keys, so each is looked for
    /// in the other list by a walk of it. Only for keys that changed.
    #[cold]
    #[cfg_attr(all(verus_keep_ghost, verus_arena), verus_spec(
        requires verus_proofs::ordered_pairs::<K, I>(), old(self).only_at(),
            verus_proofs::keyed(before, id, before.spec_count() as int).subset_of(old(self).held()),
        ensures final(self).only_at(),
            final(self).held() == old(self).held()
                - verus_proofs::keyed(before, id, before.spec_count() as int)
                + verus_proofs::keyed(after, id, after.spec_count() as int)
    ))]
    fn rekey<J: Places<K>>(&mut self, before: J, after: J, id: I) {
        #[cfg_attr(all(verus_keep_ghost, verus_arena), verus_spec(progress =>
            invariant verus_proofs::ordered_pairs::<K, I>(), self.only_at(),
                self.held() == old(self).held() - (verus_proofs::keyed(before, id, progress.index@ as int)
                    - verus_proofs::keyed(after, id, after.spec_count() as int)),
        ))]
        for at in 0..before.count() {
            #[cfg(all(verus_keep_ghost, verus_arena))]
            let held = verus_exec_expr!(Ghost(self.pairs@));
            match before.place(at) {
                Some(key) if !names(&after, key) => {
                    self.pairs.remove(&(key, Edge::At(id)));
                }
                _ => {}
            }
            #[cfg(all(verus_keep_ghost, verus_arena))]
            proof! { verus_proofs::moved_out(before, after, id, at as int, old(self).held(), held@, self.pairs@); }
        }
        #[cfg_attr(all(verus_keep_ghost, verus_arena), verus_spec(progress =>
            invariant verus_proofs::ordered_pairs::<K, I>(), self.only_at(),
                self.held() == old(self).held() - (verus_proofs::keyed(before, id, before.spec_count() as int)
                    - verus_proofs::keyed(after, id, after.spec_count() as int))
                    + (verus_proofs::keyed(after, id, progress.index@ as int)
                    - verus_proofs::keyed(before, id, before.spec_count() as int)),
        ))]
        for at in 0..after.count() {
            #[cfg(all(verus_keep_ghost, verus_arena))]
            let held = verus_exec_expr!(Ghost(self.pairs@));
            match after.place(at) {
                Some(key) if !names(&before, key) => {
                    self.pairs.insert((key, Edge::At(id)));
                }
                _ => {}
            }
            #[cfg(all(verus_keep_ghost, verus_arena))]
            proof! { verus_proofs::moved_in(before, after, id, at as int, old(self).held(), held@, self.pairs@); }
        }
        #[cfg(all(verus_keep_ghost, verus_arena))]
        proof! { verus_proofs::rekeyed(before, after, id, old(self).held(), self.held()); }
    }

    /// The pairs whose key is within `keys`, by key and then id.
    #[cfg_attr(all(verus_keep_ghost, verus_arena), verus_spec(result =>
        requires verus_proofs::ordered_pairs::<K, I>(), self.only_at(),
        ensures vstd::std_specs::iter::IteratorSpec::obeys_prophetic_iter_laws(&result),
            vstd::std_specs::iter::IteratorSpec::remaining(&result) == super::super::indexed::verus_proofs::sorted(
                super::super::indexed::verus_proofs::keyed_within(self.held(),
                    super::super::indexed::verus_proofs::owned(vstd::std_specs::range::RangeBoundsSpec::spec_start_bound(&keys)),
                    super::super::indexed::verus_proofs::owned(vstd::std_specs::range::RangeBoundsSpec::spec_end_bound(&keys))))
    ))]
    fn range(&self, keys: impl RangeBounds<K>) -> Pairs<'_, K, I> {
        use Bound::{Excluded, Included, Unbounded};
        let (low, high) = (owned(keys.start_bound()), owned(keys.end_bound()));
        #[cfg(all(verus_keep_ghost, verus_arena))]
        proof! { verus_proofs::compares::<K>(); }
        let empty = match (low, high) {
            (Included(low), Included(high)) => low > high,
            (Included(low) | Excluded(low), Included(high) | Excluded(high)) => low >= high,
            (Unbounded, _) | (_, Unbounded) => false,
        };
        let from = match low {
            Included(key) => Included((key, Edge::Low)),
            Excluded(key) => Excluded((key, Edge::High)),
            Unbounded => Unbounded,
        };
        let to = match high {
            Included(key) => Included((key, Edge::High)),
            Excluded(key) => Excluded((key, Edge::Low)),
            Unbounded => Unbounded,
        };
        #[cfg(all(verus_keep_ghost, verus_arena))]
        proof! { verus_proofs::edges_apart::<K, I>(low, high); }
        let pairs = Pairs {
            range: if empty {
                None
            } else {
                Some(self.pairs.range((from, to)))
            },
        };
        #[cfg(all(verus_keep_ghost, verus_arena))]
        proof! { verus_proofs::lists_within(self.pairs@, low, high, pairs); }
        pairs
    }

    /// The least pair, by key and then id.
    #[cfg_attr(all(verus_keep_ghost, verus_arena), verus_spec(result =>
        requires verus_proofs::ordered_pairs::<K, I>(), self.only_at(),
        ensures result == super::super::indexed::verus_proofs::first_of(self.held())
    ))]
    #[cfg_attr(all(verus_keep_ghost, verus_arena), verifier::spinoff_prover)]
    fn first(&self) -> Option<(K, I)> {
        let mut pairs = self.range(..);
        #[cfg(all(verus_keep_ghost, verus_arena))]
        proof! { verus_proofs::first_listed(self.held()); }
        pairs.next()
    }
}

/// The pairs of a range of the set, by key and then id, without the
/// bounds: one walk of the set's own range, which a range that is empty
/// by its bounds never starts.
#[cfg_attr(all(verus_keep_ghost, verus_arena), verus_verify)]
struct Pairs<'a, K, I> {
    range: Option<std::collections::btree_set::Range<'a, (K, Edge<I>)>>,
}

#[cfg_attr(all(verus_keep_ghost, verus_arena), verus_verify)]
impl<K: Copy, I: Copy> Iterator for Pairs<'_, K, I> {
    type Item = (K, I);

    #[cfg_attr(all(verus_keep_ghost, verus_arena), verifier::loop_isolation(false))]
    fn next(&mut self) -> Option<(K, I)> {
        let range = self.range.as_mut()?;
        #[cfg(all(verus_keep_ghost, verus_arena))]
        let start = verus_exec_expr!(Ghost(*range));
        #[cfg_attr(all(verus_keep_ghost, verus_arena), verus_spec(
            invariant
                verus_proofs::ats(verus_proofs::range_left(*range))
                == verus_proofs::ats(verus_proofs::range_left(start@)),
                verus_proofs::range_left(*range).len() <= verus_proofs::range_left(start@).len(),
            decreases verus_proofs::range_left(*range).len(),
        ))]
        loop {
            #[cfg(all(verus_keep_ghost, verus_arena))]
            proof! { verus_proofs::ats_front(verus_proofs::range_left(*range)); }
            if let (key, Edge::At(id)) = *range.next()? {
                return Some((key, id));
            }
        }
    }
}

impl<K: Clone, I: Clone> Clone for Index<K, I> {
    fn clone(&self) -> Self {
        Index {
            pairs: self.pairs.clone(),
        }
    }
}

/// An [`Arena`] that also answers which of its values name a key, and
/// which pair of key and value comes first, in key order and then id
/// order. A value that names several keys is found under each.
///
/// Its calls are the arena's, with the same ids, and these: a value is
/// changed only through [`replace`](Self::replace), which finds it under
/// the keys it names after the change. Two are equal, and hash alike,
/// when their arenas are: the pairs follow from the values.
#[cfg_attr(all(verus_keep_ghost, verus_arena), verus_verify)]
pub struct IndexedArena<T: Keys, const N: usize = FIXED_PLACES> {
    values: Arena<T, N>,
    index: Index<T::Key, Id<T>>,
}

#[cfg_attr(all(verus_keep_ghost, verus_arena), verus_verify)]
impl<T: Keys, const N: usize> IndexedArena<T, N> {
    /// An arena with nothing in it.
    #[cfg_attr(all(verus_keep_ghost, verus_arena), verus_spec(result =>
        ensures result.arena().empty_storage(), result.arena().valid(), result.arena().has_room(),
            result.arena().stored_live() == 0, result.arena().slot_view().len() == 0, result.indexed()
    ))]
    pub const fn new() -> Self {
        let made = IndexedArena {
            values: Arena::new(),
            index: Index::new(),
        };
        #[cfg(all(verus_keep_ghost, verus_arena))]
        proof! { verus_proofs::nothing_named(made.values); }
        made
    }

    /// Puts `value` in as [`Arena::insert`] does, under the keys it names.
    #[cfg_attr(all(verus_keep_ghost, verus_arena), verus_spec(result =>
        requires old(self).arena().valid(), old(self).arena().has_room(), old(self).indexed(),
            super::super::indexed::verus_proofs::ordered::<T::Key>(),
        ensures old(self).arena().inserted(final(self).arena(), result, value), final(self).arena().valid(),
            final(self).arena().values() == old(self).arena().values().insert(
                (result.slot_index(), result.slot_generation()), value),
            final(self).arena().resolve(result) == Some(value),
            final(self).arena().stored_live() == old(self).arena().stored_live() + 1,
            forall|id: Id<T>| old(self).arena().retired(id) ==> final(self).arena().retired(id),
            forall|id: Id<T>| old(self).arena().resolve(id).is_some() ==>
                id.slot_index() != result.slot_index()
                && final(self).arena().resolve(id) == old(self).arena().resolve(id),
            forall|id: Id<T>| id.slot_index() != result.slot_index() ==>
                final(self).arena().resolve(id) == old(self).arena().resolve(id),
            final(self).indexed()
    ))]
    pub fn insert(&mut self, value: T) -> Id<T> {
        #[cfg(all(verus_keep_ghost, verus_arena))]
        proof! { verus_proofs::ids_and_keys_ordered::<T>(); }
        let keys = value.keys();
        let id = self.values.insert(value);
        #[cfg(all(verus_keep_ghost, verus_arena))]
        proof! { verus_proofs::inserted(old(self).values, self.values, id, value); }
        self.index.add(keys, id);
        id
    }

    /// The value `id` names, if it is still here.
    #[cfg_attr(all(verus_keep_ghost, verus_arena), verus_spec(result =>
        ensures result.is_some() == self.arena().resolve(id).is_some(),
            result.is_some() ==> *result.unwrap() == self.arena().resolve(id).unwrap()
    ))]
    pub fn get(&self, id: Id<T>) -> Option<&T> {
        self.values.get(id)
    }

    /// Puts `value` in place of the value `id` names, and returns that
    /// value; `None` if `id` names nothing, which leaves the arena as it
    /// was. The value is found under the keys it names, and the set of
    /// pairs is touched only when they differ from the old value's.
    #[cfg_attr(all(verus_keep_ghost, verus_arena), verus_spec(result =>
        requires old(self).arena().valid(), old(self).indexed(),
            super::super::indexed::verus_proofs::ordered::<T::Key>(),
            vstd::laws_eq::obeys_concrete_eq::<T::Keys>(),
        ensures final(self).arena().valid(), result == old(self).arena().resolve(id),
            result.is_some() ==> final(self).arena().values() == old(self).arena().values().insert(
                (id.slot_index(), id.slot_generation()), value),
            result.is_some() ==> final(self).arena().resolve(id) == Some(value),
            result.is_some() ==> final(self).arena().slot_view() =~= old(self).arena().slot_view().update(
                id.slot_index() as int, (id.slot_generation(), Some(value))),
            result.is_none() ==> final(self).arena().values() == old(self).arena().values(),
            result.is_none() ==> final(self).arena().slot_view() == old(self).arena().slot_view(),
            result.is_some() ==> old(self).arena().value_updated(final(self).arena(), id, value),
            result.is_none() ==> old(self).arena().same_contents(final(self).arena()),
            final(self).arena().stored_live() == old(self).arena().stored_live(),
            forall|other: Id<T>| old(self).arena().retired(other) ==> final(self).arena().retired(other),
            forall|other: Id<T>| other.slot_index() != id.slot_index() ==>
                final(self).arena().resolve(other) == old(self).arena().resolve(other),
            final(self).indexed()
    ))]
    pub fn replace(&mut self, id: Id<T>, value: T) -> Option<T> {
        #[cfg(all(verus_keep_ghost, verus_arena))]
        proof! { verus_proofs::ids_and_keys_ordered::<T>(); }
        #[cfg(all(verus_keep_ghost, verus_arena))]
        let start = verus_exec_expr!(Ghost(self.values));
        let place = self.values.get_mut(id)?;
        let (before, after) = (place.keys(), value.keys());
        let old = std::mem::replace(place, value);
        #[cfg(all(verus_keep_ghost, verus_arena))]
        proof! { verus_proofs::replaced(start@, self.values, id, old, value); }
        if before != after {
            self.index.rekey(before, after, id);
        }
        Some(old)
    }

    /// Takes out the value `id` names, as [`Arena::remove`] does, and with
    /// it its keys.
    #[cfg_attr(all(verus_keep_ghost, verus_arena), verus_spec(result =>
        requires old(self).arena().valid(), old(self).indexed(),
            super::super::indexed::verus_proofs::ordered::<T::Key>(),
        ensures old(self).arena().removed(final(self).arena(), id, result), final(self).arena().valid(),
            final(self).arena().values() == old(self).arena().values().remove(
                (id.slot_index(), id.slot_generation())),
            result == old(self).arena().resolve(id), final(self).arena().resolve(id).is_none(),
            result.is_some() ==> final(self).arena().stored_live() + 1 == old(self).arena().stored_live(),
            result.is_none() ==> final(self).arena().stored_live() == old(self).arena().stored_live(),
            result.is_some() ==> final(self).arena().retired(id),
            forall|other: Id<T>| old(self).arena().retired(other) ==> final(self).arena().retired(other),
            forall|other: Id<T>| other.slot_index() != id.slot_index() ==>
                final(self).arena().resolve(other) == old(self).arena().resolve(other),
            final(self).indexed()
    ))]
    pub fn remove(&mut self, id: Id<T>) -> Option<T> {
        #[cfg(all(verus_keep_ghost, verus_arena))]
        proof! { verus_proofs::ids_and_keys_ordered::<T>(); }
        #[cfg(all(verus_keep_ghost, verus_arena))]
        proof! { verus_proofs::nothing_to_remove(self.values, id); }
        let value = self.values.remove(id)?;
        #[cfg(all(verus_keep_ghost, verus_arena))]
        proof! { verus_proofs::removed(old(self).values, self.values, id, value); }
        self.index.remove(value.keys(), id);
        Some(value)
    }

    /// Every value here, with its id, in index order.
    #[cfg_attr(all(verus_keep_ghost, verus_arena), verus_spec(result =>
        requires self.arena().valid(),
        ensures vstd::std_specs::iter::IteratorSpec::obeys_prophetic_iter_laws(&result),
            vstd::std_specs::iter::IteratorSpec::decrease(&result).is_some(),
            self.arena().iteration_from(vstd::std_specs::iter::IteratorSpec::remaining(&result), 0)
    ))]
    pub fn iter(&self) -> impl Iterator<Item = (Id<T>, &T)> {
        self.values.iter()
    }

    /// How many values are here, those that name no key included.
    #[cfg_attr(all(verus_keep_ghost, verus_arena), verus_spec(result =>
        ensures result == self.arena().stored_live(),
            self.arena().valid() ==> result == self.arena().occupied()
    ))]
    pub fn len(&self) -> usize {
        self.values.len()
    }

    /// Whether [`insert`](Self::insert) has nowhere to put a value, as
    /// [`Arena::is_full`] says.
    #[cfg_attr(all(verus_keep_ghost, verus_arena), verus_spec(result =>
        ensures result == !self.arena().has_room()
    ))]
    pub fn is_full(&self) -> bool {
        self.values.is_full()
    }

    /// Whether no value is here.
    #[cfg_attr(all(verus_keep_ghost, verus_arena), verus_spec(result =>
        ensures result == (self.arena().stored_live() == 0)
    ))]
    pub fn is_empty(&self) -> bool {
        self.values.is_empty()
    }

    /// The generation of the value in slot `index`, as
    /// [`Arena::live_generation`] gives it.
    #[cfg_attr(all(verus_keep_ghost, verus_arena), verus_spec(result =>
        ensures result == self.arena().generation_at(index)
    ))]
    pub fn live_generation(&self, index: usize) -> Option<u32> {
        self.values.live_generation(index)
    }

    /// Sets every generation to zero, as [`Arena::renumber`] does, and
    /// finds each value under its renumbered id.
    #[cfg_attr(all(verus_keep_ghost, verus_arena), verus_spec(
        requires old(self).arena().valid(), super::super::indexed::verus_proofs::ordered::<T::Key>(),
        ensures final(self).arena().stored_live() == old(self).arena().stored_live(),
            final(self).arena().slot_view() =~= old(self).arena().slot_view().map_values(
                |slot: (u32, Option<T>)| (0u32, slot.1)),
            final(self).indexed()
    ))]
    pub fn renumber(&mut self) {
        #[cfg(all(verus_keep_ghost, verus_arena))]
        proof! { verus_proofs::ids_and_keys_ordered::<T>(); crate::arena::valid_fits(self.values); }
        self.values.renumber();
        self.index = Index::new();
        let walk = self.values.scan();
        #[cfg(all(verus_keep_ghost, verus_arena))]
        let entries = verus_exec_expr!(Ghost(walk.entries_left()));
        #[cfg(all(verus_keep_ghost, verus_arena))]
        proof! { walk.entries_are_remaining(); verus_proofs::listed_all(self.values, entries@); }
        #[cfg_attr(all(verus_keep_ghost, verus_arena), verus_spec(progress =>
            invariant verus_proofs::ordered_pairs::<T::Key, Id<T>>(), self.index.only_at(),
                progress.seq() == entries@, vstd::std_specs::iter::IteratorSpec::obeys_prophetic_iter_laws(&progress.iter),
                self.index.held() == verus_proofs::listed_pairs(entries@.take(progress.index())),
        ))]
        for (id, value) in walk {
            #[cfg(all(verus_keep_ghost, verus_arena))]
            proof! { verus_proofs::listed_next(entries@, progress.index()); }
            self.index.add(value.keys(), id);
        }
    }

    /// Every value that names `key`, in id order.
    #[cfg_attr(all(verus_keep_ghost, verus_arena), verus_spec(result =>
        requires self.arena().valid(), self.indexed(), super::super::indexed::verus_proofs::ordered::<T::Key>(),
        ensures vstd::std_specs::iter::IteratorSpec::obeys_prophetic_iter_laws(&result),
            vstd::std_specs::iter::IteratorSpec::decrease(&result).is_some(),
            verus_proofs::found_ids(vstd::std_specs::iter::IteratorSpec::remaining(&result))
                == verus_proofs::named_ids(self.arena(), key),
            verus_proofs::resolved(self.arena(), vstd::std_specs::iter::IteratorSpec::remaining(&result))
    ))]
    pub fn matching(&self, key: T::Key) -> Matching<'_, T, N> {
        let one = key..=key;
        #[cfg(all(verus_keep_ghost, verus_arena))]
        proof! { verus_proofs::one_key(key, one); }
        let matching = Matching {
            found: self.range(one),
        };
        #[cfg(all(verus_keep_ghost, verus_arena))]
        proof! { verus_proofs::matching_named(self.values, key, matching); }
        matching
    }

    /// The least key any value names, with the value of least id that
    /// names it.
    #[cfg_attr(all(verus_keep_ghost, verus_arena), verus_spec(result =>
        requires self.arena().valid(), self.indexed(), super::super::indexed::verus_proofs::ordered::<T::Key>(),
        ensures verus_proofs::first_found(self.arena(), result)
    ))]
    pub fn first(&self) -> Option<(T::Key, Id<T>, &T)> {
        #[cfg(all(verus_keep_ghost, verus_arena))]
        proof! { verus_proofs::ids_and_keys_ordered::<T>(); }
        let (key, id) = self.index.first()?;
        #[cfg(all(verus_keep_ghost, verus_arena))]
        proof! { verus_proofs::least_named(self.values, key, id); }
        Some((key, id, self.values.get(id)?))
    }

    /// Every key within `keys` that a value names, with each value that
    /// names it, by key and then id.
    #[cfg_attr(all(verus_keep_ghost, verus_arena), verus_spec(result =>
        requires self.arena().valid(), self.indexed(), super::super::indexed::verus_proofs::ordered::<T::Key>(),
        ensures vstd::std_specs::iter::IteratorSpec::obeys_prophetic_iter_laws(&result),
            verus_proofs::found_pairs(vstd::std_specs::iter::IteratorSpec::remaining(&result))
                == super::super::indexed::verus_proofs::sorted(
                    super::super::indexed::verus_proofs::keyed_within(verus_proofs::pairs_of(self.arena()),
                        super::super::indexed::verus_proofs::owned(vstd::std_specs::range::RangeBoundsSpec::spec_start_bound(&keys)),
                        super::super::indexed::verus_proofs::owned(vstd::std_specs::range::RangeBoundsSpec::spec_end_bound(&keys)))),
            verus_proofs::resolved_found(self.arena(), vstd::std_specs::iter::IteratorSpec::remaining(&result))
    ))]
    pub fn range(&self, keys: impl RangeBounds<T::Key>) -> Found<'_, T, N> {
        #[cfg(all(verus_keep_ghost, verus_arena))]
        proof! {
            verus_proofs::ids_and_keys_ordered::<T>();
            verus_proofs::listed_here(self.values,
                super::super::indexed::verus_proofs::owned(vstd::std_specs::range::RangeBoundsSpec::spec_start_bound(&keys)),
                super::super::indexed::verus_proofs::owned(vstd::std_specs::range::RangeBoundsSpec::spec_end_bound(&keys)));
        }
        let found = Found {
            values: &self.values,
            pairs: self.index.range(keys),
        };
        #[cfg(all(verus_keep_ghost, verus_arena))]
        proof! { verus_proofs::found_listed(found); }
        found
    }
}

/// The keys within a range that values name, with each value that names
/// it, by key and then id: the index's pairs, each with its value.
#[cfg_attr(all(verus_keep_ghost, verus_arena), verus_verify)]
pub struct Found<'a, T: Keys, const N: usize> {
    values: &'a Arena<T, N>,
    pairs: Pairs<'a, T::Key, Id<T>>,
}

#[cfg_attr(all(verus_keep_ghost, verus_arena), verus_verify)]
impl<'a, T: Keys, const N: usize> Iterator for Found<'a, T, N> {
    type Item = (T::Key, Id<T>, &'a T);

    /// The next pair whose id names a value here. The index names only
    /// values that are here, so no pair is passed over.
    #[cfg_attr(all(verus_keep_ghost, verus_arena), verifier::loop_isolation(false))]
    fn next(&mut self) -> Option<Self::Item> {
        #[cfg(all(verus_keep_ghost, verus_arena))]
        let start = verus_exec_expr!(Ghost(*self));
        #[cfg_attr(all(verus_keep_ghost, verus_arena), verus_spec(
            invariant self.values == start@.values, self.left() == start@.left(),
                self.pairs.left().len() <= start@.pairs.left().len(),
            decreases self.pairs.left().len(),
        ))]
        loop {
            #[cfg(all(verus_keep_ghost, verus_arena))]
            let before = verus_exec_expr!(Ghost(*self));
            let (key, id) = self.pairs.next()?;
            #[cfg(all(verus_keep_ghost, verus_arena))]
            proof! { verus_proofs::found_step(before@, *self); }
            if let Some(value) = self.values.get(id) {
                return Some((key, id, value));
            }
        }
    }
}

/// The values that name one key, in id order.
#[cfg_attr(all(verus_keep_ghost, verus_arena), verus_verify)]
pub struct Matching<'a, T: Keys, const N: usize> {
    found: Found<'a, T, N>,
}

#[cfg_attr(all(verus_keep_ghost, verus_arena), verus_verify)]
impl<'a, T: Keys, const N: usize> Iterator for Matching<'a, T, N> {
    type Item = (Id<T>, &'a T);

    fn next(&mut self) -> Option<Self::Item> {
        #[cfg(all(verus_keep_ghost, verus_arena))]
        let before = verus_exec_expr!(Ghost(*self));
        let (_, id, value) = self.found.next()?;
        #[cfg(all(verus_keep_ghost, verus_arena))]
        proof! { verus_proofs::matching_step(before@, *self); }
        Some((id, value))
    }
}

impl<T: Keys, const N: usize> Default for IndexedArena<T, N> {
    fn default() -> Self {
        Self::new()
    }
}

impl<T: Keys + PartialEq, const N: usize> PartialEq for IndexedArena<T, N> {
    fn eq(&self, other: &Self) -> bool {
        self.values == other.values
    }
}

impl<T: Keys + Eq, const N: usize> Eq for IndexedArena<T, N> {}

impl<T: Keys + Hash, const N: usize> Hash for IndexedArena<T, N> {
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.values.hash(state);
    }
}

impl<T: Keys + fmt::Debug, const N: usize> fmt::Debug for IndexedArena<T, N> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.values.fmt(f)
    }
}

/// A fork has every value forked under the same id, found by the same
/// keys.
impl<T: Keys + Fork, const N: usize> Fork for IndexedArena<T, N> {
    fn fork(&self) -> Self {
        IndexedArena {
            values: self.values.fork(),
            index: self.index.clone(),
        }
    }
}

/// It holds what its values hold.
impl<T: Keys + Audit, const N: usize> Audit for IndexedArena<T, N> {
    fn audit(&self, held: &mut Held) {
        self.values.audit(held);
    }
}

/// A [`Table`] that also answers which of its values name a key, by key
/// and then by the table's own key. A value that names several keys is
/// found under each.
///
/// Its calls are the table's, and these: a value is changed only through
/// [`replace`](Self::replace), which finds it under the keys it names
/// after the change. Two are equal, and hash alike, when their tables
/// are.
#[cfg_attr(all(verus_keep_ghost, verus_arena), verus_verify)]
pub struct IndexedTable<K: Ord + Copy, V: Keys, const N: usize = FIXED_PLACES> {
    entries: Table<K, V, N>,
    index: Index<V::Key, K>,
}

#[cfg_attr(all(verus_keep_ghost, verus_arena), verus_verify)]
impl<K: Ord + Copy, V: Keys, const N: usize> IndexedTable<K, V, N> {
    /// An empty table.
    #[cfg_attr(all(verus_keep_ghost, verus_arena), verus_spec(result =>
        ensures result.table() == Map::<K, V>::empty(), result.indexed()
    ))]
    pub const fn new() -> Self {
        let made = IndexedTable {
            entries: Table::new(),
            index: Index::new(),
        };
        #[cfg(all(verus_keep_ghost, verus_arena))]
        proof! { verus_proofs::empty_table::<K, V>(); }
        made
    }

    /// How many keys it holds.
    #[cfg_attr(all(verus_keep_ghost, verus_arena), verus_spec(result =>
        requires super::super::indexed::verus_proofs::ordered::<K>(),
        ensures result == self.table().len()
    ))]
    pub fn len(&self) -> usize {
        self.entries.len()
    }

    /// Whether it holds none.
    #[cfg_attr(all(verus_keep_ghost, verus_arena), verus_spec(result =>
        ensures result == self.table().is_empty()
    ))]
    pub fn is_empty(&self) -> bool {
        self.entries.is_empty()
    }

    /// Puts `value` under `key`, and returns the value that was there.
    #[cfg_attr(all(verus_keep_ghost, verus_arena), verus_spec(result =>
        requires old(self).indexed(), super::super::indexed::verus_proofs::ordered::<K>(),
            super::super::indexed::verus_proofs::ordered::<V::Key>(),
        ensures final(self).table() == old(self).table().insert(key, value),
            result == if old(self).table().contains_key(key) { Some(old(self).table()[key]) } else { None },
            final(self).indexed()
    ))]
    pub fn insert(&mut self, key: K, value: V) -> Option<V> {
        #[cfg(all(verus_keep_ghost, verus_arena))]
        proof! {
            verus_proofs::pairs_ordered::<V::Key, K>();
            verus_proofs::table_inserted(self.entries@, key, value);
        }
        let keys = value.keys();
        let before = self.entries.insert(key, value);
        if let Some(before) = &before {
            self.index.remove(before.keys(), key);
        }
        self.index.add(keys, key);
        before
    }

    /// The value under `key`.
    #[cfg_attr(all(verus_keep_ghost, verus_arena), verus_spec(result =>
        ensures super::super::indexed::verus_proofs::ordered::<K>() ==>
            result == if self.table().contains_key(*key) { Some(&self.table()[*key]) } else { None }
    ))]
    pub fn get(&self, key: &K) -> Option<&V> {
        self.entries.get(key)
    }

    /// Puts `value` in place of the value under `key`, and returns that
    /// value; `None` if `key` holds nothing, which leaves the table as it
    /// was. The set of pairs is touched only when the keys `value` names
    /// differ from the old value's.
    #[cfg_attr(all(verus_keep_ghost, verus_arena), verus_spec(result =>
        requires old(self).indexed(), super::super::indexed::verus_proofs::ordered::<K>(),
            super::super::indexed::verus_proofs::ordered::<V::Key>(),
            vstd::laws_eq::obeys_concrete_eq::<V::Keys>(),
        ensures result == if old(self).table().contains_key(*key) { Some(old(self).table()[*key]) } else { None },
            final(self).table() == if old(self).table().contains_key(*key) {
                old(self).table().insert(*key, value)
            } else {
                old(self).table()
            },
            final(self).indexed()
    ))]
    pub fn replace(&mut self, key: &K, value: V) -> Option<V> {
        #[cfg(all(verus_keep_ghost, verus_arena))]
        proof! { verus_proofs::pairs_ordered::<V::Key, K>(); }
        #[cfg(all(verus_keep_ghost, verus_arena))]
        let start = verus_exec_expr!(Ghost(self.entries@));
        let place = self.entries.get_mut(key)?;
        let (before, after) = (place.keys(), value.keys());
        let old = std::mem::replace(place, value);
        #[cfg(all(verus_keep_ghost, verus_arena))]
        proof! { verus_proofs::table_replaced(start@, *key, old, value); }
        if before != after {
            self.index.rekey(before, after, *key);
        }
        Some(old)
    }

    /// Takes the value under `key` out.
    #[cfg_attr(all(verus_keep_ghost, verus_arena), verus_spec(result =>
        requires old(self).indexed(), super::super::indexed::verus_proofs::ordered::<K>(),
            super::super::indexed::verus_proofs::ordered::<V::Key>(),
        ensures final(self).table() == old(self).table().remove(*key),
            result == if old(self).table().contains_key(*key) { Some(old(self).table()[*key]) } else { None },
            final(self).indexed()
    ))]
    pub fn remove(&mut self, key: &K) -> Option<V> {
        #[cfg(all(verus_keep_ghost, verus_arena))]
        proof! {
            verus_proofs::pairs_ordered::<V::Key, K>();
            verus_proofs::table_removed(self.entries@, *key);
        }
        let value = self.entries.remove(key)?;
        self.index.remove(value.keys(), *key);
        Some(value)
    }

    /// The lowest key and its value.
    #[cfg_attr(all(verus_keep_ghost, verus_arena), verus_spec(result =>
        requires super::super::indexed::verus_proofs::ordered::<K>(),
        ensures match result {
            Some((key, value)) => self.table().contains_key(*key) && self.table()[*key] == *value
                && forall|other: K| #[trigger] self.table().contains_key(other) ==>
                    !(vstd::std_specs::cmp::OrdSpec::cmp_spec(key, &other) is Greater),
            None => self.table().is_empty(),
        }
    ))]
    pub fn first(&self) -> Option<(&K, &V)> {
        self.entries.first()
    }

    /// Takes the lowest key and its value out.
    #[cfg_attr(all(verus_keep_ghost, verus_arena), verus_spec(result =>
        requires old(self).indexed(), super::super::indexed::verus_proofs::ordered::<K>(),
            super::super::indexed::verus_proofs::ordered::<V::Key>(),
        ensures match result {
            Some((key, value)) => old(self).table().contains_key(key) && old(self).table()[key] == value
                && final(self).table() == old(self).table().remove(key)
                && forall|other: K| #[trigger] old(self).table().contains_key(other) ==>
                    !(vstd::std_specs::cmp::OrdSpec::cmp_spec(&key, &other) is Greater),
            None => old(self).table().is_empty() && final(self).table() == old(self).table(),
        },
            final(self).indexed()
    ))]
    pub fn pop_first(&mut self) -> Option<(K, V)> {
        #[cfg(all(verus_keep_ghost, verus_arena))]
        proof! { verus_proofs::pairs_ordered::<V::Key, K>(); }
        #[cfg(all(verus_keep_ghost, verus_arena))]
        let start = verus_exec_expr!(Ghost(self.entries@));
        let (key, value) = self.entries.pop_first()?;
        #[cfg(all(verus_keep_ghost, verus_arena))]
        proof! { verus_proofs::table_removed(start@, key); }
        self.index.remove(value.keys(), key);
        Some((key, value))
    }

    /// Every key and its value, lowest key first.
    #[cfg_attr(all(verus_keep_ghost, verus_arena), verus_spec(result =>
        requires super::super::indexed::verus_proofs::ordered::<K>(),
        ensures vstd::std_specs::iter::IteratorSpec::obeys_prophetic_iter_laws(&result),
            vstd::std_specs::iter::IteratorSpec::remaining(&result).unref().to_set() == self.table().kv_pairs(),
            vstd::std_specs::iter::IteratorSpec::remaining(&result).no_duplicates(),
            vstd::std_specs::btree::increasing_seq(
                vstd::std_specs::iter::IteratorSpec::remaining(&result).map_values(|kv: (&K, &V)| *kv.0))
    ))]
    pub fn iter(&self) -> impl Iterator<Item = (&K, &V)> {
        self.entries.iter()
    }

    /// Every key in `range` and its value, lowest key first.
    ///
    /// # Panics
    ///
    /// If `range` starts after it ends.
    #[cfg_attr(all(verus_keep_ghost, verus_arena), verus_spec(result =>
        requires super::super::indexed::verus_proofs::ordered::<K>(),
            !super::verus_proofs::bounds_cross(vstd::std_specs::range::RangeBoundsSpec::spec_start_bound(&range),
                vstd::std_specs::range::RangeBoundsSpec::spec_end_bound(&range)),
        ensures
            vstd::std_specs::iter::IteratorSpec::obeys_prophetic_iter_laws(&result),
            vstd::std_specs::iter::IteratorSpec::decrease(&result) is Some,
            super::verus_proofs::entries_within(self.table(), vstd::std_specs::iter::IteratorSpec::remaining(&result),
                vstd::std_specs::range::RangeBoundsSpec::spec_start_bound(&range),
                vstd::std_specs::range::RangeBoundsSpec::spec_end_bound(&range))
    ))]
    pub fn range(&self, range: impl RangeBounds<K>) -> impl Iterator<Item = (&K, &V)> {
        self.entries.range(range)
    }

    /// Every value that names `key`, by the table's key.
    #[cfg_attr(all(verus_keep_ghost, verus_arena), verus_spec(result =>
        requires self.indexed(), super::super::indexed::verus_proofs::ordered::<K>(),
            super::super::indexed::verus_proofs::ordered::<V::Key>(),
        ensures vstd::std_specs::iter::IteratorSpec::obeys_prophetic_iter_laws(&result),
            vstd::std_specs::iter::IteratorSpec::decrease(&result) is Some,
            super::super::indexed::verus_proofs::found_keys(vstd::std_specs::iter::IteratorSpec::remaining(&result))
                == super::super::indexed::verus_proofs::named_keys(self.table(), key),
            super::super::indexed::verus_proofs::stored(self.table(), vstd::std_specs::iter::IteratorSpec::remaining(&result))
    ))]
    pub fn matching(&self, key: V::Key) -> Matched<'_, K, V, N> {
        #[cfg(all(verus_keep_ghost, verus_arena))]
        proof! { verus_proofs::pairs_ordered::<V::Key, K>(); }
        let one = key..=key;
        #[cfg(all(verus_keep_ghost, verus_arena))]
        proof! { verus_proofs::one_key(key, one); }
        let found = Matched {
            entries: &self.entries,
            pairs: self.index.range(one),
        };
        #[cfg(all(verus_keep_ghost, verus_arena))]
        proof! { verus_proofs::matched_named(self.entries@, key, found); }
        found
    }
}

/// The values that name one key, by the table's key: the index's pairs
/// under that key, each with the value under its table key.
#[cfg_attr(all(verus_keep_ghost, verus_arena), verus_verify)]
pub struct Matched<'a, K: Ord + Copy, V: Keys, const N: usize> {
    entries: &'a Table<K, V, N>,
    pairs: Pairs<'a, V::Key, K>,
}

#[cfg_attr(all(verus_keep_ghost, verus_arena), verus_verify)]
impl<'a, K: Ord + Copy, V: Keys, const N: usize> Iterator for Matched<'a, K, V, N> {
    type Item = (K, &'a V);

    /// The next pair whose table key the table holds. The index names
    /// only keys the table holds, so no pair is passed over.
    #[cfg_attr(all(verus_keep_ghost, verus_arena), verifier::loop_isolation(false))]
    fn next(&mut self) -> Option<Self::Item> {
        #[cfg(all(verus_keep_ghost, verus_arena))]
        let start = verus_exec_expr!(Ghost(*self));
        #[cfg_attr(all(verus_keep_ghost, verus_arena), verus_spec(
            invariant self.entries == start@.entries,
                super::super::indexed::verus_proofs::ordered::<K>() ==> self.left() == start@.left(),
                self.pairs.left().len() <= start@.pairs.left().len(),
            decreases self.pairs.left().len(),
        ))]
        loop {
            #[cfg(all(verus_keep_ghost, verus_arena))]
            let before = verus_exec_expr!(Ghost(*self));
            let (_, at) = self.pairs.next()?;
            #[cfg(all(verus_keep_ghost, verus_arena))]
            proof! { verus_proofs::matched_step(before@, *self); }
            if let Some(value) = self.entries.get(&at) {
                return Some((at, value));
            }
        }
    }
}

impl<K: Ord + Copy, V: Keys, const N: usize> Default for IndexedTable<K, V, N> {
    fn default() -> Self {
        Self::new()
    }
}

impl<K: Ord + Copy, V: Keys + PartialEq, const N: usize> PartialEq for IndexedTable<K, V, N> {
    fn eq(&self, other: &Self) -> bool {
        self.entries == other.entries
    }
}

impl<K: Ord + Copy, V: Keys + Eq, const N: usize> Eq for IndexedTable<K, V, N> {}

impl<K: Ord + Copy + Hash, V: Keys + Hash, const N: usize> Hash for IndexedTable<K, V, N> {
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.entries.hash(state);
    }
}

impl<K: Ord + Copy + fmt::Debug, V: Keys + fmt::Debug, const N: usize> fmt::Debug
    for IndexedTable<K, V, N>
{
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_map().entries(self.entries.iter()).finish()
    }
}

/// A fork has every value forked under the same key, found by the same
/// keys.
impl<K: Ord + Copy + Fork, V: Keys + Fork, const N: usize> Fork for IndexedTable<K, V, N> {
    fn fork(&self) -> Self {
        IndexedTable {
            entries: self.entries.fork(),
            index: self.index.clone(),
        }
    }
}

/// It holds what its keys and values hold.
impl<K: Ord + Copy + Audit, V: Keys + Audit, const N: usize> Audit for IndexedTable<K, V, N> {
    fn audit(&self, held: &mut Held) {
        self.entries.audit(held);
    }
}

#[cfg(all(verus_keep_ghost, verus_arena))]
#[path = "../../../../verification/verus/buf/store/grown/indexed.rs"]
mod verus_proofs;
