//! The indexed containers in their scan form, for the provers: the values
//! alone, and no set beside them. Each lookup by key is a scan of the
//! values for the next pair of key and id after the last one given, a loop
//! over every slot of the arena, or over the table's places, with no
//! closures and no iterator adapters. Kani and Verus both see this form;
//! the tree form is held to it by the comparison tests.

use std::fmt;
use std::hash::{Hash, Hasher};
use std::ops::{Bound, RangeBounds};

use super::super::FIXED_PLACES;
use super::super::indexed::{Keys, Places};
use crate::arena::ArenaIter;
use crate::{Arena, Audit, Fork, Held, Id, Table};

#[cfg(all(verus_keep_ghost, verus_arena))]
use vstd::prelude::*;

/// Whether `key` is within `low` and `high`.
fn within<K: Ord>(low: &Bound<K>, high: &Bound<K>, key: &K) -> bool {
    let above = match low {
        Bound::Included(low) => key >= low,
        Bound::Excluded(low) => key > low,
        Bound::Unbounded => true,
    };
    let below = match high {
        Bound::Included(high) => key <= high,
        Bound::Excluded(high) => key < high,
        Bound::Unbounded => true,
    };
    above && below
}

/// An arena that also answers which of its values name a key, as the tree
/// form does, by a scan of its slots.
#[cfg_attr(all(verus_keep_ghost, verus_arena), verus_verify)]
pub struct IndexedArena<T: Keys, const N: usize = FIXED_PLACES> {
    values: Arena<T, N>,
}

/// The pairs of key and id within bounds, by key and then id, each found
/// by a scan of the arena's slots for the least pair after the last one.
pub struct Range<'a, T: Keys, const N: usize> {
    values: &'a Arena<T, N>,
    low: Bound<T::Key>,
    high: Bound<T::Key>,
    last: Option<(T::Key, Id<T>)>,
}

impl<'a, T: Keys, const N: usize> Iterator for Range<'a, T, N> {
    type Item = (T::Key, Id<T>, &'a T);

    fn next(&mut self) -> Option<Self::Item> {
        let mut least: Option<(T::Key, Id<T>)> = None;
        for index in 0..self.values.slots() {
            let Some(generation) = self.values.live_generation(index) else {
                continue;
            };
            let id = Id::new(index as u32, generation);
            let Some(value) = self.values.get(id) else {
                continue;
            };
            let keys = value.keys();
            for place in 0..keys.count() {
                let Some(key) = keys.place(place) else {
                    continue;
                };
                let pair = (key, id);
                if !within(&self.low, &self.high, &key) {
                    continue;
                }
                if let Some(last) = self.last
                    && pair <= last
                {
                    continue;
                }
                if let Some(best) = least
                    && pair >= best
                {
                    continue;
                }
                least = Some(pair);
            }
        }
        let (key, id) = least?;
        self.last = Some((key, id));
        Some((key, id, self.values.get(id)?))
    }
}

/// The values that name one key, in id order: one pass over the arena's
/// values, each looked at once, from the value after the last one found.
#[cfg_attr(all(verus_keep_ghost, verus_arena), verus_verify)]
pub struct Matching<'a, T: Keys, const N: usize> {
    values: ArenaIter<'a, T, N>,
    key: T::Key,
}

#[cfg_attr(all(verus_keep_ghost, verus_arena), verus_verify)]
impl<'a, T: Keys, const N: usize> Iterator for Matching<'a, T, N> {
    type Item = (Id<T>, &'a T);

    fn next(&mut self) -> Option<Self::Item> {
        #[cfg_attr(all(verus_keep_ghost, verus_arena), verus_spec(
            invariant self.passed_over(*old(self)), self.left() <= old(self).left(),
            decreases self.left(),
        ))]
        loop {
            #[cfg(all(verus_keep_ghost, verus_arena))]
            let before = verus_exec_expr!(Ghost(*self));
            let (id, value) = self.values.advance()?;
            if names(&value.keys(), self.key) {
                #[cfg(all(verus_keep_ghost, verus_arena))]
                proof! { before@.found_first(*self, (id, value)); }
                return Some((id, value));
            }
            #[cfg(all(verus_keep_ghost, verus_arena))]
            proof! { before@.skipped(*self, (id, value)); }
        }
    }
}

/// Whether one of `keys` places holds `key`.
#[cfg_attr(all(verus_keep_ghost, verus_arena), verus_verify)]
#[cfg_attr(all(verus_keep_ghost, verus_arena), verus_spec(result =>
    ensures verus_proofs::equal_keys::<K>() ==> result == verus_proofs::names_key(*keys, key)
))]
fn names<K: Copy + PartialEq>(keys: &impl Places<K>, key: K) -> bool {
    #[cfg_attr(all(verus_keep_ghost, verus_arena), verus_spec(progress =>
        invariant verus_proofs::equal_keys::<K>() ==>
            forall|place: int| 0 <= place < progress.index@ ==>
                !verus_proofs::names_at(*keys, key, place),
    ))]
    for at in 0..keys.count() {
        if matches!(keys.place(at), Some(found) if found == key) {
            #[cfg(all(verus_keep_ghost, verus_arena))]
            proof! { assert(verus_proofs::equal_keys::<K>() ==> verus_proofs::names_at(*keys, key, at as int)); }
            return true;
        }
    }
    false
}

#[cfg_attr(all(verus_keep_ghost, verus_arena), verus_verify)]
impl<T: Keys, const N: usize> IndexedArena<T, N> {
    /// An arena with nothing in it.
    #[cfg_attr(all(verus_keep_ghost, verus_arena), verus_spec(result =>
        ensures result.arena().empty_storage(), result.arena().valid(), result.arena().has_room(),
            result.arena().stored_live() == 0, result.arena().slot_view().len() == 0
    ))]
    pub const fn new() -> Self {
        IndexedArena {
            values: Arena::new(),
        }
    }

    /// Puts `value` in as [`Arena::insert`] does.
    #[cfg_attr(all(verus_keep_ghost, verus_arena), verus_spec(result =>
        requires old(self).arena().valid(), old(self).arena().has_room(),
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
                final(self).arena().resolve(id) == old(self).arena().resolve(id)
    ))]
    pub fn insert(&mut self, value: T) -> Id<T> {
        self.values.insert(value)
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
    /// was.
    #[cfg_attr(all(verus_keep_ghost, verus_arena), verus_spec(result =>
        requires old(self).arena().valid(),
        ensures final(self).arena().valid(), result == old(self).arena().resolve(id),
            result.is_some() ==> final(self).arena().values() == old(self).arena().values().insert(
                (id.slot_index(), id.slot_generation()), value),
            result.is_some() ==> final(self).arena().resolve(id) == Some(value),
            result.is_some() ==> final(self).arena().slot_view() =~= old(self).arena().slot_view().update(
                id.slot_index() as int, (id.slot_generation(), Some(value))),
            result.is_none() ==> final(self).arena().values() == old(self).arena().values(),
            result.is_none() ==> final(self).arena().slot_view() == old(self).arena().slot_view(),
            final(self).arena().stored_live() == old(self).arena().stored_live(),
            forall|other: Id<T>| old(self).arena().retired(other) ==> final(self).arena().retired(other),
            forall|other: Id<T>| other.slot_index() != id.slot_index() ==>
                final(self).arena().resolve(other) == old(self).arena().resolve(other)
    ))]
    pub fn replace(&mut self, id: Id<T>, value: T) -> Option<T> {
        Some(std::mem::replace(self.values.get_mut(id)?, value))
    }

    /// Takes out the value `id` names, as [`Arena::remove`] does.
    #[cfg_attr(all(verus_keep_ghost, verus_arena), verus_spec(result =>
        requires old(self).arena().valid(),
        ensures old(self).arena().removed(final(self).arena(), id, result), final(self).arena().valid(),
            final(self).arena().values() == old(self).arena().values().remove(
                (id.slot_index(), id.slot_generation())),
            result == old(self).arena().resolve(id), final(self).arena().resolve(id).is_none(),
            result.is_some() ==> final(self).arena().stored_live() + 1 == old(self).arena().stored_live(),
            result.is_none() ==> final(self).arena().stored_live() == old(self).arena().stored_live(),
            result.is_some() ==> final(self).arena().retired(id),
            forall|other: Id<T>| old(self).arena().retired(other) ==> final(self).arena().retired(other),
            forall|other: Id<T>| other.slot_index() != id.slot_index() ==>
                final(self).arena().resolve(other) == old(self).arena().resolve(other)
    ))]
    pub fn remove(&mut self, id: Id<T>) -> Option<T> {
        self.values.remove(id)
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

    /// Sets every generation to zero, as [`Arena::renumber`] does.
    #[cfg_attr(all(verus_keep_ghost, verus_arena), verus_spec(
        ensures final(self).arena().stored_live() == old(self).arena().stored_live(),
            final(self).arena().slot_view() =~= old(self).arena().slot_view().map_values(
                |slot: (u32, Option<T>)| (0u32, slot.1))
    ))]
    pub fn renumber(&mut self) {
        self.values.renumber();
    }

    /// Every value that names `key`, in id order.
    #[cfg_attr(all(verus_keep_ghost, verus_arena), verus_spec(result =>
        requires self.arena().valid(), verus_proofs::equal_keys::<T::Key>(),
        ensures vstd::std_specs::iter::IteratorSpec::obeys_prophetic_iter_laws(&result),
            vstd::std_specs::iter::IteratorSpec::decrease(&result).is_some(),
            self.arena().iteration_from(result.scanned(), 0),
            vstd::std_specs::iter::IteratorSpec::remaining(&result)
                == verus_proofs::named_in(result.scanned(), key)
    ))]
    pub fn matching(&self, key: T::Key) -> Matching<'_, T, N> {
        let found = Matching {
            values: self.values.scan(),
            key,
        };
        #[cfg(all(verus_keep_ghost, verus_arena))]
        proof! { found.inner_is_remaining(); }
        found
    }

    /// The least key any value names, with the value of least id that
    /// names it.
    #[cfg_attr(all(verus_keep_ghost, verus_arena), verifier::external)]
    pub fn first(&self) -> Option<(T::Key, Id<T>, &T)> {
        self.range(..).next()
    }

    /// Every key within `keys` that a value names, with each value that
    /// names it, by key and then id.
    #[cfg_attr(all(verus_keep_ghost, verus_arena), verifier::external)]
    pub fn range(&self, keys: impl RangeBounds<T::Key>) -> Range<'_, T, N> {
        Range {
            values: &self.values,
            low: keys.start_bound().cloned(),
            high: keys.end_bound().cloned(),
            last: None,
        }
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

/// A fork has every value forked under the same id.
impl<T: Keys + Fork, const N: usize> Fork for IndexedArena<T, N> {
    fn fork(&self) -> Self {
        IndexedArena {
            values: self.values.fork(),
        }
    }
}

/// It holds what its values hold.
impl<T: Keys + Audit, const N: usize> Audit for IndexedArena<T, N> {
    fn audit(&self, held: &mut Held) {
        self.values.audit(held);
    }
}

/// A table that also answers which of its values name a key, as the tree
/// form does, by a scan of its places.
pub struct IndexedTable<K: Ord + Copy, V: Keys, const N: usize = FIXED_PLACES> {
    entries: Table<K, V, N>,
}

/// The values that name one key, by the table's key, each found by a scan
/// of the table for the least key after the last one given.
pub struct Matched<'a, K: Ord + Copy, V: Keys, const N: usize> {
    entries: &'a Table<K, V, N>,
    key: V::Key,
    last: Option<K>,
}

impl<'a, K: Ord + Copy, V: Keys, const N: usize> Iterator for Matched<'a, K, V, N> {
    type Item = (K, &'a V);

    fn next(&mut self) -> Option<Self::Item> {
        let mut least: Option<(K, &'a V)> = None;
        for (&at, value) in self.entries.iter() {
            if let Some(last) = self.last
                && at <= last
            {
                continue;
            }
            if let Some((best, _)) = least
                && at >= best
            {
                continue;
            }
            let mut names = false;
            let keys = value.keys();
            for place in 0..keys.count() {
                if keys.place(place) == Some(self.key) {
                    names = true;
                }
            }
            if names {
                least = Some((at, value));
            }
        }
        let (at, value) = least?;
        self.last = Some(at);
        Some((at, value))
    }
}

impl<K: Ord + Copy, V: Keys, const N: usize> IndexedTable<K, V, N> {
    /// An empty table.
    pub const fn new() -> Self {
        IndexedTable {
            entries: Table::new(),
        }
    }

    /// How many keys it holds.
    pub fn len(&self) -> usize {
        self.entries.len()
    }

    /// Whether it holds none.
    pub fn is_empty(&self) -> bool {
        self.entries.is_empty()
    }

    /// Puts `value` under `key`, and returns the value that was there.
    pub fn insert(&mut self, key: K, value: V) -> Option<V> {
        self.entries.insert(key, value)
    }

    /// The value under `key`.
    pub fn get(&self, key: &K) -> Option<&V> {
        self.entries.get(key)
    }

    /// Puts `value` in place of the value under `key`, and returns that
    /// value; `None` if `key` holds nothing, which leaves the table as it
    /// was.
    pub fn replace(&mut self, key: &K, value: V) -> Option<V> {
        Some(std::mem::replace(self.entries.get_mut(key)?, value))
    }

    /// Takes the value under `key` out.
    pub fn remove(&mut self, key: &K) -> Option<V> {
        self.entries.remove(key)
    }

    /// The lowest key and its value.
    pub fn first(&self) -> Option<(&K, &V)> {
        self.entries.first()
    }

    /// Takes the lowest key and its value out.
    pub fn pop_first(&mut self) -> Option<(K, V)> {
        self.entries.pop_first()
    }

    /// Every key and its value, lowest key first.
    pub fn iter(&self) -> impl Iterator<Item = (&K, &V)> {
        self.entries.iter()
    }

    /// Every key in `range` and its value, lowest key first.
    ///
    /// # Panics
    ///
    /// If `range` starts after it ends.
    pub fn range(&self, range: impl RangeBounds<K>) -> impl Iterator<Item = (&K, &V)> {
        self.entries.range(range)
    }

    /// Every value that names `key`, by the table's key.
    pub fn matching(&self, key: V::Key) -> Matched<'_, K, V, N> {
        Matched {
            entries: &self.entries,
            key,
            last: None,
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

/// A fork has every value forked under the same key.
impl<K: Ord + Copy + Fork, V: Keys + Fork, const N: usize> Fork for IndexedTable<K, V, N> {
    fn fork(&self) -> Self {
        IndexedTable {
            entries: self.entries.fork(),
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
#[path = "../../../../verification/verus/buf/store/fixed/indexed.rs"]
mod verus_proofs;
