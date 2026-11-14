//! The indexed containers in their tree form: the values, and beside them
//! a set of (key, id) pairs that every insert, remove, change, fork and
//! renumbering puts right, so a lookup by key is a walk of the set.

use std::collections::BTreeSet;
use std::fmt;
use std::hash::{Hash, Hasher};
use std::ops::{Bound, Deref, DerefMut, RangeBounds};

use super::super::FIXED_PLACES;
use super::super::indexed::{Keys, Places};
use crate::{Arena, Audit, Fork, Held, Id, Table};

#[cfg(all(verus_keep_ghost, verus_arena))]
use vstd::prelude::*;

/// Whether one of `keys` places holds `key`.
#[cfg_attr(all(verus_keep_ghost, verus_arena), verus_verify)]
fn names<K: Copy + PartialEq>(keys: &impl Places<K>, key: K) -> bool {
    for at in 0..keys.count() {
        if keys.place(at) == Some(key) {
            return true;
        }
    }
    false
}

/// A place in the set of pairs: below every id under a key, at one, or
/// above every one, so that a range of keys is a range of pairs. The set
/// holds only `At` pairs; `Low` and `High` are bounds of a range.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
#[cfg_attr(all(verus_keep_ghost, verus_arena), verus_verify)]
enum Edge<I> {
    Low,
    At(I),
    High,
}

/// The pairs of key and id.
#[cfg_attr(all(verus_keep_ghost, verus_arena), verus_verify)]
struct Index<K, I> {
    pairs: BTreeSet<(K, Edge<I>)>,
}

#[cfg_attr(all(verus_keep_ghost, verus_arena), verus_verify)]
impl<K: Ord + Copy, I: Ord + Copy> Index<K, I> {
    const fn new() -> Self {
        Index {
            pairs: BTreeSet::new(),
        }
    }

    fn add(&mut self, keys: impl Places<K>, id: I) {
        for at in 0..keys.count() {
            if let Some(key) = keys.place(at) {
                self.pairs.insert((key, Edge::At(id)));
            }
        }
    }

    fn remove(&mut self, keys: impl Places<K>, id: I) {
        for at in 0..keys.count() {
            if let Some(key) = keys.place(at) {
                self.pairs.remove(&(key, Edge::At(id)));
            }
        }
    }

    /// Moves `id` from the keys it named `before` to those it names
    /// `after`: out from under each key it no longer names, and in under
    /// each it names anew. A value names few keys, so each is looked for
    /// in the other list by a walk of it. Only for keys that changed.
    #[cold]
    fn rekey<J: Places<K>>(&mut self, before: J, after: J, id: I) {
        for at in 0..before.count() {
            match before.place(at) {
                Some(key) if !names(&after, key) => {
                    self.pairs.remove(&(key, Edge::At(id)));
                }
                _ => {}
            }
        }
        for at in 0..after.count() {
            match after.place(at) {
                Some(key) if !names(&before, key) => {
                    self.pairs.insert((key, Edge::At(id)));
                }
                _ => {}
            }
        }
    }

    #[cfg_attr(all(verus_keep_ghost, verus_arena), verifier::external)]
    /// The pairs whose key is within `keys`, by key and then id.
    fn range(&self, keys: impl RangeBounds<K>) -> impl Iterator<Item = (K, I)> + '_ {
        use Bound::{Excluded, Included, Unbounded};
        let (low, high) = (keys.start_bound().cloned(), keys.end_bound().cloned());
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
        (!empty)
            .then(|| self.pairs.range((from, to)))
            .into_iter()
            .flatten()
            .filter_map(|&(key, at)| match at {
                Edge::At(id) => Some((key, id)),
                Edge::Low | Edge::High => None,
            })
    }

    #[cfg_attr(all(verus_keep_ghost, verus_arena), verifier::external)]
    fn first(&self) -> Option<(K, I)> {
        match *self.pairs.first()? {
            (key, Edge::At(id)) => Some((key, id)),
            (_, Edge::Low | Edge::High) => None,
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

/// A value of an [`IndexedArena`] or an [`IndexedTable`], to change. When
/// it is dropped, the unwinding of a panic included, the container finds
/// the value under the keys it names then.
pub struct Changing<'a, V: Keys, I: Ord + Copy> {
    value: &'a mut V,
    index: &'a mut Index<V::Key, I>,
    id: I,
    before: V::Keys,
}

impl<'a, V: Keys, I: Ord + Copy> Changing<'a, V, I> {
    fn new(value: &'a mut V, index: &'a mut Index<V::Key, I>, id: I) -> Self {
        let before = value.keys();
        Changing {
            value,
            index,
            id,
            before,
        }
    }
}

impl<V: Keys, I: Ord + Copy> Deref for Changing<'_, V, I> {
    type Target = V;

    fn deref(&self) -> &V {
        self.value
    }
}

impl<V: Keys, I: Ord + Copy> DerefMut for Changing<'_, V, I> {
    fn deref_mut(&mut self) -> &mut V {
        self.value
    }
}

impl<V: Keys, I: Ord + Copy> Drop for Changing<'_, V, I> {
    fn drop(&mut self) {
        // Most changes name the same keys as before: then the tree is not
        // touched, and the keys taken when the guard opened are compared
        // where they lie, not copied out first.
        let after = self.value.keys();
        if self.before != after {
            self.index.rekey(self.before, after, self.id);
        }
    }
}

/// An [`Arena`] that also answers which of its values name a key, and
/// which pair of key and value comes first, in key order and then id
/// order. A value that names several keys is found under each.
///
/// Its calls are the arena's, with the same ids, and these: a value is
/// changed through [`get_mut`](Self::get_mut), whose guard puts the
/// value's keys right when it is dropped. Two are equal, and hash alike,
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
            result.arena().stored_live() == 0, result.arena().slot_view().len() == 0
    ))]
    pub const fn new() -> Self {
        IndexedArena {
            values: Arena::new(),
            index: Index::new(),
        }
    }

    /// Puts `value` in as [`Arena::insert`] does, under the keys it names.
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
        let keys = value.keys();
        let id = self.values.insert(value);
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

    #[cfg_attr(all(verus_keep_ghost, verus_arena), verifier::external)]
    /// The value `id` names, if it is still here, to change.
    pub fn get_mut(&mut self, id: Id<T>) -> Option<Changing<'_, T, Id<T>>> {
        let value = self.values.get_mut(id)?;
        Some(Changing::new(value, &mut self.index, id))
    }

    /// Puts `value` in place of the value `id` names, and returns that
    /// value; `None` if `id` names nothing, which leaves the arena as it
    /// was. The value is found under the keys it names, and the set of
    /// pairs is touched only when they differ from the old value's.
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
        let place = self.values.get_mut(id)?;
        let (before, after) = (place.keys(), value.keys());
        let old = std::mem::replace(place, value);
        if before != after {
            self.index.rekey(before, after, id);
        }
        Some(old)
    }

    /// Takes out the value `id` names, as [`Arena::remove`] does, and with
    /// it its keys.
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
        let value = self.values.remove(id)?;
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

    #[cfg_attr(all(verus_keep_ghost, verus_arena), verifier::external)]
    /// Whether no value is here.
    pub fn is_empty(&self) -> bool {
        self.values.is_empty()
    }

    #[cfg_attr(all(verus_keep_ghost, verus_arena), verifier::external)]
    /// The generation of the value in slot `index`, as
    /// [`Arena::live_generation`] gives it.
    pub fn live_generation(&self, index: usize) -> Option<u32> {
        self.values.live_generation(index)
    }

    #[cfg_attr(all(verus_keep_ghost, verus_arena), verifier::external)]
    /// Sets every generation to zero, as [`Arena::renumber`] does, and
    /// finds each value under its renumbered id.
    pub fn renumber(&mut self) {
        self.values.renumber();
        self.index = Index::new();
        for (id, value) in self.values.iter() {
            self.index.add(value.keys(), id);
        }
    }

    #[cfg_attr(all(verus_keep_ghost, verus_arena), verifier::external)]
    /// Every value that names `key`, in id order.
    pub fn matching(&self, key: T::Key) -> impl Iterator<Item = (Id<T>, &T)> {
        self.range(key..=key).map(|(_, id, value)| (id, value))
    }

    #[cfg_attr(all(verus_keep_ghost, verus_arena), verifier::external)]
    /// The least key any value names, with the value of least id that
    /// names it.
    pub fn first(&self) -> Option<(T::Key, Id<T>, &T)> {
        let (key, id) = self.index.first()?;
        Some((key, id, self.values.get(id)?))
    }

    #[cfg_attr(all(verus_keep_ghost, verus_arena), verifier::external)]
    /// Every key within `keys` that a value names, with each value that
    /// names it, by key and then id.
    pub fn range(
        &self,
        keys: impl RangeBounds<T::Key>,
    ) -> impl Iterator<Item = (T::Key, Id<T>, &T)> {
        let values = &self.values;
        self.index.range(keys).map(|(key, id)| {
            (
                key,
                id,
                values.get(id).expect("a value found by a key is here"),
            )
        })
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
/// Its calls are the table's, and these: a value is changed through
/// [`get_mut`](Self::get_mut), whose guard puts the value's keys right
/// when it is dropped. Two are equal, and hash alike, when their tables
/// are.
#[cfg_attr(all(verus_keep_ghost, verus_arena), verus_verify)]
pub struct IndexedTable<K: Ord + Copy, V: Keys, const N: usize = FIXED_PLACES> {
    entries: Table<K, V, N>,
    index: Index<V::Key, K>,
}

impl<K: Ord + Copy, V: Keys, const N: usize> IndexedTable<K, V, N> {
    /// An empty table.
    pub const fn new() -> Self {
        IndexedTable {
            entries: Table::new(),
            index: Index::new(),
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
        let keys = value.keys();
        let before = self.entries.insert(key, value);
        if let Some(before) = &before {
            self.index.remove(before.keys(), key);
        }
        self.index.add(keys, key);
        before
    }

    /// The value under `key`.
    pub fn get(&self, key: &K) -> Option<&V> {
        self.entries.get(key)
    }

    /// The value under `key`, to change.
    pub fn get_mut(&mut self, key: &K) -> Option<Changing<'_, V, K>> {
        let value = self.entries.get_mut(key)?;
        Some(Changing::new(value, &mut self.index, *key))
    }

    /// Puts `value` in place of the value under `key`, and returns that
    /// value; `None` if `key` holds nothing, which leaves the table as it
    /// was. The set of pairs is touched only when the keys `value` names
    /// differ from the old value's.
    pub fn replace(&mut self, key: &K, value: V) -> Option<V> {
        let place = self.entries.get_mut(key)?;
        let (before, after) = (place.keys(), value.keys());
        let old = std::mem::replace(place, value);
        if before != after {
            self.index.rekey(before, after, *key);
        }
        Some(old)
    }

    /// Takes the value under `key` out.
    pub fn remove(&mut self, key: &K) -> Option<V> {
        let value = self.entries.remove(key)?;
        self.index.remove(value.keys(), *key);
        Some(value)
    }

    /// The lowest key and its value.
    pub fn first(&self) -> Option<(&K, &V)> {
        self.entries.first()
    }

    /// Takes the lowest key and its value out.
    pub fn pop_first(&mut self) -> Option<(K, V)> {
        let (key, value) = self.entries.pop_first()?;
        self.index.remove(value.keys(), key);
        Some((key, value))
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
    pub fn matching(&self, key: V::Key) -> impl Iterator<Item = (K, &V)> {
        let entries = &self.entries;
        self.index.range(key..=key).map(|(_, at)| {
            (
                at,
                entries.get(&at).expect("a value found by a key is here"),
            )
        })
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
