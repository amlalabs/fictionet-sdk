//! The indexed containers in their scan form, for Kani: the values alone,
//! and no set beside them. Each lookup by key is a scan of the values for
//! the next pair of key and id after the last one given, a loop over the
//! arena's `N` slots, or over the table's places, with no closures and no
//! iterator adapters, as the other containers are written for Kani.

use std::fmt;
use std::hash::{Hash, Hasher};
use std::marker::PhantomData;
use std::ops::{Bound, Deref, DerefMut, RangeBounds};

use super::super::FIXED_PLACES;
use super::super::indexed::Keys;
use crate::{Arena, Audit, Fork, Held, Id, Table};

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

/// A value of an [`IndexedArena`] or an [`IndexedTable`], to change. The
/// scan form keeps nothing beside its values, so there is nothing to put
/// right when it is dropped.
pub struct Changing<'a, V: Keys, I> {
    value: &'a mut V,
    of: PhantomData<fn() -> I>,
}

impl<'a, V: Keys, I> Changing<'a, V, I> {
    fn new(value: &'a mut V) -> Self {
        Changing {
            value,
            of: PhantomData,
        }
    }
}

impl<V: Keys, I> Deref for Changing<'_, V, I> {
    type Target = V;

    fn deref(&self) -> &V {
        self.value
    }
}

impl<V: Keys, I> DerefMut for Changing<'_, V, I> {
    fn deref_mut(&mut self) -> &mut V {
        self.value
    }
}

/// An arena that also answers which of its values name a key, as the tree
/// form does, by a scan of its slots.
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
        for index in 0..N {
            let Some(generation) = self.values.live_generation(index) else {
                continue;
            };
            let id = Id::new(index as u32, generation);
            let Some(value) = self.values.get(id) else {
                continue;
            };
            for key in value.keys() {
                let Some(key) = key else {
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

/// The values that name one key, in id order.
pub struct Matching<'a, T: Keys, const N: usize> {
    range: Range<'a, T, N>,
}

impl<'a, T: Keys, const N: usize> Iterator for Matching<'a, T, N> {
    type Item = (Id<T>, &'a T);

    fn next(&mut self) -> Option<Self::Item> {
        let (_, id, value) = self.range.next()?;
        Some((id, value))
    }
}

impl<T: Keys, const N: usize> IndexedArena<T, N> {
    /// An arena with nothing in it.
    pub const fn new() -> Self {
        IndexedArena {
            values: Arena::new(),
        }
    }

    /// Puts `value` in as [`Arena::insert`] does.
    pub fn insert(&mut self, value: T) -> Id<T> {
        self.values.insert(value)
    }

    /// The value `id` names, if it is still here.
    pub fn get(&self, id: Id<T>) -> Option<&T> {
        self.values.get(id)
    }

    /// The value `id` names, if it is still here, to change.
    pub fn get_mut(&mut self, id: Id<T>) -> Option<Changing<'_, T, Id<T>>> {
        Some(Changing::new(self.values.get_mut(id)?))
    }

    /// Takes out the value `id` names, as [`Arena::remove`] does.
    pub fn remove(&mut self, id: Id<T>) -> Option<T> {
        self.values.remove(id)
    }

    /// Every value here, with its id, in index order.
    pub fn iter(&self) -> impl Iterator<Item = (Id<T>, &T)> {
        self.values.iter()
    }

    /// How many values are here, those that name no key included.
    pub fn len(&self) -> usize {
        self.values.len()
    }

    /// Whether no value is here.
    pub fn is_empty(&self) -> bool {
        self.values.is_empty()
    }

    /// The generation of the value in slot `index`, as
    /// [`Arena::live_generation`] gives it.
    pub fn live_generation(&self, index: usize) -> Option<u32> {
        self.values.live_generation(index)
    }

    /// Sets every generation to zero, as [`Arena::renumber`] does.
    pub fn renumber(&mut self) {
        self.values.renumber();
    }

    /// Every value that names `key`, in id order.
    pub fn matching(&self, key: T::Key) -> Matching<'_, T, N> {
        Matching {
            range: self.range(key..=key),
        }
    }

    /// The least key any value names, with the value of least id that
    /// names it.
    pub fn first(&self) -> Option<(T::Key, Id<T>, &T)> {
        self.range(..).next()
    }

    /// Every key within `keys` that a value names, with each value that
    /// names it, by key and then id.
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

/// The pairs of a value's key and the table's key, with the key within
/// bounds, by the value's key and then the table's, each found by a scan
/// of the table for the least pair after the last one.
pub struct Keyed<'a, K: Ord + Copy, V: Keys, const N: usize> {
    entries: &'a Table<K, V, N>,
    low: Bound<V::Key>,
    high: Bound<V::Key>,
    last: Option<(V::Key, K)>,
}

impl<'a, K: Ord + Copy, V: Keys, const N: usize> Iterator for Keyed<'a, K, V, N> {
    type Item = (V::Key, K, &'a V);

    fn next(&mut self) -> Option<Self::Item> {
        let mut least: Option<(V::Key, K, &'a V)> = None;
        for (&at, value) in self.entries.iter() {
            for key in value.keys() {
                let Some(key) = key else {
                    continue;
                };
                if !within(&self.low, &self.high, &key) {
                    continue;
                }
                if let Some(last) = self.last
                    && (key, at) <= last
                {
                    continue;
                }
                if let Some((best, best_at, _)) = least
                    && (key, at) >= (best, best_at)
                {
                    continue;
                }
                least = Some((key, at, value));
            }
        }
        let (key, at, value) = least?;
        self.last = Some((key, at));
        Some((key, at, value))
    }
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
            for key in value.keys() {
                if key == Some(self.key) {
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

    /// The value under `key`, to change.
    pub fn get_mut(&mut self, key: &K) -> Option<Changing<'_, V, K>> {
        Some(Changing::new(self.entries.get_mut(key)?))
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

    /// Every key within `keys` that a value names, with the table's key
    /// and the value, by the value's key and then the table's.
    pub fn keyed(&self, keys: impl RangeBounds<V::Key>) -> Keyed<'_, K, V, N> {
        Keyed {
            entries: &self.entries,
            low: keys.start_bound().cloned(),
            high: keys.end_bound().cloned(),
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
