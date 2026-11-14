//! The containers as arrays of `N` places with a length, for Kani, where
//! `N` is the container's proof size, [`FIXED_PLACES`] unless its
//! declaration says otherwise. Each call is a plain scan of the array, and
//! nothing is allocated. Each panics when it is full.
//!
//! Every loop, iterators included, counts over the place numbers `0..N`,
//! so none runs more than `N` times, and a place past the length is passed
//! over by a test on the length. A loop that stops at the length instead
//! was tried and cost more: Kani often cannot see what the length is,
//! unrolls such a loop to the harness's bound, and keeps every turn. Over
//! the arena's harnesses it doubled the formula of a one-call harness and
//! took one that had passed past the 12 GiB cap. A harness over these
//! containers keeps its bound a little above the largest proof size it
//! reaches.
//!
//! In each, the places below the length hold an item and the places from
//! the length on are empty.

use std::cmp::Ordering;
use std::hash::{Hash, Hasher};
use std::ops::{Bound, RangeBounds};

use super::FIXED_PLACES;
use crate::{Audit, Fork};

pub(super) mod indexed;

pub use indexed::{IndexedArena, IndexedTable};

#[cfg(all(verus_keep_ghost, verus_fixed))]
use vstd::{laws_cmp::obeys_cmp, laws_eq::obeys_concrete_eq, prelude::*, std_specs::cmp::OrdSpec};

/// A sequence of items, added and taken at the end.
#[derive(Fork, Audit, PartialEq, Eq, Hash)]
#[cfg_attr(all(verus_keep_ghost, verus_fixed), verus_verify)]
pub struct Seq<T, const N: usize = FIXED_PLACES> {
    items: [Option<T>; N],
    len: usize,
}

#[cfg_attr(all(verus_keep_ghost, verus_fixed), verus_verify)]
impl<T, const N: usize> Seq<T, N> {
    #[cfg_attr(all(verus_keep_ghost, verus_fixed), verifier::external)]
    pub const fn new() -> Seq<T, N> {
        Seq {
            items: [const { None }; N],
            len: 0,
        }
    }

    /// Room is fixed in this form, so `capacity` is not used.
    #[cfg_attr(all(verus_keep_ghost, verus_fixed), verifier::external)]
    pub fn with_capacity(capacity: usize) -> Seq<T, N> {
        let _ = capacity;
        Seq::new()
    }

    #[cfg_attr(all(verus_keep_ghost, verus_fixed), verus_spec(result =>
        ensures result == self@.len()
    ))]
    pub fn len(&self) -> usize {
        self.len
    }

    #[cfg_attr(all(verus_keep_ghost, verus_fixed), verus_spec(result =>
        ensures result == (self@.len() == 0)
    ))]
    pub fn is_empty(&self) -> bool {
        self.len == 0
    }

    #[cfg_attr(all(verus_keep_ghost, verus_fixed), verus_spec(result =>
        ensures result == N
    ))]
    pub fn capacity(&self) -> usize {
        N
    }

    /// # Panics
    ///
    /// When all the places are taken.
    #[cfg_attr(all(verus_keep_ghost, verus_fixed), verus_spec(
        requires old(self).well_formed(), old(self)@.len() < N,
        ensures final(self).well_formed(), final(self)@ == old(self)@.push(value)
    ))]
    pub fn push(&mut self, value: T) {
        assert!(self.len < N, "a fixed sequence is full");
        self.items[self.len] = Some(value);
        self.len += 1;
    }

    #[cfg_attr(all(verus_keep_ghost, verus_fixed), verus_spec(result =>
        requires old(self).well_formed(),
        ensures
            final(self).well_formed(),
            old(self)@.len() == 0 ==> result == None && final(self)@ == old(self)@,
            old(self)@.len() > 0 ==> result == Some(old(self)@.last())
                && final(self)@ == old(self)@.drop_last()
    ))]
    pub fn pop(&mut self) -> Option<T> {
        if self.len == 0 {
            return None;
        }
        self.len -= 1;
        self.items[self.len].take()
    }

    #[cfg_attr(all(verus_keep_ghost, verus_fixed), verus_spec(result =>
        requires self.well_formed(),
        ensures
            index < self@.len() ==> result == Some(&self@[index as int]),
            index >= self@.len() ==> result == None
    ))]
    pub fn get(&self, index: usize) -> Option<&T> {
        if index < self.len {
            self.items[index].as_ref()
        } else {
            None
        }
    }

    #[cfg_attr(all(verus_keep_ghost, verus_fixed), verus_spec(result =>
        requires old(self).well_formed(),
        ensures
            final(self).well_formed(),
            index < old(self)@.len() ==> result.is_some()
                && *result.unwrap() == old(self)@[index as int]
                && final(self)@ == old(self)@.update(index as int, *final(result.unwrap())),
            index >= old(self)@.len() ==> result.is_none() && final(self)@ == old(self)@
    ))]
    pub fn get_mut(&mut self, index: usize) -> Option<&mut T> {
        if index < self.len {
            self.items[index].as_mut()
        } else {
            None
        }
    }

    /// # Panics
    ///
    /// If `index` is past the end, or all the places are taken.
    #[cfg_attr(all(verus_keep_ghost, verus_fixed), verus_spec(
        requires old(self).well_formed(), index <= old(self)@.len(), old(self)@.len() < N,
        ensures final(self).well_formed(), final(self)@ == old(self)@.insert(index as int, value)
    ))]
    pub fn insert(&mut self, index: usize, value: T) {
        assert!(index <= self.len, "an insert past the end of a sequence");
        self.push(value);
        // The new item is at the end; move it down to `index`.
        #[cfg_attr(all(verus_keep_ghost, verus_fixed), verus_spec(progress =>
            invariant old(self).well_formed(), index <= old(self)@.len() < N, self.well_formed(),
                self@ == old(self)@.insert(verus_proofs::insertion_place(
                    index as int, old(self)@.len() as int, N as int - 1 - progress.index@), value),
        ))]
        for place in (1..N).rev() {
            #[cfg(all(verus_keep_ghost, verus_fixed))]
            let before = verus_exec_expr!(Ghost(*self));
            if index < place && place < self.len {
                self.items.swap(place - 1, place);
            }
            #[cfg(all(verus_keep_ghost, verus_fixed))]
            proof! { Self::moved_down(old(self)@, before@, *self, index as int, place as int, progress.index@, value); }
        }
    }

    #[cfg_attr(all(verus_keep_ghost, verus_fixed), verifier::external)]
    pub fn partition_point(&self, mut pred: impl FnMut(&T) -> bool) -> usize {
        for index in 0..N {
            match self.get(index) {
                Some(item) if pred(item) => {}
                _ => return index.min(self.len),
            }
        }
        self.len
    }

    /// Keeps the items that answer `true` to `keep`, in their order, and
    /// drops the rest: each kept item moves down to the next free place.
    #[cfg_attr(all(verus_keep_ghost, verus_fixed), verifier::external)]
    pub fn retain(&mut self, mut keep: impl FnMut(&T) -> bool) {
        let mut kept = 0;
        for place in 0..N {
            if place < self.len
                && let Some(item) = self.items[place].take()
                && keep(&item)
            {
                self.items[kept] = Some(item);
                kept += 1;
            }
        }
        self.len = kept;
    }

    /// The items are the places up to the first empty one. Each step of
    /// the iterator looks at one place, with no loop of its own, so a
    /// loop over a sequence unrolls once per place and not once per
    /// place for each place. It counts over the place numbers `0..N`, as
    /// every loop here does, so a proof sees at most `N` steps even where
    /// it cannot tell which sequence it is reading.
    #[cfg_attr(all(verus_keep_ghost, verus_fixed), verifier::external)]
    pub fn iter(&self) -> impl Iterator<Item = &T> {
        (0..N).map_while(|place| self.items[place].as_ref())
    }
}

impl<T, const N: usize> Default for Seq<T, N> {
    fn default() -> Seq<T, N> {
        Seq::new()
    }
}

/// A queue: items go in at the back and come out at the front. The items
/// sit in a ring that starts at `head`.
#[derive(Fork, Audit)]
#[cfg_attr(all(verus_keep_ghost, verus_fixed), verus_verify)]
pub struct Fifo<T, const N: usize = FIXED_PLACES> {
    items: [Option<T>; N],
    head: usize,
    len: usize,
}

#[cfg_attr(all(verus_keep_ghost, verus_fixed), verus_verify)]
impl<T, const N: usize> Fifo<T, N> {
    #[cfg_attr(all(verus_keep_ghost, verus_fixed), verifier::external)]
    pub const fn new() -> Fifo<T, N> {
        Fifo {
            items: [const { None }; N],
            head: 0,
            len: 0,
        }
    }

    #[cfg_attr(all(verus_keep_ghost, verus_fixed), verus_spec(result =>
        ensures result == self.count()
    ))]
    pub fn len(&self) -> usize {
        self.len
    }

    #[cfg_attr(all(verus_keep_ghost, verus_fixed), verus_spec(result =>
        ensures result == (self.count() == 0)
    ))]
    pub fn is_empty(&self) -> bool {
        self.len == 0
    }

    /// # Panics
    ///
    /// When all the places are taken.
    #[cfg_attr(all(verus_keep_ghost, verus_fixed), verus_spec(
        requires old(self).well_formed(), old(self).count() < N,
            old(self).head() + old(self).count() <= usize::MAX,
        ensures final(self).well_formed(), final(self).count() == old(self).count() + 1,
            final(self)@ == old(self)@.push(value),
            final(self).head() == old(self).head(),
            final(self).places() == old(self).places().update(
                ((old(self).head() + old(self).count()) % (N as nat)) as int, Some(value))
    ))]
    pub fn push_back(&mut self, value: T) {
        assert!(self.len < N, "a fixed queue is full");
        self.items[(self.head + self.len) % N] = Some(value);
        self.len += 1;
        #[cfg(all(verus_keep_ghost, verus_fixed))]
        proof! { Self::pushed_back(*old(self), *self, value); }
    }

    #[cfg_attr(all(verus_keep_ghost, verus_fixed), verus_spec(result =>
        requires old(self).well_formed(),
        ensures final(self).well_formed(),
            old(self).count() == 0 ==> final(self)@ == old(self)@,
            old(self).count() > 0 ==> result == Some(old(self)@[0])
                && final(self)@ == old(self)@.subrange(1, old(self)@.len() as int),
            old(self).count() == 0 ==> result == None && final(self).places() == old(self).places()
                && final(self).count() == old(self).count() && final(self).head() == old(self).head(),
            old(self).count() > 0 ==> result == old(self).places()[old(self).head() as int]
                && final(self).places() == old(self).places().update(old(self).head() as int, None)
                && final(self).count() + 1 == old(self).count()
                && final(self).head() == (old(self).head() + 1) % (N as nat)
    ))]
    pub fn pop_front(&mut self) -> Option<T> {
        if self.len == 0 {
            return None;
        }
        let value = self.items[self.head].take();
        self.head = (self.head + 1) % N;
        self.len -= 1;
        #[cfg(all(verus_keep_ghost, verus_fixed))]
        proof! { Self::popped_front(*old(self), *self); }
        value
    }

    #[cfg_attr(all(verus_keep_ghost, verus_fixed), verus_spec(result =>
        requires self.well_formed(),
        ensures result == if self@.len() == 0 { None } else { Some(&self@[0]) },
        match result {
            Some(value) => self.count() > 0 && self.places()[self.head() as int] == Some(*value),
            None => self.count() == 0 || self.places()[self.head() as int] == None,
        }
    ))]
    pub fn front(&self) -> Option<&T> {
        if self.len == 0 {
            None
        } else {
            #[cfg(all(verus_keep_ghost, verus_fixed))]
            proof! { self.front_place(); }
            self.items[self.head].as_ref()
        }
    }

    #[cfg_attr(all(verus_keep_ghost, verus_fixed), verifier::external)]
    pub fn iter(&self) -> impl Iterator<Item = &T> {
        (0..N)
            .filter(|&at| at < self.len)
            .filter_map(|at| self.items[(self.head + at) % N].as_ref())
    }
}

impl<T, const N: usize> Default for Fifo<T, N> {
    fn default() -> Fifo<T, N> {
        Fifo::new()
    }
}

/// Two queues are equal when they hold equal items in the same order,
/// wherever in the array each ring starts, as two `VecDeque`s are.
impl<T: PartialEq, const N: usize> PartialEq for Fifo<T, N> {
    fn eq(&self, other: &Fifo<T, N>) -> bool {
        self.len == other.len && self.iter().eq(other.iter())
    }
}

impl<T: Eq, const N: usize> Eq for Fifo<T, N> {}

/// Hashes the length and the items in order, so equal queues hash alike.
impl<T: Hash, const N: usize> Hash for Fifo<T, N> {
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.len.hash(state);
        for item in self.iter() {
            item.hash(state);
        }
    }
}

/// Values by key. The entries are kept in key order in the places below
/// the length.
#[derive(Fork, Audit, PartialEq, Eq, Hash)]
#[cfg_attr(all(verus_keep_ghost, verus_fixed), verus_verify)]
pub struct Table<K, V, const N: usize = FIXED_PLACES> {
    entries: [Option<(K, V)>; N],
    len: usize,
}

impl<K: Ord, V, const N: usize> Table<K, V, N> {
    pub const fn new() -> Table<K, V, N> {
        Table {
            entries: [const { None }; N],
            len: 0,
        }
    }

    #[cfg_attr(all(verus_keep_ghost, verus_fixed), verus_spec(result =>
        requires self.well_formed(),
        ensures result == self.count(), result == self@.len()
    ))]
    pub fn len(&self) -> usize {
        #[cfg(all(verus_keep_ghost, verus_fixed))]
        proof! { self.map_size(); }
        self.len
    }

    #[cfg_attr(all(verus_keep_ghost, verus_fixed), verus_spec(result =>
        requires self.well_formed(),
        ensures result == (self.count() == 0), result == self@.is_empty()
    ))]
    pub fn is_empty(&self) -> bool {
        #[cfg(all(verus_keep_ghost, verus_fixed))]
        proof! { self.map_size(); }
        self.len == 0
    }

    /// Where `key` is, or where it would go, and whether it is there.
    #[cfg_attr(all(verus_keep_ghost, verus_fixed), verus_spec(result =>
        requires self.well_formed(), obeys_cmp::<K>(), obeys_concrete_eq::<K>(),
        ensures result.0 <= self.count(),
            result.1 ==> result.0 < self.count() && self.entry(result.0 as int).0 == *key,
            !result.1 ==> !self@.contains_key(*key),
            forall|i: int| 0 <= i < result.0 ==> (#[trigger] self.entry(i)).0.cmp_spec(key) is Less,
            !result.1 ==> forall|i: int| result.0 <= i < self.count() ==>
                key.cmp_spec(&(#[trigger] self.entry(i)).0) is Less
    ))]
    fn find(&self, key: &K) -> (usize, bool) {
        #[cfg_attr(all(verus_keep_ghost, verus_fixed), verus_spec(
            invariant self.well_formed(), obeys_cmp::<K>(), obeys_concrete_eq::<K>(), at <= self.len,
                forall|i: int| 0 <= i < at ==>
                    ((#[trigger] self.entry(i)).0.cmp_spec(key) is Less) && self.entry(i).0 != *key,
        ))]
        for at in 0..N {
            #[cfg(all(verus_keep_ghost, verus_fixed))]
            proof! { self.compared(at as int, *key); }
            let Some((here, _)) = &self.entries[at] else {
                return (at, false);
            };
            match here.cmp(key) {
                Ordering::Less => {}
                Ordering::Equal => return (at, true),
                Ordering::Greater => return (at, false),
            }
        }
        (N, false)
    }

    /// # Panics
    ///
    /// When `key` is new and all the places are taken.
    #[cfg_attr(all(verus_keep_ghost, verus_fixed), verus_spec(result =>
        requires old(self).well_formed(), obeys_cmp::<K>(), obeys_concrete_eq::<K>(),
            old(self)@.contains_key(key) || old(self).count() < N,
        ensures final(self).well_formed(), final(self)@ == old(self)@.insert(key, value),
            result == if old(self)@.contains_key(key) { Some(old(self)@[key]) } else { None }
    ))]
    pub fn insert(&mut self, key: K, value: V) -> Option<V> {
        let (at, found) = self.find(&key);
        if found {
            let (_, stored) = self.entries[at].as_mut()?;
            let previous = std::mem::replace(stored, value);
            #[cfg(all(verus_keep_ghost, verus_fixed))]
            proof! { old(self).entry_in_map(at as int); old(self).value_changed(*self, at as int); }
            return Some(previous);
        }
        assert!(self.len < N, "a fixed table is full");
        self.entries[self.len] = Some((key, value));
        self.len += 1;
        #[cfg(all(verus_keep_ghost, verus_fixed))]
        proof! { Self::appended(*old(self), *self, (key, value)); }
        // The new entry is at the end; move it down to its place.
        #[cfg_attr(all(verus_keep_ghost, verus_fixed), verus_spec(progress =>
            invariant
                old(self).well_formed(), at <= old(self).count() < N,
                !old(self)@.contains_key(key), self.len == old(self).len + 1,
                forall|i: int| 0 <= i < at ==> (#[trigger] old(self).entry(i)).0.cmp_spec(&key) is Less,
                forall|i: int| at <= i < old(self).len ==>
                    key.cmp_spec(&(#[trigger] old(self).entry(i)).0) is Less,
                self.places() == old(self).places().insert(verus_proofs::insertion_place(
                    at as int, old(self).len as int, N as int - 1 - progress.index@), Some((key, value))).drop_last(),
        ))]
        for place in (1..N).rev() {
            #[cfg(all(verus_keep_ghost, verus_fixed))]
            let before = verus_exec_expr!(Ghost(*self));
            if at < place && place < self.len {
                self.entries.swap(place - 1, place);
            }
            #[cfg(all(verus_keep_ghost, verus_fixed))]
            proof! { Self::entry_moved_down(old(self).places(), before@, *self, at as int, old(self).len as int, place as int, progress.index@, (key, value)); }
        }
        #[cfg(all(verus_keep_ghost, verus_fixed))]
        proof! { old(self).entry_inserted(*self, at as int, key, value); }
        None
    }

    #[cfg_attr(all(verus_keep_ghost, verus_fixed), verus_spec(result =>
        requires self.well_formed(), obeys_cmp::<K>(), obeys_concrete_eq::<K>(),
        ensures result == if self@.contains_key(*key) { Some(&self@[*key]) } else { None }
    ))]
    pub fn get(&self, key: &K) -> Option<&V> {
        match self.find(key) {
            (at, true) => {
                #[cfg(all(verus_keep_ghost, verus_fixed))]
                proof! { self.entry_in_map(at as int); }
                match &self.entries[at] {
                    Some((_, value)) => Some(value),
                    None => None,
                }
            }
            _ => None,
        }
    }

    #[cfg_attr(all(verus_keep_ghost, verus_fixed), verus_spec(result =>
        requires old(self).well_formed(), obeys_cmp::<K>(), obeys_concrete_eq::<K>(),
        ensures final(self).well_formed(), match result {
            Some(value) => old(self)@.contains_key(*key) && *value == old(self)@[*key]
                && final(self)@ == old(self)@.insert(*key, *final(value)),
            None => !old(self)@.contains_key(*key) && final(self)@ == old(self)@,
        }
    ))]
    pub fn get_mut(&mut self, key: &K) -> Option<&mut V> {
        match self.find(key) {
            (at, true) => {
                #[cfg(all(verus_keep_ghost, verus_fixed))]
                proof! { self.value_changeable(at as int, *key); }
                match self.entries[at].as_mut() {
                    Some((_, value)) => Some(value),
                    None => None,
                }
            }
            _ => None,
        }
    }

    #[cfg_attr(all(verus_keep_ghost, verus_fixed), verus_spec(result =>
        requires old(self).well_formed(), obeys_cmp::<K>(), obeys_concrete_eq::<K>(),
        ensures final(self).well_formed(), final(self)@ == old(self)@.remove(*key),
            result == if old(self)@.contains_key(*key) { Some(old(self)@[*key]) } else { None }
    ))]
    pub fn remove(&mut self, key: &K) -> Option<V> {
        match self.find(key) {
            (at, true) => {
                #[cfg(all(verus_keep_ghost, verus_fixed))]
                proof! { self.entry_in_map(at as int); }
                Some(self.take(at)?.1)
            }
            _ => None,
        }
    }

    #[cfg_attr(all(verus_keep_ghost, verus_fixed), verus_spec(result =>
        requires self.well_formed(),
        ensures match result {
            Some((key, value)) => self.places()[0] == Some((*key, *value))
                && self@.contains_key(*key) && self@[*key] == *value
                && forall|other: K| #[trigger] self@.contains_key(other) && other != *key ==>
                    key.cmp_spec(&other) is Less,
            None => (N > 0 ==> self.places()[0] == None) && self@.is_empty(),
        }
    ))]
    pub fn first(&self) -> Option<(&K, &V)> {
        if self.len == 0 {
            #[cfg(all(verus_keep_ghost, verus_fixed))]
            proof! { self.map_size(); }
            return None;
        }
        #[cfg(all(verus_keep_ghost, verus_fixed))]
        proof! { self.first_least(); }
        match &self.entries[0] {
            Some((key, value)) => Some((key, value)),
            None => None,
        }
    }

    #[cfg_attr(all(verus_keep_ghost, verus_fixed), verus_spec(result =>
        requires old(self).well_formed(),
        ensures final(self).well_formed(), match result {
            Some((key, value)) => old(self)@.contains_key(key) && old(self)@[key] == value
                && final(self)@ == old(self)@.remove(key)
                && forall|other: K| #[trigger] old(self)@.contains_key(other) && other != key ==>
                    key.cmp_spec(&other) is Less,
            None => old(self)@.is_empty() && final(self)@ == old(self)@,
        }
    ))]
    pub fn pop_first(&mut self) -> Option<(K, V)> {
        if self.len == 0 {
            #[cfg(all(verus_keep_ghost, verus_fixed))]
            proof! { self.map_size(); }
            return None;
        }
        #[cfg(all(verus_keep_ghost, verus_fixed))]
        proof! { self.first_least(); }
        self.take(0)
    }

    /// Takes the entry at `at` out, and moves the entries after it down
    /// by one.
    #[cfg_attr(all(verus_keep_ghost, verus_fixed), verus_spec(result =>
        requires old(self).well_formed(), at < N,
        ensures final(self).well_formed(),
            at >= old(self).count() ==> result == None && final(self)@ == old(self)@,
            at < old(self).count() ==> result == Some(old(self).entry(at as int))
                && final(self)@ == old(self)@.remove(old(self).entry(at as int).0)
                && final(self).count() + 1 == old(self).count()
    ))]
    fn take(&mut self, at: usize) -> Option<(K, V)> {
        let Some(entry) = self.entries[at].take() else {
            #[cfg(all(verus_keep_ghost, verus_fixed))]
            proof! { Self::nothing_taken(*old(self), *self, at as int); }
            return None;
        };
        #[cfg(all(verus_keep_ghost, verus_fixed))]
        proof! { Self::emptied(*old(self), *self, at as int); }
        #[cfg_attr(all(verus_keep_ghost, verus_fixed), verus_spec(
            invariant
                old(self).well_formed(), at < old(self).count(),
                self.len == old(self).len, entry == old(self).entry(at as int),
                self.places() == old(self).places().remove(at as int).insert(
                    verus_proofs::insertion_place(at as int, old(self).len as int - 1, place as int), None),
        ))]
        for place in 0..N.saturating_sub(1) {
            #[cfg(all(verus_keep_ghost, verus_fixed))]
            let before = verus_exec_expr!(Ghost(*self));
            if at <= place && place + 1 < self.len {
                self.entries.swap(place, place + 1);
            }
            #[cfg(all(verus_keep_ghost, verus_fixed))]
            proof! { Self::gap_moved_up(old(self).places(), before@, *self, at as int, old(self).len as int - 1, place as int); }
        }
        self.len -= 1;
        #[cfg(all(verus_keep_ghost, verus_fixed))]
        proof! { old(self).entry_removed(*self, at as int); }
        Some(entry)
    }

    /// The entries are the places up to the first empty one, as a
    /// sequence's items are, so each step of the iterator looks at one
    /// place.
    pub fn iter(&self) -> Entries<'_, K, V, N> {
        Entries {
            entries: &self.entries,
            at: 0,
            end: Bound::Unbounded,
        }
    }

    /// The entries whose keys are within `range`: from the place `find`
    /// gives for its start, while the keys are below its end, so each step
    /// of the iterator looks at one place and makes one comparison.
    ///
    /// # Panics
    ///
    /// Never: an empty range gives no entries. The standard form panics
    /// for a range that starts after it ends, which code over both forms
    /// does not ask for.
    pub fn range(&self, range: impl RangeBounds<K>) -> Entries<'_, K, V, N>
    where
        K: Clone,
    {
        let at = match range.start_bound() {
            Bound::Included(start) => self.find(start).0,
            Bound::Excluded(start) => {
                let (at, found) = self.find(start);
                at + usize::from(found)
            }
            Bound::Unbounded => 0,
        };
        Entries {
            entries: &self.entries,
            at,
            end: range.end_bound().cloned(),
        }
    }
}

/// The entries of a [`Table`] from one place on, while their keys are
/// below an end.
pub struct Entries<'a, K, V, const N: usize> {
    entries: &'a [Option<(K, V)>; N],
    at: usize,
    end: Bound<K>,
}

impl<'a, K: Ord, V, const N: usize> Iterator for Entries<'a, K, V, N> {
    type Item = (&'a K, &'a V);

    fn next(&mut self) -> Option<Self::Item> {
        let (key, value) = self.entries.get(self.at)?.as_ref()?;
        let below = match &self.end {
            Bound::Included(end) => key <= end,
            Bound::Excluded(end) => key < end,
            Bound::Unbounded => true,
        };
        if !below {
            return None;
        }
        self.at += 1;
        Some((key, value))
    }
}

impl<K: Ord, V, const N: usize> Default for Table<K, V, N> {
    fn default() -> Table<K, V, N> {
        Table::new()
    }
}

#[cfg(all(verus_keep_ghost, verus_fixed))]
#[path = "../../../verification/verus/buf/store/fixed.rs"]
mod verus_proofs;
