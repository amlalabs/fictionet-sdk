//! The containers as wrappers around the standard ones. Each takes its
//! proof size `N`, which only the array form uses, and ignores it.

use std::collections::{BTreeMap, VecDeque};

use super::FIXED_PLACES;
use crate::{Audit, Fork};

#[cfg(all(verus_keep_ghost, verus_store))]
use vstd::prelude::*;

/// A sequence of items, added and taken at the end.
#[derive(Fork, Audit, PartialEq, Eq, Hash)]
#[cfg_attr(all(verus_keep_ghost, verus_store), vstd::prelude::verus_verify)]
pub struct Seq<T, const N: usize = FIXED_PLACES>(Vec<T>);

#[cfg(all(verus_keep_ghost, verus_store))]
vstd::prelude::verus! {
    /// The standard vector's allocated capacity is an exact observation.
    pub uninterp spec fn vec_capacity<T, A: std::alloc::Allocator>(vec: Vec<T, A>) -> usize;

    #[verifier::external_fn_specification]
    pub fn std_vec_capacity<T, A: std::alloc::Allocator>(vec: &Vec<T, A>) -> (result: usize)
        ensures result == vec_capacity(*vec), result >= vec@.len(),
    {
        vec.capacity()
    }

    impl<T, const N: usize> Seq<T, N> {
        pub closed spec fn capacity_spec(&self) -> usize {
            vec_capacity(self.0)
        }
    }

    impl<T, const N: usize> vstd::view::View for Seq<T, N> {
        type V = vstd::seq::Seq<T>;

        closed spec fn view(&self) -> Self::V {
            self.0@
        }
    }
}

#[cfg_attr(all(verus_keep_ghost, verus_store), vstd::prelude::verus_verify)]
impl<T, const N: usize> Seq<T, N> {
    /// An empty sequence.
    #[cfg_attr(all(verus_keep_ghost, verus_store), vstd::prelude::verus_spec(result =>
        ensures result@ == vstd::seq::Seq::<T>::empty()
    ))]
    pub const fn new() -> Seq<T, N> {
        Seq(Vec::new())
    }

    /// An empty sequence with room for `capacity` items before it grows.
    #[cfg_attr(all(verus_keep_ghost, verus_store), vstd::prelude::verus_spec(result =>
        ensures result@ == vstd::seq::Seq::<T>::empty()
    ))]
    pub fn with_capacity(capacity: usize) -> Seq<T, N> {
        Seq(Vec::with_capacity(capacity))
    }

    /// How many items it holds.
    #[cfg_attr(all(verus_keep_ghost, verus_store), vstd::prelude::verus_spec(result =>
        ensures result == self@.len()
    ))]
    pub fn len(&self) -> usize {
        self.0.len()
    }

    /// Whether it holds none.
    #[cfg_attr(all(verus_keep_ghost, verus_store), vstd::prelude::verus_spec(result =>
        ensures result == (self@.len() == 0)
    ))]
    pub fn is_empty(&self) -> bool {
        self.0.is_empty()
    }

    /// How many items it holds before it grows.
    #[cfg_attr(all(verus_keep_ghost, verus_store), vstd::prelude::verus_spec(result =>
        ensures result == self.capacity_spec(), result >= self@.len()
    ))]
    pub fn capacity(&self) -> usize {
        self.0.capacity()
    }

    /// Adds `value` at the end.
    #[cfg_attr(all(verus_keep_ghost, verus_store), vstd::prelude::verus_spec(
        ensures final(self)@ == old(self)@.push(value)
    ))]
    pub fn push(&mut self, value: T) {
        self.0.push(value);
    }

    /// Takes the last item.
    #[cfg_attr(all(verus_keep_ghost, verus_store), vstd::prelude::verus_spec(result =>
        ensures
            old(self)@.len() == 0 ==> result == None && final(self)@ == old(self)@,
            old(self)@.len() > 0 ==> result == Some(old(self)@.last())
                && final(self)@ == old(self)@.drop_last()
    ))]
    pub fn pop(&mut self) -> Option<T> {
        self.0.pop()
    }

    /// The item at `index`.
    #[cfg_attr(all(verus_keep_ghost, verus_store), vstd::prelude::verus_spec(result =>
        ensures
            index < self@.len() ==> result == Some(&self@[index as int]),
            index >= self@.len() ==> result == None
    ))]
    pub fn get(&self, index: usize) -> Option<&T> {
        self.0.get(index)
    }

    /// The item at `index`, to change.
    #[cfg_attr(all(verus_keep_ghost, verus_store), vstd::prelude::verus_spec(result =>
        ensures
            index < old(self)@.len() ==> result.is_some()
                && *result.unwrap() == old(self)@[index as int]
                && final(self)@ == old(self)@.update(index as int, *final(result.unwrap())),
            index >= old(self)@.len() ==> result.is_none() && final(self)@ == old(self)@
    ))]
    pub fn get_mut(&mut self, index: usize) -> Option<&mut T> {
        self.0.get_mut(index)
    }

    /// Puts `value` at `index`, moving the items from there on up by one.
    ///
    /// # Panics
    ///
    /// If `index` is past the end.
    #[cfg_attr(all(verus_keep_ghost, verus_store), vstd::prelude::verus_spec(
        requires index <= old(self)@.len(),
        ensures final(self)@ == old(self)@.insert(index as int, value)
    ))]
    pub fn insert(&mut self, index: usize, value: T) {
        self.0.insert(index, value);
    }

    /// For a sequence whose items answer `true` to `pred` up to some
    /// point and `false` after it, the index of that point.
    #[cfg_attr(all(verus_keep_ghost, verus_store), verifier::external)]
    pub fn partition_point(&self, pred: impl FnMut(&T) -> bool) -> usize {
        self.0.partition_point(pred)
    }

    /// Every item, first to last.
    #[cfg_attr(all(verus_keep_ghost, verus_store), vstd::prelude::verus_spec(result =>
        ensures vstd::std_specs::iter::IteratorSpec::remaining(&result) == self@.as_ref()
    ))]
    pub fn iter(&self) -> impl Iterator<Item = &T> {
        self.0.iter()
    }
}

#[cfg_attr(all(verus_keep_ghost, verus_store), vstd::prelude::verus_verify)]
impl<T, const N: usize> Default for Seq<T, N> {
    #[cfg_attr(all(verus_keep_ghost, verus_store), vstd::prelude::verus_spec(result =>
        ensures result@ == vstd::seq::Seq::<T>::empty()
    ))]
    fn default() -> Seq<T, N> {
        Seq::new()
    }
}

/// A queue: items go in at the back and come out at the front.
#[derive(Fork, Audit, PartialEq, Eq, Hash)]
#[cfg_attr(all(verus_keep_ghost, verus_store), vstd::prelude::verus_verify)]
pub struct Fifo<T, const N: usize = FIXED_PLACES>(VecDeque<T>);

#[cfg(all(verus_keep_ghost, verus_store))]
vstd::prelude::verus! {
    impl<T, const N: usize> vstd::view::View for Fifo<T, N> {
        type V = vstd::seq::Seq<T>;

        closed spec fn view(&self) -> Self::V {
            self.0@
        }
    }

    /// This trusted standard library contract relates emptiness to the sequence view.
    #[verifier::external_fn_specification]
    pub fn deque_is_empty<T, A: std::alloc::Allocator>(queue: &VecDeque<T, A>) -> (result: bool)
        ensures result == (queue@.len() == 0)
    {
        queue.is_empty()
    }

    /// This trusted standard library contract identifies the first item, when one exists.
    #[verifier::external_fn_specification]
    pub fn deque_front<T, A: std::alloc::Allocator>(queue: &VecDeque<T, A>) -> (result: Option<&T>)
        ensures result == if queue@.len() == 0 { None } else { Some(&queue@[0]) }
    {
        queue.front()
    }
}

#[cfg_attr(all(verus_keep_ghost, verus_store), vstd::prelude::verus_verify)]
impl<T, const N: usize> Fifo<T, N> {
    /// An empty queue.
    #[cfg_attr(all(verus_keep_ghost, verus_store), vstd::prelude::verus_spec(result =>
        ensures result@ == vstd::seq::Seq::<T>::empty()
    ))]
    pub const fn new() -> Fifo<T, N> {
        Fifo(VecDeque::new())
    }

    /// How many items it holds.
    #[cfg_attr(all(verus_keep_ghost, verus_store), vstd::prelude::verus_spec(result =>
        ensures result == self@.len()
    ))]
    pub fn len(&self) -> usize {
        self.0.len()
    }

    /// Whether it holds none.
    #[cfg_attr(all(verus_keep_ghost, verus_store), vstd::prelude::verus_spec(result =>
        ensures result == (self@.len() == 0)
    ))]
    pub fn is_empty(&self) -> bool {
        self.0.is_empty()
    }

    /// Adds `value` at the back.
    #[cfg_attr(all(verus_keep_ghost, verus_store), vstd::prelude::verus_spec(
        ensures final(self)@ == old(self)@.push(value)
    ))]
    pub fn push_back(&mut self, value: T) {
        self.0.push_back(value);
    }

    /// Takes the item at the front.
    #[cfg_attr(all(verus_keep_ghost, verus_store), vstd::prelude::verus_spec(result =>
        ensures match result {
            Some(value) => old(self)@.len() > 0 && value == old(self)@[0]
                && final(self)@ == old(self)@.subrange(1, old(self)@.len() as int),
            None => old(self)@.len() == 0 && final(self)@ == old(self)@,
        }
    ))]
    pub fn pop_front(&mut self) -> Option<T> {
        self.0.pop_front()
    }

    /// The item at the front.
    #[cfg_attr(all(verus_keep_ghost, verus_store), vstd::prelude::verus_spec(result =>
        ensures result == if self@.len() == 0 { None } else { Some(&self@[0]) }
    ))]
    pub fn front(&self) -> Option<&T> {
        self.0.front()
    }

    /// Every item, front to back.
    #[cfg_attr(all(verus_keep_ghost, verus_store), vstd::prelude::verus_spec(result =>
        ensures vstd::std_specs::iter::IteratorSpec::remaining(&result) == self@.as_ref()
    ))]
    pub fn iter(&self) -> impl Iterator<Item = &T> {
        self.0.iter()
    }
}

#[cfg_attr(all(verus_keep_ghost, verus_store), vstd::prelude::verus_verify)]
impl<T, const N: usize> Default for Fifo<T, N> {
    #[cfg_attr(all(verus_keep_ghost, verus_store), vstd::prelude::verus_spec(result =>
        ensures result@ == vstd::seq::Seq::<T>::empty()
    ))]
    fn default() -> Fifo<T, N> {
        Fifo::new()
    }
}

/// Values by key, kept in key order.
#[derive(Fork, Audit)]
#[cfg_attr(all(verus_keep_ghost, verus_store), vstd::prelude::verus_verify)]
pub struct Table<K, V, const N: usize = FIXED_PLACES>(BTreeMap<K, V>);

#[cfg(all(verus_keep_ghost, verus_store))]
vstd::prelude::verus! {
    impl<K, V, const N: usize> vstd::view::View for Table<K, V, N> {
        type V = vstd::map::Map<K, V>;

        closed spec fn view(&self) -> Self::V {
            self.0@
        }
    }

    /// This trusted standard library contract identifies the least key and its value.
    #[verifier::external_fn_specification]
    pub fn map_first<K: Ord, V, A: std::alloc::Allocator + Clone>(
        table: &BTreeMap<K, V, A>,
    ) -> (result: Option<(&K, &V)>)
        requires vstd::laws_cmp::obeys_cmp::<K>(), vstd::laws_eq::obeys_concrete_eq::<K>(),
        ensures match result {
            Some((key, value)) => table@.contains_key(*key) && table@[*key] == *value
                && forall|other: K| #[trigger] table@.contains_key(other) ==>
                    !(vstd::std_specs::cmp::OrdSpec::cmp_spec(key, &other) is Greater),
            None => table@.is_empty(),
        }
    {
        table.first_key_value()
    }

    /// This trusted standard library contract removes exactly the least key and returns its entry.
    #[verifier::external_fn_specification]
    pub fn map_pop_first<K: Ord, V, A: std::alloc::Allocator + Clone>(
        table: &mut BTreeMap<K, V, A>,
    ) -> (result: Option<(K, V)>)
        requires vstd::laws_cmp::obeys_cmp::<K>(), vstd::laws_eq::obeys_concrete_eq::<K>(),
        ensures match result {
            Some((key, value)) => old(table)@.contains_key(key) && old(table)@[key] == value
                && final(table)@ == old(table)@.remove(key)
                && forall|other: K| #[trigger] old(table)@.contains_key(other) ==>
                    !(vstd::std_specs::cmp::OrdSpec::cmp_spec(&key, &other) is Greater),
            None => old(table)@.is_empty() && final(table)@ == old(table)@,
        }
    {
        table.pop_first()
    }
}

#[cfg_attr(all(verus_keep_ghost, verus_store), vstd::prelude::verus_verify)]
impl<K: Ord, V, const N: usize> Table<K, V, N> {
    /// An empty table.
    #[cfg_attr(all(verus_keep_ghost, verus_store), vstd::prelude::verus_spec(result =>
        ensures result@ == vstd::map::Map::<K, V>::empty()
    ))]
    pub const fn new() -> Table<K, V, N> {
        Table(BTreeMap::new())
    }

    /// How many keys it holds.
    #[cfg_attr(all(verus_keep_ghost, verus_store), vstd::prelude::verus_spec(result =>
        requires vstd::laws_cmp::obeys_cmp::<K>(), vstd::laws_eq::obeys_concrete_eq::<K>(),
        ensures result == self@.len()
    ))]
    pub fn len(&self) -> usize {
        self.0.len()
    }

    /// Whether it holds none.
    #[cfg_attr(all(verus_keep_ghost, verus_store), vstd::prelude::verus_spec(result =>
        ensures result == self@.is_empty()
    ))]
    pub fn is_empty(&self) -> bool {
        self.0.is_empty()
    }

    /// Puts `value` under `key`, and returns the value that was there.
    #[cfg_attr(all(verus_keep_ghost, verus_store), vstd::prelude::verus_spec(result =>
        requires vstd::laws_cmp::obeys_cmp::<K>(), vstd::laws_eq::obeys_concrete_eq::<K>(),
        ensures
            final(self)@ == old(self)@.insert(key, value),
            result == if old(self)@.contains_key(key) { Some(old(self)@[key]) } else { None }
    ))]
    pub fn insert(&mut self, key: K, value: V) -> Option<V> {
        self.0.insert(key, value)
    }

    /// The value under `key`.
    #[cfg_attr(all(verus_keep_ghost, verus_store), vstd::prelude::verus_spec(result =>
        requires vstd::laws_cmp::obeys_cmp::<K>(), vstd::laws_eq::obeys_concrete_eq::<K>(),
        ensures result == if self@.contains_key(*key) { Some(&self@[*key]) } else { None }
    ))]
    pub fn get(&self, key: &K) -> Option<&V> {
        self.0.get(key)
    }

    /// The value under `key`, to change.
    #[cfg_attr(all(verus_keep_ghost, verus_store), vstd::prelude::verus_spec(result =>
        requires vstd::laws_cmp::obeys_cmp::<K>(), vstd::laws_eq::obeys_concrete_eq::<K>(),
        ensures match result {
            Some(value) => old(self)@.contains_key(*key)
                && *value == old(self)@[*key]
                && final(self)@ == old(self)@.insert(*key, *final(value)),
            None => !old(self)@.contains_key(*key) && final(self)@ == old(self)@,
        }
    ))]
    pub fn get_mut(&mut self, key: &K) -> Option<&mut V> {
        self.0.get_mut(key)
    }

    /// Takes the value under `key` out.
    #[cfg_attr(all(verus_keep_ghost, verus_store), vstd::prelude::verus_spec(result =>
        requires vstd::laws_cmp::obeys_cmp::<K>(), vstd::laws_eq::obeys_concrete_eq::<K>(),
        ensures
            final(self)@ == old(self)@.remove(*key),
            result == if old(self)@.contains_key(*key) { Some(old(self)@[*key]) } else { None }
    ))]
    pub fn remove(&mut self, key: &K) -> Option<V> {
        self.0.remove(key)
    }

    /// The lowest key and its value.
    #[cfg_attr(all(verus_keep_ghost, verus_store), vstd::prelude::verus_spec(result =>
        requires vstd::laws_cmp::obeys_cmp::<K>(), vstd::laws_eq::obeys_concrete_eq::<K>(),
        ensures match result {
            Some((key, value)) => self@.contains_key(*key) && self@[*key] == *value
                && forall|other: K| #[trigger] self@.contains_key(other) ==>
                    !(vstd::std_specs::cmp::OrdSpec::cmp_spec(key, &other) is Greater),
            None => self@.is_empty(),
        }
    ))]
    pub fn first(&self) -> Option<(&K, &V)> {
        self.0.first_key_value()
    }

    /// Takes the lowest key and its value out.
    #[cfg_attr(all(verus_keep_ghost, verus_store), vstd::prelude::verus_spec(result =>
        requires vstd::laws_cmp::obeys_cmp::<K>(), vstd::laws_eq::obeys_concrete_eq::<K>(),
        ensures match result {
            Some((key, value)) => old(self)@.contains_key(key) && old(self)@[key] == value
                && final(self)@ == old(self)@.remove(key)
                && forall|other: K| #[trigger] old(self)@.contains_key(other) ==>
                    !(vstd::std_specs::cmp::OrdSpec::cmp_spec(&key, &other) is Greater),
            None => old(self)@.is_empty() && final(self)@ == old(self)@,
        }
    ))]
    pub fn pop_first(&mut self) -> Option<(K, V)> {
        self.0.pop_first()
    }

    /// Every key and its value, lowest key first.
    #[cfg_attr(all(verus_keep_ghost, verus_store), vstd::prelude::verus_spec(result =>
        requires vstd::laws_cmp::obeys_cmp::<K>(), vstd::laws_eq::obeys_concrete_eq::<K>(),
        ensures
            vstd::std_specs::iter::IteratorSpec::remaining(&result).unref().to_set() == self@.kv_pairs(),
            vstd::std_specs::iter::IteratorSpec::remaining(&result).no_duplicates(),
            vstd::std_specs::btree::increasing_seq(
                vstd::std_specs::iter::IteratorSpec::remaining(&result).map_values(|kv: (&K, &V)| *kv.0))
    ))]
    pub fn iter(&self) -> impl Iterator<Item = (&K, &V)> {
        self.0.iter()
    }
}

#[cfg_attr(all(verus_keep_ghost, verus_store), vstd::prelude::verus_verify)]
impl<K: Ord, V, const N: usize> Default for Table<K, V, N> {
    #[cfg_attr(all(verus_keep_ghost, verus_store), vstd::prelude::verus_spec(result =>
        ensures result@ == vstd::map::Map::<K, V>::empty()
    ))]
    fn default() -> Table<K, V, N> {
        Table::new()
    }
}
