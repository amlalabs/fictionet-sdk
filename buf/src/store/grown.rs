//! The containers as wrappers around the standard ones.

use std::collections::{BTreeMap, VecDeque};

use crate::{Audit, Fork};

/// A sequence of items, added and taken at the end.
#[derive(Fork, Audit, PartialEq, Eq, Hash)]
pub struct Seq<T>(Vec<T>);

impl<T> Seq<T> {
    /// An empty sequence.
    pub const fn new() -> Seq<T> {
        Seq(Vec::new())
    }

    /// An empty sequence with room for `capacity` items before it grows.
    pub fn with_capacity(capacity: usize) -> Seq<T> {
        Seq(Vec::with_capacity(capacity))
    }

    /// How many items it holds.
    pub fn len(&self) -> usize {
        self.0.len()
    }

    /// Whether it holds none.
    pub fn is_empty(&self) -> bool {
        self.0.is_empty()
    }

    /// How many items it holds before it grows.
    pub fn capacity(&self) -> usize {
        self.0.capacity()
    }

    /// Adds `value` at the end.
    pub fn push(&mut self, value: T) {
        self.0.push(value);
    }

    /// Takes the last item.
    pub fn pop(&mut self) -> Option<T> {
        self.0.pop()
    }

    /// The item at `index`.
    pub fn get(&self, index: usize) -> Option<&T> {
        self.0.get(index)
    }

    /// The item at `index`, to change.
    pub fn get_mut(&mut self, index: usize) -> Option<&mut T> {
        self.0.get_mut(index)
    }

    /// Puts `value` at `index`, moving the items from there on up by one.
    ///
    /// # Panics
    ///
    /// If `index` is past the end.
    pub fn insert(&mut self, index: usize, value: T) {
        self.0.insert(index, value);
    }

    /// For a sequence whose items answer `true` to `pred` up to some
    /// point and `false` after it, the index of that point.
    pub fn partition_point(&self, pred: impl FnMut(&T) -> bool) -> usize {
        self.0.partition_point(pred)
    }

    /// Every item, first to last.
    pub fn iter(&self) -> impl Iterator<Item = &T> {
        self.0.iter()
    }
}

impl<T> Default for Seq<T> {
    fn default() -> Seq<T> {
        Seq::new()
    }
}

/// A queue: items go in at the back and come out at the front.
#[derive(Fork, Audit, PartialEq, Eq, Hash)]
pub struct Fifo<T>(VecDeque<T>);

impl<T> Fifo<T> {
    /// An empty queue.
    pub const fn new() -> Fifo<T> {
        Fifo(VecDeque::new())
    }

    /// How many items it holds.
    pub fn len(&self) -> usize {
        self.0.len()
    }

    /// Whether it holds none.
    pub fn is_empty(&self) -> bool {
        self.0.is_empty()
    }

    /// Adds `value` at the back.
    pub fn push_back(&mut self, value: T) {
        self.0.push_back(value);
    }

    /// Takes the item at the front.
    pub fn pop_front(&mut self) -> Option<T> {
        self.0.pop_front()
    }

    /// The item at the front.
    pub fn front(&self) -> Option<&T> {
        self.0.front()
    }

    /// Every item, front to back.
    pub fn iter(&self) -> impl Iterator<Item = &T> {
        self.0.iter()
    }
}

impl<T> Default for Fifo<T> {
    fn default() -> Fifo<T> {
        Fifo::new()
    }
}

/// Values by key, kept in key order.
#[derive(Fork, Audit)]
pub struct Table<K, V>(BTreeMap<K, V>);

impl<K: Ord, V> Table<K, V> {
    /// An empty table.
    pub const fn new() -> Table<K, V> {
        Table(BTreeMap::new())
    }

    /// How many keys it holds.
    pub fn len(&self) -> usize {
        self.0.len()
    }

    /// Whether it holds none.
    pub fn is_empty(&self) -> bool {
        self.0.is_empty()
    }

    /// Puts `value` under `key`, and returns the value that was there.
    pub fn insert(&mut self, key: K, value: V) -> Option<V> {
        self.0.insert(key, value)
    }

    /// The value under `key`.
    pub fn get(&self, key: &K) -> Option<&V> {
        self.0.get(key)
    }

    /// The value under `key`, to change.
    pub fn get_mut(&mut self, key: &K) -> Option<&mut V> {
        self.0.get_mut(key)
    }

    /// Takes the value under `key` out.
    pub fn remove(&mut self, key: &K) -> Option<V> {
        self.0.remove(key)
    }

    /// The lowest key and its value.
    pub fn first(&self) -> Option<(&K, &V)> {
        self.0.first_key_value()
    }

    /// Takes the lowest key and its value out.
    pub fn pop_first(&mut self) -> Option<(K, V)> {
        self.0.pop_first()
    }

    /// Every key and its value, lowest key first.
    pub fn iter(&self) -> impl Iterator<Item = (&K, &V)> {
        self.0.iter()
    }
}

impl<K: Ord, V> Default for Table<K, V> {
    fn default() -> Table<K, V> {
        Table::new()
    }
}
