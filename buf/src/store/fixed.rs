//! The containers as arrays of [`FIXED_PLACES`] places with a length, for
//! Kani. Each call is a plain scan of the array, and nothing is allocated.
//! Each panics when it is full.
//!
//! Every loop, iterators included, counts over the place numbers
//! `0..FIXED_PLACES`, so none runs more than `FIXED_PLACES` times, and a
//! place past the length is passed over by a test on the length. A loop
//! that stops at the length instead was tried and cost more: Kani often
//! cannot see what the length is, unrolls such a loop to the harness's
//! bound, and keeps every turn. Over the arena's harnesses it doubled the
//! formula of a one-call harness and took one that had passed past the
//! 12 GiB cap. A harness over these containers keeps its bound a little
//! above `FIXED_PLACES`.
//!
//! In each, the places below the length hold an item and the places from
//! the length on are empty.

use std::cmp::Ordering;
use std::hash::{Hash, Hasher};

use super::FIXED_PLACES;
use crate::{Audit, Fork};

/// A sequence of items, added and taken at the end.
#[derive(Fork, Audit, PartialEq, Eq, Hash)]
pub struct Seq<T> {
    items: [Option<T>; FIXED_PLACES],
    len: usize,
}

impl<T> Seq<T> {
    pub const fn new() -> Seq<T> {
        Seq {
            items: [const { None }; FIXED_PLACES],
            len: 0,
        }
    }

    /// Room is fixed in this form, so `capacity` is not used.
    pub fn with_capacity(capacity: usize) -> Seq<T> {
        let _ = capacity;
        Seq::new()
    }

    pub fn len(&self) -> usize {
        self.len
    }

    pub fn is_empty(&self) -> bool {
        self.len == 0
    }

    pub fn capacity(&self) -> usize {
        FIXED_PLACES
    }

    /// # Panics
    ///
    /// When all the places are taken.
    pub fn push(&mut self, value: T) {
        assert!(self.len < FIXED_PLACES, "a fixed sequence is full");
        self.items[self.len] = Some(value);
        self.len += 1;
    }

    pub fn pop(&mut self) -> Option<T> {
        if self.len == 0 {
            return None;
        }
        self.len -= 1;
        self.items[self.len].take()
    }

    pub fn get(&self, index: usize) -> Option<&T> {
        if index < self.len {
            self.items[index].as_ref()
        } else {
            None
        }
    }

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
    pub fn insert(&mut self, index: usize, value: T) {
        assert!(index <= self.len, "an insert past the end of a sequence");
        self.push(value);
        // The new item is at the end; move it down to `index`.
        for place in (1..FIXED_PLACES).rev() {
            if index < place && place < self.len {
                self.items.swap(place - 1, place);
            }
        }
    }

    pub fn partition_point(&self, mut pred: impl FnMut(&T) -> bool) -> usize {
        for index in 0..FIXED_PLACES {
            match self.get(index) {
                Some(item) if pred(item) => {}
                _ => return index.min(self.len),
            }
        }
        self.len
    }

    /// The items are the places up to the first empty one. Each step of
    /// the iterator looks at one place, with no loop of its own, so a
    /// loop over a sequence unrolls once per place and not once per
    /// place for each place.
    pub fn iter(&self) -> impl Iterator<Item = &T> {
        self.items.iter().map_while(Option::as_ref)
    }
}

impl<T> Default for Seq<T> {
    fn default() -> Seq<T> {
        Seq::new()
    }
}

/// A queue: items go in at the back and come out at the front. The items
/// sit in a ring that starts at `head`.
#[derive(Fork, Audit)]
pub struct Fifo<T> {
    items: [Option<T>; FIXED_PLACES],
    head: usize,
    len: usize,
}

impl<T> Fifo<T> {
    pub const fn new() -> Fifo<T> {
        Fifo {
            items: [const { None }; FIXED_PLACES],
            head: 0,
            len: 0,
        }
    }

    pub fn len(&self) -> usize {
        self.len
    }

    pub fn is_empty(&self) -> bool {
        self.len == 0
    }

    /// # Panics
    ///
    /// When all the places are taken.
    pub fn push_back(&mut self, value: T) {
        assert!(self.len < FIXED_PLACES, "a fixed queue is full");
        self.items[(self.head + self.len) % FIXED_PLACES] = Some(value);
        self.len += 1;
    }

    pub fn pop_front(&mut self) -> Option<T> {
        if self.len == 0 {
            return None;
        }
        let value = self.items[self.head].take();
        self.head = (self.head + 1) % FIXED_PLACES;
        self.len -= 1;
        value
    }

    pub fn front(&self) -> Option<&T> {
        if self.len == 0 {
            None
        } else {
            self.items[self.head].as_ref()
        }
    }

    pub fn iter(&self) -> impl Iterator<Item = &T> {
        (0..FIXED_PLACES)
            .filter(|&at| at < self.len)
            .filter_map(|at| self.items[(self.head + at) % FIXED_PLACES].as_ref())
    }
}

impl<T> Default for Fifo<T> {
    fn default() -> Fifo<T> {
        Fifo::new()
    }
}

/// Two queues are equal when they hold equal items in the same order,
/// wherever in the array each ring starts, as two `VecDeque`s are.
impl<T: PartialEq> PartialEq for Fifo<T> {
    fn eq(&self, other: &Fifo<T>) -> bool {
        self.len == other.len && self.iter().eq(other.iter())
    }
}

impl<T: Eq> Eq for Fifo<T> {}

/// Hashes the length and the items in order, so equal queues hash alike.
impl<T: Hash> Hash for Fifo<T> {
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.len.hash(state);
        for item in self.iter() {
            item.hash(state);
        }
    }
}

/// Values by key. The entries are kept in key order in the places below
/// the length.
#[derive(Fork, Audit)]
pub struct Table<K, V> {
    entries: [Option<(K, V)>; FIXED_PLACES],
    len: usize,
}

impl<K: Ord, V> Table<K, V> {
    pub const fn new() -> Table<K, V> {
        Table {
            entries: [const { None }; FIXED_PLACES],
            len: 0,
        }
    }

    pub fn len(&self) -> usize {
        self.len
    }

    pub fn is_empty(&self) -> bool {
        self.len == 0
    }

    /// Where `key` is, or where it would go, and whether it is there.
    fn find(&self, key: &K) -> (usize, bool) {
        for at in 0..FIXED_PLACES {
            let Some((here, _)) = &self.entries[at] else {
                return (at, false);
            };
            match here.cmp(key) {
                Ordering::Less => {}
                Ordering::Equal => return (at, true),
                Ordering::Greater => return (at, false),
            }
        }
        (FIXED_PLACES, false)
    }

    /// # Panics
    ///
    /// When `key` is new and all the places are taken.
    pub fn insert(&mut self, key: K, value: V) -> Option<V> {
        let (at, found) = self.find(&key);
        if found {
            let (_, old) = self.entries[at].as_mut()?;
            return Some(std::mem::replace(old, value));
        }
        assert!(self.len < FIXED_PLACES, "a fixed table is full");
        self.entries[self.len] = Some((key, value));
        self.len += 1;
        // The new entry is at the end; move it down to its place.
        for place in (1..FIXED_PLACES).rev() {
            if at < place && place < self.len {
                self.entries.swap(place - 1, place);
            }
        }
        None
    }

    pub fn get(&self, key: &K) -> Option<&V> {
        match self.find(key) {
            (at, true) => self.entries[at].as_ref().map(|(_, value)| value),
            _ => None,
        }
    }

    pub fn get_mut(&mut self, key: &K) -> Option<&mut V> {
        match self.find(key) {
            (at, true) => self.entries[at].as_mut().map(|(_, value)| value),
            _ => None,
        }
    }

    pub fn remove(&mut self, key: &K) -> Option<V> {
        match self.find(key) {
            (at, true) => self.take(at).map(|(_, value)| value),
            _ => None,
        }
    }

    pub fn first(&self) -> Option<(&K, &V)> {
        self.entries[0].as_ref().map(|(key, value)| (key, value))
    }

    pub fn pop_first(&mut self) -> Option<(K, V)> {
        self.take(0)
    }

    /// Takes the entry at `at` out, and moves the entries after it down
    /// by one.
    fn take(&mut self, at: usize) -> Option<(K, V)> {
        let entry = self.entries[at].take()?;
        for place in 0..FIXED_PLACES - 1 {
            if at <= place && place + 1 < self.len {
                self.entries.swap(place, place + 1);
            }
        }
        self.len -= 1;
        Some(entry)
    }

    pub fn iter(&self) -> impl Iterator<Item = (&K, &V)> {
        (0..FIXED_PLACES)
            .filter(|&at| at < self.len)
            .filter_map(|at| self.entries[at].as_ref().map(|(key, value)| (key, value)))
    }
}

impl<K: Ord, V> Default for Table<K, V> {
    fn default() -> Table<K, V> {
        Table::new()
    }
}
