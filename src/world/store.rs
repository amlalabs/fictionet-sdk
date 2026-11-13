//! The containers the world core keeps its state in, standing in for
//! `fictionet_buf`'s `Seq` and `Fifo` until they land there. Each has the
//! calls, by name and signature, that the `fictionet_buf` ones have, so
//! the core moves to those by changing one import, and this module goes.

use std::collections::VecDeque;

use fictionet_buf::Fork;

/// A sequence of items, added and taken at the end.
#[derive(Fork)]
pub(crate) struct Seq<T>(Vec<T>);

impl<T> Seq<T> {
    /// An empty sequence.
    pub(crate) const fn new() -> Seq<T> {
        Seq(Vec::new())
    }

    /// How many items it holds.
    pub(crate) fn len(&self) -> usize {
        self.0.len()
    }

    /// Whether it holds none.
    pub(crate) fn is_empty(&self) -> bool {
        self.0.is_empty()
    }

    /// Adds `value` at the end.
    pub(crate) fn push(&mut self, value: T) {
        self.0.push(value);
    }

    /// Takes the last item.
    pub(crate) fn pop(&mut self) -> Option<T> {
        self.0.pop()
    }

    /// The item at `index`.
    pub(crate) fn get(&self, index: usize) -> Option<&T> {
        self.0.get(index)
    }

    /// The item at `index`, to change.
    pub(crate) fn get_mut(&mut self, index: usize) -> Option<&mut T> {
        self.0.get_mut(index)
    }

    /// Puts `value` at `index`, moving the items from there on up by one.
    pub(crate) fn insert(&mut self, index: usize, value: T) {
        self.0.insert(index, value);
    }

    /// For a sequence whose items answer `true` to `pred` up to some
    /// point and `false` after it, the index of that point.
    pub(crate) fn partition_point(&self, pred: impl FnMut(&T) -> bool) -> usize {
        self.0.partition_point(pred)
    }

    /// Every item, first to last.
    pub(crate) fn iter(&self) -> impl Iterator<Item = &T> {
        self.0.iter()
    }
}

impl<T> Default for Seq<T> {
    fn default() -> Seq<T> {
        Seq::new()
    }
}

/// A queue: items go in at the back and come out at the front.
#[derive(Fork)]
pub(crate) struct Fifo<T>(VecDeque<T>);

impl<T> Fifo<T> {
    /// An empty queue.
    pub(crate) const fn new() -> Fifo<T> {
        Fifo(VecDeque::new())
    }

    /// How many items it holds.
    pub(crate) fn len(&self) -> usize {
        self.0.len()
    }

    /// Whether it holds none.
    pub(crate) fn is_empty(&self) -> bool {
        self.0.is_empty()
    }

    /// Adds `value` at the back.
    pub(crate) fn push_back(&mut self, value: T) {
        self.0.push_back(value);
    }

    /// Takes the item at the front.
    pub(crate) fn pop_front(&mut self) -> Option<T> {
        self.0.pop_front()
    }
}

impl<T> Default for Fifo<T> {
    fn default() -> Fifo<T> {
        Fifo::new()
    }
}
