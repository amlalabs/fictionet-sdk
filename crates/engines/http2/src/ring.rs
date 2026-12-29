//! A first-in first-out queue in storage allocated once, at setup. A full
//! queue refuses; the engine sizes its queues from the spec's memory bound,
//! so a reachable state never fills one.

use alloc::vec::Vec;

#[derive(Clone)]
pub(crate) struct Ring<T> {
    slots: Vec<Option<T>>,
    head: usize,
    len: usize,
}

impl<T> Ring<T> {
    /// An empty queue with room for `capacity` items.
    pub(crate) fn with_capacity(capacity: usize) -> Ring<T> {
        let mut slots = Vec::with_capacity(capacity);
        let mut at = 0;
        while at < capacity {
            slots.push(None);
            at += 1;
        }
        Ring {
            slots,
            head: 0,
            len: 0,
        }
    }

    pub(crate) fn len(&self) -> usize {
        self.len
    }

    /// The position in storage of the item `index` places after the head.
    fn place(&self, index: usize) -> usize {
        let room = self.slots.len() - self.head;
        if index < room {
            self.head + index
        } else {
            index - room
        }
    }

    /// Appends `item`; false when the queue is full.
    pub(crate) fn push(&mut self, item: T) -> bool {
        if self.len >= self.slots.len() {
            return false;
        }
        let at = self.place(self.len);
        self.slots[at] = Some(item);
        self.len += 1;
        true
    }

    /// Removes and returns the first item.
    pub(crate) fn pop(&mut self) -> Option<T> {
        if self.len == 0 {
            return None;
        }
        let item = self.slots[self.head].take();
        self.head += 1;
        if self.head == self.slots.len() {
            self.head = 0;
        }
        self.len -= 1;
        item
    }

    /// The first item.
    pub(crate) fn front(&self) -> Option<&T> {
        if self.len == 0 {
            return None;
        }
        match &self.slots[self.head] {
            Some(item) => Some(item),
            None => None,
        }
    }

    /// The item `index` places after the head.
    pub(crate) fn get(&self, index: usize) -> Option<&T> {
        if index >= self.len {
            return None;
        }
        let at = self.place(index);
        match &self.slots[at] {
            Some(item) => Some(item),
            None => None,
        }
    }

    /// Drops every item after the first `keep`.
    pub(crate) fn keep(&mut self, keep: usize) {
        while self.len > keep {
            let at = self.place(self.len - 1);
            self.slots[at] = None;
            self.len -= 1;
        }
    }
}
