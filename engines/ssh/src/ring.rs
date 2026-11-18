//! The engine's containers: storage allocated once, at setup.
//!
//! `Ring` is a first-in, first-out queue and `Ordered` a list kept in
//! insertion order. Both hold their items in a `Vec<Option<T>>` made with
//! the configured size when the engine is built. Within that size no
//! operation allocates. The spec bounds the queues in every reachable state
//! (`SshSpec.Memory`, `SshChannelCapacity`), and the engine is built with
//! those bounds, so a `Ring` refuses a push only when the bound is broken.
//! A few lists only the application can lengthen have no spec limit: a
//! channel's requests awaiting the peer's reply (`Ring::push_growing`) and
//! the forwardings (`Ordered`). Those grow past their setup size instead of
//! refusing a step the spec allows.

use alloc::vec::Vec;

/// `count` empty slots.
fn slots<T>(count: usize) -> Vec<Option<T>> {
    let mut slots = Vec::with_capacity(count);
    let mut made = 0;
    while made < count {
        slots.push(None);
        made += 1;
    }
    slots
}

/// Items taken out in the order they were put in.
pub struct Ring<T> {
    slots: Vec<Option<T>>,
    /// The slot of the oldest item.
    head: usize,
    len: usize,
}

impl<T> Ring<T> {
    /// An empty queue with room for `capacity` items before it grows.
    pub fn new(capacity: usize) -> Self {
        Self {
            slots: slots(capacity),
            head: 0,
            len: 0,
        }
    }

    /// The count of items held.
    pub fn len(&self) -> usize {
        self.len
    }

    /// Whether the queue holds no item.
    pub fn is_empty(&self) -> bool {
        self.len == 0
    }

    /// Puts `item` after the newest. When every slot is held the queue
    /// refuses: it returns false and is left as it was. The engine's queues
    /// are built with the spec's reachable bounds, so every push the engine
    /// makes fits (`SshRefines`: each step's push is proved to succeed).
    pub fn push(&mut self, item: T) -> bool {
        let capacity = self.slots.len();
        if self.len >= capacity {
            return false;
        }
        // The slot after the newest, past the end counted from the start.
        let room = capacity - self.head;
        let pos = if self.len < room {
            self.head + self.len
        } else {
            self.len - room
        };
        self.slots[pos] = Some(item);
        self.len += 1;
        true
    }

    /// Puts `item` after the newest, growing the storage when every slot is
    /// held. Only for a list the spec does not bound (a channel's requests
    /// awaiting the peer's reply), where refusing would refuse a step the
    /// spec allows.
    pub fn push_growing(&mut self, item: T) {
        let capacity = self.slots.len();
        if self.len < capacity {
            // The slot after the newest, past the end counted from the start.
            let room = capacity - self.head;
            let pos = if self.len < room {
                self.head + self.len
            } else {
                self.len - room
            };
            self.slots[pos] = Some(item);
        } else if self.head == 0 {
            // Full and in order from slot 0: the newest is the last slot.
            self.slots.push(Some(item));
        } else {
            // Full and wrapped: the newest is just before the oldest.
            self.slots.insert(self.head, Some(item));
            self.head += 1;
        }
        self.len += 1;
    }

    /// The oldest item, left in place.
    pub fn front(&self) -> Option<&T> {
        if self.len == 0 {
            return None;
        }
        match self.slots.get(self.head) {
            Some(Some(item)) => Some(item),
            _ => None,
        }
    }

    /// The oldest item, to change in place.
    pub fn front_mut(&mut self) -> Option<&mut T> {
        if self.len == 0 {
            return None;
        }
        match self.slots.get_mut(self.head) {
            Some(Some(item)) => Some(item),
            _ => None,
        }
    }

    /// Puts `item` before the oldest. Refuses like `push` when every slot
    /// is held.
    pub fn push_front(&mut self, item: T) -> bool {
        let capacity = self.slots.len();
        if self.len >= capacity {
            return false;
        }
        self.head = if self.head == 0 {
            capacity - 1
        } else {
            self.head - 1
        };
        self.slots[self.head] = Some(item);
        self.len += 1;
        true
    }

    /// Takes the oldest item out.
    pub fn pop(&mut self) -> Option<T> {
        if self.len == 0 {
            return None;
        }
        let capacity = self.slots.len();
        if self.head >= capacity {
            return None;
        }
        let item = self.slots[self.head].take();
        self.head += 1;
        if self.head >= capacity {
            self.head = 0;
        }
        self.len -= 1;
        item
    }

    /// The item `k` places after the oldest.
    pub fn get(&self, k: usize) -> Option<&T> {
        if k >= self.len {
            return None;
        }
        let capacity = self.slots.len();
        let room = capacity - self.head;
        let pos = if k < room { self.head + k } else { k - room };
        match self.slots.get(pos) {
            Some(Some(item)) => Some(item),
            _ => None,
        }
    }

    /// Drops every item.
    pub fn clear(&mut self) {
        while self.len > 0 {
            let _ = self.pop();
        }
        self.head = 0;
    }
}

/// Items in the order they were added; removing one keeps the order of the
/// rest.
pub struct Ordered<T> {
    slots: Vec<Option<T>>,
    len: usize,
}

impl<T> Ordered<T> {
    /// An empty list with room for `capacity` items before it grows.
    pub fn new(capacity: usize) -> Self {
        Self {
            slots: slots(capacity),
            len: 0,
        }
    }

    /// The count of items held.
    pub fn len(&self) -> usize {
        self.len
    }

    /// Adds `item` after the last.
    pub fn push(&mut self, item: T) {
        if self.len < self.slots.len() {
            self.slots[self.len] = Some(item);
        } else {
            self.slots.push(Some(item));
        }
        self.len += 1;
    }

    /// The item at place `at`.
    pub fn get(&self, pos: usize) -> Option<&T> {
        if pos >= self.len {
            return None;
        }
        match self.slots.get(pos) {
            Some(Some(item)) => Some(item),
            _ => None,
        }
    }

    /// The item at place `at`, to change in place.
    pub fn get_mut(&mut self, pos: usize) -> Option<&mut T> {
        if pos >= self.len {
            return None;
        }
        match self.slots.get_mut(pos) {
            Some(Some(item)) => Some(item),
            _ => None,
        }
    }

    /// Takes the item at place `at` out, moving the later items one place
    /// earlier.
    pub fn remove(&mut self, pos: usize) -> Option<T> {
        if pos >= self.len {
            return None;
        }
        let item = self.slots[pos].take();
        let mut dest = pos;
        while dest + 1 < self.len {
            self.slots.swap(dest, dest + 1);
            dest += 1;
        }
        self.len -= 1;
        item
    }
}
