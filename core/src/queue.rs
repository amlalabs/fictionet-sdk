//! A first-in, first-out queue of at most a fixed number of items.

/// At most `N` items, taken out in the order they were put in. Nothing
/// grows: a push onto a full queue is refused and hands the item back.
pub struct Queue<T, const N: usize> {
    slots: [Option<T>; N],
    /// The slot of the oldest item.
    head: usize,
    len: usize,
}

impl<T, const N: usize> Default for Queue<T, N> {
    fn default() -> Self {
        Self::new()
    }
}

impl<T, const N: usize> Queue<T, N> {
    /// An empty queue.
    #[must_use]
    pub fn new() -> Self {
        Self {
            slots: core::array::from_fn(|_| None),
            head: 0,
            len: 0,
        }
    }

    /// The count of items held.
    pub const fn len(&self) -> usize {
        self.len
    }

    /// Whether the queue holds no item.
    pub const fn is_empty(&self) -> bool {
        self.len == 0
    }

    /// The item `index` places after the oldest, if the queue holds that many.
    #[must_use]
    pub const fn get(&self, index: usize) -> Option<&T> {
        if index >= self.len {
            return None;
        }
        // The same wrap as `push`: past the end, count on from the start.
        let room = N - self.head;
        let at = if index < room {
            self.head + index
        } else {
            index - room
        };
        // `Option::as_ref` is an axiom in Aeneas's library.
        match &self.slots[at] {
            Some(item) => Some(item),
            None => None,
        }
    }

    /// The item `index` places after the oldest, in place, for the caller
    /// to change where it lies; `None` past the newest.
    #[must_use]
    pub const fn get_mut(&mut self, index: usize) -> Option<&mut T> {
        if index >= self.len {
            return None;
        }
        // The same wrap as `get`.
        let room = N - self.head;
        let at = if index < room {
            self.head + index
        } else {
            index - room
        };
        // `Option::as_mut` has no model in Aeneas's library.
        match &mut self.slots[at] {
            Some(item) => Some(item),
            None => None,
        }
    }

    /// Puts `item` after the newest, or hands it back when the queue is full.
    ///
    /// # Errors
    ///
    /// Returns `item` when the queue already holds `N` items.
    pub fn push(&mut self, item: T) -> Result<(), T> {
        if self.len >= N {
            return Err(item);
        }
        // The slot after the newest, past the end counted from the start.
        let room = N - self.head;
        let at = if self.len < room {
            self.head + self.len
        } else {
            self.len - room
        };
        self.slots[at] = Some(item);
        self.len += 1;
        Ok(())
    }

    /// The slot after the newest, for the caller to write its item into
    /// where it will sit, or `None` when the queue is full. The slot holds
    /// `None`. The caller writes `Some(item)` and then calls `commit`.
    pub fn back(&mut self) -> Option<&mut Option<T>> {
        if self.len >= N {
            return None;
        }
        // The same slot `push` writes.
        let room = N - self.head;
        let at = if self.len < room {
            self.head + self.len
        } else {
            self.len - room
        };
        self.slots.get_mut(at)
    }

    /// Counts the slot `back` gave as the newest item. The caller has
    /// written `Some(item)` into it.
    pub const fn commit(&mut self) {
        if self.len < N {
            self.len += 1;
        }
    }

    /// The oldest item, read where it sits. `discard` then drops it, so the
    /// item is never moved out.
    #[must_use]
    pub const fn front(&self) -> Option<&T> {
        if self.len == 0 {
            return None;
        }
        if self.head >= N {
            return None;
        }
        // `Option::as_ref` is an axiom in Aeneas's library.
        match &self.slots[self.head] {
            Some(item) => Some(item),
            None => None,
        }
    }

    /// Takes the oldest item out.
    pub const fn pop(&mut self) -> Option<T> {
        if self.len == 0 {
            return None;
        }
        if self.head >= N {
            return None;
        }
        let item = self.slots[self.head].take();
        self.head += 1;
        if self.head >= N {
            self.head = 0;
        }
        self.len -= 1;
        item
    }

    /// The oldest item, in place. A caller reads it, or changes it, where
    /// it lies and then calls `discard`, so the item is never moved out.
    #[must_use]
    pub const fn front_mut(&mut self) -> Option<&mut T> {
        if self.len == 0 {
            return None;
        }
        if self.head >= N {
            return None;
        }
        // `Option::as_mut` has no model in Aeneas's library; it would translate to
        // an axiom.
        match &mut self.slots[self.head] {
            Some(item) => Some(item),
            None => None,
        }
    }

    /// Drops the oldest item where it lies, without moving it out, as
    /// `pop` takes it out; on an empty queue, does nothing.
    pub fn discard(&mut self) {
        if self.len == 0 {
            return;
        }
        if self.head >= N {
            return;
        }
        self.slots[self.head] = None;
        self.head += 1;
        if self.head >= N {
            self.head = 0;
        }
        self.len -= 1;
    }

    /// Move the first matching item to the back and discard later matches.
    /// When no item matches, the queue keeps the same logical order.
    pub fn move_to_back(&mut self, target: &T)
    where
        T: PartialEq,
    {
        let mut selected = None;
        let mut remaining = self.len();
        while remaining > 0 {
            if let Some(item) = self.pop() {
                if item == *target {
                    if selected.is_none() {
                        selected = Some(item);
                    }
                } else {
                    let _ = self.push(item);
                }
            }
            remaining -= 1;
        }
        if let Some(item) = selected {
            let _ = self.push(item);
        }
    }
}

/// A queue gives its items oldest first, moved out by `next` or read where
/// they sit by `front` and dropped by `discard`.
impl<T, const N: usize> crate::Source<T> for Queue<T, N> {
    fn next(&mut self) -> Option<T> {
        self.pop()
    }

    fn front(&self) -> Option<&T> {
        Self::front(self)
    }

    fn discard(&mut self) {
        Self::discard(self);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn front_shows_the_item_pop_takes() {
        let mut queue: Queue<u8, 3> = Queue::new();
        let mut popped: Queue<u8, 3> = Queue::new();
        for round in 0..5u8 {
            for item in [round, round + 10] {
                assert_eq!(queue.push(item), Ok(()));
                assert_eq!(popped.push(item), Ok(()));
            }
            while let Some(front) = queue.front() {
                let seen = *front;
                queue.discard();
                assert_eq!(popped.pop(), Some(seen));
                assert_eq!(queue.len(), popped.len());
            }
            assert!(popped.is_empty());
        }
        let none: Queue<u8, 0> = Queue::new();
        assert_eq!(none.front(), None);
    }

    #[test]
    fn an_item_written_in_its_slot_is_the_item_pushed() {
        let mut written: Queue<u8, 3> = Queue::new();
        let mut pushed: Queue<u8, 3> = Queue::new();
        for round in 0..7u8 {
            for item in [round, round + 10, round + 20, round + 30] {
                let wrote = match written.back() {
                    Some(slot) => {
                        assert!(slot.is_none(), "the slot `back` gives is empty");
                        *slot = Some(item);
                        written.commit();
                        true
                    }
                    None => false,
                };
                assert_eq!(pushed.push(item).is_ok(), wrote);
                assert_eq!(written.len(), pushed.len());
            }
            assert_eq!(written.pop(), pushed.pop());
            assert_eq!(written.pop(), pushed.pop());
            written.discard();
            assert_eq!(pushed.pop().is_some(), written.len() == pushed.len());
        }
        let mut none: Queue<u8, 0> = Queue::new();
        assert!(none.back().is_none());
    }

    #[test]
    fn items_come_out_in_order_across_the_wrap() {
        let mut queue: Queue<u8, 3> = Queue::new();
        for round in 0..4u8 {
            assert_eq!(queue.push(round), Ok(()));
            assert_eq!(queue.push(round + 10), Ok(()));
            assert_eq!(queue.pop(), Some(round));
            assert_eq!(queue.pop(), Some(round + 10));
        }
        assert!(queue.is_empty());
        assert_eq!(queue.pop(), None);
    }

    #[test]
    fn a_full_queue_refuses() {
        let mut queue: Queue<u8, 2> = Queue::new();
        assert_eq!(queue.push(1), Ok(()));
        assert_eq!(queue.push(2), Ok(()));
        assert_eq!(queue.push(3), Err(3));
        assert_eq!(queue.len(), 2);
        assert_eq!(queue.pop(), Some(1));
        assert_eq!(queue.push(3), Ok(()));
        assert_eq!(queue.pop(), Some(2));
        assert_eq!(queue.pop(), Some(3));
        let mut none: Queue<u8, 0> = Queue::new();
        assert_eq!(none.push(1), Err(1));
        assert_eq!(none.pop(), None);
    }

    #[test]
    fn front_then_discard_takes_what_pop_takes() {
        let mut queue: Queue<u8, 3> = Queue::new();
        let mut popped: Queue<u8, 3> = Queue::new();
        for round in 0..5u8 {
            for item in [round, round + 10] {
                assert_eq!(queue.push(item), Ok(()));
                assert_eq!(popped.push(item), Ok(()));
            }
            while let Some(front) = queue.front_mut() {
                *front += 1;
                let seen = *front;
                queue.discard();
                assert_eq!(popped.pop().map(|item| item + 1), Some(seen));
                assert_eq!(queue.len(), popped.len());
            }
            assert!(popped.is_empty());
        }
        queue.discard();
        assert!(queue.is_empty());
        let mut none: Queue<u8, 0> = Queue::new();
        assert_eq!(none.front_mut(), None);
        none.discard();
        assert!(none.is_empty());
    }
}
