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

/// A first-in, first-out queue over the caller's slots `S`.
///
/// The slots are a slice of `Option<T>` (an array, or a slice cut from
/// memory the caller owns): as many items as there are slots, taken out in
/// the order they were put in. Nothing grows: a push onto a full ring is refused and hands the item
/// back. Its size is in no type, so one machine's code serves any size of
/// memory the caller gives it.
pub struct Ring<T, S> {
    slots: S,
    /// The slot of the oldest item.
    head: usize,
    len: usize,
    marker: core::marker::PhantomData<T>,
}

impl<T, S: AsRef<[Option<T>]> + AsMut<[Option<T>]>> Ring<T, S> {
    /// An empty ring over `slots`. Whatever the slots hold is dropped.
    pub fn new(mut slots: S) -> Self {
        let rows: &mut [Option<T>] = slots.as_mut();
        let mut i = 0;
        while i < rows.len() {
            let _ = rows[i].take();
            i += 1;
        }
        Self {
            slots,
            head: 0,
            len: 0,
            marker: core::marker::PhantomData,
        }
    }

    /// A ring over `slots` that holds the items of its first slots, oldest
    /// first, up to the first empty one. Items after it are dropped.
    pub fn filled(mut slots: S) -> Self {
        let rows: &mut [Option<T>] = slots.as_mut();
        let len = filled_len(rows);
        let mut i = len;
        while i < rows.len() {
            let _ = rows[i].take();
            i += 1;
        }
        Self {
            slots,
            head: 0,
            len,
            marker: core::marker::PhantomData,
        }
    }

    /// The slots, for the caller to have back.
    pub fn into_slots(self) -> S {
        self.slots
    }

    /// How many slots there are: the most items the ring holds.
    #[inline]
    pub fn capacity(&self) -> usize {
        let rows: &[Option<T>] = self.slots.as_ref();
        rows.len()
    }

    /// The count of items held.
    pub const fn len(&self) -> usize {
        self.len
    }

    /// Whether the ring holds no item.
    pub const fn is_empty(&self) -> bool {
        self.len == 0
    }

    /// The slot `index` places after the oldest, counted on from the start
    /// past the end, for `index` below the capacity.
    fn at(&self, index: usize) -> usize {
        let room = self.capacity() - self.head;
        if index < room {
            self.head + index
        } else {
            index - room
        }
    }

    /// The item `index` places after the oldest, if the ring holds that
    /// many.
    #[must_use]
    pub fn get(&self, index: usize) -> Option<&T> {
        if index >= self.len {
            return None;
        }
        let at = self.at(index);
        let rows: &[Option<T>] = self.slots.as_ref();
        if at >= rows.len() {
            return None;
        }
        // `Option::as_ref` is an axiom in Aeneas's library.
        match &rows[at] {
            Some(item) => Some(item),
            None => None,
        }
    }

    /// The item `index` places after the oldest, in place, for the caller
    /// to change where it lies; `None` past the newest.
    #[must_use]
    pub fn get_mut(&mut self, index: usize) -> Option<&mut T> {
        if index >= self.len {
            return None;
        }
        let at = self.at(index);
        let rows: &mut [Option<T>] = self.slots.as_mut();
        if at >= rows.len() {
            return None;
        }
        // `Option::as_mut` has no model in Aeneas's library.
        match &mut rows[at] {
            Some(item) => Some(item),
            None => None,
        }
    }

    /// Puts `item` after the newest, or hands it back when the ring is
    /// full.
    ///
    /// # Errors
    ///
    /// Returns `item` when every slot holds an item.
    pub fn push(&mut self, item: T) -> Result<(), T> {
        if self.len >= self.capacity() {
            return Err(item);
        }
        let at = self.at(self.len);
        let rows: &mut [Option<T>] = self.slots.as_mut();
        if at >= rows.len() {
            return Err(item);
        }
        rows[at] = Some(item);
        self.len += 1;
        Ok(())
    }

    /// The slot after the newest, for the caller to write its item into
    /// where it will sit, or `None` when the ring is full. The slot holds
    /// `None`. The caller writes `Some(item)` and then calls `commit`.
    pub fn back(&mut self) -> Option<&mut Option<T>> {
        if self.len >= self.capacity() {
            return None;
        }
        let at = self.at(self.len);
        let rows: &mut [Option<T>] = self.slots.as_mut();
        rows.get_mut(at)
    }

    /// Counts the slot `back` gave as the newest item. The caller has
    /// written `Some(item)` into it.
    pub fn commit(&mut self) {
        if self.len < self.capacity() {
            self.len += 1;
        }
    }

    /// The oldest item, read where it sits. `discard` then drops it, so the
    /// item is never moved out.
    #[must_use]
    pub fn front(&self) -> Option<&T> {
        if self.len == 0 {
            return None;
        }
        let rows: &[Option<T>] = self.slots.as_ref();
        if self.head >= rows.len() {
            return None;
        }
        // `Option::as_ref` is an axiom in Aeneas's library.
        match &rows[self.head] {
            Some(item) => Some(item),
            None => None,
        }
    }

    /// The oldest item, in place, for the caller to change where it lies.
    #[must_use]
    pub fn front_mut(&mut self) -> Option<&mut T> {
        if self.len == 0 {
            return None;
        }
        let head = self.head;
        let rows: &mut [Option<T>] = self.slots.as_mut();
        if head >= rows.len() {
            return None;
        }
        // `Option::as_mut` has no model in Aeneas's library.
        match &mut rows[head] {
            Some(item) => Some(item),
            None => None,
        }
    }

    /// Takes the oldest item out.
    pub fn pop(&mut self) -> Option<T> {
        if self.len == 0 {
            return None;
        }
        let head = self.head;
        let rows: &mut [Option<T>] = self.slots.as_mut();
        let capacity = rows.len();
        if head >= capacity {
            return None;
        }
        let item = rows[head].take();
        self.head = if head + 1 < capacity { head + 1 } else { 0 };
        self.len -= 1;
        item
    }

    /// Drops the oldest item where it lies, without moving it out, as
    /// `pop` takes it out; on an empty ring, does nothing.
    pub fn discard(&mut self) {
        if self.len == 0 {
            return;
        }
        let head = self.head;
        let rows: &mut [Option<T>] = self.slots.as_mut();
        let capacity = rows.len();
        if head >= capacity {
            return;
        }
        rows[head] = None;
        self.head = if head + 1 < capacity { head + 1 } else { 0 };
        self.len -= 1;
    }

    /// Drops every item.
    pub fn clear(&mut self) {
        while self.len > 0 {
            self.discard();
        }
        self.head = 0;
    }
}

/// How many of the first places of `rows` hold an item, up to the first
/// empty one.
const fn filled_len<T>(rows: &[Option<T>]) -> usize {
    let mut len = 0;
    while len < rows.len() {
        if rows[len].is_none() {
            return len;
        }
        len += 1;
    }
    len
}

/// A ring gives its items oldest first, moved out by `next` or read where
/// they sit by `front` and dropped by `discard`.
impl<T, S: AsRef<[Option<T>]> + AsMut<[Option<T>]>> crate::Source<T> for Ring<T, S> {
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
    fn a_ring_over_a_slice_keeps_the_order_a_queue_keeps() {
        let mut slots = [None, None, None];
        let mut ring: Ring<u8, &mut [Option<u8>]> = Ring::new(&mut slots[..]);
        let mut queue: Queue<u8, 3> = Queue::new();
        for round in 0..7u8 {
            for item in [round, round + 10, round + 20, round + 30] {
                assert_eq!(ring.push(item), queue.push(item));
                assert_eq!(ring.len(), queue.len());
            }
            assert_eq!(ring.get(1), queue.get(1));
            assert_eq!(ring.front(), queue.front());
            assert_eq!(ring.pop(), queue.pop());
            ring.discard();
            queue.discard();
        }
        ring.clear();
        assert!(ring.is_empty() & ring.back().is_some());
        let mut none: Ring<u8, [Option<u8>; 0]> = Ring::new([]);
        assert!(none.back().is_none() & none.push(1).is_err());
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
