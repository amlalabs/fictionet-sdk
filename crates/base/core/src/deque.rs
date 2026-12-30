//! A double-ended queue of at most a fixed number of items.
//!
//! `Queue` takes items at the back only. Some outputs go ahead of everything
//! already queued (the HTTP/3 engine's critical stream requests and the
//! control stream's first frames), so this queue takes items at both ends.
//! Nothing grows: a push onto a full queue is refused and hands the item back.

/// At most `N` items. Item `k` from the front sits in the slot `k` places
/// after `head`, wrapping at the end of the slots.
pub struct Deque<T, const N: usize> {
    slots: [Option<T>; N],
    /// The slot of the front item.
    head: usize,
    len: usize,
}

impl<T: Clone, const N: usize> Clone for Deque<T, N> {
    fn clone(&self) -> Self {
        Self {
            slots: core::array::from_fn(|at| crate::clone_option(&self.slots[at])),
            head: self.head,
            len: self.len,
        }
    }
}

impl<T, const N: usize> Default for Deque<T, N> {
    fn default() -> Self {
        Self::new()
    }
}

impl<T, const N: usize> Deque<T, N> {
    /// An empty deque.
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

    /// Whether no item is held.
    pub const fn is_empty(&self) -> bool {
        self.len == 0
    }

    /// The slot `k` places after the front, for `k < N`.
    const fn slot(&self, k: usize) -> usize {
        let room = N - self.head;
        if k < room { self.head + k } else { k - room }
    }

    /// Puts `item` after the back item, or hands it back when full.
    ///
    /// # Errors
    ///
    /// `Err(item)` when `N` items are held.
    pub fn push_back(&mut self, item: T) -> Result<(), T> {
        if self.len >= N {
            return Err(item);
        }
        if self.head >= N {
            return Err(item);
        }
        let at = self.slot(self.len);
        self.slots[at] = Some(item);
        self.len += 1;
        Ok(())
    }

    /// Puts `item` before the front item, or hands it back when full.
    ///
    /// # Errors
    ///
    /// `Err(item)` when `N` items are held.
    pub fn push_front(&mut self, item: T) -> Result<(), T> {
        if self.len >= N {
            return Err(item);
        }
        if self.head >= N {
            return Err(item);
        }
        let at = if self.head == 0 { N - 1 } else { self.head - 1 };
        self.slots[at] = Some(item);
        self.head = at;
        self.len += 1;
        Ok(())
    }

    /// The item `k` places from the front.
    pub const fn get(&self, k: usize) -> Option<&T> {
        if k >= self.len {
            return None;
        }
        if self.head >= N {
            return None;
        }
        let at = self.slot(k);
        match &self.slots[at] {
            Some(item) => Some(item),
            None => None,
        }
    }

    /// Takes the front item out.
    pub const fn pop_front(&mut self) -> Option<T> {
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

    /// Forgets every item. Slots keep their old values; nothing reads a
    /// slot outside the held window.
    pub const fn clear(&mut self) {
        self.head = 0;
        self.len = 0;
    }
}

#[cfg(test)]
mod tests {
    use super::Deque;
    use alloc::collections::VecDeque;
    use core::cell::Cell;

    #[test]
    fn clear_drops_items_on_both_sides_of_the_wrap() {
        struct Item<'a>(&'a Cell<usize>);

        impl Drop for Item<'_> {
            fn drop(&mut self) {
                self.0.set(self.0.get() + 1);
            }
        }

        let drops = Cell::new(0);
        let mut deque = Deque::<_, 3>::new();
        assert!(deque.push_front(Item(&drops)).is_ok());
        assert!(deque.push_back(Item(&drops)).is_ok());
        assert_eq!(drops.get(), 0);
        deque.clear();
        assert_eq!(drops.get(), 2);
    }

    /// Every operation agrees with the standard double-ended queue, for
    /// every capacity up to four and every sequence of operations of length
    /// six over a small alphabet.
    #[test]
    fn agrees_with_a_model() {
        fn run<const N: usize>(ops: &[u8]) {
            let mut deque: Deque<u32, N> = Deque::new();
            let mut model: VecDeque<u32> = VecDeque::new();
            for (step, op) in ops.iter().enumerate() {
                let item = step as u32;
                match op % 4 {
                    0 => {
                        let full = model.len() >= N;
                        let pushed = deque.push_back(item).is_ok();
                        assert_eq!(pushed, !full);
                        if pushed {
                            model.push_back(item);
                        }
                    }
                    1 => {
                        let full = model.len() >= N;
                        let pushed = deque.push_front(item).is_ok();
                        assert_eq!(pushed, !full);
                        if pushed {
                            model.push_front(item);
                        }
                    }
                    2 => assert_eq!(deque.pop_front(), model.pop_front()),
                    _ => {
                        if step % 3 == 0 {
                            deque.clear();
                            model.clear();
                        }
                    }
                }
                assert_eq!(deque.len(), model.len());
                for k in 0..=N {
                    assert_eq!(deque.get(k).copied(), model.get(k).copied());
                }
            }
        }
        let mut ops = [0u8; 6];
        for code in 0..4u32.pow(6) {
            let mut rest = code;
            for op in &mut ops {
                *op = (rest % 4) as u8;
                rest /= 4;
            }
            run::<0>(&ops);
            run::<1>(&ops);
            run::<2>(&ops);
            run::<3>(&ops);
            run::<4>(&ops);
        }
    }
}
