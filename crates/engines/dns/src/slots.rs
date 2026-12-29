//! A list in stable slots: rows never move, and the list order is kept
//! apart in a small order array. `order[..count]` names the live slots in
//! list order; `order[count..]` names the free ones. Removing an entry
//! moves two-octet slot numbers, never rows, and a new entry takes the
//! first free slot. `N` is below 65536, so a slot number fits a `u16`.

use crate::table::Test;

/// Move the entries at positions `from..count` up one position.
fn shift_up<const N: usize>(order: &mut [u16; N], from: usize, count: usize) {
    let mut k = from;
    while k < count {
        if k < N {
            if k > 0 {
                let entry = order[k];
                order[k - 1] = entry;
            }
        }
        k += 1;
    }
}

/// Move the entries at positions `..count` down one position, from the
/// last one, so that position 0 can take a new entry.
fn shift_down<const N: usize>(order: &mut [u16; N], count: usize) {
    let mut k = count;
    while k > 0 {
        if k < N {
            let entry = order[k - 1];
            order[k] = entry;
        }
        k -= 1;
    }
}

#[derive(Clone)]
pub struct Slots<T, const N: usize> {
    pub rows: [T; N],
    pub order: [u16; N],
    pub count: usize,
}

impl<T: Copy, const N: usize> Slots<T, N> {
    /// No entries; every row holds `empty` and every slot is free, in
    /// slot order.
    pub fn new(empty: T) -> Self {
        Slots {
            rows: [empty; N],
            order: core::array::from_fn(|at| at as u16),
            count: 0,
        }
    }

    /// The slot of the entry at position `at`.
    pub fn slot(&self, at: usize) -> usize {
        if at < N { self.order[at] as usize } else { 0 }
    }

    /// The first free slot, or `N` when every slot is live. A caller
    /// fills its row in place and then appends it with `take_free`.
    pub fn free(&self) -> usize {
        if self.count < N {
            self.order[self.count] as usize
        } else {
            N
        }
    }

    /// Append the first free slot's row to the list.
    pub fn take_free(&mut self) {
        if self.count < N {
            self.count += 1;
        }
    }

    /// Remove the entry at position `at`: the later entries move up one
    /// position and its slot becomes the first free one.
    pub fn remove_at(&mut self, at: usize) {
        let count = self.count;
        if at >= count {
            return;
        }
        if count > N {
            return;
        }
        let slot = self.order[at];
        shift_up(&mut self.order, at + 1, count);
        self.order[count - 1] = slot;
        self.count = count - 1;
    }

    /// Put `entry` first, in the first free slot; the other entries move
    /// down one position. Nothing changes when every slot is live.
    pub fn push_front(&mut self, entry: T) {
        let count = self.count;
        if count >= N {
            return;
        }
        let slot = self.order[count];
        self.rows[slot as usize] = entry;
        shift_down(&mut self.order, count);
        self.order[0] = slot;
        self.count = count + 1;
    }

    /// Remove every entry `test` picks; the others keep their order.
    pub fn remove_all<K: Test<T>>(&mut self, test: &K) {
        let mut at = self.find_from(test, 0);
        while at < self.count {
            self.remove_at(at);
            at = self.find_from(test, at);
        }
    }

    /// The position of the first entry `test` picks, or the count.
    pub fn find<K: Test<T>>(&self, test: &K) -> usize {
        self.find_from(test, 0)
    }

    /// The position of the first entry from position `from` on that
    /// `test` picks, or the count.
    pub fn find_from<K: Test<T>>(&self, test: &K, from: usize) -> usize {
        let mut at = from;
        while at < self.count {
            if at < N {
                let slot = self.order[at] as usize;
                if slot < N {
                    if test.test(&self.rows[slot]) {
                        return at;
                    }
                }
            }
            at += 1;
        }
        self.count
    }

    /// Whether an entry passes `test`.
    pub fn any<K: Test<T>>(&self, test: &K) -> bool {
        self.find(test) < self.count
    }
}
