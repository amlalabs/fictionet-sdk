//! Rows kept in order by a key: finding a key's place takes one halving
//! search, and inserting moves the rows after the place once.

use alloc::vec::Vec;

/// A key being looked for in ordered rows: whether `row` comes before it.
pub(crate) trait Below<K> {
    fn below(&self, row: &K) -> bool;
}

/// The first place in `rows`, which are in order, whose row does not come
/// before `wanted`; the length when every row does.
pub(crate) fn place_of<K, B: Below<K>>(rows: &[K], wanted: &B) -> usize {
    let mut low = 0;
    let mut high = rows.len();
    while low < high {
        let middle = low + (high - low) / 2;
        if wanted.below(&rows[middle]) {
            low = middle + 1;
        } else {
            high = middle;
        }
    }
    low
}

/// Puts `item` at place `at`, at most the length, moving the rows from
/// `at` on one place later.
pub(crate) fn insert<T: Copy>(rows: &mut Vec<T>, at: usize, item: T) {
    rows.push(item);
    let mut to = rows.len() - 1;
    while to > at {
        rows[to] = rows[to - 1];
        to -= 1;
    }
    rows[at] = item;
}
