//! Binary min-heaps kept in the first rows of a store that only grows. A
//! heap is the first `len` rows of its store; row 0 is its least item, and
//! rows from `len` on are vacant. Each change moves one item along one
//! path: work grows with the logarithm of the heap's length, never with the
//! store.

use alloc::vec::Vec;

/// The order of a heap: whether `self` comes out before `other`.
pub(crate) trait Before {
    fn before(&self, other: &Self) -> bool;
}

/// Puts `item` in row `at` of a store whose rows from `at` on are vacant,
/// growing the store by one row when `at` is its length.
pub(crate) fn place<T>(rows: &mut Vec<Option<T>>, at: usize, item: T) {
    if at < rows.len() {
        rows[at] = Some(item);
    } else {
        rows.push(Some(item));
    }
}

/// Adds `item` to the heap of the first `len` rows, which then has
/// `len + 1` rows.
pub(crate) fn push<T: Before>(rows: &mut Vec<Option<T>>, len: usize, item: T) {
    place(rows, len, item);
    let mut at = len;
    while at > 0 {
        let parent = (at - 1) / 2;
        if !earlier(rows, at, parent) {
            return;
        }
        swap(rows, at, parent);
        at = parent;
    }
}

/// Takes the least item out of the heap of the first `len` rows, which
/// then has `len - 1` rows.
pub(crate) fn pop<T: Before>(rows: &mut [Option<T>], len: usize) -> Option<T> {
    if len == 0 {
        return None;
    }
    let last = len - 1;
    swap(rows, 0, last);
    let least = rows[last].take();
    let rest = last;
    let mut at = 0;
    while 2 * at + 1 < rest {
        let child = smaller(rows, rest, 2 * at + 1);
        if !earlier(rows, child, at) {
            return least;
        }
        swap(rows, at, child);
        at = child;
    }
    least
}

/// Of the children `left` and `left + 1` in a heap of `len` rows, the one
/// that comes out first; `left` among equals.
fn smaller<T: Before>(rows: &[Option<T>], len: usize, left: usize) -> usize {
    let right = left + 1;
    if right >= len {
        return left;
    }
    if earlier(rows, right, left) {
        right
    } else {
        left
    }
}

/// Whether row `a` holds an item that comes out before row `b`'s.
fn earlier<T: Before>(rows: &[Option<T>], a: usize, b: usize) -> bool {
    let first = match &rows[a] {
        Some(item) => item,
        None => return false,
    };
    match &rows[b] {
        Some(second) => first.before(second),
        None => true,
    }
}

/// Exchanges rows `a` and `b`.
fn swap<T>(rows: &mut [Option<T>], a: usize, b: usize) {
    let first = rows[a].take();
    let second = rows[b].take();
    rows[a] = second;
    rows[b] = first;
}
