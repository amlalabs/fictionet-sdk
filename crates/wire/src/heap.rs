//! Binary min-heaps kept in the first rows of memory the caller provides.
//! A heap is the first `len` rows of its rows; row 0 is its least item, and
//! rows from `len` on are vacant. Each change moves one item along one
//! path: work grows with the logarithm of the heap's length, never with the
//! rows.

/// The order of a heap: whether `self` comes out before `other`.
pub trait Before {
    /// Whether `self` comes out before `other`.
    fn before(&self, other: &Self) -> bool;
}

/// Adds `item` to the heap of the first `len` rows, which then has
/// `len + 1` rows. Row `len` must exist.
pub fn push<T: Before>(rows: &mut [Option<T>], len: usize, item: T) {
    rows[len] = Some(item);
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
pub fn pop<T: Before>(rows: &mut [Option<T>], len: usize) -> Option<T> {
    if len == 0 {
        return None;
    }
    let last = len - 1;
    swap(rows, 0, last);
    let taken = rows[last].take();
    let rest = last;
    let mut at = 0;
    // `2 * at + 1 < rest`, written so it cannot overflow.
    while at < rest / 2 {
        let child = smaller(rows, rest, 2 * at + 1);
        if !earlier(rows, child, at) {
            return taken;
        }
        swap(rows, at, child);
        at = child;
    }
    taken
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
    let Some(first) = &rows[a] else { return false };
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

/// Empties every row.
pub fn vacate<T>(rows: &mut [Option<T>]) {
    let mut at = 0;
    while at < rows.len() {
        let _ = rows[at].take();
        at += 1;
    }
}
