//! Binary min-heaps kept in runs of one fixed array, so several heaps share
//! one store. A heap is the `len` rows from `start`; row `start` is its
//! least item. Each change moves one item along one path: work grows with
//! the logarithm of the heap's length, never with the store.

/// The order of a heap: whether `self` comes out before `other`.
pub(crate) trait Before {
    fn before(&self, other: &Self) -> bool;
}

/// Adds `item` to the heap of `len` rows from `start`, which then has
/// `len + 1` rows. The caller keeps the heap inside its run.
pub(crate) fn push<T: Before, const N: usize>(
    rows: &mut [Option<T>; N],
    start: usize,
    len: usize,
    item: T,
) {
    if start + len >= N {
        return;
    }
    rows[start + len] = Some(item);
    let mut at = len;
    while at > 0 {
        let parent = (at - 1) / 2;
        if !earlier(rows, start + at, start + parent) {
            return;
        }
        swap(rows, start + at, start + parent);
        at = parent;
    }
}

/// Takes the least item out of the heap of `len` rows from `start`, which
/// then has `len - 1` rows.
pub(crate) fn pop<T: Before, const N: usize>(
    rows: &mut [Option<T>; N],
    start: usize,
    len: usize,
) -> Option<T> {
    if len == 0 {
        return None;
    }
    if start + len > N {
        return None;
    }
    let last = start + len - 1;
    swap(rows, start, last);
    let least = rows[last].take();
    let rest = len - 1;
    let mut at = 0;
    while 2 * at + 1 < rest {
        let left = 2 * at + 1;
        let child = smaller(rows, start, rest, left);
        if !earlier(rows, start + child, start + at) {
            return least;
        }
        swap(rows, start + at, start + child);
        at = child;
    }
    least
}

/// Of the children `left` and `left + 1` of a heap of `len` rows from
/// `start`, the one that comes out first; `left` among equals.
fn smaller<T: Before, const N: usize>(
    rows: &[Option<T>; N],
    start: usize,
    len: usize,
    left: usize,
) -> usize {
    let right = left + 1;
    if right >= len {
        return left;
    }
    if earlier(rows, start + right, start + left) {
        right
    } else {
        left
    }
}

/// Whether row `a` holds an item that comes out before row `b`'s.
fn earlier<T: Before, const N: usize>(rows: &[Option<T>; N], a: usize, b: usize) -> bool {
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
fn swap<T, const N: usize>(rows: &mut [Option<T>; N], a: usize, b: usize) {
    let first = rows[a].take();
    let second = rows[b].take();
    rows[a] = second;
    rows[b] = first;
}
