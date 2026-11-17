//! Binary min-heaps kept in the first rows of a store that only grows. A
//! heap is the first `len` rows of its store; row 0 is its least item, and
//! rows from `len` on are vacant. Each change moves one item along one
//! path: work grows with the logarithm of the heap's length, never with the
//! store. `Ranked` keeps a fixed set of ids in such a heap by a key each
//! may have, and knows where each id is, so one id's key can change.

#![allow(
    clippy::collapsible_if,
    clippy::manual_map,
    reason = "Written for Aeneas: one check per condition, no Option helpers."
)]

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
    // `2 * at + 1 < rest`, written so it cannot overflow.
    while at < rest / 2 {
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

/// Times on one scale: the earlier comes out first.
impl Before for u128 {
    fn before(&self, other: &Self) -> bool {
        *self < *other
    }
}

/// A fixed set of ids `0..n`, each with a key or none, kept in a heap by
/// key: the id with the least key is known at once, and setting or
/// clearing one id's key moves one id along one path.
pub(crate) struct Ranked<K> {
    /// The ids that have a key: a heap by key in the first `len` rows.
    order: Vec<usize>,
    len: usize,
    /// Each id's row in `order`, while it has a key.
    rows: Vec<Option<usize>>,
    keys: Vec<Option<K>>,
}

impl<K: Copy + Before> Ranked<K> {
    /// The ids `0..ids`, none with a key.
    pub(crate) fn new(ids: usize) -> Self {
        let mut rows = Vec::new();
        let mut keys = Vec::new();
        while rows.len() < ids {
            rows.push(None);
            keys.push(None);
        }
        Self {
            order: Vec::new(),
            len: 0,
            rows,
            keys,
        }
    }

    /// The id with the least key, and that key.
    pub(crate) fn least(&self) -> Option<(usize, K)> {
        if self.len == 0 {
            return None;
        }
        let id = self.order[0];
        match self.keys[id] {
            Some(key) => Some((id, key)),
            None => None,
        }
    }

    /// Gives `id` the key `key`, in place of any key it had.
    pub(crate) fn set(&mut self, id: usize, key: K) {
        self.keys[id] = Some(key);
        let at = match self.rows[id] {
            Some(at) => at,
            None => {
                let at = self.len;
                if at < self.order.len() {
                    self.order[at] = id;
                } else {
                    self.order.push(id);
                }
                self.rows[id] = Some(at);
                self.len += 1;
                at
            }
        };
        let at = self.up(at);
        self.down(at);
    }

    /// Takes away the key of `id`, if it has one.
    pub(crate) fn clear(&mut self, id: usize) {
        let Some(at) = self.rows[id] else {
            return;
        };
        self.keys[id] = None;
        self.rows[id] = None;
        let last = self.len - 1;
        self.len = last;
        if at == last {
            return;
        }
        let moved = self.order[last];
        self.order[at] = moved;
        self.rows[moved] = Some(at);
        let at = self.up(at);
        self.down(at);
    }

    /// Moves the id in row `at` toward row 0 while its key comes first,
    /// and gives the row it ends in.
    fn up(&mut self, at: usize) -> usize {
        let mut at = at;
        while at > 0 {
            let parent = (at - 1) / 2;
            if !self.earlier(at, parent) {
                return at;
            }
            self.exchange(at, parent);
            at = parent;
        }
        at
    }

    /// Moves the id in row `at` away from row 0 while a child's key comes
    /// first.
    fn down(&mut self, at: usize) {
        let mut at = at;
        // `2 * at + 1 < self.len`, written so it cannot overflow.
        while at < self.len / 2 {
            let left = 2 * at + 1;
            let mut child = left;
            if left + 1 < self.len {
                if self.earlier(left + 1, left) {
                    child = left + 1;
                }
            }
            if !self.earlier(child, at) {
                return;
            }
            self.exchange(at, child);
            at = child;
        }
    }

    /// Whether the key of the id in row `a` comes before that in row `b`.
    fn earlier(&self, a: usize, b: usize) -> bool {
        let first = match &self.keys[self.order[a]] {
            Some(key) => key,
            None => return false,
        };
        match &self.keys[self.order[b]] {
            Some(second) => first.before(second),
            None => true,
        }
    }

    /// Exchanges the ids in rows `a` and `b`.
    fn exchange(&mut self, a: usize, b: usize) {
        let first = self.order[a];
        let second = self.order[b];
        self.order[a] = second;
        self.order[b] = first;
        self.rows[second] = Some(a);
        self.rows[first] = Some(b);
    }
}
