//! Binary min-heaps kept in the first rows of memory the caller provides.
//! A heap is the first `len` rows of its rows; row 0 is its least item, and
//! rows from `len` on are vacant. Each change moves one item along one
//! path: work grows with the logarithm of the heap's length, never with the
//! rows. `Ranked` keeps a fixed set of ids in such a heap by the time each
//! may have, and knows where each id is, so one id's time can change.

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

/// Empties the first `count` rows; false when there are fewer.
pub fn vacate<T>(rows: &mut [Option<T>], count: usize) -> bool {
    if rows.len() < count {
        return false;
    }
    let mut at = 0;
    while at < count {
        let _ = rows[at].take();
        at += 1;
    }
    true
}

/// A fixed set of ids `0..n`, each with a time or none, kept in a heap by
/// time: the id with the least time is known at once, and setting or
/// clearing one id's time moves one id along one path.
///
/// `order` holds the ids that have a time, a heap by time in its first
/// `len` rows; `rows` holds each id's row in `order` while it has a time,
/// and `times` each id's time. All three are memory the caller provides,
/// at least `n` rows each.
#[derive(Clone)]
pub struct Ranked<O, R, S> {
    order: O,
    len: usize,
    rows: R,
    times: S,
}

impl<O, R, S> Ranked<O, R, S>
where
    O: AsRef<[usize]> + AsMut<[usize]>,
    R: AsRef<[Option<usize>]> + AsMut<[Option<usize>]>,
    S: AsRef<[Option<u128>]> + AsMut<[Option<u128>]>,
{
    /// The ids `0..ids`, none with a time, over the caller's memory, or
    /// `None` when a part of it has fewer than `ids` rows. Every row of
    /// `rows` and `times` is emptied, so an id outside `0..ids` has no
    /// time either.
    pub fn new(order: O, rows: R, times: S, ids: usize) -> Option<Self> {
        let room: &[usize] = order.as_ref();
        if room.len() < ids {
            return None;
        }
        let mut ranked = Self {
            order,
            len: 0,
            rows,
            times,
        };
        if !ranked.clear_all(ids) {
            return None;
        }
        Some(ranked)
    }

    /// Takes away the time of every id `rows` and `times` have a row for;
    /// false when either has fewer than `ids` rows.
    fn clear_all(&mut self, ids: usize) -> bool {
        let rows: &mut [Option<usize>] = self.rows.as_mut();
        let room = rows.len();
        let times: &mut [Option<u128>] = self.times.as_mut();
        let room_times = times.len();
        (ids <= room)
            & (ids <= room_times)
            & vacate(self.rows.as_mut(), room)
            & vacate(self.times.as_mut(), room_times)
    }

    /// The id with the least time, and that time.
    pub fn least(&self) -> Option<(usize, u128)> {
        if self.len == 0 {
            return None;
        }
        let order: &[usize] = self.order.as_ref();
        let id = order[0];
        let times: &[Option<u128>] = self.times.as_ref();
        match &times[id] {
            Some(time) => Some((id, *time)),
            None => None,
        }
    }

    /// Gives `id` the time `time`, in place of any time it had.
    pub fn set(&mut self, id: usize, time: u128) {
        let times: &mut [Option<u128>] = self.times.as_mut();
        times[id] = Some(time);
        let at = self.place(id);
        let at = self.up(at);
        self.down(at);
    }

    /// The row of `id` in `order`, giving it the next row when it has none.
    fn place(&mut self, id: usize) -> usize {
        let rows: &mut [Option<usize>] = self.rows.as_mut();
        if let Some(at) = &rows[id] {
            return *at;
        }
        let at = self.len;
        rows[id] = Some(at);
        let order: &mut [usize] = self.order.as_mut();
        order[at] = id;
        self.len += 1;
        at
    }

    /// Takes away the time of `id`, if it has one.
    pub fn clear(&mut self, id: usize) {
        let rows: &mut [Option<usize>] = self.rows.as_mut();
        let at = match &rows[id] {
            Some(at) => *at,
            None => return,
        };
        rows[id] = None;
        let times: &mut [Option<u128>] = self.times.as_mut();
        times[id] = None;
        let last = self.len - 1;
        self.len = last;
        if at == last {
            return;
        }
        let order: &mut [usize] = self.order.as_mut();
        let moved = order[last];
        order[at] = moved;
        let rows: &mut [Option<usize>] = self.rows.as_mut();
        rows[moved] = Some(at);
        let at = self.up(at);
        self.down(at);
    }

    /// Moves the id in row `at` toward row 0 while its time comes first,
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

    /// Moves the id in row `at` away from row 0 while a child's time comes
    /// first.
    #[allow(
        clippy::collapsible_if,
        reason = "`&&` makes Charon copy the rest of the loop for each operand"
    )]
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

    /// Whether the time of the id in row `a` comes before that in row `b`.
    fn earlier(&self, a: usize, b: usize) -> bool {
        let order: &[usize] = self.order.as_ref();
        let times: &[Option<u128>] = self.times.as_ref();
        let Some(first) = &times[order[a]] else {
            return false;
        };
        match &times[order[b]] {
            Some(second) => *first < *second,
            None => true,
        }
    }

    /// Exchanges the ids in rows `a` and `b`.
    fn exchange(&mut self, a: usize, b: usize) {
        let order: &mut [usize] = self.order.as_mut();
        let first = order[a];
        let second = order[b];
        order[a] = second;
        order[b] = first;
        let rows: &mut [Option<usize>] = self.rows.as_mut();
        rows[second] = Some(a);
        rows[first] = Some(b);
    }
}
