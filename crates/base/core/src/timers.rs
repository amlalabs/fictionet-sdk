//! Deadlines by row, in a binary heap of fixed size.

use crate::Time;

/// Why a row's timer could not be armed. Either refusal leaves the table unchanged.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum TimerArmError {
    /// The row is valid, but the timer capacity is exhausted.
    Full(usize),
    /// The row is outside `0..N`.
    OutOfRange(usize),
}

/// At most one deadline for each of the rows `0..N`.
///
/// An engine keys it by
/// the row `Table` gives each entry, so a row's timer is found by indexing,
/// never by search. At most `CAPACITY` timers may be pending; by default
/// this is `N`. Rearming a pending timer always succeeds. Nothing grows.
///
/// Due timers come out by deadline, and timers with the same deadline by
/// ascending row, so a run never depends on the order timers were armed in.
/// The clock may move either way between calls; only the time given matters.
/// Reading the earliest deadline takes constant time. Arming, cancelling and
/// taking a due timer move a timer at most once per level of the heap, so
/// they take time logarithmic in `N`.
#[derive(Clone, Copy, Debug)]
pub struct TimerTable<const N: usize, const CAPACITY: usize = N> {
    /// Slots `0..len` hold the rows that have a timer, as a binary heap in
    /// firing order: the row in slot `j > 0` fires after the row in slot
    /// `(j - 1) / 2`, so the next to fire is in slot 0.
    heap: [usize; N],
    /// The slot in `heap` of each row that has a timer, and `N` for each row
    /// that has none.
    slot_of: [usize; N],
    /// The deadline of each row that has a timer.
    deadlines: [Time; N],
    len: usize,
}

impl<const N: usize, const CAPACITY: usize> Default for TimerTable<N, CAPACITY> {
    fn default() -> Self {
        Self::new()
    }
}

impl<const N: usize, const CAPACITY: usize> TimerTable<N, CAPACITY> {
    /// A table with no pending timers.
    #[must_use]
    pub const fn new() -> Self {
        Self {
            heap: [0; N],
            slot_of: [N; N],
            deadlines: [Time::ZERO; N],
            len: 0,
        }
    }

    /// The count of pending timers.
    #[must_use]
    pub const fn len(&self) -> usize {
        self.len
    }

    /// Whether no timer is pending.
    #[must_use]
    pub const fn is_empty(&self) -> bool {
        self.len == 0
    }

    /// The earliest pending deadline.
    #[must_use]
    pub const fn next_deadline(&self) -> Option<Time> {
        if self.len == 0 {
            return None;
        }
        Some(self.deadlines[self.heap[0]])
    }

    /// The deadline of `row`.
    #[must_use]
    pub const fn deadline(&self, row: usize) -> Option<Time> {
        if !self.holds(row) {
            return None;
        }
        Some(self.deadlines[row])
    }

    /// Sets the deadline of `row`, replacing the one it had. Refuses rows
    /// outside `0..N`, or a new timer when capacity is exhausted.
    ///
    /// # Errors
    ///
    /// `TimerArmError::OutOfRange(row)` when `row` is not below `N`.
    /// `TimerArmError::Full(row)` when `row` has no pending timer and
    /// `CAPACITY` timers are already pending. The table is then unchanged.
    pub const fn arm(&mut self, row: usize, deadline: Time) -> Result<(), TimerArmError> {
        if row >= N {
            return Err(TimerArmError::OutOfRange(row));
        }
        let at = self.slot_of[row];
        if at < self.len {
            let earlier = deadline.micros < self.deadlines[row].micros;
            self.deadlines[row] = deadline;
            if earlier {
                self.sift_up(at);
            } else {
                self.sift_down(at);
            }
            return Ok(());
        }
        if self.len >= CAPACITY {
            return Err(TimerArmError::Full(row));
        }
        let at = self.len;
        self.heap[at] = row;
        self.slot_of[row] = at;
        self.deadlines[row] = deadline;
        self.len = at + 1;
        self.sift_up(at);
        Ok(())
    }

    /// Removes the deadline of `row`, if it has one.
    pub const fn cancel(&mut self, row: usize) {
        if self.holds(row) {
            let at = self.slot_of[row];
            self.remove(at);
        }
    }

    /// Takes out the next timer to fire, with its deadline, when that
    /// deadline is at or before `now`.
    pub const fn pop_due(&mut self, now: Time) -> Option<(usize, Time)> {
        if self.len == 0 {
            return None;
        }
        let row = self.heap[0];
        let deadline = self.deadlines[row];
        if deadline.micros > now.micros {
            return None;
        }
        self.remove(0);
        Some((row, deadline))
    }

    /// Whether `row` has a timer.
    const fn holds(&self, row: usize) -> bool {
        row < N && self.slot_of[row] < self.len
    }

    /// Removes the timer in slot `at`, which is below `len`: the last slot's
    /// row takes its place and moves up or down to where it fires.
    const fn remove(&mut self, at: usize) {
        let row = self.heap[at];
        let last = self.len - 1;
        if at == last {
            self.slot_of[row] = N;
            self.len = last;
            return;
        }
        let moved = self.heap[last];
        let earlier = self.fires_before(moved, row);
        self.slot_of[row] = N;
        self.len = last;
        self.heap[at] = moved;
        self.slot_of[moved] = at;
        if earlier {
            self.sift_up(at);
        } else {
            self.sift_down(at);
        }
    }

    /// Moves the row in slot `at` toward slot 0 while it fires before the
    /// row in the slot above it.
    const fn sift_up(&mut self, at: usize) {
        let mut child = at;
        while child > 0 {
            let parent = (child - 1) / 2;
            let first = self.fires_before(self.heap[child], self.heap[parent]);
            if !first {
                break;
            }
            self.swap(child, parent);
            child = parent;
        }
    }

    /// Moves the row in slot `at` away from slot 0 while one of the rows in
    /// the slots below it fires before it, trading places with the one of
    /// them that fires first.
    const fn sift_down(&mut self, at: usize) {
        let mut parent = at;
        while parent < self.len / 2 {
            let left = 2 * parent + 1;
            let right = left + 1;
            let child = if right < self.len && self.fires_before(self.heap[right], self.heap[left])
            {
                right
            } else {
                left
            };
            let first = self.fires_before(self.heap[child], self.heap[parent]);
            if !first {
                break;
            }
            self.swap(child, parent);
            parent = child;
        }
    }

    /// Trades the rows in slots `i` and `j`, both below `len`.
    const fn swap(&mut self, i: usize, j: usize) {
        let a = self.heap[i];
        let b = self.heap[j];
        self.heap[i] = b;
        self.heap[j] = a;
        self.slot_of[b] = i;
        self.slot_of[a] = j;
    }

    /// Whether the timer of row `a` fires before the timer of row `b`: the
    /// earlier deadline first, then the smaller row.
    const fn fires_before(&self, a: usize, b: usize) -> bool {
        let first = self.deadlines[a].micros;
        let second = self.deadlines[b].micros;
        if first != second {
            return first < second;
        }
        a < b
    }
}
