//! Deadlines by key, in a fixed number of slots.

use core::cmp::Ordering;

use crate::Time;

/// At most `N` pending deadlines, at most one per key. Nothing grows: arming
/// a key that has no deadline in a full table is refused and hands the key
/// back. A key that has a deadline can always be rearmed.
///
/// Due timers come out by deadline, and timers with the same deadline by
/// ascending key under `Ord`, so a run never depends on the order timers
/// were armed in. The clock may move either way between calls; only the time
/// given matters. The earliest deadline is read and taken in constant time.
/// Arming and cancelling look for the key in one pass over the pending
/// timers. Arming then moves only the timers between the key's old and new
/// places (for a new key, the timers that fire before it); cancelling moves
/// the timers that fire before the cancelled one.
pub struct TimerTable<K, const N: usize> {
    /// Slots `0..len` hold the pending timers, the last to fire first, so the
    /// next to fire is in slot `len - 1`. The other slots are vacant.
    slots: [Option<(K, Time)>; N],
    len: usize,
}

impl<K, const N: usize> Default for TimerTable<K, N> {
    fn default() -> Self {
        Self::new()
    }
}

impl<K, const N: usize> TimerTable<K, N> {
    /// A table with no pending timers.
    pub fn new() -> Self {
        Self {
            slots: core::array::from_fn(|_| None),
            len: 0,
        }
    }

    /// The count of pending timers.
    pub fn len(&self) -> usize {
        self.len
    }

    /// Whether no timer is pending.
    pub fn is_empty(&self) -> bool {
        self.len == 0
    }

    /// The earliest pending deadline.
    pub fn next_deadline(&self) -> Option<Time> {
        if self.len == 0 {
            return None;
        }
        match &self.slots[self.len - 1] {
            Some((_, deadline)) => Some(*deadline),
            None => None,
        }
    }

    /// Takes out the next timer to fire, with its deadline, when that
    /// deadline is at or before `now`.
    pub fn pop_due(&mut self, now: Time) -> Option<(K, Time)> {
        if self.len == 0 {
            return None;
        }
        let last = self.len - 1;
        let due = match &self.slots[last] {
            Some((_, deadline)) => deadline.0 <= now.0,
            None => false,
        };
        if !due {
            return None;
        }
        self.len = last;
        self.slots[last].take()
    }
}

impl<K: Ord, const N: usize> TimerTable<K, N> {
    /// Sets the deadline of `key`, replacing the one it had. Hands `key`
    /// back, changing nothing, when it has no deadline and the table is full.
    pub fn arm(&mut self, key: K, deadline: Time) -> Result<(), K> {
        let hole = match self.position(&key) {
            Some(at) => self.advance_hole(at, &key, deadline),
            None => {
                if self.len >= N {
                    return Err(key);
                }
                let hole = self.len;
                self.len += 1;
                hole
            }
        };
        self.place(hole, key, deadline);
        Ok(())
    }

    /// Removes the deadline of `key`, if it has one.
    pub fn cancel(&mut self, key: &K) {
        if let Some(at) = self.position(key) {
            self.remove(at);
        }
    }

    /// The deadline of `key`.
    pub fn deadline(&self, key: &K) -> Option<Time> {
        let at = match self.position(key) {
            Some(at) => at,
            None => return None,
        };
        match &self.slots[at] {
            Some((_, deadline)) => Some(*deadline),
            None => None,
        }
    }

    /// The slot holding `key`'s timer.
    fn position(&self, key: &K) -> Option<usize> {
        let mut at = 0;
        while at < self.len {
            let found = match &self.slots[at] {
                Some((other, _)) => same(key, other),
                None => false,
            };
            if found {
                return Some(at);
            }
            at += 1;
        }
        None
    }

    /// Removes the timer in slot `at`, which is below `len`, and moves the
    /// timers after it down one slot.
    fn remove(&mut self, at: usize) {
        let last = self.len - 1;
        let mut hole = at;
        while hole < last {
            let next = hole + 1;
            let moved = self.slots[next].take();
            self.slots[hole] = moved;
            hole = next;
        }
        self.slots[last] = None;
        self.len = last;
    }

    /// Moves the hole at slot `hole`, below `len`, toward the next to fire
    /// past every timer that the timer of `key` at `deadline` fires before:
    /// those timers move down one slot. Returns where the hole ends.
    fn advance_hole(&mut self, hole: usize, key: &K, deadline: Time) -> usize {
        let mut at = hole;
        while at + 1 < self.len {
            let next = at + 1;
            let later = match &self.slots[next] {
                Some((other, other_deadline)) => {
                    fires_before(key, deadline, other, *other_deadline)
                }
                None => false,
            };
            if !later {
                break;
            }
            let moved = self.slots[next].take();
            self.slots[at] = moved;
            at = next;
        }
        at
    }

    /// Puts the timer of `key` at `deadline` in the hole at slot `hole`,
    /// after moving the hole toward the last to fire past every timer that
    /// fires before it: those timers move up one slot.
    fn place(&mut self, hole: usize, key: K, deadline: Time) {
        let mut at = hole;
        while at > 0 {
            let previous = at - 1;
            let first = match &self.slots[previous] {
                Some((other, other_deadline)) => {
                    fires_before(other, *other_deadline, &key, deadline)
                }
                None => false,
            };
            if !first {
                break;
            }
            let moved = self.slots[previous].take();
            self.slots[at] = moved;
            at = previous;
        }
        self.slots[at] = Some((key, deadline));
    }
}

/// Whether `key` and `other` are the same key under `Ord`.
fn same<K: Ord>(key: &K, other: &K) -> bool {
    matches!(key.cmp(other), Ordering::Equal)
}

/// Whether the timer of `key` at `deadline` fires before the timer of
/// `other` at `other_deadline`: the earlier deadline first, then the smaller
/// key.
fn fires_before<K: Ord>(key: &K, deadline: Time, other: &K, other_deadline: Time) -> bool {
    if deadline.0 < other_deadline.0 {
        return true;
    }
    if deadline.0 > other_deadline.0 {
        return false;
    }
    matches!(key.cmp(other), Ordering::Less)
}
