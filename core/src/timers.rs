use alloc::collections::{BTreeMap, BinaryHeap};
use alloc::vec::Vec;
use core::cmp::Reverse;

use crate::Time;

/// Deadlines indexed by key, with at most one pending deadline per key.
///
/// Setting replaces the key's previous deadline. Cancelling removes it.
/// A key cannot be returned after cancellation or at a replaced deadline,
/// unless a later set schedules it there again. Each set permits at most
/// one return. Returns are ordered by deadline, then by ascending key
/// according to `Ord`. Keys must obey the usual `Ord` and `Clone` laws.
/// The clock may move in either direction; only the supplied time matters.
pub trait Timers<K> {
    /// Set or replace the deadline for `key`.
    fn set(&mut self, key: K, deadline: Time);

    /// Remove any pending deadline for `key`.
    fn cancel(&mut self, key: &K);

    /// Remove the earliest key if its deadline is at or before `now`.
    /// Return `None` exactly when no pending deadline is due.
    fn pop_due(&mut self, now: Time) -> Option<K>;

    /// Return the earliest pending deadline, or `None` when empty.
    fn next_deadline(&mut self) -> Option<Time>;
}

/// A binary heap with lazy deletion and a map of current deadlines.
///
/// Setting and cancelling take logarithmic time. Queries discard stale
/// heap entries only as they reach the root; they never scan the heap.
/// Space is proportional to sets not yet removed from the heap, including
/// stale entries. Keys are cloned when set.
pub struct TimerHeap<K> {
    pending: BTreeMap<K, Time>,
    heap: BinaryHeap<Reverse<(Time, K)>>,
}

impl<K> Default for TimerHeap<K> {
    fn default() -> Self {
        Self {
            pending: BTreeMap::new(),
            heap: BinaryHeap::new(),
        }
    }
}

impl<K: Ord + Clone> TimerHeap<K> {
    fn discard_stale(&mut self) {
        while let Some(Reverse((deadline, key))) = self.heap.peek() {
            if self.pending.get(key) == Some(deadline) {
                break;
            }
            self.heap.pop();
        }
    }
}

impl<K: Ord + Clone> Timers<K> for TimerHeap<K> {
    fn set(&mut self, key: K, deadline: Time) {
        self.pending.insert(key.clone(), deadline);
        self.heap.push(Reverse((deadline, key)));
    }

    fn cancel(&mut self, key: &K) {
        self.pending.remove(key);
    }

    fn pop_due(&mut self, now: Time) -> Option<K> {
        self.discard_stale();
        let Reverse((deadline, _)) = self.heap.peek()?;
        if *deadline > now {
            return None;
        }
        let Reverse((_, key)) = self.heap.pop()?;
        self.pending.remove(&key);
        Some(key)
    }

    fn next_deadline(&mut self) -> Option<Time> {
        self.discard_stale();
        self.heap.peek().map(|Reverse((deadline, _))| *deadline)
    }
}

/// A list sorted by descending deadline and key, with no stale entries.
/// Setting and cancelling take linear time; queries take constant time.
/// Vacant slots are reused after cancellation or removal.
pub struct TimerList<K> {
    entries: Vec<Option<(Time, K)>>,
    len: usize,
}

impl<K> Default for TimerList<K> {
    fn default() -> Self {
        Self {
            entries: Vec::new(),
            len: 0,
        }
    }
}

impl<K: Ord> Timers<K> for TimerList<K> {
    fn set(&mut self, key: K, deadline: Time) {
        self.cancel(&key);
        let mut position = 0;
        while position < self.len {
            if let Some((other_deadline, other_key)) = &self.entries[position]
                && (*other_deadline < deadline || (*other_deadline == deadline && *other_key < key))
            {
                break;
            }
            position += 1;
        }
        if self.len == self.entries.len() {
            self.entries.push(None);
        }
        let mut end = self.len;
        while position < end {
            let previous = end - 1;
            let entry = self.entries[previous].take();
            self.entries[end] = entry;
            end = previous;
        }
        self.entries[position] = Some((deadline, key));
        self.len += 1;
    }

    fn cancel(&mut self, key: &K) {
        let mut position = 0;
        while position < self.len {
            if let Some((_, other)) = &self.entries[position]
                && other == key
            {
                self.len -= 1;
                self.entries[position] = None;
                while position < self.len {
                    let next = position + 1;
                    let entry = self.entries[next].take();
                    self.entries[position] = entry;
                    position = next;
                }
                return;
            }
            position += 1;
        }
    }

    fn pop_due(&mut self, now: Time) -> Option<K> {
        if self.len == 0 {
            return None;
        }
        let position = self.len - 1;
        if let Some((deadline, _)) = &self.entries[position]
            && *deadline > now
        {
            return None;
        }
        self.len = position;
        match self.entries[position].take() {
            Some((_, key)) => Some(key),
            None => None,
        }
    }

    fn next_deadline(&mut self) -> Option<Time> {
        if self.len == 0 {
            return None;
        }
        match &self.entries[self.len - 1] {
            Some((deadline, _)) => Some(*deadline),
            None => None,
        }
    }
}
