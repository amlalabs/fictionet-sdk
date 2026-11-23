//! Text that arrives ahead of RCV.NXT, held for later (RFC 9293 section
//! 3.10.7.4, seventh check: "segments with higher beginning sequence numbers
//! SHOULD be held for later processing").
//!
//! The octets are written into the receive buffer's free room at their own
//! place past the held text, and the positions they cover are kept as at
//! most `RUNS` runs, in order and apart, each a lifted start and end. When
//! RCV.NXT reaches the first run, its octets are already in place and join
//! the held text.

/// How many runs of early text are kept. A segment that would make one more
/// is dropped, as one lost on the way.
pub const RUNS: usize = 4;

/// The runs of early text, first `len`, in order and apart: run `i` covers
/// the lifted positions `starts[i]..ends[i]`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Early {
    /// Each run's first position.
    pub starts: [u64; RUNS],
    /// Each run's end: one past its last position.
    pub ends: [u64; RUNS],
    /// How many runs.
    pub len: usize,
}

impl Early {
    /// No early text.
    pub const EMPTY: Self = Self {
        starts: [0; RUNS],
        ends: [0; RUNS],
        len: 0,
    };

    /// Drops every run.
    pub const fn clear(&mut self) {
        self.len = 0;
    }

    /// The first run that ends at or after `at`, or `len`.
    const fn first_from(&self, at: u64) -> usize {
        let mut i = 0;
        while i < self.len {
            if self.ends[i] >= at {
                return i;
            }
            i += 1;
        }
        self.len
    }

    /// Records `start..end` as held, merged with the runs it touches.
    /// Answers the index of the resulting run, or `None` when a new run
    /// would exceed `RUNS`.
    pub const fn add_at(&mut self, start: u64, end: u64) -> Option<usize> {
        if start >= end {
            return None;
        }
        let i = self.first_from(start);
        if i == self.len {
            if self.insert(i, start, end) {
                return Some(i);
            }
            return None;
        }
        if end < self.starts[i] {
            if self.insert(i, start, end) {
                return Some(i);
            }
            return None;
        }
        if start < self.starts[i] {
            self.starts[i] = start;
        }
        let hi = self.merge_from(i, end);
        self.ends[i] = hi;
        Some(i)
    }

    /// Records `start..end` as held, merged with the runs it touches.
    /// Answers whether it was recorded: a new run past the last place is
    /// not.
    pub const fn add(&mut self, start: u64, end: u64) -> bool {
        self.add_at(start, end).is_some()
    }

    /// Inserts a run at `i`, the later runs moved up one place.
    const fn insert(&mut self, i: usize, start: u64, end: u64) -> bool {
        if self.len == RUNS {
            return false;
        }
        let mut j = self.len;
        while j > i {
            self.starts[j] = self.starts[j - 1];
            self.ends[j] = self.ends[j - 1];
            j -= 1;
        }
        self.starts[i] = start;
        self.ends[i] = end;
        self.len += 1;
        true
    }

    /// Removes `count` runs from `i` on, the later runs moved down.
    const fn remove(&mut self, i: usize, count: usize) {
        let mut k = i;
        while k + count < self.len {
            self.starts[k] = self.starts[k + count];
            self.ends[k] = self.ends[k + count];
            k += 1;
        }
        self.len -= count;
    }

    /// The end of the run at `i` once the runs after it that `end` reaches
    /// are merged into it; those are removed.
    const fn merge_from(&mut self, i: usize, end: u64) -> u64 {
        let mut hi = if end > self.ends[i] {
            end
        } else {
            self.ends[i]
        };
        let mut gone = 0;
        let mut j = i + 1;
        while j < self.len {
            if self.starts[j] <= hi {
                if self.ends[j] > hi {
                    hi = self.ends[j];
                }
                gone += 1;
            }
            j += 1;
        }
        self.remove(i + 1, gone);
        hi
    }

    /// RCV.NXT moved to `next`: the end of the held text it now reaches,
    /// the first run removed when it starts at or before `next`.
    pub const fn reached(&mut self, next: u64) -> u64 {
        if self.len == 0 {
            return next;
        }
        let start = self.starts[0];
        let end = self.ends[0];
        if start > next {
            return next;
        }
        self.remove(0, 1);
        if end > next { end } else { next }
    }

    /// Drops or trims every run at or below `ack` (for `SACKed` send-range
    /// tracking once `SND.UNA` advances to `ack`).
    pub const fn prune_below(&mut self, ack: u64) {
        let mut drop = 0;
        while drop < self.len {
            if self.ends[drop] <= ack {
                drop += 1;
            } else {
                break;
            }
        }
        if drop > 0 {
            self.remove(0, drop);
        }
        if self.len > 0 && self.starts[0] < ack {
            self.starts[0] = ack;
        }
    }

    /// The first unsacked interval `[hole_start, hole_end)` starting at or
    /// after `from` and before `max` (RFC 6675 selective retransmission).
    /// Returns `(from, from)` when everything in `from..max` is `SACKed` or
    /// `from >= max`.
    #[must_use]
    pub const fn first_hole(&self, from: u64, max: u64) -> (u64, u64) {
        if from >= max {
            return (from, from);
        }
        let mut cur = from;
        let mut i = 0;
        while i < self.len {
            if self.ends[i] <= cur {
                i += 1;
            } else if self.starts[i] > cur {
                let end = if self.starts[i] < max {
                    self.starts[i]
                } else {
                    max
                };
                return (cur, end);
            } else {
                cur = self.ends[i];
                if cur >= max {
                    return (max, max);
                }
                i += 1;
            }
        }
        (cur, max)
    }
}
