//! Text that arrives ahead of RCV.NXT, held for later (RFC 9293 section
//! 3.10.7.4, seventh check: "segments with higher beginning sequence numbers
//! SHOULD be held for later processing").
//!
//! The octets are written into the receive buffer's free room at their own
//! place past the held text, and the positions they cover are kept as runs,
//! in order and apart, each a lifted start and end, in a table on storage
//! the caller gives once. The table holds as many runs as the storage has
//! places (`Config::early_runs`, a small number, so a segment's cost is
//! bounded by it, as smoltcp's assembler's is by
//! `ASSEMBLER_MAX_SEGMENT_COUNT`); a segment that would make one more is
//! not held, as one lost on the way, and nothing held is dropped for it.
//! When RCV.NXT reaches the first run, its octets are already in place and
//! join the held text.
//!
//! The same table is the sender's scoreboard of the ranges the peer
//! selectively acknowledged (RFC 2018, RFC 6675). A range the full table
//! drops is one the peer did report, and so may be a run the cumulative
//! ACK falls in, which the table drops whole; the table keeps the end of
//! the highest such range, so that a gap it may have covered is not taken
//! as one the peer left.
//!
//! Each algorithm is a function over the rows and the count of runs; the
//! methods of [`Runs`] call it on the table's storage and keep the new
//! count.

use crate::seq::{max64, min64, sub0};

/// One run: the lifted positions `start..end`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Run {
    /// The run's first position.
    pub(crate) start: u64,
    /// The run's end: one past its last position.
    pub(crate) end: u64,
}

impl Run {
    /// A place that holds no run.
    pub const EMPTY: Self = Self { start: 0, end: 0 };
}

/// A table of runs, the first `len` rows, in order and apart. The storage
/// `E` is the caller's (an array, a boxed slice); its length is the most
/// runs the table holds.
#[derive(Clone, Debug)]
pub struct Runs<E> {
    /// The storage, its length the table's capacity.
    pub(crate) rows: E,
    /// How many runs.
    pub(crate) len: usize,
    /// The end of the highest range dropped for want of a place, or as a
    /// run the cumulative ACK fell in (`prune_below`), since the table was
    /// last cleared, or 0 with none. Every position at or past
    /// it that a range added since then covers is in a run, unless
    /// `reached` or `prune_below` has passed it.
    pub(crate) dropped: u64,
}

/// The first of the `len` runs of `rows` that ends at or after `at`, or
/// `len`.
const fn first_from(rows: &[Run], len: usize, at: u64) -> usize {
    let mut i = 0;
    while i < len {
        if rows[i].end >= at {
            return i;
        }
        i += 1;
    }
    len
}

/// Moves the runs of `rows` from `i` on up one place and writes
/// `start..end` at `i`. Answers the place and the new count, or `None` and
/// `len` when every place of `rows` holds a run.
const fn insert(
    rows: &mut [Run],
    len: usize,
    i: usize,
    start: u64,
    end: u64,
) -> (Option<usize>, usize) {
    if len >= rows.len() {
        return (None, len);
    }
    let mut j = len;
    while j > i {
        rows[j] = rows[j - 1];
        j -= 1;
    }
    rows[i] = Run { start, end };
    (Some(i), len + 1)
}

/// Removes `count` of the `len` runs of `rows` from `i` on, the later runs
/// moved down. Answers the new count.
const fn remove(rows: &mut [Run], len: usize, i: usize, count: usize) -> usize {
    if count == 0 {
        return len;
    }
    let mut k = i;
    while k + count < len {
        rows[k] = rows[k + count];
        k += 1;
    }
    len - count
}

/// The end of the run at `i` once the runs after it that `end` reaches are
/// merged into it, and the count with those removed. The runs are in order
/// and apart, so the walk stops at the first run that starts past the
/// merged end.
const fn merge_from(rows: &mut [Run], len: usize, i: usize, end: u64) -> (u64, usize) {
    let mut hi = max64(end, rows[i].end);
    let mut gone = 0;
    let mut j = i + 1;
    while j < len {
        let run = rows[j];
        if run.start > hi {
            break;
        }
        if run.end > hi {
            hi = run.end;
        }
        gone += 1;
        j += 1;
    }
    let left = remove(rows, len, i + 1, gone);
    (hi, left)
}

/// Records `start..end` in the `len` runs of `rows`, merged with the runs
/// it touches. Answers the index of the resulting run, or `None` when a
/// new run would exceed the places of `rows`, and the new count.
const fn add_at(rows: &mut [Run], len: usize, start: u64, end: u64) -> (Option<usize>, usize) {
    if start >= end {
        return (None, len);
    }
    let i = first_from(rows, len, start);
    if i == len {
        return insert(rows, len, i, start, end);
    }
    if end < rows[i].start {
        return insert(rows, len, i, start, end);
    }
    if start < rows[i].start {
        rows[i].start = start;
    }
    let (hi, left) = merge_from(rows, len, i, end);
    rows[i].end = hi;
    (Some(i), left)
}

/// Whether `start..end` can be recorded in the `len` runs of `rows`: a
/// place is free, or it touches a run it would merge with.
const fn fits(rows: &[Run], len: usize, start: u64, end: u64) -> bool {
    if len < rows.len() {
        return true;
    }
    let i = first_from(rows, len, start);
    (i < len) && (end >= rows[i].start)
}

/// RCV.NXT moved to `next`: the end of the held text it now reaches, every
/// run of the `len` runs of `rows` starting at or before the advancing cursor
/// removed, and the new count.
const fn reached(rows: &mut [Run], len: usize, next: u64) -> (u64, usize) {
    let mut cur = next;
    let mut gone = 0;
    while gone < len {
        let run = rows[gone];
        if run.start > cur {
            break;
        }
        if run.end > cur {
            cur = run.end;
        }
        gone += 1;
    }
    let left = remove(rows, len, 0, gone);
    (cur, left)
}

/// Drops every one of the `len` runs of `rows` that starts at or below
/// `ack`, the one `ack` falls in too: a run that starts at or below the
/// cumulative ACK marks nothing past it (RFC 2883: a block below the
/// cumulative ACK reports duplicates, not new SACK information). Answers
/// the new count and the end of the dropped run `ack` falls in, or 0 with
/// none.
const fn prune_below(rows: &mut [Run], len: usize, ack: u64) -> (usize, u64) {
    let mut drop = 0;
    let mut cut = 0;
    while drop < len {
        if rows[drop].start <= ack {
            if rows[drop].end > ack {
                cut = rows[drop].end;
            }
            drop += 1;
        } else {
            break;
        }
    }
    let left = remove(rows, len, 0, drop);
    (left, cut)
}

/// The first interval `[hole_start, hole_end)` in none of the `len` runs of
/// `rows`, starting at or after `from` and before `max`. Answers
/// `(from, from)` when `from >= max` and `(max, max)` when the runs cover
/// everything in `from..max`.
const fn first_hole(rows: &[Run], len: usize, from: u64, max: u64) -> (u64, u64) {
    if from >= max {
        return (from, from);
    }
    let mut cur = from;
    let mut i = 0;
    while i < len {
        let run = rows[i];
        if run.end <= cur {
            i += 1;
        } else if run.start > cur {
            return (cur, min64(run.start, max));
        } else {
            cur = run.end;
            if cur >= max {
                return (max, max);
            }
            i += 1;
        }
    }
    (cur, max)
}

/// The start of the highest of the `len` runs of `rows` from which the
/// runs on number three, all starting at or past `dropped`, or hold more
/// than two segments of `mss` octets (counted only when `mss` is positive,
/// as RFC 6675 section 4 counts SMSS), or 0 with no such run.
const fn lost_edge(rows: &[Run], len: usize, mss: u64, dropped: u64) -> u64 {
    let mut above_bytes: u64 = 0;
    let mut above_runs: u64 = 0;
    let mut i = len;
    while i > 0 {
        i -= 1;
        let run = rows[i];
        above_bytes += run.end - run.start;
        if run.start >= dropped {
            above_runs += 1;
        }
        if above_runs >= 3 {
            return run.start;
        }
        if (mss > 0) & (above_bytes > 2 * mss) {
            return run.start;
        }
    }
    0
}

/// What the positions `from..to`, none `SACKed`, add to the pipe of RFC
/// 6675 section 4: those at or past `edge`, and those below `rxt`.
const fn hole_pipe(from: u64, to: u64, edge: u64, rxt: u64) -> u64 {
    let live = sub0(to, max64(from, edge));
    let again = sub0(min64(to, rxt), from);
    live + again
}

/// The pipe of the positions `una..max` outside the `len` runs of `rows`:
/// the sum of [`hole_pipe`] over the holes before, between and after the
/// runs.
const fn pipe(rows: &[Run], len: usize, una: u64, max: u64, edge: u64, rxt: u64) -> u64 {
    let mut pipe: u64 = 0;
    let mut from = una;
    let mut i = 0;
    while i < len {
        let run = rows[i];
        pipe += hole_pipe(from, run.start, edge, rxt);
        from = run.end;
        i += 1;
    }
    pipe + hole_pipe(from, max, edge, rxt)
}

impl<E: AsRef<[Run]> + AsMut<[Run]>> Runs<E> {
    /// A table of no runs on `rows`.
    #[must_use]
    pub(crate) const fn new(rows: E) -> Self {
        Self {
            rows,
            len: 0,
            dropped: 0,
        }
    }

    /// The most runs the table holds.
    #[must_use]
    pub(crate) fn capacity(&self) -> usize {
        self.rows.as_ref().len()
    }

    /// Drops every run, and forgets the ranges dropped.
    pub(crate) const fn clear(&mut self) {
        self.len = 0;
        self.dropped = 0;
    }

    /// Records `start..end` as held, merged with the runs it touches.
    /// Answers the index of the resulting run, or `None` when a new run
    /// would exceed the capacity; `dropped` then reaches `end`.
    pub(crate) fn add_at(&mut self, start: u64, end: u64) -> Option<usize> {
        let (at, len) = add_at(self.rows.as_mut(), self.len, start, end);
        self.len = len;
        if at.is_none() & (start < end) {
            self.dropped = max64(self.dropped, end);
        }
        at
    }

    /// Whether `start..end` would be recorded: a place is free, or it
    /// touches a run it merges with.
    #[must_use]
    pub fn fits(&self, start: u64, end: u64) -> bool {
        fits(self.rows.as_ref(), self.len, start, end)
    }

    /// Records `start..end` as held, merged with the runs it touches.
    /// Answers whether it was recorded: a new run past the last place is
    /// not, and `dropped` then reaches `end`.
    pub(crate) fn add(&mut self, start: u64, end: u64) -> bool {
        self.add_at(start, end).is_some()
    }

    /// RCV.NXT moved to `next`: the end of the held text it now reaches,
    /// the first run removed when it starts at or before `next`.
    pub(crate) fn reached(&mut self, next: u64) -> u64 {
        let (end, len) = reached(self.rows.as_mut(), self.len, next);
        self.len = len;
        end
    }

    /// Drops every run that starts at or below `ack` (for `SACKed`
    /// send-range tracking once `SND.UNA` advances to `ack`). A dropped run
    /// that ends past `ack` may hold ranges the peer reported above it, so
    /// `dropped` moves to its end, as for a range the full table drops.
    pub(crate) fn prune_below(&mut self, ack: u64) {
        let (len, cut) = prune_below(self.rows.as_mut(), self.len, ack);
        self.len = len;
        if cut > self.dropped {
            self.dropped = cut;
        }
    }

    /// The first unsacked interval `[hole_start, hole_end)` starting at or
    /// after `from` and before `max` (RFC 6675 selective retransmission).
    /// Returns `(from, from)` when everything in `from..max` is `SACKed` or
    /// `from >= max`.
    #[must_use]
    pub(crate) fn first_hole(&self, from: u64, max: u64) -> (u64, u64) {
        first_hole(self.rows.as_ref(), self.len, from, max)
    }

    /// The loss edge of a scoreboard of `SACKed` runs (RFC 6675 section 4,
    /// `IsLost`, with `DupThresh` 3): every position below the edge that is
    /// not `SACKed` is lost, "`DupThresh` discontiguous `SACKed` sequences
    /// have arrived above" it "or more than (`DupThresh` - 1) * SMSS bytes
    /// with sequence numbers greater than" it "have been `SACKed`". It is
    /// the start of the highest run from which the runs on number three or
    /// hold more than two segments of `mss` octets, or 0 with no such run.
    /// A run is counted only when it starts at or past `dropped`: a gap
    /// below may lie in a range the peer reported and the full table
    /// dropped, while every gap above is one the peer left. The octets are
    /// counted in every run, each of them `SACKed`.
    #[must_use]
    pub(crate) fn lost_edge(&self, mss: u64) -> u64 {
        lost_edge(self.rows.as_ref(), self.len, mss, self.dropped)
    }

    /// RFC 6675 section 4, `SetPipe`: the octets taken to be in transit,
    /// of those from `una` up to `max` not `SACKed`. An octet at or past
    /// the loss `edge` counts once ("(a) If `IsLost` (S1) returns false");
    /// one below `rxt`, one past the highest position sent again in this
    /// loss recovery, counts once more ("(b) If S1 <= `HighRxt`").
    #[must_use]
    pub(crate) fn pipe(&self, una: u64, max: u64, edge: u64, rxt: u64) -> u64 {
        pipe(self.rows.as_ref(), self.len, una, max, edge, rxt)
    }
}
