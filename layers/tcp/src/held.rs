//! Text held ahead of RCV.NXT (RFC 9293 section 3.10.7.4, seventh check:
//! "segments with higher beginning sequence numbers SHOULD be held for
//! later processing"), as one bit per octet of the receive buffer.
//!
//! The octets are written into the receive buffer's free room at their own
//! place; the map marks which of them are held. Bit `p % B` stands for the
//! lifted position `p`, where `B`, the map's bits, is more than the buffer's
//! capacity. Every held position lies from RCV.NXT up to RCV.NXT plus the
//! buffer's room, `top`, so the map is exact over the `B` positions below
//! `top`: a bit is set exactly when its position there is held. The map
//! never runs out of places, so text the peer was told is held (in a SACK
//! block) stays held while it lies in the window (RFC 2018 section 8).
//!
//! The map's storage is a run table's (two words to a place). Beside the
//! map the table keeps the count of runs held, and the last four runs
//! reported (RFC 2018 section 4: the first SACK block holds the latest
//! segment, the others the most recently reported blocks), each a whole
//! run, so a SACK block is read without walking the map.
//!
//! The cost of a segment is in the octets it holds, not in the buffer: a
//! segment's bits are set and the runs it touches found a word at a time.
#![allow(
    clippy::many_single_char_names,
    reason = "bit positions i..j, word k, mask m and word x, as the map's description names them"
)]

use crate::Run;

/// The early text held: a map of one bit per octet, the count of runs it
/// holds and the runs most recently reported.
#[derive(Debug)]
pub struct Held<E> {
    /// The storage: two map words to a place.
    pub rows: E,
    /// How many runs are held.
    pub len: usize,
    /// Whether bits may be set with no run held: the table was cleared
    /// without its words, which the next hold zeroes.
    pub dirty: bool,
    /// The runs most recently reported, newest first, each a whole run
    /// held.
    pub recent: [Run; 4],
    /// How many of `recent` there are.
    pub recent_len: usize,
}

/// The map word `k`: two words to a place of the run table.
#[inline]
const fn word(rows: &[Run], k: usize) -> u64 {
    let r = rows[k / 2];
    if k & 1 == 0 { r.start } else { r.end }
}

/// Writes the map word `k`.
#[inline]
const fn set_word(rows: &mut [Run], k: usize, v: u64) {
    if k & 1 == 0 {
        rows[k / 2].start = v;
    } else {
        rows[k / 2].end = v;
    }
}

/// The bits `lo..hi` of a word, `lo < hi <= 64`.
#[inline]
const fn mask(lo: u64, hi: u64) -> u64 {
    let upper = if hi == 64 { u64::MAX } else { (1u64 << hi) - 1 };
    upper & (u64::MAX << lo)
}

/// The lowest set bit of `x`, `x != 0`, written with `leading_zeros` only.
#[inline]
const fn lowest(x: u64) -> u64 {
    63 - (x & ((!x) + 1)).leading_zeros() as u64
}

/// The set bits of `x`, counted one by one (no `count_ones`, which the
/// translation has no model of).
#[inline]
const fn ones(mut x: u64) -> u64 {
    let mut n = 0;
    while x != 0 {
        n += 1;
        x &= x - 1;
    }
    n
}

/// Whether bit `i` of the map is set.
#[inline]
const fn bit(w: &[Run], i: u64) -> bool {
    (word(w, (i / 64) as usize) >> (i % 64)) & 1 == 1
}

/// The runs starting in a word `old` under mask `m`, `carry` the bit
/// below its bit 0.
#[inline]
const fn word_starts(old: u64, carry: u64, m: u64) -> u64 {
    ones(old & !((old << 1) | carry) & m)
}

/// The bit below bit 0 of a word whose filled bits start at `lo`: `prev`
/// when they start at 0, else none.
#[inline]
const fn below(lo: u64, prev: bool) -> u64 {
    if (lo == 0) & prev { 1 } else { 0 }
}

/// Sets (`on`) or clears the map bits `i..j`, `j <= bits`, and answers how
/// many runs started in `i..j` before (set, the bit before clear; `prev`
/// is the bit before `i`).
const fn fill_lin(w: &mut [Run], i: u64, j: u64, on: bool, prev: bool) -> u64 {
    if i >= j {
        return 0;
    }
    let first = (i / 64) as usize;
    let last = ((j - 1) / 64) as usize;
    let lo = i % 64;
    let hi = j - 64 * last as u64;
    let fill = if on { u64::MAX } else { 0 };
    if first == last {
        let m = mask(lo, hi);
        let old = word(w, first);
        let carry = below(lo, prev);
        set_word(w, first, (old & !m) | (fill & m));
        return word_starts(old, carry, m);
    }
    let m = mask(lo, 64);
    let old = word(w, first);
    let mut count = word_starts(old, below(lo, prev), m);
    let mut carry = old >> 63;
    set_word(w, first, (old & !m) | (fill & m));
    let mut k = first + 1;
    while k < last {
        let old = word(w, k);
        if old != 0 {
            count += word_starts(old, carry, u64::MAX);
        }
        carry = old >> 63;
        set_word(w, k, fill);
        k += 1;
    }
    let m = mask(0, hi);
    let old = word(w, last);
    count += word_starts(old, carry, m);
    set_word(w, last, (old & !m) | (fill & m));
    count
}

/// The first of the map bits `i..j` equal to `want`, or `j`.
const fn find_lin(w: &[Run], i: u64, j: u64, want: bool) -> u64 {
    if i >= j {
        return j;
    }
    let first = (i / 64) as usize;
    let last = ((j - 1) / 64) as usize;
    let flip = if want { 0 } else { u64::MAX };
    let mut k = first;
    let mut x = (word(w, k) ^ flip) & (u64::MAX << (i % 64));
    while x == 0 {
        k += 1;
        if k > last {
            return j;
        }
        x = word(w, k) ^ flip;
    }
    let at = 64 * k as u64 + lowest(x);
    if at < j { at } else { j }
}

/// The last of the map bits `i..j` equal to `want`, or `j` with none.
const fn find_back_lin(w: &[Run], i: u64, j: u64, want: bool) -> u64 {
    if i >= j {
        return j;
    }
    let first = (i / 64) as usize;
    let last = ((j - 1) / 64) as usize;
    let flip = if want { 0 } else { u64::MAX };
    let top = j - 64 * last as u64;
    let mut k = last;
    let mut x = (word(w, k) ^ flip) & mask(0, top);
    while x == 0 {
        if k == first {
            return j;
        }
        k -= 1;
        x = word(w, k) ^ flip;
    }
    let at = 64 * k as u64 + 63 - x.leading_zeros() as u64;
    if at >= i { at } else { j }
}

impl<E: AsRef<[Run]> + AsMut<[Run]>> Held<E> {
    /// Nothing held, on `rows`.
    #[must_use]
    pub const fn new(rows: E) -> Self {
        Self {
            rows,
            len: 0,
            dirty: true,
            recent: [Run::EMPTY; 4],
            recent_len: 0,
        }
    }

    /// The places a map over a buffer of `bytes` octets needs: more bits
    /// than octets.
    #[must_use]
    pub const fn places_for(bytes: usize) -> usize {
        bytes / 128 + 1
    }

    /// The map's bits.
    #[must_use]
    pub fn bits(&self) -> u64 {
        self.rows.as_ref().len() as u64 * 128
    }

    /// The most runs the map holds over a buffer of `bytes` octets: every
    /// one it can need.
    #[must_use]
    pub fn capacity(&self) -> usize {
        self.rows.as_ref().len()
    }

    /// Drops every run held.
    pub const fn clear(&mut self) {
        if self.len > 0 {
            self.dirty = true;
        }
        self.len = 0;
        self.recent_len = 0;
    }

    /// Whether position `p` is held.
    #[must_use]
    pub fn has(&self, p: u64) -> bool {
        bit(self.rows.as_ref(), p % self.bits())
    }

    /// Sets or clears the bits of positions `p..p + n`, `n <= bits`, and
    /// answers how many runs started there before.
    fn fill(&mut self, p: u64, n: u64, on: bool) -> u64 {
        let b = self.bits();
        let i = p % b;
        let w = self.rows.as_mut();
        let prev = bit(w, (i + b - 1) % b);
        if i + n <= b {
            fill_lin(w, i, i + n, on, prev)
        } else {
            let last = bit(w, b - 1);
            let first = fill_lin(w, i, b, on, prev);
            first + fill_lin(w, 0, i + n - b, on, last)
        }
    }

    /// The first position of `p..p + n` whose bit is `want`, or `p + n`.
    #[must_use]
    pub fn find(&self, p: u64, n: u64, want: bool) -> u64 {
        let b = self.bits();
        let i = p % b;
        let w = self.rows.as_ref();
        if i + n <= b {
            let at = find_lin(w, i, i + n, want);
            p + (at - i)
        } else {
            let at = find_lin(w, i, b, want);
            if at < b {
                return p + (at - i);
            }
            let at2 = find_lin(w, 0, i + n - b, want);
            p + (b - i) + at2
        }
    }

    /// The last position of `p - n..p` whose bit is `want`, or `p` with none.
    fn find_back(&self, p: u64, n: u64, want: bool) -> u64 {
        let b = self.bits();
        let j = p % b;
        let w = self.rows.as_ref();
        if n <= j {
            let at = find_back_lin(w, j - n, j, want);
            if at == j { p } else { p - (j - at) }
        } else {
            let at = find_back_lin(w, 0, j, want);
            if at < j {
                return p - (j - at);
            }
            let at2 = find_back_lin(w, b - (n - j), b, want);
            if at2 == b { p } else { p - j - (b - at2) }
        }
    }

    /// The recent run covering position `p`, if one does.
    const fn recent_covering(&self, p: u64) -> Option<Run> {
        let mut k = 0;
        while k < self.recent_len {
            let r = self.recent[k];
            if (r.start <= p) & (p < r.end) {
                return Some(r);
            }
            k += 1;
        }
        None
    }

    /// Zeroes the map's words when a clear left bits set.
    pub fn clean(&mut self) {
        if self.dirty {
            let w = self.rows.as_mut();
            let mut k = 0;
            while k < w.len() * 2 {
                set_word(w, k, 0);
                k += 1;
            }
            self.dirty = false;
        }
    }

    /// Records `start..end` held, the positions from `next` up to `top`
    /// being the room. Answers the whole run now holding it, and makes it
    /// the newest of the recent runs.
    pub fn hold(&mut self, next: u64, top: u64, start: u64, end: u64) -> Run {
        self.clean();
        let left = (start > next) && self.has(start - 1);
        let right = (end < top) && self.has(end) && !self.has(end - 1);
        let before = u64::from(left) + self.fill(start, end - start, true) + u64::from(right);
        self.len = self.len + 1 - before as usize;
        let run_start = if !left {
            start
        } else if let Some(r) = self.recent_covering(start - 1) {
            r.start
        } else {
            self.find_back(start, start - next, false) + 1
        };
        let run_end = if let Some(r) = self.recent_covering(end) {
            r.end
        } else {
            self.find(end, top - end, false)
        };
        let run = Run {
            start: run_start,
            end: run_end,
        };
        let mut next_recent = [Run::EMPTY; 4];
        next_recent[0] = run;
        let mut out = 1;
        let mut k = 0;
        while (k < self.recent_len) & (out < 4) {
            let r = self.recent[k];
            if !((run.start <= r.start) & (r.end <= run.end)) {
                next_recent[out] = r;
                out += 1;
            }
            k += 1;
        }
        self.recent = next_recent;
        self.recent_len = out;
        run
    }

    /// RCV.NXT moved from `old` to `next` over text taken in order, the
    /// room ending at `top`: the end of the held text it now reaches. The
    /// runs it reaches or passed are dropped.
    pub fn reached(&mut self, old: u64, next: u64, top: u64) -> u64 {
        let end = if !self.has(next) {
            next
        } else if let Some(r) = self.recent_covering(next) {
            r.end
        } else {
            self.find(next, top - next, false)
        };
        let gone = self.fill(old, end - old, false);
        self.len -= gone as usize;
        let mut kept = [Run::EMPTY; 4];
        let mut out = 0;
        let mut k = 0;
        while k < self.recent_len {
            let r = self.recent[k];
            if r.start >= end {
                kept[out] = r;
                out += 1;
            }
            k += 1;
        }
        self.recent = kept;
        self.recent_len = out;
        end
    }

    /// Whether a held run ends at `at`; if so every run past it is
    /// dropped, the room ending at `top`.
    pub fn end_at(&mut self, next: u64, top: u64, at: u64) -> bool {
        if (at <= next) | (at >= top) || !self.has(at - 1) || self.has(at) {
            return false;
        }
        let gone = self.fill(at, top - at, false);
        self.len -= gone as usize;
        let mut kept = [Run::EMPTY; 4];
        let mut out = 0;
        let mut k = 0;
        while k < self.recent_len {
            let r = self.recent[k];
            if r.end <= at {
                kept[out] = r;
                out += 1;
            }
            k += 1;
        }
        self.recent = kept;
        self.recent_len = out;
        true
    }

    /// The first held run starting at or after `from`, below `top`.
    #[must_use]
    pub fn run_from(&self, from: u64, top: u64) -> Option<Run> {
        if from >= top {
            return None;
        }
        let s = self.find(from, top - from, true);
        if s >= top {
            return None;
        }
        let e = self.find(s, top - s, false);
        Some(Run { start: s, end: e })
    }
}
