//! The receiving side's storage (`TcpSpec.Tcb.ready` and `held`): the
//! receive buffer the opener hands over, and the connection's own bitmap
//! of held positions.
//!
//! Position `p` lives in slot `p mod size`, `size` the buffer's length
//! (or as much of it as the bitmap covers), and its held bit is bit `slot
//! mod 64` of word `slot / 64`. Within a word the slots are consecutive;
//! the last word's bits past the end are never set. The ready text is the octets `[start, start + ready)`: in order, taken, not
//! yet delivered. Octets held above a gap are the set bits of `held`, at
//! positions from `start + ready` on. Each position is held once: the
//! first copy stays, as the spec's shared `retain` keeps it.
//!
//! `runs` counts the slots that begin a run of held positions: a set bit
//! whose slot before it (slots wrap around) is clear. Between operations
//! the slot of the next position is clear and nothing outside the held
//! range is set, so this is the number of held runs, which SACK reporting
//! reads (RFC 2018 section 4). Each operation recounts only the slots
//! whose run status it can change.
//!
//! Without a buffer `size` is zero: nothing is held or ready, and every
//! walk over positions stops before it reads a slot.

use crate::control::min64;
use crate::send::{mask, ones};

pub struct Window<R, V> {
    /// The receive buffer, from the open or listen that brought it.
    bytes: Option<R>,
    /// The held bitmap, the connection's own: its first `words` words are
    /// in use.
    held: V,
    /// The ring's length in octets.
    size: u64,
    /// The bitmap words in use: `size / 64` rounded up.
    words: usize,
    held_count: u64,
    runs: u64,
    start: u64,
    ready: u64,
}

impl<R: AsRef<[u8]> + AsMut<[u8]>, V: AsRef<[u64]> + AsMut<[u64]>> Window<R, V> {
    /// A window with no buffer, over the bitmap `held`, cleared once here:
    /// afterwards every word is clear whenever nothing is held.
    /// The held bitmap, for the caller to have back. The receive buffer,
    /// if one is attached, is dropped.
    pub fn into_held(self) -> V {
        self.held
    }

    pub fn new(held: V) -> Self {
        let mut held = held;
        let words = held.as_mut();
        let mut i = 0;
        while i < words.len() {
            words[i] = 0;
            i += 1;
        }
        Self {
            bytes: None,
            held,
            size: 0,
            words: 0,
            held_count: 0,
            runs: 0,
            start: 0,
            ready: 0,
        }
    }

    /// The most octets a receive buffer of `length` octets holds here: its
    /// length, at most what the bitmap covers and less than the sequence
    /// space's cycle of `2^32`.
    pub fn fits(&self, length: usize) -> u64 {
        // Past 2^26 words the bitmap covers more than the cap below.
        let covered = min64(self.held.as_ref().len() as u64, 1 << 26) * 64;
        min64(min64(length as u64, covered), (1 << 32) - 1)
    }

    /// Takes `bytes` as the receive buffer, its first `fits` octets in use,
    /// with the next position at `next`. Returns the previous buffer.
    pub fn attach(&mut self, bytes: R, next: u64) -> Option<R> {
        self.clear_held();
        let size = self.fits(bytes.as_ref().len());
        let old = core::mem::replace(&mut self.bytes, Some(bytes));
        self.size = size;
        self.words = size.div_ceil(64) as usize;
        self.start = next;
        self.ready = 0;
        old
    }

    /// Gives the receive buffer back, dropping what it holds.
    pub fn detach(&mut self) -> Option<R> {
        self.clear_held();
        self.size = 0;
        self.words = 0;
        self.ready = 0;
        self.bytes.take()
    }

    /// The ring's length in octets: zero without a buffer.
    pub const fn size(&self) -> u64 {
        self.size
    }

    /// Octets taken in order and not yet delivered.
    pub const fn ready(&self) -> u64 {
        self.ready
    }

    /// Octets held above a gap.
    pub const fn held(&self) -> u64 {
        self.held_count
    }

    /// How many runs of held octets there are.
    pub const fn runs(&self) -> u64 {
        self.runs
    }

    /// The bit of the slot before the first of `word` (slots wrap around).
    fn bit_before(&self, word: usize) -> u64 {
        if word == 0 {
            let last = self.size - 1;
            (self.held.as_ref()[(last / 64) as usize] >> (last % 64)) & 1
        } else {
            self.held.as_ref()[word - 1] >> 63
        }
    }

    /// How many of the slots of positions `[from, to)` begin a run: set,
    /// with the slot before clear. The positions span at most `size` slots.
    fn starts(&self, from: u64, to: u64) -> u64 {
        let mut count = 0u64;
        let mut at = from;
        while at < to {
            let slot = at % self.size;
            let word = (slot / 64) as usize;
            let offset = slot % 64;
            let n = min64(min64(64 - offset, to - at), self.size - slot);
            let bits = self.held.as_ref()[word];
            let before = (bits << 1) | self.bit_before(word);
            count += ones(bits & !before & mask(offset, n));
            at += n;
        }
        count
    }

    /// The positions whose run status a change of the bits at `[low,
    /// high)` can alter: those slots and the one after, at most `size`.
    fn affected(&self, low: u64, high: u64) -> u64 {
        min64(high + 1, low + self.size)
    }

    /// The position of the first ready octet.
    pub const fn start(&self) -> u64 {
        self.start
    }

    /// Drops what is held above a gap and puts the ready text back at
    /// `[start, start + ready)`, octets the buffer still holds.
    pub fn resume(&mut self, start: u64, ready: u64) {
        self.reset(start);
        self.ready = ready;
    }

    /// The position after the ready text.
    pub const fn next(&self) -> u64 {
        self.start + self.ready
    }

    /// Drops everything and puts the next position at `next`.
    pub fn reset(&mut self, next: u64) {
        self.clear_held();
        self.start = next;
        self.ready = 0;
    }

    /// Drops the octets held above a gap.
    pub fn clear_held(&mut self) {
        if self.held_count > 0 {
            let words = self.held.as_mut();
            let mut i = 0;
            while i < self.words {
                words[i] = 0;
                i += 1;
            }
            self.held_count = 0;
            self.runs = 0;
        }
    }

    /// Whether position `at` is held above a gap.
    pub fn holds(&self, at: u64) -> bool {
        if self.size == 0 {
            return false;
        }
        let slot = at % self.size;
        (self.held.as_ref()[(slot / 64) as usize] >> (slot % 64)) & 1 == 1
    }

    /// RFC 9293 section 3.10.7.4 (`TcpSpec.retainText` over one segment):
    /// the octets of `data`, which starts at position `data_at`, at the
    /// positions `[low, high)`, each kept unless one is already held, the
    /// first `budget` new ones in order. The caller's budget is at most the
    /// room the buffer has.
    pub fn retain(&mut self, data: &[u8], data_at: u64, low: u64, high: u64, budget: u64) {
        if self.size == 0 {
            return;
        }
        let to = self.affected(low, high);
        let before = self.starts(low, to);
        self.set_bits(data, data_at, low, high, budget);
        let after = self.starts(low, to);
        self.runs = self.runs - before + after;
    }

    /// `retain`'s copy and bit setting.
    fn set_bits(&mut self, data: &[u8], data_at: u64, low: u64, high: u64, budget: u64) {
        let Some(buffer) = &mut self.bytes else {
            return;
        };
        let bytes = buffer.as_mut();
        let held = self.held.as_mut();
        let mut at = low;
        let mut left = budget;
        while (at < high) & (left > 0) {
            let slot = at % self.size;
            let word = (slot / 64) as usize;
            let offset = slot % 64;
            let n = min64(min64(64 - offset, high - at), self.size - slot);
            let free = mask(offset, n) & !held[word];
            let mut new = free;
            let mut count = ones(free);
            if count > left {
                new = lowest(free, left);
                count = left;
            }
            let from = (at - data_at) as usize;
            if new == mask(offset, n) {
                let s = slot as usize;
                let k = n as usize;
                bytes[s..s + k].copy_from_slice(&data[from..from + k]);
            } else {
                let mut b = 0u64;
                while b < n {
                    if (new >> (offset + b)) & 1 == 1 {
                        bytes[(slot + b) as usize] = data[from + b as usize];
                    }
                    b += 1;
                }
            }
            held[word] |= new;
            self.held_count += count;
            left -= count;
            at += n;
        }
    }

    /// `retain` followed by `drain` when nothing is held and the text
    /// starts at the next position: the first `count` octets of `data`
    /// from `from` are copied into the buffer and taken at once, in at most
    /// two copies. The caller's count is at most the room the buffer has.
    pub fn append(&mut self, data: &[u8], from: usize, count: u64) {
        if self.size == 0 {
            return;
        }
        let Some(buffer) = &mut self.bytes else {
            return;
        };
        let bytes = buffer.as_mut();
        let size = self.size as usize;
        let slot = ((self.start + self.ready) % self.size) as usize;
        let total = count as usize;
        let room = size - slot;
        let first = if total < room { total } else { room };
        bytes[slot..slot + first].copy_from_slice(&data[from..from + first]);
        if first < total {
            let rest = total - first;
            bytes[0..rest].copy_from_slice(&data[from + first..from + total]);
        }
        self.ready += count;
    }

    /// RFC 9293 section 3.10.7.4 (`TcpSpec.drain`): takes the held octets in
    /// order from the next position, at most `fuel` of them. Returns how
    /// many.
    pub fn drain(&mut self, fuel: u64) -> u64 {
        if self.size == 0 {
            return 0;
        }
        // The taken slots were one run, so only its first slot began a run;
        // afterwards they are clear and only the slot after them can.
        let at = self.next();
        let before = self.starts(at, at + 1);
        let taken = self.take_run(fuel);
        if taken > 0 {
            let after = if taken < self.size {
                self.starts(at + taken, at + taken + 1)
            } else {
                0
            };
            self.runs = self.runs - before + after;
        }
        taken
    }

    /// `drain`'s taking of the run at the next position.
    fn take_run(&mut self, fuel: u64) -> u64 {
        let held = self.held.as_mut();
        let mut taken = 0u64;
        while taken < fuel {
            let at = self.start + self.ready;
            let slot = at % self.size;
            let word = (slot / 64) as usize;
            let offset = slot % 64;
            let n = min64(min64(64 - offset, fuel - taken), self.size - slot);
            let bits = held[word] >> offset;
            let run = min64(trailing_ones(bits), n);
            if run == 0 {
                return taken;
            }
            held[word] &= !mask(offset, run);
            self.held_count -= run;
            self.ready += run;
            taken += run;
            if run < n {
                return taken;
            }
        }
        taken
    }

    /// Drops the held octets at `from` and after (`TcpSpec.receiveData`'s
    /// filter below the FIN).
    pub fn drop_from(&mut self, from: u64) {
        if self.held_count == 0 {
            return;
        }
        let low = if from < self.next() {
            self.next()
        } else {
            from
        };
        let end = self.start + self.size;
        let to = self.affected(low, end);
        let before = self.starts(low, to);
        self.clear_from(low, end);
        let after = self.starts(low, to);
        self.runs = self.runs - before + after;
    }

    /// `drop_from`'s clearing of the bits at `[low, end)`.
    fn clear_from(&mut self, low: u64, end: u64) {
        let held = self.held.as_mut();
        let mut at = low;
        while at < end {
            let slot = at % self.size;
            let word = (slot / 64) as usize;
            let offset = slot % 64;
            let n = min64(min64(64 - offset, end - at), self.size - slot);
            let m = mask(offset, n);
            self.held_count -= ones(held[word] & m);
            held[word] &= !m;
            at += n;
        }
    }

    /// The first `count` ready octets: the part up to the end of the slots,
    /// then the part from their start.
    pub fn readable(&self, count: u64) -> (&[u8], &[u8]) {
        let Some(buffer) = &self.bytes else {
            return (&[], &[]);
        };
        if self.size == 0 {
            return (&[], &[]);
        }
        let bytes = buffer.as_ref();
        let size = self.size as usize;
        let n = min64(count, self.ready) as usize;
        let head = (self.start % self.size) as usize;
        let room = size - head;
        if n <= room {
            return (&bytes[head..head + n], &bytes[0..0]);
        }
        (&bytes[head..size], &bytes[0..n - room])
    }

    /// The ready octets up to the end of the slots, where they lie, for
    /// the taker to read and change: the first part `readable` gives.
    /// `None` with no buffer (none ready).
    pub fn readable_front_mut(&mut self) -> Option<&mut [u8]> {
        let size = self.size;
        let ready = self.ready;
        let start = self.start;
        match &mut self.bytes {
            Some(buffer) => {
                let (head, n) = if size == 0 {
                    (0, 0)
                } else {
                    let head = start % size;
                    (head as usize, min64(ready, size - head) as usize)
                };
                Some(&mut buffer.as_mut()[head..head + n])
            }
            None => None,
        }
    }

    /// Delivers the first `count` ready octets.
    pub fn skip(&mut self, count: u64) {
        let n = min64(count, self.ready);
        self.start += n;
        self.ready -= n;
    }

    /// The first run of held positions at or after `from`, before `limit`:
    /// `[left, right)`.
    pub fn run_from(&self, from: u64, limit: u64) -> Option<(u64, u64)> {
        if self.size == 0 {
            return None;
        }
        let held = self.held.as_ref();
        let mut at = from;
        while at < limit {
            let slot = at % self.size;
            let word = (slot / 64) as usize;
            let offset = slot % 64;
            let n = min64(min64(64 - offset, limit - at), self.size - slot);
            let bits = (held[word] >> offset) & mask(0, n);
            if bits != 0 {
                let left = at + trailing_zeros(bits);
                return Some((left, self.run_end(left, limit)));
            }
            at += n;
        }
        None
    }

    /// The end of the run of held positions that starts at `left`.
    fn run_end(&self, left: u64, limit: u64) -> u64 {
        let held = self.held.as_ref();
        let mut at = left;
        while at < limit {
            let slot = at % self.size;
            let word = (slot / 64) as usize;
            let offset = slot % 64;
            let n = min64(min64(64 - offset, limit - at), self.size - slot);
            let run = min64(trailing_ones(held[word] >> offset), n);
            at += run;
            if run < n {
                return at;
            }
        }
        at
    }

    /// The run of held positions containing `at`, if it is held, between
    /// `floor` and `limit`.
    pub fn run_at(&self, at: u64, floor: u64, limit: u64) -> Option<(u64, u64)> {
        if (at < floor) | (at >= limit) {
            return None;
        }
        if !self.holds(at) {
            return None;
        }
        Some((self.run_start(at, floor), self.run_end(at, limit)))
    }

    /// The least position `left`, at least `floor`, with every position in
    /// `[left, at)` held: a word at a time, from the highest clear bit
    /// below `at`.
    fn run_start(&self, at: u64, floor: u64) -> u64 {
        let held = self.held.as_ref();
        let mut left = at;
        while left > floor {
            let last = left - 1;
            let slot = last % self.size;
            let word = (slot / 64) as usize;
            let offset = slot % 64;
            let n = min64(offset + 1, left - floor);
            let clear = !held[word] & mask(offset + 1 - n, n);
            if clear != 0 {
                let high = 63 - clear.leading_zeros() as u64;
                return left - (offset - high);
            }
            left -= n;
        }
        left
    }
}

/// The lowest `k` set bits of `x`.
fn lowest(x: u64, k: u64) -> u64 {
    let mut out = 0u64;
    let mut rest = x;
    let mut left = k;
    while (left > 0) & (rest != 0) {
        let bit = rest & (!rest + 1);
        out |= bit;
        rest &= !bit;
        left -= 1;
    }
    out
}

/// How many low bits of `x` are set before the first clear one.
pub fn trailing_ones(x: u64) -> u64 {
    trailing_zeros(!x)
}

/// How many low bits of `x` are clear before the first set one (64 for
/// zero). `!x & (x - 1)` sets exactly the bits below the lowest set bit,
/// so the count is 64 minus that word's leading zeros, with no branch.
pub fn trailing_zeros(x: u64) -> u64 {
    let below = !x & x.wrapping_sub(1);
    64 - below.leading_zeros() as u64
}
