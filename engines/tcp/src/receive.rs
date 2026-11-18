//! The receiving side's storage (`TcpSpec.Tcb.ready` and `held`).
//!
//! Position `p` lives in slot `p mod N`. The ready text is the octets
//! `[start, start + ready)`: in order, taken, not yet delivered. Octets held
//! above a gap are the set bits of `held`, at positions from `start +
//! ready` on. Each position is held once: the first copy stays, as the
//! spec's shared `retain` keeps it.

use crate::control::min64;
use crate::send::{mask, ones};

pub struct Window<const N: usize, const WORDS: usize> {
    bytes: [u8; N],
    held: [u64; WORDS],
    held_count: u64,
    start: u64,
    ready: u64,
}

impl<const N: usize, const WORDS: usize> Window<N, WORDS> {
    pub fn new() -> Self {
        Self {
            bytes: [0; N],
            held: [0; WORDS],
            held_count: 0,
            start: 0,
            ready: 0,
        }
    }

    /// Octets taken in order and not yet delivered.
    pub fn ready(&self) -> u64 {
        self.ready
    }

    /// Octets held above a gap.
    pub fn held(&self) -> u64 {
        self.held_count
    }

    /// The position after the ready text.
    pub fn next(&self) -> u64 {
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
            let mut i = 0;
            while i < WORDS {
                self.held[i] = 0;
                i += 1;
            }
            self.held_count = 0;
        }
    }

    /// Whether position `at` is held above a gap.
    pub fn holds(&self, at: u64) -> bool {
        let slot = at % (N as u64);
        (self.held[(slot / 64) as usize] >> (slot % 64)) & 1 == 1
    }

    /// RFC 9293 section 3.10.7.4 (`TcpSpec.retainText` over one segment):
    /// the octets of `data`, which starts at position `data_at`, at the
    /// positions `[low, high)`, each kept unless one is already held, the
    /// first `budget` new ones in order.
    pub fn retain(&mut self, data: &[u8], data_at: u64, low: u64, high: u64, budget: u64) {
        let mut at = low;
        let mut left = budget;
        while (at < high) & (left > 0) {
            let slot = at % (N as u64);
            let word = (slot / 64) as usize;
            let offset = slot % 64;
            let n = min64(64 - offset, high - at);
            let free = mask(offset, n) & !self.held[word];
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
                self.bytes[s..s + k].copy_from_slice(&data[from..from + k]);
            } else {
                let mut b = 0u64;
                while b < n {
                    if (new >> (offset + b)) & 1 == 1 {
                        self.bytes[(slot + b) as usize] = data[from + b as usize];
                    }
                    b += 1;
                }
            }
            self.held[word] |= new;
            self.held_count += count;
            left -= count;
            at += n;
        }
    }

    /// `retain` followed by `drain` when nothing is held and the text
    /// starts at the next position: the first `count` octets of `data`
    /// from `from` are kept and taken at once, in at most two copies.
    pub fn append(&mut self, data: &[u8], from: usize, count: u64) {
        let slot = (self.next() % (N as u64)) as usize;
        let total = count as usize;
        let room = N - slot;
        let first = if total < room { total } else { room };
        self.bytes[slot..slot + first].copy_from_slice(&data[from..from + first]);
        if first < total {
            let rest = total - first;
            self.bytes[0..rest].copy_from_slice(&data[from + first..from + total]);
        }
        self.ready += count;
    }

    /// RFC 9293 section 3.10.7.4 (`TcpSpec.drain`): takes the held octets in
    /// order from the next position, at most `fuel` of them. Returns how
    /// many.
    pub fn drain(&mut self, fuel: u64) -> u64 {
        let mut taken = 0u64;
        while taken < fuel {
            let at = self.start + self.ready;
            let slot = at % (N as u64);
            let word = (slot / 64) as usize;
            let offset = slot % 64;
            let n = min64(64 - offset, fuel - taken);
            let bits = self.held[word] >> offset;
            let run = min64(trailing_ones(bits), n);
            if run == 0 {
                return taken;
            }
            self.held[word] &= !mask(offset, run);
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
        let mut at = if from < self.next() {
            self.next()
        } else {
            from
        };
        let end = self.start + N as u64;
        while at < end {
            let slot = at % (N as u64);
            let word = (slot / 64) as usize;
            let offset = slot % 64;
            let n = min64(64 - offset, end - at);
            let m = mask(offset, n);
            self.held_count -= ones(self.held[word] & m);
            self.held[word] &= !m;
            at += n;
        }
    }

    /// The first `count` ready octets: the part up to the end of the slots,
    /// then the part from their start.
    pub fn readable(&self, count: u64) -> (&[u8], &[u8]) {
        let n = min64(count, self.ready) as usize;
        let head = (self.start % (N as u64)) as usize;
        let room = N - head;
        if n <= room {
            return (&self.bytes[head..head + n], &self.bytes[0..0]);
        }
        (&self.bytes[head..N], &self.bytes[0..n - room])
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
        let mut at = from;
        while at < limit {
            let slot = at % (N as u64);
            let word = (slot / 64) as usize;
            let offset = slot % 64;
            let n = min64(64 - offset, limit - at);
            let bits = (self.held[word] >> offset) & mask(0, n);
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
        let mut at = left;
        while at < limit {
            let slot = at % (N as u64);
            let word = (slot / 64) as usize;
            let offset = slot % 64;
            let n = min64(64 - offset, limit - at);
            let run = min64(trailing_ones(self.held[word] >> offset), n);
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
        let mut left = at;
        while (left > floor) && self.holds(left - 1) {
            left -= 1;
        }
        Some((left, self.run_end(at, limit)))
    }
}

impl<const N: usize, const WORDS: usize> Default for Window<N, WORDS> {
    fn default() -> Self {
        Self::new()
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

/// How many low bits of `x` are clear before the first set one.
pub fn trailing_zeros(x: u64) -> u64 {
    if x == 0 {
        return 64;
    }
    let mut n = 0u64;
    let mut y = x;
    if y & 0xffff_ffff == 0 {
        n += 32;
        y >>= 32;
    }
    if y & 0xffff == 0 {
        n += 16;
        y >>= 16;
    }
    if y & 0xff == 0 {
        n += 8;
        y >>= 8;
    }
    if y & 0xf == 0 {
        n += 4;
        y >>= 4;
    }
    if y & 0x3 == 0 {
        n += 2;
        y >>= 2;
    }
    if y & 0x1 == 0 {
        n += 1;
    }
    n
}
