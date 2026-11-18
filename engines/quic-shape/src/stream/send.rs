//! Per-stream ownership for application writes. Recovery acknowledges byte
//! ranges that it has checked against sent packets.

use alloc::vec::Vec;

use fictionet_core::Piece;

use super::ID_LIMIT;
use super::control::SendLimits;

struct Entry<B> {
    offset: u64,
    span: Piece<B>,
    remaining: usize,
}

struct Slot<B> {
    entry: Option<Entry<B>>,
    acknowledged: Vec<u64>,
}

#[derive(Clone, Copy)]
enum FirstByte {
    Acknowledged,
    Unacknowledged,
}

impl FirstByte {
    fn bits(self, word: u64) -> u64 {
        match self {
            Self::Acknowledged => word,
            Self::Unacknowledged => !word,
        }
    }
}

impl<B> Slot<B> {
    fn new(words: usize) -> Self {
        let mut acknowledged = Vec::with_capacity(words);
        let mut i = 0;
        while i < words {
            acknowledged.push(0);
            i += 1;
        }
        Self {
            entry: None,
            acknowledged,
        }
    }

    /// Vacant slots keep their bitmap cleared for reuse.
    fn release(&mut self, size: usize) {
        let words = words_for(size);
        let mut i = 0;
        while i < words {
            self.acknowledged[i] = 0;
            i += 1;
        }
        self.entry = None;
    }
}

fn words_for(size: usize) -> usize {
    size / 64 + (size & 63 != 0) as usize
}

fn mask(start: usize, end: usize) -> u64 {
    (u64::MAX << start) & (u64::MAX >> (64 - end))
}

// Sum bits in parallel, then sum the byte counts. The translated standard
// count_ones intrinsic currently has no definition.
fn count_bits(mut word: u64) -> usize {
    word -= (word >> 1) & 0x5555_5555_5555_5555;
    word = (word & 0x3333_3333_3333_3333) + ((word >> 2) & 0x3333_3333_3333_3333);
    word = (word + (word >> 4)) & 0x0f0f_0f0f_0f0f_0f0f;
    (word.wrapping_mul(0x0101_0101_0101_0101) >> 56) as usize
}

/// Return the first acknowledged bit in the requested part of a word, or its
/// upper bound when every requested bit is clear.
fn clear_end(word: u64, start: usize, end: usize) -> usize {
    if word & mask(start, end) == 0 {
        return end;
    }
    let mut bit = start;
    while bit < end {
        if (word >> bit) & 1 != 0 {
            return bit;
        }
        bit += 1;
    }
    end
}

impl<B: AsRef<[u8]>> Slot<B> {
    fn acknowledged(&mut self, lower: u64, upper: u64) -> usize {
        let entry = match &mut self.entry {
            Some(entry) => entry,
            None => return 0,
        };
        let size = entry.span.len();
        let end = entry.offset + size as u64;
        if (upper <= entry.offset) | (lower >= end) {
            return 0;
        }
        if (lower <= entry.offset) & (upper >= end) {
            self.release(size);
            return size;
        }
        let start = (lower.saturating_sub(entry.offset)) as usize;
        let stop = (upper.min(end) - entry.offset) as usize;
        let mut at = start;
        let mut remaining = entry.remaining;
        while at < stop {
            let word = at / 64;
            let bit = at % 64;
            let count = (stop - at).min(64 - bit);
            let wanted = mask(bit, bit + count);
            let old = self.acknowledged[word];
            self.acknowledged[word] = old | wanted;
            remaining -= count_bits(wanted & !old);
            at += count;
        }
        if remaining == 0 {
            self.release(size);
            return size;
        }
        entry.remaining = remaining;
        0
    }

    fn first_byte(&self, start_bytes: usize, end_bytes: usize, find: FirstByte) -> usize {
        let mut at = start_bytes;
        while at < end_bytes {
            let word = at / 64;
            let bit = at % 64;
            let limit = bit + (end_bytes - at).min(64 - bit);
            let stop = clear_end(find.bits(self.acknowledged[word]), bit, limit);
            let next = at + (stop - bit);
            if stop < limit {
                return next;
            }
            at = next;
        }
        end_bytes
    }

    fn first_unacknowledged(&self, offset: u64, sent_end: u64) -> Option<u64> {
        let entry = match &self.entry {
            Some(entry) => entry,
            None => return None,
        };
        let size_bytes = entry.span.len() as u64;
        let start_bytes = offset.saturating_sub(entry.offset);
        let end_bytes = sent_end.saturating_sub(entry.offset).min(size_bytes);
        if start_bytes >= end_bytes {
            return None;
        }
        let first_bytes = self.first_byte(
            start_bytes as usize,
            end_bytes as usize,
            FirstByte::Unacknowledged,
        ) as u64;
        if first_bytes == end_bytes {
            return None;
        }
        Some(entry.offset + first_bytes)
    }

    fn repair(&self, offset: u64, sent_end: u64, budget_bytes: usize) -> &[u8] {
        let entry = match &self.entry {
            Some(entry) => entry,
            None => return &[],
        };
        let size = entry.span.len();
        if offset < entry.offset {
            return &[];
        }
        let start = offset - entry.offset;
        if (start >= size as u64) | (offset >= sent_end) {
            return &[];
        }
        let start = start as usize;
        let end = size.min(start.saturating_add(budget_bytes));
        let end = (end as u64).min(sent_end - entry.offset) as usize;
        let stop = self.first_byte(start, end, FirstByte::Acknowledged);
        match entry.span.as_ref().get(start..stop) {
            Some(bytes) => bytes,
            None => &[],
        }
    }
}

/// Fixed send descriptors and bitmaps, reserved at construction. The live
/// prefix of `order` lists slots by write offset. Its tail lists free slots.
/// ACKs can release entries in any order without moving other owners.
pub struct SendBuffer<B> {
    slots: Vec<Slot<B>>,
    order: Vec<usize>,
    live: usize,
    charged: usize,
    next: u64,
    limits: SendLimits,
    sealed: bool,
    abandoned: bool,
}

impl<B: AsRef<[u8]>> SendBuffer<B> {
    pub fn new(limits: SendLimits) -> Option<Self> {
        if !limits.valid() {
            return None;
        }
        let words = words_for(limits.segment);
        let mut slots = Vec::with_capacity(limits.slots);
        let mut order = Vec::with_capacity(limits.slots);
        let mut i = 0;
        while i < limits.slots {
            slots.push(Slot::new(words));
            order.push(i);
            i += 1;
        }
        Some(Self {
            slots,
            order,
            live: 0,
            charged: 0,
            next: 0,
            limits,
            sealed: false,
            abandoned: false,
        })
    }

    /// Space for a maximum-sized write. The producer still supplies a
    /// well-formed range whose backing fits the configured service limit.
    pub fn room(&self) -> bool {
        !self.sealed
            & !self.abandoned
            & (self.live < self.limits.slots)
            & (self.limits.segment <= self.limits.bytes - self.charged)
            & ((self.limits.segment as u64) < ID_LIMIT - self.next)
    }

    /// Admit the whole write or return its owner intact.
    pub fn write(&mut self, span: Piece<B>) -> Result<(), Piece<B>> {
        let size = span.len();
        if self.sealed
            | self.abandoned
            | (self.live >= self.limits.slots)
            | (size == 0)
            | (size > self.limits.segment)
            | (size > self.limits.bytes - self.charged)
        {
            return Err(span);
        }
        if size as u64 >= ID_LIMIT - self.next {
            return Err(span);
        }
        if span.buffer().as_ref().len() > self.limits.backing {
            return Err(span);
        }
        let slot = self.order[self.live];
        self.slots[slot].entry = Some(Entry {
            offset: self.next,
            span,
            remaining: size,
        });
        self.live += 1;
        self.charged += size;
        self.next += size as u64;
        Ok(())
    }

    /// The next unsupplied byte offset, or the final size after finish.
    pub fn end(&self) -> u64 {
        self.next
    }

    /// Seal the send half without losing the owners needed for retransmission.
    pub fn finish(&mut self) -> bool {
        if self.sealed | self.abandoned {
            return false;
        }
        self.sealed = true;
        true
    }

    /// Mark the interval and release exactly the newly completed owners.
    /// The remaining write descriptors keep their physical positions.
    pub fn acknowledge(&mut self, offset: u64, length: u64) {
        if length == 0 {
            return;
        }
        let upper = offset.saturating_add(length);
        let mut at = 0;
        let mut kept = 0;
        // Reorder slot numbers only. Each removed number moves into the free
        // suffix by swapping with the next survivor.
        while at < self.live {
            let slot = self.order[at];
            let released = self.slots[slot].acknowledged(offset, upper);
            if released == 0 {
                if at != kept {
                    self.order[at] = self.order[kept];
                    self.order[kept] = slot;
                }
                kept += 1;
            } else {
                self.charged -= released;
            }
            at += 1;
        }
        self.live = kept;
    }

    // Partition the live order between writes starting at or below the
    // requested offset and writes starting after it.
    fn repair_partition(&self, offset: u64) -> usize {
        let mut lower = 0;
        let mut upper = self.live;
        while lower < upper {
            let mid = lower + (upper - lower) / 2;
            let slot = self.order[mid];
            let entry = match &self.slots[slot].entry {
                Some(entry) => entry,
                None => return 0,
            };
            if entry.offset <= offset {
                lower = mid + 1;
            } else {
                upper = mid;
            }
        }
        lower
    }

    fn repair_slot(&self, offset: u64) -> Option<usize> {
        let partition = self.repair_partition(offset);
        if partition == 0 {
            return None;
        }
        Some(self.order[partition - 1])
    }

    /// Lend the unacknowledged prefix of a lost packet's STREAM range.
    /// The range starts at `offset`, stops before `sent_end`, and stays
    /// inside one write owner and the packet budget. An acknowledged
    /// starting byte, a freed owner or an empty range gives an empty slice.
    pub fn repair(&self, offset: u64, sent_end: u64, budget_bytes: usize) -> &[u8] {
        let slot = match self.repair_slot(offset) {
            Some(slot) => slot,
            None => return &[],
        };
        self.slots[slot].repair(offset, sent_end, budget_bytes)
    }

    fn repair_position(&self, offset: u64, sent_end: u64) -> Option<(usize, u64)> {
        let mut at = self.repair_partition(offset).saturating_sub(1);
        while at < self.live {
            let slot = self.order[at];
            match self.slots[slot].first_unacknowledged(offset, sent_end) {
                Some(first) => return Some((slot, first)),
                None => {}
            }
            match &self.slots[slot].entry {
                Some(entry) => {
                    if entry.offset >= sent_end {
                        return None;
                    }
                }
                None => return None,
            }
            at += 1;
        }
        None
    }

    /// Lend the first nonempty unacknowledged run inside a lost STREAM range.
    /// The returned absolute offset can skip acknowledged bytes and released
    /// owners. The slice ends at the first acknowledged byte, the owner end,
    /// the original sent end or the packet's byte budget.
    pub fn repair_next(
        &self,
        offset: u64,
        sent_end: u64,
        budget_bytes: usize,
    ) -> Option<(u64, &[u8])> {
        if (offset >= sent_end) | (budget_bytes == 0) {
            return None;
        }
        match self.repair_position(offset, sent_end) {
            Some((slot, first)) => Some((
                first,
                self.slots[slot].repair(first, sent_end, budget_bytes),
            )),
            None => None,
        }
    }

    /// Reset releases every retained owner. The logical write offset stays.
    pub fn abandon(&mut self) {
        let mut at = 0;
        while at < self.live {
            let slot = self.order[at];
            let size = match &self.slots[slot].entry {
                Some(entry) => entry.span.len(),
                None => 0,
            };
            self.slots[slot].release(size);
            at += 1;
        }
        self.live = 0;
        self.charged = 0;
        self.abandoned = true;
    }
}
