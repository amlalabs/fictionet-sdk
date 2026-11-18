//! The sending side's storage: the application's owned write ranges, the
//! retransmission queue's descriptors, and the peer's SACK coverage.
//!
//! The spec keeps queued text as `unsent` and each queue entry's text in
//! `Sent.data`. Here every accepted octet stays in the range the
//! application wrote it in, until it is acknowledged; a descriptor names
//! positions, and a segment's payload is cut from the ranges without
//! copying.

use alloc::vec;
use alloc::vec::Vec;
use fictionet_core::byte_stream::octets::Octets;

use crate::control::{min64, sub0};
use crate::types::{Payload, Services};

/// The application's write ranges, oldest first, holding every octet from
/// `base` that is sent and not acknowledged or not yet sent.
pub struct Ranges<B, const SLOTS: usize> {
    slots: [Option<Octets<B>>; SLOTS],
    head: usize,
    len: usize,
    /// Octets at the front of the oldest range that are already released.
    skip: usize,
    /// The position of the first retained octet.
    base: u64,
    /// How many octets are retained.
    bytes: u64,
}

impl<B: AsRef<[u8]> + AsMut<[u8]> + Clone, const SLOTS: usize> Ranges<B, SLOTS> {
    pub fn new() -> Self {
        Self {
            slots: core::array::from_fn(|_| None),
            head: 0,
            len: 0,
            skip: 0,
            base: 0,
            bytes: 0,
        }
    }

    /// How many octets are retained.
    pub fn bytes(&self) -> u64 {
        self.bytes
    }

    /// The position of the first retained octet.
    pub fn base(&self) -> u64 {
        self.base
    }

    /// Whether another range can be accepted.
    pub fn has_room(&self) -> bool {
        self.len < SLOTS
    }

    /// The slot `j` places after the head.
    fn slot(&self, j: usize) -> usize {
        let room = SLOTS - self.head;
        if j < room { self.head + j } else { j - room }
    }

    /// The length of the range `j` places after the head.
    fn range_len(&self, j: usize) -> usize {
        let at = self.slot(j);
        match &self.slots[at] {
            Some(octets) => octets.len(),
            None => 0,
        }
    }

    /// Drops every range and starts the positions at `base`.
    pub fn reset(&mut self, base: u64) {
        while self.len > 0 {
            let at = self.head;
            let _ = self.slots[at].take();
            self.head = if at + 1 < SLOTS { at + 1 } else { 0 };
            self.len -= 1;
        }
        self.head = 0;
        self.skip = 0;
        self.base = base;
        self.bytes = 0;
    }

    /// Moves the positions so that the first retained octet is at `base`.
    /// Queued text that was never sent takes the positions after a new SYN.
    pub fn rebase(&mut self, base: u64) {
        self.base = base;
    }

    /// Accepts a range after the newest. An empty range takes no slot.
    pub fn push(&mut self, octets: Octets<B>) -> Result<(), Octets<B>> {
        let size = octets.len();
        if size == 0 {
            return Ok(());
        }
        if self.len >= SLOTS {
            return Err(octets);
        }
        let at = self.slot(self.len);
        self.slots[at] = Some(octets);
        self.len += 1;
        self.bytes += size as u64;
        Ok(())
    }

    /// Frees a slot by copying the two newest ranges into one buffer the
    /// world gives. Every octet keeps its position. Returns whether a slot
    /// was freed.
    pub fn merge_newest<S: Services<B>>(&mut self, services: &mut S) -> bool {
        if self.len < 2 {
            return false;
        }
        let j = self.len - 2;
        let offset = if j == 0 { self.skip } else { 0 };
        let older = self.range_len(j) - offset;
        let newer = self.range_len(j + 1);
        let mut buffer = services.buffer(older + newer);
        let at = self.slot(j);
        let next = self.slot(j + 1);
        let wrote = match &self.slots[at] {
            Some(octets) => copy_into(buffer.as_mut(), 0, octets.bytes(), offset, older),
            None => 0,
        };
        let _ = match &self.slots[next] {
            Some(octets) => copy_into(buffer.as_mut(), wrote, octets.bytes(), 0, newer),
            None => 0,
        };
        self.slots[at] = Some(Octets::new(buffer));
        let _ = self.slots[next].take();
        self.len -= 1;
        if j == 0 {
            self.skip = 0;
        }
        true
    }

    /// Releases every retained octet before `position`.
    pub fn release(&mut self, position: u64) {
        while (self.bytes > 0) & (self.base < position) {
            let whole = self.range_len(0);
            let left = whole - self.skip;
            let count = min64(left as u64, position - self.base) as usize;
            self.skip += count;
            self.base += count as u64;
            self.bytes -= count as u64;
            if self.skip >= whole {
                let at = self.head;
                let _ = self.slots[at].take();
                self.head = if at + 1 < SLOTS { at + 1 } else { 0 };
                self.len -= 1;
                self.skip = 0;
            }
        }
    }

    /// Finds the range holding `position`: its place after the head and the
    /// octet's offset in it. `None` when the position is not retained.
    fn locate(&self, position: u64) -> Option<(usize, usize)> {
        if position < self.base {
            return None;
        }
        let mut offset = (position - self.base) + self.skip as u64;
        let mut j = 0;
        while j < self.len {
            let length = self.range_len(j) as u64;
            if offset < length {
                return Some((j, offset as usize));
            }
            offset -= length;
            j += 1;
        }
        None
    }

    /// The octets at `[position, position + count)` of range `j` from
    /// `offset` on, shared with the range.
    fn part(&self, j: usize, offset: usize, count: usize) -> Octets<B> {
        let at = self.slot(j);
        match &self.slots[at] {
            Some(octets) => octets.part(offset, offset + count),
            None => Octets::Short(fictionet_core::byte_stream::octets::Short::new()),
        }
    }

    /// The octets at `[position, position + count)`. Text within one or two
    /// ranges is shared with them; text across more is copied into one
    /// buffer the world gives.
    pub fn span<S: Services<B>>(&self, position: u64, count: u64, services: &mut S) -> Payload<B> {
        if count == 0 {
            return Payload::empty();
        }
        let (j, offset) = match self.locate(position) {
            Some(found) => found,
            None => return Payload::empty(),
        };
        let first_len = self.range_len(j) - offset;
        if count <= first_len as u64 {
            return Payload::one(self.part(j, offset, count as usize));
        }
        let rest = count - first_len as u64;
        if (j + 1 < self.len) & (rest <= self.range_len(j + 1) as u64) {
            return Payload {
                first: self.part(j, offset, first_len),
                second: self.part(j + 1, 0, rest as usize),
            };
        }
        self.copied(j, offset, count, services)
    }

    /// The octets from range `j`, offset `offset`, `count` of them, copied.
    fn copied<S: Services<B>>(
        &self,
        j: usize,
        offset: usize,
        count: u64,
        services: &mut S,
    ) -> Payload<B> {
        let mut buffer = services.buffer(count as usize);
        let mut written = 0usize;
        let mut range = j;
        let mut from = offset;
        let total = count as usize;
        while (written < total) & (range < self.len) {
            let at = self.slot(range);
            let wrote = match &self.slots[at] {
                Some(octets) => copy_into(
                    buffer.as_mut(),
                    written,
                    octets.bytes(),
                    from,
                    total - written,
                ),
                None => 0,
            };
            written += wrote;
            range += 1;
            from = 0;
        }
        Payload::one(Octets::new(buffer))
    }
}

impl<B: AsRef<[u8]> + AsMut<[u8]> + Clone, const SLOTS: usize> Default for Ranges<B, SLOTS> {
    fn default() -> Self {
        Self::new()
    }
}

/// Copies at most `limit` octets of `source` from `from` on into `out` at
/// `at`, as many as fit; returns how many.
pub fn copy_into(out: &mut [u8], at: usize, source: &[u8], from: usize, limit: usize) -> usize {
    if (at > out.len()) | (from > source.len()) {
        return 0;
    }
    let mut count = source.len() - from;
    if count > limit {
        count = limit;
    }
    if count > out.len() - at {
        count = out.len() - at;
    }
    out[at..at + count].copy_from_slice(&source[from..from + count]);
    count
}

/// RFC 9293 sections 3.3.1 and 3.10.8 (`TcpSpec.Sent`): one entry of the
/// retransmission queue. Its text is the octets at `[text_start, end)`
/// minus a FIN; `ts` is the timestamp the spec's `tsHistory` holds for
/// this entry's end.
#[derive(Clone, Copy)]
pub struct Sent {
    pub start: u64,
    pub len: u64,
    pub syn: bool,
    pub fin: bool,
    pub psh: bool,
    pub first_sent_at: u64,
    pub sent_at: u64,
    pub transmissions: u64,
    pub timeout_sent: bool,
    pub probe: bool,
    pub probe_mtu: Option<u64>,
    pub ts: Option<(u32, u64)>,
}

impl Sent {
    pub const EMPTY: Sent = Sent {
        start: 0,
        len: 0,
        syn: false,
        fin: false,
        psh: false,
        first_sent_at: 0,
        sent_at: 0,
        transmissions: 1,
        timeout_sent: false,
        probe: false,
        probe_mtu: None,
        ts: None,
    };

    /// RFC 9293 section 3.4 (`TcpSpec.Sent.length`).
    pub fn length(&self) -> u64 {
        let syn = if self.syn { 1 } else { 0 };
        let fin = if self.fin { 1 } else { 0 };
        self.len + syn + fin
    }

    /// The position after the entry.
    pub fn end(&self) -> u64 {
        self.start + self.length()
    }

    /// The position of the entry's first octet of text.
    pub fn text_start(&self) -> u64 {
        if self.syn { self.start + 1 } else { self.start }
    }

    /// RFC 9293 section 3.10.7.4 (`TcpSpec.Sent.after`): what remains
    /// after an acknowledgment of `ack`.
    pub fn after(&self, ack: u64) -> Sent {
        let used = sub0(ack, self.start);
        let end = self.end();
        let mut rest = *self;
        rest.start = if self.start < ack { ack } else { self.start };
        rest.syn = self.syn & (used == 0);
        let dropped = sub0(used, if self.syn { 1 } else { 0 });
        rest.len = sub0(self.len, dropped);
        rest.fin = self.fin & (ack < end);
        rest
    }
}

/// The retransmission queue, oldest first. Entries are contiguous in
/// sequence space.
pub struct SentRing<const SENT: usize> {
    entries: [Sent; SENT],
    head: usize,
    len: usize,
    /// How many entries carry text.
    text: usize,
}

/// 1 when `entry` carries text.
/// Whether `entry` holds position `end`: `start < end <= entry end`.
fn holds(entry: Sent, end: u64) -> bool {
    (entry.start < end) & (end <= entry.end())
}

fn texts(entry: &Sent) -> usize {
    if entry.len > 0 { 1 } else { 0 }
}

impl<const SENT: usize> SentRing<SENT> {
    pub fn new() -> Self {
        Self {
            entries: [Sent::EMPTY; SENT],
            head: 0,
            len: 0,
            text: 0,
        }
    }

    pub fn len(&self) -> usize {
        self.len
    }

    pub fn is_empty(&self) -> bool {
        self.len == 0
    }

    /// Free places.
    pub fn free(&self) -> usize {
        SENT - self.len
    }

    fn slot(&self, j: usize) -> usize {
        let room = SENT - self.head;
        if j < room { self.head + j } else { j - room }
    }

    pub fn clear(&mut self) {
        self.head = 0;
        self.len = 0;
        self.text = 0;
    }

    /// The entry `j` places after the oldest.
    pub fn get(&self, j: usize) -> Sent {
        if j < self.len {
            self.entries[self.slot(j)]
        } else {
            Sent::EMPTY
        }
    }

    pub fn set(&mut self, j: usize, entry: Sent) {
        if j < self.len {
            let at = self.slot(j);
            self.text = self.text - texts(&self.entries[at]) + texts(&entry);
            self.entries[at] = entry;
        }
    }

    pub fn front(&self) -> Option<Sent> {
        if self.len > 0 {
            Some(self.entries[self.head])
        } else {
            None
        }
    }

    pub fn push_back(&mut self, entry: Sent) -> bool {
        if self.len >= SENT {
            return false;
        }
        let at = self.slot(self.len);
        self.text += texts(&entry);
        self.entries[at] = entry;
        self.len += 1;
        true
    }

    pub fn push_front(&mut self, entry: Sent) -> bool {
        if self.len >= SENT {
            return false;
        }
        self.head = if self.head == 0 {
            SENT - 1
        } else {
            self.head - 1
        };
        self.text += texts(&entry);
        self.entries[self.head] = entry;
        self.len += 1;
        true
    }

    pub fn pop_front(&mut self) -> Option<Sent> {
        if self.len == 0 {
            return None;
        }
        let entry = self.entries[self.head];
        self.text -= texts(&entry);
        self.head = if self.head + 1 < SENT {
            self.head + 1
        } else {
            0
        };
        self.len -= 1;
        Some(entry)
    }

    /// RFC 9293 section 3.10.7.4: drops the entries `ack` covers and trims
    /// the first remaining one (`filter` then `map (after ack)`).
    pub fn acknowledge(&mut self, ack: u64) {
        while self.len > 0 {
            let first = self.entries[self.head];
            self.text -= texts(&first);
            if ack < first.end() {
                let at = self.head;
                let rest = first.after(ack);
                self.text += texts(&rest);
                self.entries[at] = rest;
                return;
            }
            self.head = if self.head + 1 < SENT {
                self.head + 1
            } else {
                0
            };
            self.len -= 1;
        }
    }

    /// The place of the entry that starts at wire position `seq`. Entries
    /// are contiguous and nonempty with fewer than 2^31 positions in
    /// flight, so at most one starts there: the oldest and the newest are
    /// tried first, since a segment being queued is almost always one of
    /// them, then the rest.
    pub fn find_start(&self, seq: u32) -> Option<usize> {
        if self.len == 0 {
            return None;
        }
        if crate::control::wire(self.entries[self.head].start) == seq {
            return Some(0);
        }
        let last = self.len - 1;
        if crate::control::wire(self.entries[self.slot(last)].start) == seq {
            return Some(last);
        }
        let mut j = 1;
        while j < last {
            let entry = self.entries[self.slot(j)];
            if crate::control::wire(entry.start) == seq {
                return Some(j);
            }
            j += 1;
        }
        None
    }

    /// The place of the first entry holding position `end`, that is with
    /// `start < end <= entry end` (`TcpSpec.entryEnd`). Entries are
    /// contiguous, so at most one holds it: a segment just sent comes from
    /// the newest (a new segment) or the oldest (a retransmission), which
    /// are tried first, then the rest.
    pub fn find_holding(&self, end: u64) -> Option<usize> {
        if self.len == 0 {
            return None;
        }
        let last = self.len - 1;
        if holds(self.entries[self.slot(last)], end) {
            return Some(last);
        }
        if holds(self.entries[self.head], end) {
            return Some(0);
        }
        let mut j = 1;
        while j < last {
            if holds(self.entries[self.slot(j)], end) {
                return Some(j);
            }
            j += 1;
        }
        None
    }

    /// Whether some entry carries text (`TcpSpec.isDuplicateAck`).
    pub fn any_text(&self) -> bool {
        self.text > 0
    }

    /// Whether some entry is a window probe starting at wire position `seq`
    /// (`TcpSpec.newData`): the one entry starting there, if any.
    pub fn probe_at(&self, seq: u32) -> bool {
        match self.find_start(seq) {
            Some(j) => self.get(j).probe,
            None => false,
        }
    }

    /// Whether some entry's timestamp is `echo`, recorded before `now`
    /// (`TcpSpec.takeTimestampSample`'s search of `tsHistory`).
    pub fn echoed(&self, echo: u32, now: u64) -> bool {
        let mut j = 0;
        while j < self.len {
            let entry = self.entries[self.slot(j)];
            if let Some((value, at)) = entry.ts {
                if (value == echo) & (at < now) {
                    return true;
                }
            }
            j += 1;
        }
        false
    }

    /// RFC 6298 section 3 (`TcpSpec.takeSample`): the first entry sent once
    /// and wholly covered by `ack`.
    pub fn sampled(&self, ack: u64) -> Option<Sent> {
        let mut j = 0;
        while j < self.len {
            let entry = self.entries[self.slot(j)];
            if (entry.transmissions == 1) & (entry.end() <= ack) {
                return Some(entry);
            }
            j += 1;
        }
        None
    }
}

impl<const SENT: usize> Default for SentRing<SENT> {
    fn default() -> Self {
        Self::new()
    }
}

/// How many bits of `x` are set.
pub fn ones(x: u64) -> u64 {
    let x = x - ((x >> 1) & 0x5555_5555_5555_5555);
    let x = (x & 0x3333_3333_3333_3333) + ((x >> 2) & 0x3333_3333_3333_3333);
    let x = (x + (x >> 4)) & 0x0f0f_0f0f_0f0f_0f0f;
    let x = x + (x >> 8);
    let x = x + (x >> 16);
    let x = x + (x >> 32);
    x & 0x7f
}

/// The bits `[at, at + n)` of a word, for `at + n <= 64`.
pub fn mask(at: u64, n: u64) -> u64 {
    let ones = if n < 64 { (1u64 << n) - 1 } else { u64::MAX };
    ones << at
}

/// RFC 2018 (`TcpSpec.Tcb.peerSacks`): the positions the peer's SACK
/// blocks cover, at or after SND.UNA. The spec keeps the blocks; it reads
/// them only through their union and whether any reaches past SND.UNA, so
/// a bitmap of the union is all of it. Position `p` is bit `p mod 64 W`.
pub struct Scoreboard<const W: usize> {
    words: Vec<u64>,
    count: u64,
}

impl<const W: usize> Scoreboard<W> {
    pub fn new() -> Self {
        Self {
            words: vec![0; W],
            count: 0,
        }
    }

    /// How many positions are covered.
    pub fn count(&self) -> u64 {
        self.count
    }

    pub fn clear(&mut self) {
        if self.count > 0 {
            let mut i = 0;
            while i < W {
                self.words[i] = 0;
                i += 1;
            }
            self.count = 0;
        }
    }

    /// Applies `op` to `[left, right)`: 0 tests that every bit is set, 1
    /// sets them, 2 clears them. Returns whether every bit was set before.
    fn walk(&mut self, left: u64, right: u64, op: u8) -> bool {
        if (self.count == 0) & (op != 1) {
            // Nothing is covered: nothing to clear, and a nonempty range is
            // not covered.
            return left >= right;
        }
        let bits = 64 * W as u64;
        let mut all = true;
        let mut at = left;
        while at < right {
            let bit = at % bits;
            let word = (bit / 64) as usize;
            let offset = bit % 64;
            let room = 64 - offset;
            let n = min64(room, right - at);
            let m = mask(offset, n);
            let old = self.words[word];
            if old & m != m {
                all = false;
                if op == 0 {
                    return false;
                }
            }
            if op == 1 {
                self.count += n - ones(old & m);
                self.words[word] = old | m;
            } else if op == 2 {
                self.count -= ones(old & m);
                self.words[word] = old & !m;
            }
            at += n;
        }
        all
    }

    /// Whether every position of `[left, right)` is covered.
    pub fn covers(&mut self, left: u64, right: u64) -> bool {
        self.walk(left, right, 0)
    }

    pub fn add(&mut self, left: u64, right: u64) {
        let _ = self.walk(left, right, 1);
    }

    pub fn remove(&mut self, left: u64, right: u64) {
        let _ = self.walk(left, right, 2);
    }
}

impl<const W: usize> Default for Scoreboard<W> {
    fn default() -> Self {
        Self::new()
    }
}
