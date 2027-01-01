//! Bytes of a stream put back in order, and flow-control credit.
//!
//! `ReceiveBuffer` holds the bytes of a stream and gives them back in
//! order. `Credit` is the account of what a flow-control window allows.
//! [`octets::Octets`] is the owned range every layer moves. The byte-stream
//! interface itself, its commands and events, and the proved pipe that
//! provides it are in `fictionet-interface-byte-stream`.
//! The spec is `rfc/byte-stream` (library `ByteStream`); `crates/base/core/verification/proofs/CreditProofs.lean` and
//! `crates/base/core/verification/proofs/ReceiveBufferProofs.lean` prove this code meets it.
//!
//! Offsets and counts are documented to stay below 2^62 (QUIC's limit, RFC
//! 9000 section 2.1). Values from a peer (segment offsets and lengths, frame
//! lengths) are handled for every value their types hold.

// The shapes Aeneas translates without axioms: nested `if` in place of `&&`,
// `match` in place of `Option::map`, a compare in place of `saturating_sub`.
#![allow(
    clippy::collapsible_if,
    clippy::manual_map,
    clippy::implicit_saturating_sub
)]

pub mod octets;

/// What the receiver does with a segment that carries a byte different from
/// one it holds.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum OnConflict {
    /// Keep the first copy (RFC 9000 section 2.2).
    KeepFirst,
    /// Refuse the segment (RFC 9000 section 2.2, `PROTOCOL_VIOLATION`).
    Refuse,
}

/// What the receiver does with a segment that reaches past the right edge.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum OnOverflow {
    /// Keep the part that fits (RFC 9293 section 3.10.7.4).
    Trim,
    /// Refuse the whole segment (RFC 9000 section 7.5).
    Refuse,
}

/// The receiver's choices for one segment.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Choice {
    /// What to do when the segment differs from a byte already held.
    pub conflict: OnConflict,
    /// What to do when the segment reaches past the right edge.
    pub overflow: OnOverflow,
}

/// Why a segment was refused. The buffer is unchanged.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Refusal {
    /// The segment reached past the right edge under `OnOverflow::Refuse`.
    Overflow,
    /// The segment differed from a held byte under `OnConflict::Refuse`.
    Conflict,
}

/// Slots per word of the held bitmap.
const WORD_BITS: usize = 64;

/// Up to `N` slots for the stream offsets `[base, right_edge)`.
///
/// The right edge is `base + N` capped at `u64::MAX`. At the end of the
/// offset range the window shrinks to zero. The last byte the reader can
/// take is at `u64::MAX - 1`.
///
/// A segment's bytes go to their slots; the reader takes the bytes from `base` up to the first
/// gap, in order. Taking frees slots at the far end, so the right edge never
/// moves left. `WORDS` is the number of words in the held bitmap: `N` must be
/// `64 * WORDS`.
#[derive(Debug)]
pub struct ReceiveBuffer<const N: usize, const WORDS: usize> {
    bytes: [u8; N],
    /// Bit `p % 64` of word `p / 64` is set when slot `p` holds a byte.
    held: [u64; WORDS],
    /// The slot of the byte at `base`.
    head: usize,
    /// The offset of the first byte the reader has not taken.
    base: u64,
    /// The first offset with no slot.
    right_edge: u64,
    /// How many bytes from `base` on are held with no gap.
    readable_len: usize,
}

/// The bits `[at, at + n)` of a word, for `at + n <= 64`.
const fn bits(at: usize, n: usize) -> u64 {
    let ones = if n < WORD_BITS {
        (1u64 << n) - 1
    } else {
        u64::MAX
    };
    ones << at
}

/// How many of `left` slots from slot `at` on lie in `at`'s word.
const fn chunk(at: usize, left: usize) -> usize {
    let room = WORD_BITS - at % WORD_BITS;
    if left < room { left } else { room }
}

/// The words of `words` OR-ed together. The loop has no exit, so the
/// compiler ORs many words per instruction.
const fn or_words(words: &[u64]) -> u64 {
    let mut seen = 0;
    let mut i = 0;
    while i < words.len() {
        seen |= words[i];
        i += 1;
    }
    seen
}

/// How many words from the start of `words` have every bit set.
const fn full_words(words: &[u64]) -> usize {
    let mut i = 0;
    while i < words.len() {
        if words[i] != u64::MAX {
            return i;
        }
        i += 1;
    }
    i
}

/// How many of the low `n` bits of `x` are set before the first clear one.
const fn low_ones(x: u64, n: usize) -> usize {
    let low = bits(0, n);
    if x & low == low {
        return n;
    }
    // A gap right at the start, as when a segment arrives out of order.
    if x & 1 == 0 {
        return 0;
    }
    // A bit below `n` is clear: halve the search six times to find the
    // first one.
    let (count, rest) = skip_ones(0, x, 32);
    let (count, rest) = skip_ones(count, rest, 16);
    let (count, rest) = skip_ones(count, rest, 8);
    let (count, rest) = skip_ones(count, rest, 4);
    let (count, rest) = skip_ones(count, rest, 2);
    let (count, _) = skip_ones(count, rest, 1);
    count
}

/// One halving step of `low_ones`: when the low `width` bits of `rest` are
/// all set, counts them and shifts them out.
const fn skip_ones(count: usize, rest: u64, width: usize) -> (usize, u64) {
    let ones = bits(0, width);
    if rest & ones == ones {
        (count + width, rest >> width)
    } else {
        (count, rest)
    }
}

impl<const N: usize, const WORDS: usize> ReceiveBuffer<N, WORDS> {
    /// An empty buffer whose reader starts at offset `base`.
    ///
    /// # Panics
    ///
    /// If `N` is not `WORDS` times the bits of a word: one bit of `held`
    /// marks each byte.
    #[must_use]
    pub fn new(base: u64) -> Self {
        assert_eq!(N, WORDS * WORD_BITS);
        Self {
            bytes: [0; N],
            held: [0; WORDS],
            head: 0,
            base,
            right_edge: base.saturating_add(N as u64),
            readable_len: 0,
        }
    }

    /// Empties the buffer where it is and starts its reader at offset `base`:
    /// for storage the caller already holds, such as a buffer reused for a
    /// new connection.
    pub fn reset(&mut self, base: u64) {
        self.held.fill(0);
        self.head = 0;
        self.base = base;
        self.right_edge = base.saturating_add(N as u64);
        self.readable_len = 0;
    }

    /// The first offset not yet received.
    #[must_use]
    pub const fn frontier(&self) -> u64 {
        self.base + self.readable_len as u64
    }

    /// The first offset the buffer cannot hold.
    #[must_use]
    pub const fn right_edge(&self) -> u64 {
        self.right_edge
    }

    /// The free space past the frontier.
    #[must_use]
    pub const fn window(&self) -> u64 {
        self.right_edge - self.frontier()
    }

    /// The slot `j` places after the head, wrapping at the end.
    const fn slot(&self, j: usize) -> usize {
        let room = N - self.head;
        if j < room { self.head + j } else { j - room }
    }

    /// Whether slot `place` holds a byte.
    const fn holds(&self, place: usize) -> bool {
        (self.held[place / WORD_BITS] >> (place % WORD_BITS)) & 1 == 1
    }

    /// The byte held at stream offset `at`.
    #[must_use]
    pub const fn get(&self, at: u64) -> Option<u8> {
        if at < self.base {
            return None;
        }
        if at >= self.right_edge {
            return None;
        }
        let place = self.slot((at - self.base) as usize);
        if self.holds(place) {
            Some(self.bytes[place])
        } else {
            None
        }
    }

    /// Whether `length` bytes at `offset` reach past the right edge.
    const fn overflows(&self, offset: u64, length: u64) -> bool {
        if length == 0 {
            return false;
        }
        if offset >= self.right_edge {
            return true;
        }
        length > self.right_edge - offset
    }

    /// The part of `length` bytes at `offset` that has slots: how many bytes
    /// of the segment to skip, the first slot (counted from the head), and
    /// how many bytes.
    const fn overlap(&self, offset: u64, length: u64) -> (usize, usize, usize) {
        if offset >= self.right_edge {
            return (0, 0, 0);
        }
        let capacity = (self.right_edge - self.base) as usize;
        if offset >= self.base {
            let first = (offset - self.base) as usize;
            let room = capacity - first;
            if length < room as u64 {
                return (0, first, length as usize);
            }
            return (0, first, room);
        }
        let gap = self.base - offset;
        if gap >= length {
            return (0, 0, 0);
        }
        let rest = length - gap;
        if rest < capacity as u64 {
            return (gap as usize, 0, rest as usize);
        }
        (gap as usize, 0, capacity)
    }

    /// Whether one of the `n` held slots from `at` on, those whose bit in
    /// `held` is set (bit `i` for slot `at + i`), holds a byte other than
    /// the one at `from + i` in `data`.
    const fn differs(&self, data: &[u8], from: usize, at: usize, n: usize, held: u64) -> bool {
        let mut i = 0;
        while i < n {
            if (held >> i) & 1 == 1 {
                if self.bytes[at + i] != data[from + i] {
                    return true;
                }
            }
            i += 1;
        }
        false
    }

    /// Whether the `n` slots from `at` on hold the bytes of `data` from
    /// `from` on. The loop has no exit, so the compiler compares many bytes
    /// per instruction.
    fn matches(&self, data: &[u8], from: usize, at: usize, n: usize) -> bool {
        let kept = &self.bytes[at..at + n];
        let sent = &data[from..from + n];
        let mut same = true;
        let mut i = 0;
        while i < n {
            same &= kept[i] == sent[i];
            i += 1;
        }
        same
    }

    /// Whether one of the slots `[start, start + len)` holds a byte other
    /// than the one for it in `data`, from `from` on. A word whose slots
    /// are all held is compared whole.
    fn conflicts_run(&self, data: &[u8], from: usize, start: usize, len: usize) -> bool {
        let mut k = 0;
        while k < len {
            let at = start + k;
            let n = chunk(at, len - k);
            let bit = at % WORD_BITS;
            let mask = bits(bit, n);
            let held = self.held[at / WORD_BITS] & mask;
            if held == mask {
                if !self.matches(data, from + k, at, n) {
                    return true;
                }
            } else if held != 0 {
                if self.differs(data, from + k, at, n, held >> bit) {
                    return true;
                }
            }
            k += n;
        }
        false
    }

    /// Whether one of `count` bytes of `data` from `skip` on differs from
    /// the byte held in its slot, the first at slot `first` from the head.
    fn conflicts(&self, data: &[u8], skip: usize, first: usize, count: usize) -> bool {
        let start = self.slot(first);
        let room = N - start;
        if count <= room {
            return self.conflicts_run(data, skip, start, count);
        }
        if self.conflicts_run(data, skip, start, room) {
            return true;
        }
        self.conflicts_run(data, skip + room, 0, count - room)
    }

    /// Puts bytes of `data` from `from` on into those of the `n` slots from
    /// `at` on whose bit in `held` is clear (bit `i` for slot `at + i`).
    const fn store_gaps(&mut self, data: &[u8], from: usize, at: usize, n: usize, held: u64) {
        let mut i = 0;
        while i < n {
            if (held >> i) & 1 == 0 {
                self.bytes[at + i] = data[from + i];
            }
            i += 1;
        }
    }

    /// Puts the bytes of `data` from `from` on into the empty slots among
    /// `[start, start + len)`, a word at a time; an empty word's stretch is
    /// one copy. Held bytes stay, and so do the held bits.
    fn store_words(&mut self, data: &[u8], from: usize, start: usize, len: usize) {
        let mut k = 0;
        while k < len {
            let at = start + k;
            let n = chunk(at, len - k);
            let bit = at % WORD_BITS;
            let mask = bits(bit, n);
            let word = self.held[at / WORD_BITS];
            if word & mask == 0 {
                self.bytes[at..at + n].copy_from_slice(&data[from + k..from + k + n]);
            } else if word & mask != mask {
                self.store_gaps(data, from + k, at, n, word >> bit);
            }
            k += n;
        }
    }

    /// The held bits of the slots `[start, start + len)`, for `0 < len`,
    /// OR-ed over their words: zero exactly when none of them holds a byte.
    fn held_bits(&self, start: usize, len: usize) -> u64 {
        let end = start + len;
        let first = start / WORD_BITS;
        let last = (end - 1) / WORD_BITS;
        let lo = start % WORD_BITS;
        if first == last {
            self.held[first] & bits(lo, len)
        } else {
            let edges = (self.held[first] & bits(lo, WORD_BITS - lo))
                | (self.held[last] & bits(0, end - last * WORD_BITS));
            edges | or_words(&self.held[first + 1..last])
        }
    }

    /// Marks the slots `[start, start + len)` held, for `0 < len`: the
    /// partial words at the ends through masks, the words between whole.
    fn mark(&mut self, start: usize, len: usize) {
        let end = start + len;
        let first = start / WORD_BITS;
        let last = (end - 1) / WORD_BITS;
        let lo = start % WORD_BITS;
        if first == last {
            self.held[first] |= bits(lo, len);
        } else {
            self.held[first] |= bits(lo, WORD_BITS - lo);
            self.held[first + 1..last].fill(u64::MAX);
            self.held[last] |= bits(0, end - last * WORD_BITS);
        }
    }

    /// Puts the bytes of `data` from `from` on into the empty slots among
    /// `[start, start + len)` and marks them held. Held bytes stay. When
    /// none is held, which is every in-order segment, the bytes go in one
    /// copy.
    fn store_run(&mut self, data: &[u8], from: usize, start: usize, len: usize) {
        if len > 0 {
            if self.held_bits(start, len) == 0 {
                self.bytes[start..start + len].copy_from_slice(&data[from..from + len]);
            } else {
                self.store_words(data, from, start, len);
            }
            self.mark(start, len);
        }
    }

    /// Puts `count` bytes of `data` from `skip` on into the empty slots among
    /// theirs, the first at slot `first` from the head. Held bytes stay.
    fn store(&mut self, data: &[u8], skip: usize, first: usize, count: usize) {
        let start = self.slot(first);
        let room = N - start;
        if count <= room {
            self.store_run(data, skip, start, count);
            return;
        }
        self.store_run(data, skip, start, room);
        self.store_run(data, skip + room, 0, count - room);
    }

    /// The slots from `at`, the first of a word, that are held in whole
    /// words, up to the end of the ring and to `left` slots.
    fn full_run(&self, at: usize, left: usize) -> usize {
        let room = N - at;
        let span = if left < room { left } else { room };
        let first = at / WORD_BITS;
        full_words(&self.held[first..first + span / WORD_BITS]) * WORD_BITS
    }

    /// Moves `readable_len` over the held slots after it: whole words at a
    /// time where it can, else up to the first gap in its word.
    fn advance(&mut self) {
        while self.readable_len < N {
            let at = self.slot(self.readable_len);
            let left = N - self.readable_len;
            let n = chunk(at, left);
            let word = self.held[at / WORD_BITS] >> (at % WORD_BITS);
            // `word` has every bit set only when `at` starts a full word.
            let whole = if word == u64::MAX {
                if n == WORD_BITS {
                    self.full_run(at, left)
                } else {
                    0
                }
            } else {
                0
            };
            if whole > 0 {
                self.readable_len += whole;
            } else {
                let ones = low_ones(word, n);
                self.readable_len += ones;
                if ones < n {
                    return;
                }
            }
        }
    }

    /// A segment: `data` at stream offset `offset`. Bytes already taken and
    /// bytes past the right edge are dropped, and held bytes stay, unless the
    /// choices refuse the segment; then nothing changes.
    ///
    /// # Errors
    ///
    /// `Refusal::Overflow` when `choice.overflow` is `OnOverflow::Refuse` and
    /// the segment reaches past the right edge. `Refusal::Conflict` when
    /// `choice.conflict` is `OnConflict::Refuse` and a byte of the segment
    /// differs from the byte held at its offset.
    pub fn insert(&mut self, choice: Choice, offset: u64, data: &[u8]) -> Result<(), Refusal> {
        let length = data.len() as u64;
        if matches!(choice.overflow, OnOverflow::Refuse) {
            if self.overflows(offset, length) {
                return Err(Refusal::Overflow);
            }
        }
        let (skip, first, count) = self.overlap(offset, length);
        if matches!(choice.conflict, OnConflict::Refuse) {
            if self.conflicts(data, skip, first, count) {
                return Err(Refusal::Conflict);
            }
        }
        self.store(data, skip, first, count);
        self.advance();
        Ok(())
    }

    /// The first `n` readable bytes, or all of them if fewer, in order: the
    /// part up to the end of the slots, then the part from their start.
    #[must_use]
    pub fn readable(&self, n: u64) -> (&[u8], &[u8]) {
        let count = if n < self.readable_len as u64 {
            n as usize
        } else {
            self.readable_len
        };
        let room = N - self.head;
        if count <= room {
            return (&self.bytes[self.head..self.head + count], &self.bytes[0..0]);
        }
        (&self.bytes[self.head..N], &self.bytes[0..count - room])
    }

    /// Frees the slots `[start, start + len)`: the partial words at the ends
    /// through masks, the words between whole.
    fn release_run(&mut self, start: usize, len: usize) {
        if len > 0 {
            let end = start + len;
            let first = start / WORD_BITS;
            let last = (end - 1) / WORD_BITS;
            let lo = start % WORD_BITS;
            if first == last {
                self.held[first] &= !bits(lo, len);
            } else {
                self.held[first] &= !bits(lo, WORD_BITS - lo);
                self.held[first + 1..last].fill(0);
                self.held[last] &= !bits(0, end - last * WORD_BITS);
            }
        }
    }

    /// Takes the first `n` readable bytes, or all of them if fewer, and
    /// frees their slots.
    pub fn skip(&mut self, n: u64) {
        let count = if n < self.readable_len as u64 {
            n as usize
        } else {
            self.readable_len
        };
        self.right_edge = self.right_edge.saturating_add(count as u64);
        let room = N - self.head;
        if count <= room {
            self.release_run(self.head, count);
        } else {
            self.release_run(self.head, room);
            self.release_run(0, count - room);
        }
        self.head = self.slot(count);
        self.base += count as u64;
        self.readable_len -= count;
    }
}

/// How an HTTP/2 sender settles RFC 9113 section 6.9.1 against section 6.9.2
/// for an empty DATA frame with `END_STREAM` while its window is held back.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum EmptyEndStream {
    /// Section 6.9.1 governs: the frame may be sent.
    Allowed,
    /// Section 6.9.2 governs: nothing until the window is positive.
    Blocked,
}

/// One side's account of a flow-control window: the total the receiver
/// allows and the total counted against it. What is left may be negative.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Credit {
    limit: i64,
    used: u64,
}

impl Credit {
    /// An account allowing `limit` with nothing counted.
    #[must_use]
    pub const fn new(limit: i64) -> Self {
        Self { limit, used: 0 }
    }

    /// The total the receiver allows.
    #[must_use]
    pub const fn limit(&self) -> i64 {
        self.limit
    }

    /// The total counted.
    #[must_use]
    pub const fn used(&self) -> u64 {
        self.used
    }

    /// What is left: `limit - used`.
    #[must_use]
    pub const fn available(&self) -> i128 {
        self.limit as i128 - self.used as i128
    }

    /// What may still be sent: nothing while `available` is not positive.
    #[must_use]
    pub const fn usable(&self) -> u64 {
        let left = self.available();
        if left <= 0 {
            return 0;
        }
        left as u64
    }

    /// Whether `n` more fit.
    #[must_use]
    pub const fn allows(&self, n: u64) -> bool {
        self.used as i128 + n as i128 <= self.limit as i128
    }

    /// Counts `n`. `None` when the count would pass `u64::MAX`.
    #[must_use]
    pub const fn charge(self, n: u64) -> Option<Self> {
        if n > u64::MAX - self.used {
            return None;
        }
        Some(Self {
            limit: self.limit,
            used: self.used + n,
        })
    }

    /// Counts up to the offset `stop`: the largest offset counts.
    #[must_use]
    pub const fn charge_to(self, stop: u64) -> Self {
        if stop > self.used {
            return Self {
                limit: self.limit,
                used: stop,
            };
        }
        self
    }

    /// Data on one stream reaching `stop`: the stream counts up to it, the
    /// connection counts how far the stream's count grew. Returns the
    /// connection and the stream after. `None` when the connection's count
    /// would pass `u64::MAX`.
    #[must_use]
    pub const fn charge_stream(conn: Self, stream: Self, stop: u64) -> Option<(Self, Self)> {
        let growth = if stop > stream.used {
            stop - stream.used
        } else {
            0
        };
        match conn.charge(growth) {
            Some(after) => Some((after, stream.charge_to(stop))),
            None => None,
        }
    }

    /// Whether more was counted than allowed.
    #[must_use]
    pub const fn violated(&self) -> bool {
        (self.limit as i128) < self.used as i128
    }

    /// Takes `limit` if it is larger.
    #[must_use]
    pub const fn raise(self, limit: i64) -> Self {
        if limit > self.limit {
            return Self {
                limit,
                used: self.used,
            };
        }
        self
    }

    /// Takes `limit` as it is.
    #[must_use]
    pub const fn set_limit(self, limit: i64) -> Self {
        Self {
            limit,
            used: self.used,
        }
    }

    /// Adds `more` to the window. `None` when the window would pass `max`,
    /// or the limit would pass `i64::MAX`.
    #[must_use]
    #[allow(
        clippy::cast_lossless,
        reason = "From<u64> for i128 is an axiom in Aeneas's library"
    )]
    pub const fn grant(self, more: u64, max: u64) -> Option<Self> {
        if (max as i128) < self.available() + more as i128 {
            return None;
        }
        let limit = self.limit as i128 + more as i128;
        if limit > i64::MAX as i128 {
            return None;
        }
        Some(Self {
            limit: limit as i64,
            used: self.used,
        })
    }

    /// Moves the window by `new - old`. `None` when the window would pass
    /// `max`, or the limit would leave the range of `i64`.
    #[must_use]
    #[allow(
        clippy::cast_lossless,
        reason = "From<u64> for i128 is an axiom in Aeneas's library"
    )]
    pub const fn shift(self, old: u64, new: u64, max: u64) -> Option<Self> {
        let change = new as i128 - old as i128;
        if (max as i128) < self.available() + change {
            return None;
        }
        let limit = self.limit as i128 + change;
        if limit > i64::MAX as i128 {
            return None;
        }
        if limit < i64::MIN as i128 {
            return None;
        }
        Some(Self {
            limit: limit as i64,
            used: self.used,
        })
    }

    /// Whether an HTTP/2 sender's window is held back after a change.
    /// Only an accepted `WINDOW_UPDATE` leaving positive credit clears the
    /// remembered negative window. Pass `window_update` only for that event.
    #[must_use]
    pub const fn awaits_positive(&self, was: bool, window_update: bool) -> bool {
        let left = self.available();
        (left < 0) | (was & !(window_update & (left > 0)))
    }

    /// Whether an HTTP/2 sender may send a DATA frame of `n` octets, with
    /// `END_STREAM` when `last`.
    #[must_use]
    pub const fn may_send(
        &self,
        reading: EmptyEndStream,
        awaits_positive: bool,
        n: u64,
        last: bool,
    ) -> bool {
        let fits = !awaits_positive & self.allows(n);
        let empty_end = match reading {
            EmptyEndStream::Allowed => (n == 0) & last & (self.available() <= 0),
            EmptyEndStream::Blocked => false,
        };
        fits | empty_end
    }

    /// Whether a receiver may treat a DATA frame of `n` octets, with
    /// `END_STREAM` when `last`, as a flow-control violation.
    #[must_use]
    #[allow(
        clippy::cast_lossless,
        reason = "From<u64> for i128 is an axiom in Aeneas's library"
    )]
    pub const fn exceeded_by(&self, n: u64, last: bool) -> bool {
        !((n == 0) & last) & (self.available() < n as i128)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use alloc::vec::Vec;

    const KEEP: Choice = Choice {
        conflict: OnConflict::KeepFirst,
        overflow: OnOverflow::Trim,
    };
    const STRICT: Choice = Choice {
        conflict: OnConflict::Refuse,
        overflow: OnOverflow::Refuse,
    };

    fn take<const N: usize, const WORDS: usize>(
        buffer: &mut ReceiveBuffer<N, WORDS>,
        n: u64,
    ) -> Vec<u8> {
        let (a, b) = buffer.readable(n);
        let mut out = a.to_vec();
        out.extend_from_slice(b);
        buffer.skip(n);
        out
    }

    #[test]
    fn a_receive_buffer_near_the_end_of_u64_holds_its_bytes() {
        let base = u64::MAX - 4;
        let mut buffer: ReceiveBuffer<64, 1> = ReceiveBuffer::new(base);
        assert_eq!(buffer.insert(KEEP, base + 2, b"cd"), Ok(()));
        assert_eq!(buffer.get(base + 3), Some(b'd'));
        assert_eq!(buffer.frontier(), base);
        assert_eq!(buffer.right_edge(), u64::MAX);
        assert_eq!(buffer.window(), 4);
        assert_eq!(buffer.insert(STRICT, base, b"ab"), Ok(()));
        assert_eq!(buffer.frontier(), u64::MAX);
        assert_eq!(take(&mut buffer, 2), b"ab");
        assert_eq!(buffer.window(), 0);
        assert_eq!(take(&mut buffer, u64::MAX), b"cd");
        assert_eq!(buffer.frontier(), u64::MAX);
        assert_eq!(
            buffer.insert(STRICT, u64::MAX, b"x"),
            Err(Refusal::Overflow)
        );
        assert_eq!(buffer.insert(KEEP, u64::MAX, b"x"), Ok(()));
        assert_eq!(take(&mut buffer, 1), b"");
    }

    #[test]
    fn reset_near_the_end_trims_both_ends_of_a_segment() {
        let mut buffer: ReceiveBuffer<64, 1> = ReceiveBuffer::new(0);
        assert_eq!(buffer.insert(KEEP, 0, b"old"), Ok(()));
        let base = u64::MAX - 3;
        buffer.reset(base);
        assert_eq!(
            buffer.insert(STRICT, base - 1, b"abcd!"),
            Err(Refusal::Overflow)
        );
        assert_eq!(buffer.get(base), None);
        assert_eq!(buffer.insert(KEEP, base - 1, b"abcd!"), Ok(()));
        assert_eq!(take(&mut buffer, 5), b"bcd");
        assert_eq!(buffer.window(), 0);
        buffer.reset(7);
        assert_eq!(buffer.window(), 64);
    }

    #[test]
    fn skipping_near_the_end_opens_only_the_remaining_offsets() {
        let base = u64::MAX - 65;
        let mut buffer: ReceiveBuffer<64, 1> = ReceiveBuffer::new(base);
        assert_eq!(buffer.insert(STRICT, base, &[0; 64]), Ok(()));
        buffer.skip(63);
        assert_eq!(buffer.right_edge(), u64::MAX);
        assert_eq!(buffer.window(), 1);
        assert_eq!(buffer.insert(KEEP, base + 64, b"ab"), Ok(()));
        assert_eq!(buffer.frontier(), u64::MAX);
        assert_eq!(take(&mut buffer, 3), [0, b'a']);
        assert_eq!(buffer.window(), 0);
    }

    #[test]
    fn out_of_order_segments_come_out_in_order_across_the_wrap() {
        let mut buffer: ReceiveBuffer<64, 1> = ReceiveBuffer::new(100);
        assert_eq!(buffer.insert(KEEP, 160, b"cdef"), Ok(()));
        assert_eq!(buffer.frontier(), 100);
        assert_eq!(buffer.insert(KEEP, 100, &[b'a'; 60]), Ok(()));
        assert_eq!(buffer.frontier(), 164);
        assert_eq!(take(&mut buffer, 61).len(), 61);
        assert_eq!(buffer.right_edge(), 225);
        assert_eq!(buffer.insert(KEEP, 164, b"ghij"), Ok(()));
        assert_eq!(buffer.frontier(), 168);
        assert_eq!(take(&mut buffer, 100), b"defghij");
        assert_eq!(buffer.window(), 64);
    }

    #[test]
    fn held_bytes_stay_and_refusals_change_nothing() {
        let mut buffer: ReceiveBuffer<64, 1> = ReceiveBuffer::new(0);
        assert_eq!(buffer.insert(KEEP, 1, b"x"), Ok(()));
        assert_eq!(buffer.insert(KEEP, 0, b"ay"), Ok(()));
        assert_eq!(buffer.get(1), Some(b'x'));
        assert_eq!(buffer.insert(STRICT, 1, b"z"), Err(Refusal::Conflict));
        assert_eq!(buffer.insert(STRICT, 63, b"bc"), Err(Refusal::Overflow));
        assert_eq!(buffer.get(63), None);
        assert_eq!(buffer.insert(KEEP, 63, b"bc"), Ok(()));
        assert_eq!(buffer.get(63), Some(b'b'));
        assert_eq!(buffer.insert(KEEP, u64::MAX, b"q"), Ok(()));
        assert_eq!(buffer.frontier(), 2);
        buffer.reset(7);
        assert_eq!(
            (buffer.frontier(), buffer.right_edge(), buffer.get(7)),
            (7, 71, None)
        );
    }

    #[test]
    fn crypto_keeps_four_kibibytes_beyond_the_first_gap() {
        let data = [7u8; 4096];
        let mut small: ReceiveBuffer<4096, 64> = ReceiveBuffer::new(0);
        assert_eq!(small.insert(STRICT, 1, &data), Err(Refusal::Overflow));
        assert_eq!(small.frontier(), 0);
        assert_eq!(small.get(1), None);
        assert_eq!(small.get(4095), None);

        // The missing byte needs its own slot; the bitmap rounds 4097 up to 4160.
        let mut buffer: ReceiveBuffer<4160, 65> = ReceiveBuffer::new(0);
        assert_eq!(buffer.insert(STRICT, 1, &data), Ok(()));
        assert_eq!(buffer.frontier(), 0);
        assert_eq!(buffer.get(4096), Some(7));
        assert_eq!(buffer.insert(STRICT, 0, &[3]), Ok(()));
        assert_eq!(buffer.frontier(), 4097);
        let delivered = take(&mut buffer, 4097);
        assert_eq!(delivered.len(), 4097);
        assert_eq!(delivered[0], 3);
        assert_eq!(&delivered[1..], &data);
        assert_eq!(buffer.window(), 4160);
    }

    /// Random segments against a buffer of `Option<u8>` slots kept the plain
    /// way, crossing words and the end of the ring.
    #[test]
    fn matches_slot_by_slot_model() {
        const N: usize = 192;
        let mut buffer: ReceiveBuffer<N, 3> = ReceiveBuffer::new(0);
        let mut base = 0u64;
        let mut slots: Vec<Option<u8>> = alloc::vec![None; N];
        let mut seed = 0x9e37_79b9_7f4a_7c15u64;
        let mut next = |m: u64| {
            seed ^= seed << 13;
            seed ^= seed >> 7;
            seed ^= seed << 17;
            seed % m
        };
        for _ in 0..20_000 {
            let offset = base + next(N as u64 + 40);
            let offset = offset.saturating_sub(20);
            let length = next(150) as usize;
            let fill = next(3) as u8;
            let data: Vec<u8> = (0..length)
                .map(|i| (offset as usize + i) as u8 ^ fill)
                .collect();
            let strict = next(2) == 0;
            let choice = if strict { STRICT } else { KEEP };
            let mut conflict = false;
            let mut over = false;
            for (i, &x) in data.iter().enumerate() {
                let p = offset + i as u64;
                if p >= base + N as u64 {
                    over = true;
                } else if p >= base {
                    if let Some(y) = slots[(p - base) as usize] {
                        conflict |= y != x;
                    }
                }
            }
            let expected = if strict & over {
                Err(Refusal::Overflow)
            } else if strict & conflict {
                Err(Refusal::Conflict)
            } else {
                for (i, &x) in data.iter().enumerate() {
                    let p = offset + i as u64;
                    if (p >= base) & (p < base + N as u64) {
                        let s = &mut slots[(p - base) as usize];
                        if s.is_none() {
                            *s = Some(x);
                        }
                    }
                }
                Ok(())
            };
            assert_eq!(buffer.insert(choice, offset, &data), expected);
            let ready = slots.iter().take_while(|s| s.is_some()).count();
            assert_eq!(buffer.frontier(), base + ready as u64);
            for p in base..base + N as u64 {
                assert_eq!(buffer.get(p), slots[(p - base) as usize]);
            }
            let n = next(ready as u64 + 2);
            let got = take(&mut buffer, n);
            let k = (n as usize).min(ready);
            let want: Vec<u8> = slots.drain(..k).map(|s| s.unwrap()).collect();
            assert_eq!(got, want);
            slots.extend(core::iter::repeat_n(None, k));
            base += k as u64;
        }
    }

    #[test]
    fn credit_follows_rfc_9113_and_rfc_9000() {
        let window = Credit::new(65_535);
        let window = window.charge(65_535).unwrap();
        let window = window
            .shift(65_535, 65_535 - 45_056, 2_147_483_647)
            .unwrap();
        assert_eq!(window.available(), -45_056);
        assert!(window.awaits_positive(false, false));
        assert!(!window.may_send(EmptyEndStream::Blocked, true, 0, true));
        assert!(window.may_send(EmptyEndStream::Allowed, true, 0, true));
        assert_eq!(window.grant(2_147_483_647 + 45_057, 2_147_483_647), None);
        let open = window.grant(45_057, 2_147_483_647).unwrap();
        assert_eq!(open.available(), 1);
        assert!(!open.awaits_positive(true, true));
        let stream = Credit::new(1000).charge_to(800);
        assert_eq!(stream.raise(500), stream);
        let (conn, stream) = Credit::charge_stream(Credit::new(2000), stream, 900).unwrap();
        assert_eq!((conn.used(), stream.used()), (100, 900));
        assert!(!stream.violated());
        assert!(stream.charge_to(1001).violated());
    }

    #[test]
    fn settings_cannot_release_a_negative_window() {
        let max = 2_147_483_647;
        let initial = Credit::new(65_535).charge(65_535).unwrap();
        let negative = initial.shift(65_535, 20_479, max).unwrap();
        let held = negative.awaits_positive(false, false);
        assert!(held);

        let zero = negative.grant(45_056, max).unwrap();
        let held = zero.awaits_positive(held, true);
        assert_eq!(zero.available(), 0);
        assert!(held);
        assert!(zero.may_send(EmptyEndStream::Allowed, held, 0, true));
        assert!(!zero.may_send(EmptyEndStream::Blocked, held, 0, true));
        assert!(!zero.may_send(EmptyEndStream::Allowed, held, 0, false));

        let positive = zero.shift(20_479, 24_575, max).unwrap();
        let held = positive.awaits_positive(held, false);
        assert_eq!(positive.available(), 4096);
        assert!(held);
        for reading in [EmptyEndStream::Allowed, EmptyEndStream::Blocked] {
            assert!(!positive.may_send(reading, held, 0, true));
            assert!(!positive.may_send(reading, held, 0, false));
            assert!(!positive.may_send(reading, held, 1, false));
        }
        assert_eq!(positive.grant(max, max), None);
        assert!(positive.awaits_positive(held, false));

        let open = positive.grant(1, max).unwrap();
        let held = open.awaits_positive(held, true);
        assert!(!held);
        assert!(open.may_send(EmptyEndStream::Blocked, held, 4097, false));
        assert!(!open.may_send(EmptyEndStream::Allowed, held, 4098, false));

        let zero = Credit::new(0);
        let held = zero.awaits_positive(false, false);
        assert!(!held);
        assert!(zero.may_send(EmptyEndStream::Blocked, held, 0, false));
    }
}
