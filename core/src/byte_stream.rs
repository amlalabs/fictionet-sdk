//! Bytes of a stream put back in order, and the credit a flow-control window
//! allows. The spec is `core/verification/byte-stream-spec` (library
//! `ByteStream`); `core/verification/CreditProofs.lean` and
//! `core/verification/ReceiveBufferProofs.lean` prove this code meets it.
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

/// What the receiver does with a segment that carries a byte different from
/// one it holds.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum OnConflict {
    /// Keep the first copy (RFC 9000 section 2.2).
    KeepFirst,
    /// Refuse the segment (RFC 9000 section 2.2, PROTOCOL_VIOLATION).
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
    pub conflict: OnConflict,
    pub overflow: OnOverflow,
}

/// Why a segment was refused. The buffer is unchanged.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Refusal {
    Overflow,
    Conflict,
}

/// `N` slots for the stream offsets `[base, base + N)`. A segment's bytes go
/// to their slots; the reader takes the bytes from `base` up to the first
/// gap, in order. Taking frees slots at the far end, so the right edge never
/// moves left.
pub struct ReceiveBuffer<const N: usize> {
    bytes: [u8; N],
    held: [bool; N],
    /// The slot of the byte at `base`.
    head: usize,
    /// The offset of the first byte the reader has not taken.
    base: u64,
    /// `base + N`: the first offset with no slot.
    right_edge: u64,
    /// How many bytes from `base` on are held with no gap.
    readable_len: usize,
}

impl<const N: usize> ReceiveBuffer<N> {
    /// An empty buffer whose reader starts at offset `base`.
    pub fn new(base: u64) -> Self {
        Self {
            bytes: [0; N],
            held: [false; N],
            head: 0,
            base,
            right_edge: base + N as u64,
            readable_len: 0,
        }
    }

    /// The first offset not yet received.
    pub fn frontier(&self) -> u64 {
        self.base + self.readable_len as u64
    }

    /// The first offset the buffer cannot hold.
    pub fn right_edge(&self) -> u64 {
        self.right_edge
    }

    /// The free space past the frontier.
    pub fn window(&self) -> u64 {
        (N - self.readable_len) as u64
    }

    /// The slot `j` places after the head, wrapping at the end.
    fn slot(&self, j: usize) -> usize {
        let room = N - self.head;
        if j < room { self.head + j } else { j - room }
    }

    /// The byte held at stream offset `at`.
    pub fn get(&self, at: u64) -> Option<u8> {
        if at < self.base {
            return None;
        }
        if at >= self.right_edge {
            return None;
        }
        let place = self.slot((at - self.base) as usize);
        if self.held[place] {
            Some(self.bytes[place])
        } else {
            None
        }
    }

    /// Whether `length` bytes at `offset` reach past the right edge.
    fn overflows(&self, offset: u64, length: u64) -> bool {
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
    fn overlap(&self, offset: u64, length: u64) -> (usize, usize, usize) {
        if offset >= self.right_edge {
            return (0, 0, 0);
        }
        if offset >= self.base {
            let first = (offset - self.base) as usize;
            let room = N - first;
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
        if rest < N as u64 {
            return (gap as usize, 0, rest as usize);
        }
        (gap as usize, 0, N)
    }

    /// Whether one of `count` bytes of `data` from `skip` on differs from
    /// the byte held in its slot, the first at slot `first`.
    fn conflicts(&self, data: &[u8], skip: usize, first: usize, count: usize) -> bool {
        let mut k = 0;
        while k < count {
            let place = self.slot(first + k);
            if self.held[place] {
                if self.bytes[place] != data[skip + k] {
                    return true;
                }
            }
            k += 1;
        }
        false
    }

    /// Puts `count` bytes of `data` from `skip` on into the empty slots among
    /// theirs, the first at slot `first`. Held bytes stay.
    fn store(&mut self, data: &[u8], skip: usize, first: usize, count: usize) {
        let mut k = 0;
        while k < count {
            let place = self.slot(first + k);
            if !self.held[place] {
                self.bytes[place] = data[skip + k];
                self.held[place] = true;
            }
            k += 1;
        }
    }

    /// Moves `readable_len` over the held slots after it.
    fn advance(&mut self) {
        while self.readable_len < N {
            let place = self.slot(self.readable_len);
            if !self.held[place] {
                return;
            }
            self.readable_len += 1;
        }
    }

    /// A segment: `data` at stream offset `offset`. Bytes already taken and
    /// bytes past the right edge are dropped, and held bytes stay, unless the
    /// choices refuse the segment; then nothing changes.
    pub fn insert(&mut self, choice: Choice, offset: u64, data: &[u8]) -> Result<(), Refusal> {
        let length = data.len() as u64;
        if let OnOverflow::Refuse = choice.overflow {
            if self.overflows(offset, length) {
                return Err(Refusal::Overflow);
            }
        }
        let (skip, first, count) = self.overlap(offset, length);
        if let OnConflict::Refuse = choice.conflict {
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

    /// Takes the first `n` readable bytes, or all of them if fewer, and
    /// frees their slots.
    pub fn skip(&mut self, n: u64) {
        let count = if n < self.readable_len as u64 {
            n as usize
        } else {
            self.readable_len
        };
        self.right_edge += count as u64;
        let mut k = 0;
        while k < count {
            let place = self.slot(k);
            self.held[place] = false;
            k += 1;
        }
        self.head = self.slot(count);
        self.base += count as u64;
        self.readable_len -= count;
    }
}

/// How an HTTP/2 sender settles RFC 9113 section 6.9.1 against section 6.9.2
/// for an empty DATA frame with END_STREAM while its window is held back.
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
    pub fn new(limit: i64) -> Credit {
        Credit { limit, used: 0 }
    }

    /// The total the receiver allows.
    pub fn limit(&self) -> i64 {
        self.limit
    }

    /// The total counted.
    pub fn used(&self) -> u64 {
        self.used
    }

    /// What is left: `limit - used`.
    pub fn available(&self) -> i128 {
        self.limit as i128 - self.used as i128
    }

    /// What may still be sent: nothing while `available` is not positive.
    pub fn usable(&self) -> u64 {
        let left = self.available();
        if left <= 0 {
            return 0;
        }
        left as u64
    }

    /// Whether `n` more fit.
    pub fn allows(&self, n: u64) -> bool {
        self.used as i128 + n as i128 <= self.limit as i128
    }

    /// Counts `n`. `None` when the count would pass `u64::MAX`.
    pub fn charge(self, n: u64) -> Option<Credit> {
        if n > u64::MAX - self.used {
            return None;
        }
        Some(Credit {
            limit: self.limit,
            used: self.used + n,
        })
    }

    /// Counts up to the offset `stop`: the largest offset counts.
    pub fn charge_to(self, stop: u64) -> Credit {
        if stop > self.used {
            return Credit {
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
    pub fn charge_stream(conn: Credit, stream: Credit, stop: u64) -> Option<(Credit, Credit)> {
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
    pub fn violated(&self) -> bool {
        (self.limit as i128) < self.used as i128
    }

    /// Takes `limit` if it is larger.
    pub fn raise(self, limit: i64) -> Credit {
        if limit > self.limit {
            return Credit {
                limit,
                used: self.used,
            };
        }
        self
    }

    /// Takes `limit` as it is.
    pub fn set_limit(self, limit: i64) -> Credit {
        Credit {
            limit,
            used: self.used,
        }
    }

    /// Adds `more` to the window. `None` when the window would pass `max`,
    /// or the limit would pass `i64::MAX`.
    pub fn grant(self, more: u64, max: u64) -> Option<Credit> {
        if (max as i128) < self.available() + more as i128 {
            return None;
        }
        let limit = self.limit as i128 + more as i128;
        if limit > i64::MAX as i128 {
            return None;
        }
        Some(Credit {
            limit: limit as i64,
            used: self.used,
        })
    }

    /// Moves the window by `new - old`. `None` when the window would pass
    /// `max`, or the limit would leave the range of `i64`.
    pub fn shift(self, old: u64, new: u64, max: u64) -> Option<Credit> {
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
        Some(Credit {
            limit: limit as i64,
            used: self.used,
        })
    }

    /// Whether an HTTP/2 sender's window is held back after a change that
    /// left it here, given whether it was before: negative, or not positive
    /// and held back before.
    pub fn awaits_positive(&self, was: bool) -> bool {
        let left = self.available();
        (left < 0) | (was & (left <= 0))
    }

    /// Whether an HTTP/2 sender may send a DATA frame of `n` octets, with
    /// END_STREAM when `last`.
    pub fn may_send(
        &self,
        reading: EmptyEndStream,
        awaits_positive: bool,
        n: u64,
        last: bool,
    ) -> bool {
        let fits = !awaits_positive & self.allows(n);
        let empty_end = match reading {
            EmptyEndStream::Allowed => (n == 0) & last,
            EmptyEndStream::Blocked => false,
        };
        fits | empty_end
    }

    /// Whether a receiver may treat a DATA frame of `n` octets, with
    /// END_STREAM when `last`, as a flow-control violation.
    pub fn exceeded_by(&self, n: u64, last: bool) -> bool {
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

    fn take<const N: usize>(buffer: &mut ReceiveBuffer<N>, n: u64) -> Vec<u8> {
        let (a, b) = buffer.readable(n);
        let mut out = a.to_vec();
        out.extend_from_slice(b);
        buffer.skip(n);
        out
    }

    #[test]
    fn out_of_order_segments_come_out_in_order_across_the_wrap() {
        let mut buffer: ReceiveBuffer<4> = ReceiveBuffer::new(100);
        assert_eq!(buffer.insert(KEEP, 102, b"cd"), Ok(()));
        assert_eq!(buffer.frontier(), 100);
        assert_eq!(buffer.insert(KEEP, 100, b"ab"), Ok(()));
        assert_eq!(buffer.frontier(), 104);
        assert_eq!(take(&mut buffer, 3), b"abc");
        assert_eq!(buffer.right_edge(), 107);
        assert_eq!(buffer.insert(KEEP, 104, b"efgh"), Ok(()));
        assert_eq!(buffer.frontier(), 107);
        assert_eq!(take(&mut buffer, 10), b"defg");
        assert_eq!(buffer.window(), 4);
    }

    #[test]
    fn held_bytes_stay_and_refusals_change_nothing() {
        let mut buffer: ReceiveBuffer<4> = ReceiveBuffer::new(0);
        assert_eq!(buffer.insert(KEEP, 1, b"x"), Ok(()));
        assert_eq!(buffer.insert(KEEP, 0, b"ay"), Ok(()));
        assert_eq!(buffer.get(1), Some(b'x'));
        assert_eq!(buffer.insert(STRICT, 1, b"z"), Err(Refusal::Conflict));
        assert_eq!(buffer.insert(STRICT, 3, b"bc"), Err(Refusal::Overflow));
        assert_eq!(buffer.get(3), None);
        assert_eq!(buffer.insert(KEEP, 3, b"bc"), Ok(()));
        assert_eq!(buffer.get(3), Some(b'b'));
        assert_eq!(buffer.insert(KEEP, u64::MAX, b"q"), Ok(()));
        assert_eq!(buffer.frontier(), 2);
        assert_eq!(buffer.insert(KEEP, 2, b"?"), Ok(()));
        assert_eq!(buffer.frontier(), 4);
    }

    #[test]
    fn credit_follows_rfc_9113_and_rfc_9000() {
        let window = Credit::new(65_535);
        let window = window.charge(65_535).unwrap();
        let window = window
            .shift(65_535, 65_535 - 45_056, 2_147_483_647)
            .unwrap();
        assert_eq!(window.available(), -45_056);
        assert!(window.awaits_positive(false));
        assert!(!window.may_send(EmptyEndStream::Blocked, true, 0, true));
        assert!(window.may_send(EmptyEndStream::Allowed, true, 0, true));
        assert_eq!(window.grant(2_147_483_647 + 45_057, 2_147_483_647), None);
        let open = window.grant(45_057, 2_147_483_647).unwrap();
        assert_eq!(open.available(), 1);
        assert!(!open.awaits_positive(true));
        let stream = Credit::new(1000).charge_to(800);
        assert_eq!(stream.raise(500), stream);
        let (conn, stream) = Credit::charge_stream(Credit::new(2000), stream, 900).unwrap();
        assert_eq!((conn.used(), stream.used()), (100, 900));
        assert!(!stream.violated());
        assert!(stream.charge_to(1001).violated());
    }
}
