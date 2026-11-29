//! Packet boundaries for selective retransmission after a path MTU decrease.

use crate::Run;
use crate::seq::{max64, min64};

// The smallest supported PMTU, less the IPv4, TCP, and timestamp headers.
// Shorter packets fit even after the largest supported reduction.
const SMALLEST_MSS: u64 = crate::MTU_MIN_V4 as u64 - 20 - 20 - 12;
const INLINE_PACKETS: usize = 16;

pub struct Flight<E> {
    arena: Option<E>,
    inline: [Run; INLINE_PACKETS],
    head: usize,
    len: usize,
    retry_at: u64,
    retry_end: u64,
    pending_packet_end: u64,
}

impl<E> Flight<E> {
    pub const fn new(arena: Option<E>) -> Self {
        Self {
            arena,
            inline: [Run::EMPTY; INLINE_PACKETS],
            head: 0,
            len: 0,
            retry_at: 0,
            retry_end: 0,
            pending_packet_end: 0,
        }
    }

    pub const fn clear(&mut self) {
        self.head = 0;
        self.len = 0;
        self.cancel_retry();
    }

    pub const fn has_retry(&self) -> bool {
        self.retry_at < self.retry_end
    }

    pub const fn retry_at(&self) -> u64 {
        self.retry_at
    }

    pub const fn cancel_retry(&mut self) {
        self.retry_at = self.retry_end;
        self.pending_packet_end = 0;
    }
}

impl<E: AsRef<[Run]> + AsMut<[Run]>> Flight<E> {
    #[cfg(feature = "trace")]
    pub fn arena_len(&self) -> Option<usize> {
        match &self.arena {
            Some(arena) => Some(arena.as_ref().len()),
            None => None,
        }
    }

    fn entries(&self) -> &[Run] {
        match &self.arena {
            Some(arena) => arena.as_ref(),
            None => &self.inline,
        }
    }

    fn entries_mut(&mut self) -> &mut [Run] {
        match &mut self.arena {
            Some(arena) => arena.as_mut(),
            None => &mut self.inline,
        }
    }

    fn index(&self, offset: usize) -> usize {
        let index = self.head + offset;
        let cap = self.entries().len();
        if index < cap { index } else { index - cap }
    }

    pub fn acknowledge(&mut self, una: u64) {
        while self.len != 0 && self.entries()[self.head].end <= una {
            self.head = self.index(1);
            self.len -= 1;
        }
        if self.has_retry() {
            self.retry_at = max64(self.retry_at, una);
        }
        if self.pending_packet_end <= una {
            self.pending_packet_end = 0;
        }
    }

    pub fn record(&mut self, start: u64, end: u64) {
        if end.saturating_sub(start) <= SMALLEST_MSS || self.len == self.entries().len() {
            return;
        }
        let index = self.index(self.len);
        self.entries_mut()[index] = Run { start, end };
        self.len += 1;
    }

    pub fn begin_retry(&mut self, una: u64, max: u64, mss: u64) {
        self.retry_at = una;
        self.retry_end = max;
        if self.oversized(una, una, mss).is_none() {
            self.cancel_retry();
        }
    }

    fn first_after(&self, position: u64) -> usize {
        let mut low = 0;
        let mut high = self.len;
        while low < high {
            let mid = low + (high - low) / 2;
            if self.entries()[self.index(mid)].end <= position {
                low = mid + 1;
            } else {
                high = mid;
            }
        }
        low
    }

    pub fn oversized(&self, from: u64, una: u64, mss: u64) -> Option<Run> {
        let mut offset = self.first_after(from);
        while offset < self.len {
            let packet = self.entries()[self.index(offset)];
            let end = min64(packet.end, self.retry_end);
            let start = max64(packet.start, una);
            let needs_retry =
                end.saturating_sub(start) > mss || packet.end == self.pending_packet_end;
            if needs_retry && end > from && end > start {
                return Some(Run {
                    start: max64(start, from),
                    end,
                });
            }
            offset += 1;
        }
        None
    }

    pub fn repaired(&mut self, una: u64, start: u64, end: u64, mss: u64) {
        self.retry_at = end;
        let offset = self.first_after(start);
        if offset < self.len {
            let packet = self.entries()[self.index(offset)];
            if packet.start <= start && end <= packet.end {
                let starts_packet = start == max64(packet.start, una);
                if end == packet.end {
                    self.pending_packet_end = 0;
                    if end - start <= SMALLEST_MSS && starts_packet {
                        self.remove(offset);
                    }
                } else {
                    self.pending_packet_end = packet.end;
                    if starts_packet {
                        self.split_repaired(offset, start, end);
                    }
                }
            }
        }
        if self.oversized(end, una, mss).is_none() {
            self.cancel_retry();
        }
    }

    fn remove(&mut self, offset: usize) {
        let mut at = offset;
        while at + 1 < self.len {
            let index = self.index(at);
            let next = self.index(at + 1);
            self.entries_mut()[index] = self.entries()[next];
            at += 1;
        }
        self.len -= 1;
    }

    // The retransmitted prefix becomes a real packet of its own. Keep the
    // suffix until it too has gone, even if it now fits the reduced MSS.
    fn split_repaired(&mut self, offset: usize, start: u64, end: u64) {
        let index = self.index(offset);
        if end - start <= SMALLEST_MSS {
            self.entries_mut()[index].start = end;
            return;
        }
        if self.len == self.entries().len() {
            return;
        }
        let mut at = self.len;
        while at > offset {
            let to = self.index(at);
            let from = self.index(at - 1);
            self.entries_mut()[to] = self.entries()[from];
            at -= 1;
        }
        let suffix = self.index(offset + 1);
        self.entries_mut()[suffix].start = end;
        self.entries_mut()[index] = Run { start, end };
        self.len += 1;
    }
}

/// Places required for a flight table that can track every potentially
/// oversized packet in a send buffer of `bytes` octets.
#[must_use]
pub const fn flight_runs_for(bytes: usize) -> usize {
    bytes / (SMALLEST_MSS as usize + 1) + 1
}
