//! Packet boundaries for selective retransmission after a path MTU decrease.

use crate::Run;
use crate::seq::{max64, min64};

// IPv4 can lose two fixed headers and timestamps from its ICMP MTU floor.
// Packets at or below this length fit every supported ICMP estimate.
pub const SMALLEST_MSS: u64 = crate::icmp::PATH_MTU_FLOOR_V4 - 20 - 20 - 12;

#[derive(Clone, Copy)]
struct PacketRun {
    start: u64,
    end: u64,
    packet_len: u64,
}

impl PacketRun {
    const EMPTY: Self = Self {
        start: 0,
        end: 0,
        packet_len: 0,
    };

    const fn packet(self, position: u64) -> Run {
        let start =
            self.start + position.saturating_sub(self.start) / self.packet_len * self.packet_len;
        Run {
            start,
            end: start + self.packet_len,
        }
    }

    // Use one caller slot per group. The sequence base is unwrapped, but the
    // flight spans less than one sequence cycle and a packet fits in 32 bits.
    const fn pack(self) -> Run {
        Run {
            start: self.start,
            end: ((self.end - self.start) << 32) | self.packet_len,
        }
    }

    fn unpack(slot: Run) -> Self {
        Self {
            start: slot.start,
            end: slot.start + (slot.end >> 32),
            packet_len: slot.end & u64::from(u32::MAX),
        }
    }
}

pub struct Flight<E> {
    arena: Option<E>,
    capacity: usize,
    head: usize,
    len: usize,
    // Sending equal-sized adjacent packets extends this group without
    // indexing the arena. Flush it only when a different group starts.
    tail: PacketRun,
    retry_at: u64,
    retry_end: u64,
    pending_packet_end: u64,
}

impl<E> Flight<E> {
    pub const fn new(arena: Option<E>) -> Self {
        let capacity = if arena.is_some() { usize::MAX } else { 0 };
        Self {
            arena,
            capacity,
            head: 0,
            len: 0,
            tail: PacketRun::EMPTY,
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
        self.retry_end != 0
    }

    pub const fn retry_at(&self) -> u64 {
        self.retry_at
    }

    pub const fn cancel_retry(&mut self) {
        self.retry_end = 0;
        self.pending_packet_end = 0;
    }
}

const fn index(head: usize, capacity: usize, offset: usize) -> usize {
    let at = head + offset;
    if at < capacity { at } else { at - capacity }
}

impl<E: AsRef<[Run]> + AsMut<[Run]>> Flight<E> {
    #[cfg(feature = "trace")]
    pub fn arena_len(&self) -> usize {
        self.arena.as_ref().map_or(0, |arena| arena.as_ref().len())
    }

    #[cold]
    #[inline(never)]
    fn initialize_capacity(&mut self) {
        if let Some(arena) = &self.arena {
            self.capacity = arena.as_ref().len();
        }
    }

    #[inline]
    pub fn record(&mut self, start: u64, end: u64) {
        let packet_len = end.saturating_sub(start);
        if packet_len <= SMALLEST_MSS {
            return;
        }
        if self.len == 0 {
            if self.capacity == usize::MAX {
                self.initialize_capacity();
            }
            if self.capacity != 0 {
                self.tail = PacketRun {
                    start,
                    end,
                    packet_len,
                };
                self.len = 1;
            }
        } else if self.tail.end == start
            && self.tail.packet_len == packet_len
            && end - self.tail.start <= u64::from(u32::MAX)
        {
            self.tail.end = end;
        } else {
            self.append_group(start, end, packet_len);
        }
    }

    #[cold]
    #[inline(never)]
    fn append_group(&mut self, start: u64, end: u64, packet_len: u64) {
        if self.len < self.capacity
            && let Some(arena) = &mut self.arena
        {
            arena.as_mut()[index(self.head, self.capacity, self.len - 1)] = self.tail.pack();
            self.tail = PacketRun {
                start,
                end,
                packet_len,
            };
            self.len += 1;
        }
    }

    #[inline]
    pub fn acknowledge(&mut self, una: u64) -> bool {
        if self.len == 0 {
            return false;
        }
        if self.tail.end <= una {
            self.len = 0;
        } else if self.len > 1 {
            self.discard_acked_groups(una);
        }
        self.has_retry() && self.acknowledge_retry(una)
    }

    #[cold]
    #[inline(never)]
    const fn acknowledge_retry(&mut self, una: u64) -> bool {
        if self.len == 0 || una >= self.retry_end {
            self.cancel_retry();
            return false;
        }
        self.retry_at = max64(self.retry_at, una);
        if self.pending_packet_end <= una {
            self.pending_packet_end = 0;
        }
        true
    }

    #[cold]
    #[inline(never)]
    fn discard_acked_groups(&mut self, una: u64) {
        if let Some(arena) = &self.arena {
            let groups = arena.as_ref();
            while self.len > 1 && PacketRun::unpack(groups[self.head]).end <= una {
                self.head = index(self.head, self.capacity, 1);
                self.len -= 1;
            }
        }
    }

    pub fn begin_retry(&mut self, una: u64, max: u64, mss: u64) {
        self.retry_at = una;
        self.retry_end = max;
        if self.oversized(una, una, mss).is_none() {
            self.cancel_retry();
        }
    }

    fn group(&self, offset: usize) -> PacketRun {
        if offset + 1 == self.len {
            self.tail
        } else if let Some(arena) = &self.arena {
            PacketRun::unpack(arena.as_ref()[index(self.head, self.capacity, offset)])
        } else {
            PacketRun::EMPTY
        }
    }

    fn first_after(&self, position: u64) -> usize {
        let mut low = 0;
        let mut high = self.len;
        while low < high {
            let mid = low + (high - low) / 2;
            if self.group(mid).end <= position {
                low = mid + 1;
            } else {
                high = mid;
            }
        }
        low
    }

    pub fn oversized(&self, from: u64, una: u64, mss: u64) -> Option<Run> {
        let cursor = max64(from, una);
        let mut offset = self.first_after(cursor);
        while offset < self.len {
            let group = self.group(offset);
            let packet = group.packet(cursor);
            let end = min64(packet.end, self.retry_end);
            let start = max64(packet.start, una);
            if end <= cursor {
                break;
            }
            if end - start > mss || packet.end == self.pending_packet_end {
                return Some(Run {
                    start: max64(start, cursor),
                    end,
                });
            }
            // A partial ACK can make the first packet fit, while the next
            // full packet in the same group still needs retransmission.
            if packet.end < group.end {
                let next_end = min64(packet.end + group.packet_len, self.retry_end);
                if next_end.saturating_sub(packet.end) > mss
                    || (next_end > packet.end && next_end == self.pending_packet_end)
                {
                    return Some(Run {
                        start: packet.end,
                        end: next_end,
                    });
                }
            }
            offset += 1;
        }
        None
    }

    pub fn repaired(&mut self, una: u64, start: u64, end: u64, mss: u64) {
        self.retry_at = end;
        let offset = self.first_after(start);
        if offset < self.len {
            let group = self.group(offset);
            let packet = group.packet(start);
            if packet.start <= start && end <= packet.end {
                self.pending_packet_end = if end == packet.end { 0 } else { packet.end };
                if start == max64(packet.start, una)
                    && (end < packet.end || end - start <= SMALLEST_MSS)
                {
                    self.replace_packet(offset, group, packet, Run { start, end });
                }
            }
        }
        if self.oversized(end, una, mss).is_none() {
            self.cancel_retry();
        }
    }

    // Keep the original boundaries on either side of the repaired packet. A
    // new packet that fits the minimum need not be kept. Its unsent suffix
    // stays pending, even when the suffix now fits.
    fn replace_packet(&mut self, offset: usize, group: PacketRun, packet: Run, repaired: Run) {
        let prefix = PacketRun {
            end: packet.start,
            ..group
        };
        let repaired_len = repaired.end - repaired.start;
        let sent = if repaired_len > SMALLEST_MSS {
            PacketRun {
                start: repaired.start,
                end: repaired.end,
                packet_len: repaired_len,
            }
        } else {
            PacketRun::EMPTY
        };
        let pending = PacketRun {
            start: repaired.end,
            end: packet.end,
            packet_len: packet.end - repaired.end,
        };
        let suffix = PacketRun {
            start: packet.end,
            ..group
        };
        let mut replacement = [PacketRun::EMPTY; 4];
        let mut count = 0;
        for part in [prefix, sent, pending, suffix] {
            if part.start < part.end {
                replacement[count] = part;
                count += 1;
            }
        }
        let new_len = self.len - 1 + count;
        if new_len > self.capacity {
            return;
        }
        if let Some(arena) = &mut self.arena {
            let groups = arena.as_mut();
            let place = |at| index(self.head, self.capacity, at);
            groups[place(self.len - 1)] = self.tail.pack();
            if count == 0 {
                for at in offset + 1..self.len {
                    groups[place(at - 1)] = groups[place(at)];
                }
            } else {
                for at in (offset + 1..self.len).rev() {
                    groups[place(at + count - 1)] = groups[place(at)];
                }
                for (at, part) in replacement[..count].iter().enumerate() {
                    groups[place(offset + at)] = part.pack();
                }
            }
            self.len = new_len;
            if new_len != 0 {
                self.tail = PacketRun::unpack(groups[place(new_len - 1)]);
            }
        }
    }
}

/// Slots for the flight of a send buffer of `bytes` octets, including a
/// partially acknowledged first packet and a pending retransmission suffix.
#[must_use]
pub const fn flight_runs_for(bytes: usize) -> usize {
    bytes / (SMALLEST_MSS as usize + 1) + 2
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn partial_ack_skips_the_fitting_packet_inside_a_run() {
        let mut flight = Flight::new(Some([Run::EMPTY; 8]));
        for start in [100, 1100, 2100] {
            flight.record(start, start + 1000);
        }
        assert_eq!(flight.len, 1);

        flight.acknowledge(700);
        flight.begin_retry(700, 3100, 512);
        assert_eq!(
            flight.oversized(700, 700, 512),
            Some(Run {
                start: 1100,
                end: 2100
            })
        );
        flight.repaired(700, 1100, 1612, 512);
        assert_eq!(
            flight.oversized(1612, 700, 512),
            Some(Run {
                start: 1612,
                end: 2100
            })
        );
        flight.repaired(700, 1612, 2100, 512);
        assert_eq!(
            flight.oversized(2100, 700, 512),
            Some(Run {
                start: 2100,
                end: 3100
            })
        );

        flight.begin_retry(700, 3100, 500);
        assert_eq!(
            flight.oversized(700, 700, 500),
            Some(Run {
                start: 1100,
                end: 1612
            })
        );
    }
}
