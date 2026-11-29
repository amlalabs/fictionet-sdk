//! Packet boundaries for selective retransmission after a path MTU decrease.

use crate::Run;
use crate::seq::{max64, min64};

// IPv4 can lose two fixed headers and timestamps from its ICMP MTU floor.
// Packets at or below this length fit every supported ICMP estimate.
pub const SMALLEST_MSS: u64 = crate::icmp::PATH_MTU_FLOOR_V4
    - fictionet_proto_ip::ipv4::HEADER_MIN as u64
    - fictionet_proto_tcp::segment::FIXED_LEN as u64
    - crate::arrive::TIMESTAMPS_LEN;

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

    // Use one caller slot per group. An equal-sized run can span several
    // sequence cycles as ACKs advance. Drop its acknowledged prefix when
    // necessary to pack the remaining flight, which is less than a cycle.
    const fn pack(self, una: u64) -> Run {
        let start = if self.end - self.start > u32::MAX as u64 {
            self.packet(min64(una, self.end - 1)).start
        } else {
            self.start
        };
        Run {
            start,
            end: ((self.end - start) << 32) | self.packet_len,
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
    // indexing the arena. A zero packet length marks an empty table.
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
        self.clear_groups();
        self.cancel_retry();
    }

    const fn clear_groups(&mut self) {
        self.len = 0;
        self.tail.packet_len = 0;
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
    pub fn record(&mut self, start: u64, end: u64, una: u64) {
        let packet_len = end.saturating_sub(start);
        if packet_len <= SMALLEST_MSS {
            return;
        }
        if self.tail.end == start && self.tail.packet_len == packet_len {
            self.tail.end = end;
        } else {
            self.append_group(start, end, packet_len, una);
        }
    }

    #[cold]
    #[inline(never)]
    fn append_group(&mut self, start: u64, end: u64, packet_len: u64, una: u64) {
        if self.capacity == usize::MAX {
            self.initialize_capacity();
        }
        self.discard_acked_groups(una);
        if self.len == self.capacity {
            return;
        }
        if self.len != 0
            && let Some(arena) = &mut self.arena
        {
            arena.as_mut()[index(self.head, self.capacity, self.len - 1)] = self.tail.pack(una);
        }
        self.tail = PacketRun {
            start,
            end,
            packet_len,
        };
        self.len += 1;
    }

    #[inline]
    pub fn acknowledge(&mut self, una: u64) -> bool {
        self.has_retry() && self.acknowledge_retry(una)
    }

    #[cold]
    #[inline(never)]
    fn acknowledge_retry(&mut self, una: u64) -> bool {
        self.discard_acked_groups(una);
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

    // Ordinary ACKs already advance SND.UNA. Reclaim their slots only
    // on demand for another group or a path retry.
    fn discard_acked_groups(&mut self, una: u64) {
        if self.tail.end <= una {
            self.clear_groups();
        } else if let Some(arena) = &self.arena {
            let groups = arena.as_ref();
            while self.len > 1 && PacketRun::unpack(groups[self.head]).end <= una {
                self.head = index(self.head, self.capacity, 1);
                self.len -= 1;
            }
        }
    }

    pub fn begin_retry(&mut self, una: u64, max: u64, mss: u64) {
        self.discard_acked_groups(una);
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
                    self.replace_packet(offset, group, packet, Run { start, end }, una);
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
    fn replace_packet(
        &mut self,
        offset: usize,
        group: PacketRun,
        packet: Run,
        repaired: Run,
        una: u64,
    ) {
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
        let parts = [prefix, sent, pending, suffix];
        let mut replacement = [PacketRun::EMPTY; 4];
        let mut count = 0;
        let mut at = 0;
        while at < parts.len() {
            let part = parts[at];
            if part.start < part.end {
                replacement[count] = part;
                count += 1;
            }
            at += 1;
        }
        let new_len = self.len - 1 + count;
        if new_len > self.capacity {
            return;
        }
        if let Some(arena) = &mut self.arena {
            let groups = arena.as_mut();
            let head = self.head;
            let capacity = self.capacity;
            groups[index(head, capacity, self.len - 1)] = self.tail.pack(una);
            if count == 0 {
                let mut at = offset + 1;
                while at < self.len {
                    groups[index(head, capacity, at - 1)] = groups[index(head, capacity, at)];
                    at += 1;
                }
            } else {
                let mut at = self.len;
                while at > offset + 1 {
                    at -= 1;
                    groups[index(head, capacity, at + count - 1)] =
                        groups[index(head, capacity, at)];
                }
                let mut at = 0;
                while at < count {
                    groups[index(head, capacity, offset + at)] = replacement[at].pack(una);
                    at += 1;
                }
            }
            if new_len == 0 {
                self.clear_groups();
            } else {
                self.len = new_len;
                self.tail = PacketRun::unpack(groups[index(head, capacity, new_len - 1)]);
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
            flight.record(start, start + 1000, 100);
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

    #[test]
    fn spilling_a_long_run_keeps_its_partially_acked_packet() {
        let mut flight = Flight::new(Some([Run::EMPTY; 2]));
        let start = 1 << 32;
        let end = start + (1 << 33);
        flight.record(start, start + 1024, start);
        flight.tail.end = end;
        let una = end - 2000;
        flight.record(end, end + 1024, una);
        flight.record(end + 1024, end + 2048 + 1024, una);

        flight.begin_retry(una, end + 2048 + 1024, 512);
        assert_eq!(
            flight.oversized(una, una, 512),
            Some(Run {
                start: una,
                end: end - 1024,
            })
        );
        assert_eq!(flight.group(1).start, end + 1024);
    }

    #[test]
    fn appending_to_a_full_table_reuses_acked_storage() {
        let mut flight = Flight::new(Some([Run::EMPTY; 2]));
        flight.record(100, 800, 100);
        flight.record(800, 1700, 100);

        assert!(!flight.acknowledge(800));
        flight.record(1700, 2700, 800);
        flight.begin_retry(800, 2700, 512);
        assert_eq!(
            flight.oversized(800, 800, 512),
            Some(Run {
                start: 800,
                end: 1700
            })
        );
        assert_eq!(
            flight.oversized(1700, 800, 512),
            Some(Run {
                start: 1700,
                end: 2700
            })
        );
    }
}
