//! Packet boundaries for selective retransmission after a path MTU decrease.

use crate::Run;
use crate::seq::{max64, min64};

// IPv4 can lose two fixed headers and timestamps from its minimum forwarding
// MTU. Packets at or below this length fit every supported ICMP estimate.
pub const SMALLEST_MSS: u64 = crate::icmp::MTU_MIN_V4 as u64
    - 20
    - fictionet_proto_tcp::segment::FIXED_LEN as u64
    - crate::arrive::TIMESTAMPS_LEN;

/// The least send MSS that a path MTU notice leaves, with timestamps. A packet
/// of at most this length is never sent again for a smaller path.
const SMALLEST_PATH_MSS: u64 = crate::icmp::floored_path_mss(0) - crate::arrive::TIMESTAMPS_LEN;

/// The most groups that one segment adds: a resend that cuts a packet out of a
/// group leaves up to four more, and new text behind it is another.
const MOST_ADDED: usize = 5;

/// The send time of a packet of which an octet went more than once: Karn's
/// algorithm takes no round trip from it (RFC 6298 section 3).
pub const RESENT: u64 = u64::MAX;

/// Adjacent packets of one length, sent in the same millisecond.
#[derive(Clone, Copy)]
struct PacketRun {
    start: u64,
    end: u64,
    packet_len: u64,
    sent_at: u64,
}

impl PacketRun {
    const EMPTY: Self = Self {
        start: 0,
        end: 0,
        packet_len: 0,
        sent_at: RESENT,
    };

    /// What a retransmission leaves of a packet, or the packet it sends.
    const fn single(start: u64, end: u64) -> Self {
        let packet_len = end - start;
        if packet_len <= SMALLEST_MSS {
            return Self::EMPTY;
        }
        Self {
            start,
            end,
            packet_len,
            sent_at: RESENT,
        }
    }

    const fn packet(self, position: u64) -> Run {
        let start =
            self.start + position.saturating_sub(self.start) / self.packet_len * self.packet_len;
        Run {
            start,
            end: start + self.packet_len,
        }
    }
}

/// The group at `place`. A group takes two of the caller's runs: its range,
/// then its packet length and its send time.
const fn load(groups: &[Run], place: usize) -> PacketRun {
    let range = groups[2 * place];
    let packets = groups[2 * place + 1];
    PacketRun {
        start: range.start,
        end: range.end,
        packet_len: packets.start,
        sent_at: packets.end,
    }
}

const fn store(groups: &mut [Run], place: usize, group: PacketRun) {
    groups[2 * place] = Run {
        start: group.start,
        end: group.end,
    };
    groups[2 * place + 1] = Run {
        start: group.packet_len,
        end: group.sent_at,
    };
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
    fin_packet_len: u64,
    fin_resent: bool,
    retry_fin: bool,
}

impl<E: Clone> Clone for Flight<E> {
    fn clone(&self) -> Self {
        Self {
            arena: match &self.arena {
                Some(arena) => Some(arena.clone()),
                None => None,
            },
            capacity: self.capacity,
            head: self.head,
            len: self.len,
            tail: self.tail,
            retry_at: self.retry_at,
            retry_end: self.retry_end,
            pending_packet_end: self.pending_packet_end,
            fin_packet_len: self.fin_packet_len,
            fin_resent: self.fin_resent,
            retry_fin: self.retry_fin,
        }
    }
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
            fin_packet_len: 0,
            fin_resent: false,
            retry_fin: false,
        }
    }

    pub const fn clear(&mut self) {
        self.capacity = if self.arena.is_some() { usize::MAX } else { 0 };
        self.head = 0;
        self.clear_groups();
        self.cancel_retry();
        self.fin_packet_len = 0;
        self.fin_resent = false;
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

    /// Compares the last FIN packet against the path MTU less the IP header
    /// and fixed TCP header. TCP options count against the remaining room.
    pub const fn fin_needs_repair(&self, path_mss: u64) -> bool {
        self.fin_packet_len
            .saturating_sub(fictionet_proto_tcp::segment::FIXED_LEN as u64)
            > path_mss
    }

    /// Whether the next segment may need a place that the table does not have.
    #[inline]
    pub const fn is_short(&self) -> bool {
        self.capacity - self.len < MOST_ADDED
    }

    pub const fn retries_fin(&self) -> bool {
        self.retry_fin
    }

    pub const fn cancel_retry(&mut self) {
        self.retry_end = 0;
        self.pending_packet_end = 0;
        self.retry_fin = false;
    }
}

const fn index(head: usize, capacity: usize, offset: usize) -> usize {
    let room = capacity - head;
    if offset < room {
        head + offset
    } else {
        offset - room
    }
}

const fn count_non_empty(parts: &[PacketRun]) -> usize {
    let mut count = 0;
    let mut i = 0;
    while i < parts.len() {
        if parts[i].start < parts[i].end {
            count += 1;
        }
        i += 1;
    }
    count
}

const fn shift_groups(
    groups: &mut [Run],
    head: usize,
    capacity: usize,
    len: usize,
    after: usize,
    count: usize,
    removed: usize,
) {
    if count < removed {
        let shift = removed - count;
        let mut at = after;
        while at < len {
            let group = load(groups, index(head, capacity, at));
            store(groups, index(head, capacity, at - shift), group);
            at += 1;
        }
    } else if count > removed {
        let shift = count - removed;
        let mut at = len;
        while at > after {
            at -= 1;
            let group = load(groups, index(head, capacity, at));
            store(groups, index(head, capacity, at + shift), group);
        }
    }
}

const fn write_parts(
    groups: &mut [Run],
    head: usize,
    capacity: usize,
    first: usize,
    parts: &[PacketRun],
) {
    let mut at = first;
    let mut j = 0;
    while j < parts.len() {
        let part = parts[j];
        if part.start < part.end {
            store(groups, index(head, capacity, at), part);
            at += 1;
        }
        j += 1;
    }
}

impl<E: AsRef<[Run]> + AsMut<[Run]>> Flight<E> {
    #[cold]
    #[inline(never)]
    fn initialize_capacity(&mut self) {
        if let Some(arena) = &self.arena {
            self.capacity = arena.as_ref().len() / 2;
        }
    }

    /// The runs to ask for when the table is short: twice what it has, and at
    /// most `most`. `None` when it has so many.
    pub const fn more_runs(&self, most: usize) -> Option<usize> {
        let held = self.capacity;
        if held >= most / 2 {
            None
        } else if held > most / 4 {
            Some(most)
        } else {
            Some(4 * held)
        }
    }

    /// Moves the table to `larger`, with every group, and drops the arena it had.
    /// An arena that has no more places is dropped instead.
    #[cold]
    #[inline(never)]
    pub fn move_to(&mut self, larger: E) {
        let mut larger = larger;
        let capacity = larger.as_ref().len() / 2;
        if capacity <= self.capacity {
            return;
        }
        if let Some(arena) = &self.arena {
            let groups = arena.as_ref();
            let places = larger.as_mut();
            let mut at = 0;
            while at < self.len {
                let group = load(groups, index(self.head, self.capacity, at));
                store(places, at, group);
                at += 1;
            }
            self.arena = Some(larger);
            self.head = 0;
            self.capacity = capacity;
        }
    }

    pub fn record_fin(&mut self, packet_len: u64, repaired: bool, resent: bool) {
        if self.capacity == usize::MAX {
            self.initialize_capacity();
        }
        if self.capacity != 0 {
            self.fin_packet_len = packet_len;
            self.fin_resent = resent;
            if repaired {
                self.cancel_retry();
            } else {
                self.retry_fin = false;
            }
        }
    }

    /// Keeps the octets `start..end`, sent at `sent_at` in one packet.
    #[inline]
    pub fn record(&mut self, start: u64, end: u64, una: u64, sent_at: u64) {
        let packet = PacketRun {
            start,
            end,
            packet_len: end - start,
            sent_at,
        };
        if self.tail.end == start
            && self.tail.packet_len == packet.packet_len
            && self.tail.sent_at == sent_at
        {
            self.tail.end = end;
        } else {
            self.append_group(packet, una);
        }
    }

    /// In a full table, a packet that a smaller path MTU can make too large
    /// takes the place of one that always fits: of one that fits every path, or
    /// else of one that fits every path a notice tells of.
    #[cold]
    #[inline(never)]
    fn append_group(&mut self, packet: PacketRun, una: u64) {
        if self.capacity == usize::MAX {
            self.initialize_capacity();
        }
        self.discard_acked_groups(una);
        if (self.len == self.capacity) & (self.capacity != 0) & (packet.packet_len > SMALLEST_MSS) {
            self.drop_small(1, self.len, self.len, SMALLEST_MSS);
        }
        if (self.len == self.capacity)
            & (self.capacity != 0)
            & (packet.packet_len > SMALLEST_PATH_MSS)
        {
            self.drop_small(1, self.len, self.len, SMALLEST_PATH_MSS);
        }
        if self.len == self.capacity {
            return;
        }
        if self.len != 0
            && let Some(arena) = &mut self.arena
        {
            let last = index(self.head, self.capacity, self.len - 1);
            store(arena.as_mut(), last, self.tail);
        }
        self.tail = packet;
        self.len += 1;
    }

    /// Drops the oldest `count` groups of packets of at most `small` octets, or all
    /// there are, outside the groups `first..after` and but for the suffix a
    /// path retry still has to send. Answers how many of them were before
    /// `first`.
    fn drop_small(&mut self, count: usize, first: usize, after: usize, small: u64) -> usize {
        let mut kept = 0;
        let mut before = 0;
        if let Some(arena) = &mut self.arena {
            let groups = arena.as_mut();
            store(
                groups,
                index(self.head, self.capacity, self.len - 1),
                self.tail,
            );
            let mut at = 0;
            while at < self.len {
                let group = load(groups, index(self.head, self.capacity, at));
                let outside = (at < first) | (after <= at);
                let fits = (group.packet_len <= small) & (group.end != self.pending_packet_end);
                if (at - kept < count) & outside & fits {
                    if at < first {
                        before += 1;
                    }
                } else {
                    store(groups, index(self.head, self.capacity, kept), group);
                    self.tail = group;
                    kept += 1;
                }
                at += 1;
            }
        }
        self.len = kept;
        before
    }

    #[inline]
    pub fn acknowledge(&mut self, una: u64) -> bool {
        self.has_retry() && self.acknowledge_retry(una)
    }

    #[cold]
    #[inline(never)]
    fn acknowledge_retry(&mut self, una: u64) -> bool {
        self.discard_acked_groups(una);
        if (self.len == 0 && !self.retry_fin) || una >= self.retry_end {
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
            while self.len > 1 && load(groups, self.head).end <= una {
                self.head = index(self.head, self.capacity, 1);
                self.len -= 1;
            }
        }
    }

    pub fn begin_retry(&mut self, una: u64, max: u64, mss: u64, retry_fin: bool) {
        self.discard_acked_groups(una);
        self.retry_at = una;
        self.retry_end = max;
        self.retry_fin = retry_fin;
        if !retry_fin && self.oversized(una, una, mss).is_none() {
            self.cancel_retry();
        }
    }

    fn group(&self, offset: usize) -> PacketRun {
        if offset + 1 == self.len {
            self.tail
        } else if let Some(arena) = &self.arena {
            load(arena.as_ref(), index(self.head, self.capacity, offset))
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

    /// Whether the groups from `offset` on hold every octet of `at..end`, each
    /// sent once.
    fn went_once(&self, offset: usize, at: u64, end: u64) -> bool {
        let mut offset = offset;
        let mut at = at;
        while at < end {
            if offset >= self.len {
                return false;
            }
            let group = self.group(offset);
            if (group.start > at) | (group.sent_at == RESENT) {
                return false;
            }
            at = group.end;
            offset += 1;
        }
        true
    }

    /// When the first packet of text that an ACK from `una` to `ack`
    /// acknowledges whole was sent, or [`RESENT`] if the table does not hold
    /// every octet of text that the ACK covers or one of them went more than
    /// once. The FIN takes the octet at `fin_at`: it may have gone with the
    /// last text, so an ACK of all the text takes no time once the FIN went
    /// again. Linux too takes no round trip from an ACK that also covers an
    /// octet sent again (`tcp_clean_rtx_queue`).
    ///
    /// `RESENT` does not mean that a segment went more than once: a full
    /// table lets small packets go, and an octet it does not hold may have
    /// been sent once.
    pub fn sent_once(&self, una: u64, ack: u64, fin_at: u64) -> u64 {
        let end = min64(ack, fin_at);
        if una >= end || (ack >= fin_at && self.fin_resent) {
            return RESENT;
        }
        let first = self.first_after(una);
        if !self.went_once(first, una, end) {
            return RESENT;
        }
        let group = self.group(first);
        if group.packet(una).end <= end {
            group.sent_at
        } else {
            RESENT
        }
    }

    pub fn oversized(&self, from: u64, una: u64, mss: u64) -> Option<Run> {
        let cursor = max64(from, una);
        let mut offset = self.first_after(cursor);
        while offset < self.len {
            let group = self.group(offset);
            let packet = group.packet(cursor);
            let end = min64(packet.end, self.retry_end);
            let start = max64(packet.start, una);
            if end <= cursor || end <= start {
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
                let next_end = min64(
                    min64(packet.end + group.packet_len, group.end),
                    self.retry_end,
                );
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
                self.replace_packet(offset, group, packet, Run { start, end }, una);
            }
        }
        if !self.retry_fin && self.oversized(end, una, mss).is_none() {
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
        let kept_start = max64(packet.start, una);
        let prefix_tail = if repaired.start > kept_start {
            PacketRun::single(kept_start, repaired.start)
        } else {
            PacketRun::EMPTY
        };
        let sent = PacketRun::single(repaired.start, repaired.end);
        let pending = PacketRun {
            start: repaired.end,
            end: packet.end,
            packet_len: packet.end - repaired.end,
            sent_at: RESENT,
        };
        let suffix = PacketRun {
            start: packet.end,
            ..group
        };
        self.replace_groups(
            offset,
            offset + 1,
            &[prefix, prefix_tail, sent, pending, suffix],
        );
    }

    /// Replace the original packet boundaries across a timer resend. The
    /// retransmission may cover several original packets or cut through
    /// one, because the retransmission's window and MSS can differ.
    pub fn retransmitted(&mut self, start: u64, end: u64, una: u64) {
        if end <= start {
            return;
        }
        if self.capacity == usize::MAX {
            self.initialize_capacity();
        }
        if self.capacity == 0 {
            self.clear_groups();
            self.cancel_retry();
            return;
        }
        self.discard_acked_groups(una);
        let first = self.first_after(start);
        let last = self.first_after(end - 1);
        let mut after = last;
        let sent = PacketRun::single(start, end);
        let mut prefix = PacketRun::EMPTY;
        let mut prefix_tail = PacketRun::EMPTY;
        let mut suffix = PacketRun::EMPTY;
        let mut suffix_head = PacketRun::EMPTY;
        if first < self.len {
            let group = self.group(first);
            if group.start < start {
                let packet = group.packet(start);
                prefix = PacketRun {
                    end: packet.start,
                    ..group
                };
                prefix_tail = PacketRun::single(packet.start, start);
            }
        }
        if last < self.len {
            let group = self.group(last);
            if group.start < end {
                let packet = group.packet(end - 1);
                suffix_head = PacketRun::single(end, packet.end);
                suffix = PacketRun {
                    start: packet.end,
                    ..group
                };
                after += 1;
            }
        }
        if self.pending_packet_end != 0
            && start < self.pending_packet_end
            && end >= self.pending_packet_end
        {
            self.pending_packet_end = 0;
        }
        // What went again now does not go once more for the path.
        if start <= self.retry_at {
            self.retry_at = max64(self.retry_at, end);
        }
        self.replace_groups(
            first,
            after,
            &[prefix, prefix_tail, sent, suffix_head, suffix],
        );
    }

    fn replace_groups(&mut self, first: usize, after: usize, parts: &[PacketRun]) {
        let count = count_non_empty(parts);
        let removed = after - first;
        let mut first = first;
        if self.len - removed + count > self.capacity {
            let excess = self.len - removed + count - self.capacity;
            first -= self.drop_small(excess, first, after, SMALLEST_MSS);
        }
        if self.len - removed + count > self.capacity {
            let excess = self.len - removed + count - self.capacity;
            first -= self.drop_small(excess, first, first + removed, SMALLEST_PATH_MSS);
        }
        let after = first + removed;
        let base = self.len - removed;
        if count > self.capacity - base {
            self.clear_groups();
            self.cancel_retry();
            return;
        }
        let new_len = base + count;
        if let Some(arena) = &mut self.arena {
            let groups = arena.as_mut();
            let head = self.head;
            let capacity = self.capacity;
            if self.len != 0 {
                store(groups, index(head, capacity, self.len - 1), self.tail);
            }
            shift_groups(groups, head, capacity, self.len, after, count, removed);
            write_parts(groups, head, capacity, first, parts);
            if new_len == 0 {
                self.clear_groups();
            } else {
                self.len = new_len;
                self.tail = load(groups, index(head, capacity, new_len - 1));
            }
        }
    }
}

/// Runs for the packets in flight from a send buffer of `bytes` octets.
///
/// A packet takes two runs, 32 octets, and there are places for each packet of
/// more than `SMALLEST_MSS` octets that the buffer can hold, for a partially
/// acknowledged first packet and for a pending retransmission suffix: about
/// two octets for each octet of the buffer. More packets than that can be out
/// only when some are smaller; the round trip of one without a place is not
/// measured after a retransmission.
#[must_use]
pub const fn flight_runs_for(bytes: usize) -> usize {
    2 * (bytes / (SMALLEST_MSS as usize + 1) + 2)
}

/// Runs for a table that grows, for a send buffer of `bytes` octets.
///
/// There are places for each packet that a notice of a smaller path MTU can make
/// too large, for a partially acknowledged first packet, for a pending
/// retransmission suffix and for what a resend cuts: about a sixteenth of an octet
/// for each octet of the buffer, and never more than [`flight_runs_for`].
#[must_use]
pub const fn first_flight_runs_for(bytes: usize) -> usize {
    let first = 2 * (bytes / (SMALLEST_PATH_MSS as usize + 1) + 2 + MOST_ADDED);
    let most = flight_runs_for(bytes);
    if first < most { first } else { most }
}

#[cfg(test)]
impl<E: AsRef<[Run]> + AsMut<[Run]>> Flight<E> {
    /// What the host invariant states of a seated row's table (Lean
    /// `PlanningFlightWf`, and the log-free clauses of `RowPathRetry`), in
    /// every state: capacity and ring indexes, group bounds and order, the
    /// retry cursor, FIN storage, an empty table before the SYN, and the
    /// pending mark.
    pub(crate) fn assert_host_invariant(&self, iss: u64, una: u64, max: u64, text_end: u64) {
        match &self.arena {
            None => assert!(self.capacity == 0 && self.head == 0 && self.len == 0),
            Some(arena) => {
                let lazy = self.capacity == usize::MAX && self.head == 0 && self.len == 0;
                let real = self.capacity == arena.as_ref().len() / 2
                    && (self.capacity != 0 || (self.head == 0 && self.len == 0))
                    && (self.capacity == 0
                        || (self.head < self.capacity && self.len <= self.capacity));
                assert!(lazy || real, "flight capacity");
            }
        }
        assert!(
            self.len != 0 || self.tail.packet_len == 0,
            "empty table with a tail"
        );
        let mut previous_end = 0;
        for offset in 0..self.len {
            let group = self.group(offset);
            assert!(0 < group.packet_len && group.packet_len <= 1_073_741_826);
            assert!(group.start < group.end, "empty group");
            assert!(iss < group.start, "group at or below the ISS");
            assert!(
                (group.end - group.start).is_multiple_of(group.packet_len),
                "ragged group"
            );
            assert!(group.end <= max, "group past SND.MAX");
            assert!(group.end <= text_end, "group past the queued text");
            assert!(previous_end <= group.start, "groups out of order");
            previous_end = group.end;
            let pending = self.pending_packet_end;
            if group.start < pending && pending <= group.end {
                assert!(
                    (group.end - pending).is_multiple_of(group.packet_len),
                    "mark inside a packet"
                );
            }
        }
        assert!(self.retry_end <= max, "retry end past SND.MAX");
        assert!(
            self.retry_end == 0 || iss < una,
            "retry before the SYN is acknowledged"
        );
        if self.fin_packet_len != 0 || self.retry_fin {
            assert!(
                self.arena
                    .as_ref()
                    .is_some_and(|arena| arena.as_ref().len() > 1),
                "FIN history without storage"
            );
        }
        if max == iss {
            assert!(
                self.len == 0 && self.retry_end == 0,
                "history before the SYN"
            );
        }
        assert!(self.pending_packet_end <= max, "pending mark past SND.MAX");
        assert!(
            self.pending_packet_end == 0 || self.retry_end != 0,
            "mark without a retry"
        );
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn partial_ack_skips_the_fitting_packet_inside_a_run() {
        let mut flight = Flight::new(Some([Run::EMPTY; 16]));
        for start in [100, 1100, 2100] {
            flight.record(start, start + 1000, 100, 0);
        }
        assert_eq!(flight.len, 1);

        flight.acknowledge(700);
        flight.begin_retry(700, 3100, 512, false);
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

        flight.begin_retry(700, 3100, 500, false);
        assert_eq!(
            flight.oversized(700, 700, 500),
            Some(Run {
                start: 1100,
                end: 1612
            })
        );
    }

    #[test]
    fn timer_resend_replaces_boundaries_and_keeps_the_neighboring_octets() {
        let mut flight = Flight::new(Some([Run::EMPTY; 8]));
        flight.record(100, 1600, 100, 0);
        flight.record(1600, 3100, 100, 0);
        flight.record(3100, 4100, 100, 0);

        flight.retransmitted(1000, 2400, 100);
        flight.begin_retry(100, 4100, 512, false);
        for (start, end) in [(100, 1000), (1000, 2400), (2400, 3100), (3100, 4100)] {
            assert_eq!(flight.oversized(start, 100, 512), Some(Run { start, end }));
        }
    }

    #[test]
    fn spilling_a_long_run_keeps_its_partially_acked_packet() {
        let mut flight = Flight::new(Some([Run::EMPTY; 4]));
        let start = 1 << 32;
        let end = start + (1 << 33);
        flight.record(start, start + 1024, start, 0);
        flight.tail.end = end;
        let una = end - 2000;
        flight.record(end, end + 1024, una, 0);
        flight.record(end + 1024, end + 2048 + 1024, una, 0);

        flight.begin_retry(una, end + 2048 + 1024, 512, false);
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
    fn a_whole_packet_resent_in_a_path_retry_gives_no_send_time() {
        let mut flight = Flight::new(Some([Run::EMPTY; 8]));
        flight.record(100, 1500, 100, 7);
        flight.record(1500, 2900, 100, 7);
        assert_eq!(flight.sent_once(100, 1500, u64::MAX), 7);

        flight.begin_retry(100, 2900, 560, false);
        flight.repaired(100, 100, 1500, 560);
        assert_eq!(flight.sent_once(100, 1500, u64::MAX), RESENT);
        assert_eq!(flight.sent_once(1500, 2900, u64::MAX), 7);
    }

    #[test]
    fn text_gives_no_send_time_once_its_fin_was_resent() {
        let mut flight = Flight::new(Some([Run::EMPTY; 8]));
        flight.record_fin(1440, false, false);
        flight.record(100, 1500, 100, 7);
        assert_eq!(flight.sent_once(100, 1500, 1500), 7);
        assert_eq!(flight.sent_once(100, 1501, 1500), 7);

        flight.record_fin(40, false, true);
        assert_eq!(flight.sent_once(100, 1500, 1500), RESENT);
        assert_eq!(flight.sent_once(100, 1501, 1500), RESENT);
    }

    #[test]
    fn a_fin_gives_no_send_time_once_the_text_it_went_with_was_resent() {
        let mut flight = Flight::new(Some([Run::EMPTY; 8]));
        flight.record_fin(1440, false, false);
        flight.record(100, 1500, 100, 7);
        flight.retransmitted(100, 800, 100);
        flight.acknowledge(1500);
        assert_eq!(flight.sent_once(1500, 1501, 1500), RESENT);
    }

    #[test]
    fn a_full_table_gives_no_send_time_for_the_small_packet_it_has_no_place_for() {
        let mut flight = Flight::new(Some([Run::EMPTY; 6]));
        flight.record(100, 101, 100, 1);
        flight.record(101, 103, 100, 2);
        flight.record(103, 106, 100, 3);
        flight.record(106, 110, 100, 4);
        assert_eq!(flight.sent_once(100, 101, u64::MAX), 1);
        assert_eq!(flight.sent_once(101, 103, u64::MAX), 2);
        assert_eq!(flight.sent_once(103, 106, u64::MAX), 3);
        assert_eq!(flight.sent_once(106, 110, u64::MAX), RESENT);
    }

    #[test]
    fn an_ack_that_also_covers_a_resent_packet_takes_no_send_time() {
        let mut flight = Flight::new(Some([Run::EMPTY; 8]));
        flight.record(100, 1500, 100, 7);
        flight.record(1500, 2900, 100, 8);
        flight.retransmitted(1500, 2900, 100);
        assert_eq!(flight.sent_once(100, 1500, u64::MAX), 7);
        assert_eq!(flight.sent_once(100, 2900, u64::MAX), RESENT);
    }

    #[test]
    fn an_ack_that_ends_inside_a_packet_takes_no_send_time() {
        let mut flight = Flight::new(Some([Run::EMPTY; 8]));
        flight.record(100, 1500, 100, 7);
        assert_eq!(flight.sent_once(100, 1000, u64::MAX), RESENT);
        assert_eq!(flight.sent_once(100, 1500, u64::MAX), 7);
    }

    #[test]
    fn appending_to_a_full_table_reuses_acked_storage() {
        let mut flight = Flight::new(Some([Run::EMPTY; 4]));
        flight.record(100, 800, 100, 0);
        flight.record(800, 1700, 100, 0);

        assert!(!flight.acknowledge(800));
        flight.record(1700, 2700, 800, 0);
        flight.begin_retry(800, 2700, 512, false);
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

    #[test]
    fn repaired_after_sack_hole_preserves_both_sides_and_updates_repaired_size() {
        let mut flight = Flight::new(Some([Run::EMPTY; 16]));
        flight.record(100, 1500, 100, 0);
        flight.record(1500, 2900, 100, 0);
        assert_eq!(flight.len, 1);

        flight.begin_retry(100, 2900, 600, false);
        // Simulate [100, 500) SACKed so repair starts at 500 inside [100, 1500).
        flight.repaired(100, 500, 1100, 600);
        assert_eq!(
            flight.oversized(1100, 100, 600),
            Some(Run {
                start: 1100,
                end: 1500,
            })
        );
        flight.repaired(100, 1100, 1500, 600);

        // A second reduction to 700 must not re-flag [500, 1100) (600 bytes) or
        // [1100, 1500) (400 bytes), and must still flag [1500, 2900).
        flight.begin_retry(100, 2900, 700, false);
        assert_eq!(
            flight.oversized(100, 100, 700),
            Some(Run {
                start: 1500,
                end: 2900,
            })
        );

        // A further reduction to 350 still remembers the left side [100, 500) (400 bytes).
        flight.begin_retry(100, 2900, 350, false);
        assert_eq!(
            flight.oversized(100, 100, 350),
            Some(Run {
                start: 100,
                end: 500,
            })
        );
    }

    #[test]
    fn replace_groups_overflow_discards_unusable_retry_and_keeps_recovery_safe() {
        let mut flight = Flight::new(Some([Run::EMPTY; 4]));
        flight.record(100, 1500, 100, 0);
        flight.record(1500, 2900, 100, 0);
        flight.record(2900, 3900, 100, 0);
        assert_eq!(flight.len, 2);

        flight.begin_retry(100, 3900, 560, false);
        // Splitting [100, 2900) into [100, 660), [660, 1500), [1500, 2900) needs 3 slots
        // while only 1 slot is free after removing the old group.
        flight.repaired(100, 100, 660, 560);
        assert!(!flight.has_retry());
        assert_eq!(flight.len, 0);

        // Subsequent sends record and retry cleanly without resurrecting stale entries.
        flight.record(3900, 5300, 100, 0);
        flight.begin_retry(100, 5300, 560, false);
        assert_eq!(
            flight.oversized(100, 100, 560),
            Some(Run {
                start: 3900,
                end: 5300,
            })
        );

        // Exact overflow in retransmitted also clears stale oversized groups.
        let mut flight2 = Flight::new(Some([Run::EMPTY; 4]));
        flight2.record(100, 1500, 100, 0);
        flight2.record(1500, 2900, 100, 0);
        flight2.record(2900, 3900, 100, 0);
        assert_eq!(flight2.len, 2);
        flight2.retransmitted(500, 1000, 100);
        assert!(!flight2.has_retry());
        assert_eq!(flight2.len, 0);
    }

    #[test]
    fn retransmitted_covering_pending_packet_end_clears_pending_marker() {
        let mut flight = Flight::new(Some([Run::EMPTY; 16]));
        flight.record(100, 1100, 100, 0);

        flight.begin_retry(100, 1100, 500, false);
        // Half-repair [100, 1100): [100, 600) sent, leaving [600, 1100) pending (pending_packet_end = 1100).
        flight.repaired(100, 100, 600, 500);
        assert_eq!(
            flight.oversized(600, 100, 500),
            Some(Run {
                start: 600,
                end: 1100,
            })
        );

        // An ordinary retransmission (such as fast retransmit) now sends [600, 1100) at 500 bytes.
        flight.retransmitted(600, 1100, 100);
        // [600, 1100) has already been resent fitting the reduced MSS; oversized must not flag it again.
        assert_eq!(flight.oversized(600, 100, 500), None);
    }

    struct Octets {
        base: u64,
        last_len: Vec<u64>,
        since_cut: Vec<bool>,
    }
    impl Octets {
        fn sent(&mut self, start: u64, end: u64) {
            for position in start..end {
                let at = (position - self.base) as usize;
                if at >= self.last_len.len() {
                    self.last_len.resize(at + 1, 0);
                    self.since_cut.resize(at + 1, true);
                }
                self.last_len[at] = end - start;
                self.since_cut[at] = true;
            }
        }
        fn at(&self, position: u64) -> (u64, bool) {
            let at = (position - self.base) as usize;
            (self.last_len[at], self.since_cut[at])
        }
    }
    fn check(
        flight: &Flight<Vec<Run>>,
        octets: &Octets,
        una: u64,
        max: u64,
        mss: u64,
        cut_mss: u64,
    ) {
        let mut previous_end = 0;
        for offset in 0..flight.len {
            let group = flight.group(offset);
            assert!(previous_end <= group.start && group.start < group.end);
            assert!(group.end <= max);
            previous_end = group.end;
            // The pending mark is a packet boundary of the group it lies in.
            let pending = flight.pending_packet_end;
            assert!(pending <= max, "pending mark past SND.MAX");
            if group.start < pending && pending <= group.end {
                assert!(
                    (group.end - pending).is_multiple_of(group.packet_len),
                    "pending mark inside a packet"
                );
            }
            let mut position = max64(group.start, una);
            while position < group.end {
                let (last_len, since_cut) = octets.at(position);
                assert!(
                    group.packet_len <= last_len,
                    "group longer than last packet"
                );
                let pending = flight.pending_packet_end;
                assert!(pending == 0 || flight.has_retry());
                let selectable = flight.has_retry()
                    && (mss < group.packet_len
                        || (pending != 0
                            && group.start < pending
                            && pending <= group.end
                            && position < pending));
                if selectable {
                    assert!(!since_cut, "selectable octet was sent after the cut");
                    assert!(last_len > cut_mss, "selectable octet fit the cut MSS");
                }
                position += 1;
            }
        }
    }
    // The outstanding ranges a path retry may select, in order.
    fn selectable(flight: &Flight<Vec<Run>>, una: u64, mss: u64) -> Vec<(u64, u64)> {
        let mut ranges = Vec::new();
        if !flight.has_retry() {
            return ranges;
        }
        let pending = flight.pending_packet_end;
        for offset in 0..flight.len {
            let group = flight.group(offset);
            let start = max64(group.start, una);
            let end = if mss < group.packet_len {
                group.end
            } else if pending != 0 && group.start < pending && pending <= group.end {
                pending
            } else {
                start
            };
            if start < end {
                ranges.push((start, end));
            }
        }
        ranges
    }
    // What the proofs assume of a send of `[start, end)`: no octet
    // becomes selectable, and no octet it carried stays selectable.
    fn sent_keeps(
        before: &[(u64, u64)],
        had_retry: bool,
        flight: &Flight<Vec<Run>>,
        una: u64,
        mss: u64,
        start: u64,
        end: u64,
    ) {
        assert!(!flight.has_retry() || had_retry);
        for (low, high) in selectable(flight, una, mss) {
            assert!(
                high <= start || end <= low,
                "a sent octet stayed selectable"
            );
            let mut cursor = low;
            for &(old_low, old_high) in before {
                if old_low <= cursor && cursor < old_high {
                    cursor = old_high;
                }
            }
            assert!(high <= cursor, "a send made an octet selectable");
        }
    }

    /// One random history of a flight table: the table, the send positions,
    /// the current and cut MSS, the octet record and the counts of the cases
    /// reached.
    struct History {
        flight: Flight<Vec<Run>>,
        una: u64,
        max: u64,
        mss: u64,
        cut_mss: u64,
        octets: Octets,
        repairs: u64,
        partial_repairs: u64,
        cuts_armed: u64,
        fins_recorded: u64,
    }

    impl History {
        fn groups(&self) -> Vec<(u64, u64, u64)> {
            (0..self.flight.len)
                .map(|offset| self.flight.group(offset))
                .map(|group| (group.start, group.end, group.packet_len))
                .collect()
        }

        // A FIN packet: the groups stay, the FIN repair is no longer
        // pending, and a repaired FIN ends the retry.
        fn fin(&mut self, next: &mut impl FnMut(u64) -> u64) {
            let before = selectable(&self.flight, self.una, self.mss);
            let had_retry = self.flight.has_retry();
            let groups = self.groups();
            let pending = self.flight.pending_packet_end;
            let repaired = had_retry && next(2) == 0;
            self.flight.record_fin(40 + next(self.mss), repaired, false);
            assert_eq!(groups, self.groups(), "a FIN packet changed the groups");
            assert!(!self.flight.retries_fin());
            assert!(
                self.flight.pending_packet_end == pending || self.flight.pending_packet_end == 0
            );
            if self.flight.capacity != 0 {
                assert!(!repaired || !self.flight.has_retry());
                self.fins_recorded += 1;
            } else {
                assert_eq!(self.flight.fin_packet_len, 0);
            }
            sent_keeps(
                &before,
                had_retry,
                &self.flight,
                self.una,
                self.mss,
                self.max,
                self.max,
            );
        }

        fn send(&mut self, next: &mut impl FnMut(u64) -> u64) {
            let len = if next(4) == 0 {
                1 + next(self.mss)
            } else {
                self.mss
            };
            let before = selectable(&self.flight, self.una, self.mss);
            let had_retry = self.flight.has_retry();
            if len > SMALLEST_MSS {
                self.flight.record(self.max, self.max + len, self.una, 0);
            }
            sent_keeps(
                &before,
                had_retry,
                &self.flight,
                self.una,
                self.mss,
                self.max,
                self.max + len,
            );
            self.octets.sent(self.max, self.max + len);
            self.max += len;
        }

        fn ack(&mut self, next: &mut impl FnMut(u64) -> u64) {
            if self.una < self.max {
                self.una += 1 + next(self.max - self.una);
                self.flight.acknowledge(self.una);
            }
        }

        fn cut(&mut self, next: &mut impl FnMut(u64) -> u64) {
            if self.mss > SMALLEST_MSS + 2 && self.una < self.max {
                self.mss = SMALLEST_MSS + 1 + next(self.mss - SMALLEST_MSS - 1);
                self.cut_mss = self.mss;
                self.octets.since_cut.fill(false);
                self.flight.begin_retry(self.una, self.max, self.mss, false);
                self.cuts_armed += u64::from(self.flight.has_retry());
            }
        }

        fn repair(&mut self, next: &mut impl FnMut(u64) -> u64) {
            if self.flight.has_retry()
                && let Some(packet) =
                    self.flight
                        .oversized(self.flight.retry_at(), self.una, self.mss)
            {
                let edge = packet.start + 1 + next(packet.end - packet.start);
                let end = min64(packet.end, edge);
                let text = min64(end - packet.start, self.mss);
                let start = packet.start;
                assert!(self.una <= start && start + text <= self.max);
                for position in start..start + text {
                    let (last_len, since_cut) = self.octets.at(position);
                    assert!(!since_cut, "repair resends an octet sent after the cut");
                    assert!(last_len > self.cut_mss, "repair resends a fitting packet");
                }
                let before = selectable(&self.flight, self.una, self.mss);
                self.flight
                    .repaired(self.una, start, start + text, self.mss);
                sent_keeps(
                    &before,
                    true,
                    &self.flight,
                    self.una,
                    self.mss,
                    start,
                    start + text,
                );
                self.repairs += 1;
                self.partial_repairs += u64::from(self.flight.pending_packet_end != 0);
                self.octets.sent(start, start + text);
            }
        }

        fn resend(&mut self, next: &mut impl FnMut(u64) -> u64) {
            if self.una < self.max {
                let start = self.una + next(self.max - self.una);
                let end = min64(start + 1 + next(self.mss), self.max);
                let before = selectable(&self.flight, self.una, self.mss);
                let had_retry = self.flight.has_retry();
                self.flight.retransmitted(start, end, self.una);
                sent_keeps(
                    &before,
                    had_retry,
                    &self.flight,
                    self.una,
                    self.mss,
                    start,
                    end,
                );
                self.octets.sent(start, end);
            }
        }
    }

    /// Runs random sends, ACKs, path cuts, path repairs and timer resends
    /// against a per-octet record of the last packet that carried each
    /// octet. It checks the two facts the path-retry proofs state: a stored
    /// group is never longer than the last packet of an outstanding octet
    /// in it, and an octet a path retry may select was last sent before the
    /// cut in a packet longer than the cut MSS.
    #[test]
    fn path_retry_history_matches_last_packets() {
        let mut state = 0x9e37_79b9_7f4a_7c15u64;
        let mut next = move |bound: u64| {
            state ^= state << 13;
            state ^= state >> 7;
            state ^= state << 17;
            state % bound
        };
        let (mut repairs, mut partial_repairs, mut cuts_armed, mut fins_recorded) = (0, 0, 0, 0);
        for round in 0..4000u64 {
            let capacity = [0usize, 1, 2, 3, 5, 8, 64][(round % 7) as usize];
            let arena = if capacity == 0 && round % 2 == 0 {
                None
            } else {
                Some(vec![Run::EMPTY; capacity])
            };
            let base = 100u64;
            let mss = 200 + next(1300);
            let mut history = History {
                flight: Flight::new(arena),
                una: base,
                max: base,
                mss,
                cut_mss: mss,
                octets: Octets {
                    base,
                    last_len: Vec::new(),
                    since_cut: Vec::new(),
                },
                repairs: 0,
                partial_repairs: 0,
                cuts_armed: 0,
                fins_recorded: 0,
            };
            for _ in 0..120 {
                match next(9) {
                    8 => history.fin(&mut next),
                    0..=2 => history.send(&mut next),
                    3 => history.ack(&mut next),
                    4 => history.cut(&mut next),
                    5 | 6 => history.repair(&mut next),
                    _ => history.resend(&mut next),
                }
                check(
                    &history.flight,
                    &history.octets,
                    history.una,
                    history.max,
                    history.mss,
                    history.cut_mss,
                );
            }
            repairs += history.repairs;
            partial_repairs += history.partial_repairs;
            cuts_armed += history.cuts_armed;
            fins_recorded += history.fins_recorded;
        }
        // The run must reach the cases the checks are about.
        assert!(cuts_armed > 1000 && repairs > 1000 && partial_repairs > 100);
        assert!(fins_recorded > 1000);
    }

    /// The groups of `flight` and its marks.
    fn holds(flight: &Flight<Vec<Run>>) -> (Vec<[u64; 4]>, [u64; 6]) {
        let groups = (0..flight.len).map(|at| flight.group(at));
        let marks = [
            flight.retry_at,
            flight.retry_end,
            flight.pending_packet_end,
            flight.fin_packet_len,
            u64::from(flight.fin_resent),
            u64::from(flight.retry_fin),
        ];
        let numbers = |g: PacketRun| [g.start, g.end, g.packet_len, g.sent_at];
        (groups.map(numbers).collect(), marks)
    }

    /// A table that grows, one of the full size and one whose growth is always
    /// refused, for a send buffer of `bytes` octets.
    struct Tables {
        flights: [Flight<Vec<Run>>; 3],
        bytes: usize,
        una: u64,
        max: u64,
        mss: u64,
        grown: u64,
        repairs: u64,
        /// Repairs that left the third table with fewer packets than the others.
        fewer: u64,
    }

    impl Tables {
        fn new(bytes: usize, mss: u64) -> Self {
            let [first, full] = [first_flight_runs_for(bytes), flight_runs_for(bytes)];
            Self {
                flights: [first, full, first].map(|runs| Flight::new(Some(vec![Run::EMPTY; runs]))),
                bytes,
                una: 100,
                max: 100,
                mss,
                grown: 0,
                repairs: 0,
                fewer: 0,
            }
        }

        /// Asks for more places as the row does after a segment.
        fn grow(&mut self) {
            let flight = &mut self.flights[0];
            if flight.is_short()
                && let Some(runs) = flight.more_runs(flight_runs_for(self.bytes))
            {
                let had = holds(flight);
                flight.move_to(vec![Run::EMPTY; runs]);
                *flight = flight.clone();
                assert_eq!(holds(flight), had, "a larger table has every packet");
                self.grown += 1;
            }
        }

        fn send(&mut self, len: u64, now: u64) {
            self.grow();
            for f in &mut self.flights {
                f.record(self.max, self.max + len, self.una, now);
            }
            self.max += len;
        }

        fn resend(&mut self, start: u64, end: u64) {
            self.grow();
            for f in &mut self.flights {
                f.retransmitted(start, end, self.una);
            }
        }

        /// A notice of a smaller path.
        fn cut(&mut self, mss: u64) {
            self.mss = mss;
            for f in &mut self.flights {
                f.begin_retry(self.una, self.max, mss, false);
            }
        }

        /// The next packet that the path has no room for.
        fn oversized(&self, table: usize) -> Option<Run> {
            let f = &self.flights[table];
            f.has_retry()
                .then(|| f.oversized(f.retry_at(), self.una, self.mss))
                .flatten()
        }

        fn repair(&mut self, next: &mut impl FnMut(u64) -> u64) {
            let packet = self.oversized(1);
            assert_eq!(self.oversized(2), packet, "without growth, the same repair");
            let Some(packet) = packet else {
                return;
            };
            self.grow();
            let text = min64(1 + next(packet.end - packet.start), self.mss);
            for f in &mut self.flights {
                f.repaired(self.una, packet.start, packet.start + text, self.mss);
            }
            self.repairs += 1;
            self.fewer += u64::from(self.flights[2].len < self.flights[1].len);
        }

        fn step(&mut self, next: &mut impl FnMut(u64) -> u64, now: u64, small: u64) {
            let room = self.bytes as u64 - (self.max - self.una);
            let out = self.max - self.una;
            match next(10) {
                0..=5 if room > 0 => {
                    let most = if next(3) < small { 40 } else { self.mss };
                    self.send(min64(1 + next(min64(most, self.mss)), room), now);
                }
                6 if out > 0 => {
                    self.una += 1 + next(out);
                    for f in &mut self.flights {
                        f.acknowledge(self.una);
                    }
                }
                7 if out > 0 && self.mss > SMALLEST_PATH_MSS => {
                    self.cut(SMALLEST_PATH_MSS + next(self.mss - SMALLEST_PATH_MSS));
                }
                8 if out > 0 && next(4) == 0 => {
                    let start = self.una + next(out);
                    self.resend(start, min64(start + 1 + next(self.mss), self.max));
                }
                _ => self.repair(next),
            }
        }
    }

    /// Without growth, a table at its first size keeps the packets that the path
    /// has no room for, also when it holds a partially acknowledged packet and the
    /// rest of one that was sent again in part, and a resend cuts a group into
    /// five.
    #[test]
    fn the_first_size_has_places_for_what_a_resend_cuts() {
        let mut flight = Flight::new(Some(vec![Run::EMPTY; first_flight_runs_for(1157)]));
        for (start, end) in [(100, 700), (700, 1201), (1201, 1702)] {
            flight.record(start, end, 100, 1);
        }
        for start in [1702, 1753, 1804] {
            flight.record(start, start + 51, 699, 2);
        }
        flight.begin_retry(699, 1855, 500, false);
        flight.repaired(699, 700, 1200, 500);
        flight.retransmitted(1770, 1787, 699);
        for (start, end) in [(1200, 1201), (1201, 1702)] {
            assert_eq!(flight.oversized(start, 699, 500), Some(Run { start, end }));
        }
    }

    /// Random sends, ACKs, path cuts, repairs and timer resends. After every step
    /// the table that grows holds what the one of the full size does and gives the
    /// same send times. The table that never grows still repairs what they do.
    #[test]
    fn a_table_that_grows_holds_what_the_largest_one_does() {
        let mut state = 0x2545_f491_4f6c_dd1du64;
        let mut next = move |bound: u64| {
            state ^= state << 13;
            state ^= state >> 7;
            state ^= state << 17;
            state % bound
        };
        let (mut grown, mut repairs, mut fewer) = (0, 0, 0);
        for round in 0..3000 {
            let bytes = 40 + next([100, 2000, 20_000][round % 3]) as usize;
            let small = next(3);
            let mut tables = Tables::new(bytes, [30, 600, 1460][round / 3 % 3]);
            let mut now = 0;
            for _ in 0..400 {
                now += next(2);
                tables.step(&mut next, now, small);
                assert_eq!(holds(&tables.flights[0]), holds(&tables.flights[1]));
                let ack = tables.una + next(tables.max - tables.una + 1);
                let times =
                    [0, 1].map(|at| tables.flights[at].sent_once(tables.una, ack, u64::MAX));
                assert_eq!(times[0], times[1]);
            }
            grown += tables.grown;
            repairs += tables.repairs;
            fewer += tables.fewer;
        }
        assert!(
            grown > 1000 && repairs > 1000 && fewer > 100,
            "{grown} {repairs} {fewer}"
        );
    }
}
