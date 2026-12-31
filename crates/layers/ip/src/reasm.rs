//! Reassembly into the caller's memory (RFC 791 section 3.2, RFC 815, RFC
//! 1122 section 3.3.2, RFC 8200 section 4.5, RFC 5722).
//!
//! The memory is cut into [`SLOTS`] slots, one datagram each. A slot holds
//! the headers of the fragment at offset zero, laid against the data so
//! that the reassembled datagram is one run of octets, then the data at
//! the offsets the fragments name, then one octet per eight of data
//! saying whether a fragment brought them (RFC 791 section 3.2's
//! fragment block bit table, RCVBT). A datagram is complete when its total
//! length is known (a fragment with More Fragments clear came), its
//! headers came, and every block up to the end did.

use fictionet_core::sat_mul_usize;
use fictionet_interface_packets::LinkCast;

use crate::memory::{Layout, Memory};

/// How many datagrams are reassembled at once by default
/// (`Limits::slots`).
pub const SLOTS: usize = 4;
/// The most octets of headers a slot keeps in front of the data: an IPv4
/// header (at most sixty) or an IPv6 packet's Per-Fragment headers.
pub const HEAD: usize = 128;
/// The most octets of data a slot holds, whatever the memory: the 65,535
/// of the longest IPv6 payload (RFC 8200 section 3) in whole blocks of
/// eight. A datagram that completes longer than its length field can say
/// is dropped then.
pub const DATA_MAX: usize = 65_536;
/// The end of a datagram whose last fragment has not come.
const UNKNOWN: usize = usize::MAX;

/// The octets one slot takes for `data_max` octets of data: the headers,
/// the data, and an octet for each eight; `usize::MAX` when they do not
/// fit a `usize`.
#[must_use]
pub const fn slot_bytes(data_max: usize) -> usize {
    HEAD.saturating_add(data_max)
        .saturating_add(data_max.div_ceil(8))
}

/// The memory to reassemble datagrams of up to `data_max` octets of data.
///
/// It holds [`SLOTS`] at once (`layout` gives it for any number) and one packet
/// that stays inside the host; `usize::MAX` when it does not fit a `usize`.
#[must_use]
pub const fn reassembly_bytes(data_max: usize) -> usize {
    sat_mul_usize(SLOTS + 1, slot_bytes(data_max))
}

/// Where a slot stands.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Phase {
    /// Holds nothing.
    Free,
    /// Fragments are coming.
    Gathering,
    /// Given up (an IPv6 overlap): the fragments of its key are dropped
    /// until the deadline (RFC 5722 section 4: "discard the entire
    /// datagram (and any constituent fragments, including those not yet
    /// received)").
    Abandoned,
    /// Complete, and handed up.
    Held,
}

/// The IP version of a datagram in reassembly.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Version {
    /// IPv4.
    V4,
    /// IPv6.
    V6,
}

/// What fragments of one datagram share.
///
/// RFC 791 section 3.2: "source, destination, protocol, and
/// identification"; RFC 8200 section 4.5: "the same Source Address,
/// Destination Address, and Fragment Identification".
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(C)]
pub struct Key {
    /// The source address.
    pub source: u128,
    /// The destination address.
    pub destination: u128,
    /// The Identification.
    pub id: u32,
    /// The IP version.
    pub version: Version,
    /// The protocol (IPv4); zero for IPv6.
    pub protocol: u8,
}

/// One datagram in reassembly.
#[derive(Clone, Copy, Debug)]
#[repr(C)]
pub struct Slot {
    /// Where it stands.
    pub phase: Phase,
    /// Its fragments' key.
    pub key: Key,
    /// When it is given up: its first fragment's arrival and the timeout,
    /// at most `u64::MAX`; for the wake only (`expired` reads `first`).
    pub deadline: u64,
    /// When its first fragment arrived.
    pub first: u64,
    /// Its place in the order the slots were opened, from zero; the last
    /// opened has the highest.
    pub turn: usize,
    /// How long after `first` it is given up.
    pub timeout_ms: u64,
    /// The headers of the fragment at offset zero, kept; zero before it.
    pub head: usize,
    /// The data octets that fragment carried.
    pub zero: usize,
    /// The data's length, once a fragment with More Fragments clear came.
    pub total: usize,
    /// The furthest end of the data held.
    pub reach: usize,
    /// The ECN codepoints seen, one bit each (RFC 3168 section 5.3).
    pub ecn: u8,
    /// How the link addressed the fragment at offset zero.
    pub cast: LinkCast,
    /// IPv6: the Next Header of that fragment's Fragment header.
    pub next: u8,
    /// IPv6: where in its headers the Next Header field naming the
    /// Fragment header lies.
    pub field: usize,
    /// IPv6: the Fragment header of the offset-zero fragment, for the quote
    /// of a Time Exceeded.
    pub zero_quote: [u8; 8],
}

/// A slot holding nothing.
pub const FREE: Slot = Slot {
    phase: Phase::Free,
    key: Key {
        version: Version::V4,
        source: 0,
        destination: 0,
        protocol: 0,
        id: 0,
    },
    deadline: u64::MAX,
    first: 0,
    turn: 0,
    timeout_ms: 0,
    head: 0,
    zero: 0,
    total: UNKNOWN,
    reach: 0,
    ecn: 0,
    cast: LinkCast::Unicast,
    next: 0,
    field: 0,
    zero_quote: [0; 8],
};

/// What placing a fragment's data did.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Placed {
    /// The data is in.
    In,
    /// Some octet of it was already held, and overlaps are refused.
    Overlap,
}

/// Whether a fragment may cover octets already held.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Overlaps {
    /// IPv4: the later copy is kept (RFC 791 section 3.2, RFC 1122
    /// section 3.3.2: "fragments may overlap").
    Allowed,
    /// IPv6: refused (RFC 8200 section 4.5, RFC 5722).
    Refused,
}

/// The datagrams in reassembly, in the caller's memory: the slots and
/// their octets, the arenas `M` names.
#[derive(Clone)]
pub struct Reassembly<M: Memory> {
    /// The octets: `count` slots of [`slot_bytes`] each, then as many octets
    /// for one packet that stays inside the host.
    pub memory: M::Reassembly,
    /// The slots, first `count`.
    pub slots: M::Slots,
    /// How many slots.
    pub count: usize,
    /// The most data octets a slot holds.
    pub data_max: usize,
    /// The slot handed up, or `count` for none.
    pub holding: usize,
    /// The earliest deadline of a slot in use.
    pub earliest: u64,
}

/// Frees every slot and initializes each slot's arrival-order turn to its index.
fn init_slots(slots: &mut [Slot], count: usize) {
    slots.fill(FREE);
    let mut at = 0;
    while at < count {
        let mut slot = FREE;
        slot.turn = at;
        slots[at] = slot;
        at += 1;
    }
}

/// Makes slot `at` (which currently has `turn`) the last of the first `count`
/// slots in arrival order.
const fn put_last_in(slots: &mut [Slot], count: usize, at: usize, turn: usize) {
    let mut other = 0;
    while other < count {
        let slot = &mut slots[other];
        if slot.turn > turn {
            slot.turn -= 1;
        }
        other += 1;
    }
    slots[at].turn = count - 1;
}

/// The name the layer uses.
pub type Reasm<M> = Reassembly<M>;

impl<M: Memory> Reassembly<M> {
    /// Reassembly of `layout.slots` datagrams of up to `layout.data_max`
    /// data octets, in `octets` and `slots`, every slot freed. (Not
    /// `memory`: in the Lean translation a parameter named like a module
    /// hides the module.)
    #[must_use]
    pub fn new(octets: M::Reassembly, slots: M::Slots, layout: &Layout) -> Self {
        let mut reassembly = Self {
            memory: octets,
            slots,
            count: layout.slots,
            data_max: layout.data_max,
            holding: layout.slots,
            earliest: u64::MAX,
        };
        init_slots(reassembly.slots.as_mut(), layout.slots);
        let mut at = 0;
        while at < layout.slots {
            let blocks = at * slot_bytes(layout.data_max) + HEAD + layout.data_max;
            let end = blocks + layout.data_max.div_ceil(8);
            reassembly.memory.as_mut()[blocks..end].fill(0);
            at += 1;
        }
        reassembly
    }

    /// The slot at `at`.
    #[must_use]
    pub fn slot(&self, at: usize) -> Slot {
        self.slots.as_ref()[at]
    }

    /// Where slot `at` starts in the memory.
    const fn base(&self, at: usize) -> usize {
        at * slot_bytes(self.data_max)
    }

    /// The slot in use for `key`, or `count`.
    #[must_use]
    pub fn find(&self, key: &Key) -> usize {
        let slots = self.slots.as_ref();
        let mut at = 0;
        while at < self.count {
            let slot = &slots[at];
            let used = matches!(slot.phase, Phase::Gathering | Phase::Abandoned);
            if used & same_key(&slot.key, key) {
                return at;
            }
            at += 1;
        }
        self.count
    }

    /// The first free slot, or `count`.
    fn first_free(&self) -> usize {
        let slots = self.slots.as_ref();
        let mut at = 0;
        while at < self.count {
            if matches!(slots[at].phase, Phase::Free) {
                return at;
            }
            at += 1;
        }
        self.count
    }

    /// Whether more than `kept` slots are free.
    pub fn more_free_than(&self, kept: usize) -> bool {
        let slots = self.slots.as_ref();
        let mut left = kept;
        let mut at = 0;
        while at < self.count {
            if matches!(slots[at].phase, Phase::Free) {
                if left == 0 {
                    return true;
                }
                left -= 1;
            }
            at += 1;
        }
        false
    }

    /// The gathering or abandoned slot that was opened first, or `count`
    /// when no slot is either.
    fn oldest(&self) -> usize {
        let slots = self.slots.as_ref();
        let mut oldest = self.count;
        let mut turn = self.count;
        let mut at = 0;
        while at < self.count {
            let slot = &slots[at];
            let used = matches!(slot.phase, Phase::Gathering | Phase::Abandoned);
            if used & (slot.turn < turn) {
                oldest = at;
                turn = slot.turn;
            }
            at += 1;
        }
        oldest
    }

    /// `open` when every slot is in use: the incomplete datagram that was
    /// begun first is given up, and its slot opened. Answers `count` when
    /// there is none. Out of line, so the path with a free slot stays short.
    #[cold]
    #[inline(never)]
    pub fn open_oldest(&mut self, key: Key, now: u64, timeout_ms: u64) -> usize {
        if self.data_max == 0 {
            return self.count;
        }
        let oldest = self.oldest();
        if oldest == self.count {
            return self.count;
        }
        self.free(oldest);
        self.open(key, now, timeout_ms)
    }

    /// Makes slot `at` the last in the order the slots were opened.
    fn put_last(&mut self, at: usize) {
        let count = self.count;
        let turn = self.slots.as_ref()[at].turn;
        put_last_in(self.slots.as_mut(), count, at, turn);
    }

    /// A free slot opened for `key` at `now`, given up `timeout_ms` later,
    /// its blocks cleared; or `count` when none is free.
    pub fn open(&mut self, key: Key, now: u64, timeout_ms: u64) -> usize {
        let deadline = now.saturating_add(timeout_ms);
        if self.data_max == 0 {
            return self.count;
        }
        let at = self.first_free();
        if at == self.count {
            return self.count;
        }
        self.put_last(at);
        let slot = &mut self.slots.as_mut()[at];
        slot.phase = Phase::Gathering;
        slot.key = key;
        slot.deadline = deadline;
        slot.first = now;
        slot.timeout_ms = timeout_ms;
        slot.head = 0;
        slot.zero = 0;
        slot.total = UNKNOWN;
        slot.reach = 0;
        slot.ecn = 0;
        slot.cast = LinkCast::Unicast;
        slot.next = 0;
        slot.field = 0;
        slot.zero_quote = [0; 8];
        let wake = if deadline == u64::MAX {
            u64::MAX - 1
        } else {
            deadline
        };
        if wake < self.earliest {
            self.earliest = wake;
        }
        at
    }

    /// Frees slot `at`.
    pub fn free(&mut self, at: usize) {
        let reach = self.slots.as_ref()[at].reach;
        if reach > 0 {
            let blocks = self.base(at) + HEAD + self.data_max;
            let end = blocks + reach.div_ceil(8);
            self.memory.as_mut()[blocks..end].fill(0);
        }
        self.slots.as_mut()[at].phase = Phase::Free;
        self.recount();
    }

    /// Where the octets for a packet of `len` octets that stays inside the
    /// host start, past every slot: datagrams in reassembly never delay it.
    /// `None` when the packet is longer than a slot takes.
    #[cold]
    #[inline(never)]
    #[must_use]
    pub fn local_scratch(&self, len: usize) -> Option<usize> {
        if len > HEAD + self.data_max {
            return None;
        }
        let from = self.base(self.count);
        if from + len > self.memory.as_ref().len() {
            return None;
        }
        Some(from)
    }

    /// Gives up slot `at` until its deadline.
    pub fn abandon(&mut self, at: usize) {
        self.slots.as_mut()[at].phase = Phase::Abandoned;
    }

    /// Recomputes the earliest deadline.
    fn recount(&mut self) {
        let slots = self.slots.as_ref();
        let mut earliest = u64::MAX;
        let mut at = 0;
        while at < self.count {
            let slot = &slots[at];
            let used = matches!(slot.phase, Phase::Gathering | Phase::Abandoned);
            let wake = if slot.deadline == u64::MAX {
                u64::MAX - 1
            } else {
                slot.deadline
            };
            if used & (wake < earliest) {
                earliest = wake;
            }
            at += 1;
        }
        self.earliest = earliest;
    }

    /// Whether slot `at` is gathering or abandoned and its deadline has
    /// come by `now`.
    #[must_use]
    pub fn expired(&self, at: usize, now: u64) -> bool {
        let slot = &self.slots.as_ref()[at];
        let used = matches!(slot.phase, Phase::Gathering | Phase::Abandoned);
        // `now - first`, not `first + timeout`: exact even where that sum
        // passes u64::MAX.
        used & (slot.first <= now) && (now - slot.first >= slot.timeout_ms)
    }

    /// The earliest deadline of a slot in use.
    #[must_use]
    pub const fn wake(&self) -> u64 {
        self.earliest
    }

    /// Places `data`, a fragment's data at octet `start` of the datagram,
    /// in slot `at`, and marks its blocks: unless `overlaps` refuses it
    /// and some octet of it is held already.
    pub fn place(&mut self, at: usize, start: usize, data: &[u8], overlaps: Overlaps) -> Placed {
        let end = start + data.len();
        if end == start {
            // An empty fragment holds no octet but still reaches its offset.
            let slot = &mut self.slots.as_mut()[at];
            if end > slot.reach {
                slot.reach = end;
            }
            return Placed::In;
        }
        if matches!(overlaps, Overlaps::Refused) && self.touches(at, start, end) {
            return Placed::Overlap;
        }
        let data_at = self.base(at) + HEAD + start;
        self.memory.as_mut()[data_at..data_at + data.len()].copy_from_slice(data);
        self.mark(at, start, end);
        Placed::In
    }

    /// Marks the blocks of a nonempty fragment as held.
    fn mark(&mut self, at: usize, start: usize, end: usize) {
        let blocks = self.base(at) + HEAD + self.data_max;
        self.memory.as_mut()[blocks + start / 8..blocks + end.div_ceil(8)].fill(1);
        let slot = &mut self.slots.as_mut()[at];
        if end > slot.reach {
            slot.reach = end;
        }
    }

    /// Where octet `octet` of the datagram slot `at` holds lies in the
    /// memory, its headers counted.
    pub(crate) fn position(&self, at: usize, octet: usize) -> usize {
        self.base(at) + HEAD - self.slots.as_ref()[at].head + octet
    }

    /// Places the `len` octets at `from` of the memory, at least one, as a
    /// fragment's data at octet `start` of slot `at`'s datagram, unless some
    /// octet of it is held already.
    pub(crate) fn bring(&mut self, at: usize, start: usize, from: usize, len: usize) -> Placed {
        let end = start + len;
        if self.touches(at, start, end) {
            return Placed::Overlap;
        }
        let to = self.base(at) + HEAD + start;
        shift(self.memory.as_mut(), from, to, len);
        self.mark(at, start, end);
        Placed::In
    }

    /// Keeps a repeated IPv4 range and reports any partial overlap.
    pub(crate) fn place_ipv4(
        &mut self,
        at: usize,
        start: usize,
        end: usize,
        data: &[u8],
    ) -> Placed {
        if (end > start) && self.covers(at, start, end) {
            return Placed::In;
        }
        self.place(at, start, data, Overlaps::Refused)
    }

    /// Checks whether some block of a nonempty fragment is already held.
    fn touches(&self, at: usize, start: usize, end: usize) -> bool {
        let blocks = self.base(at) + HEAD + self.data_max;
        any_marked(&self.memory.as_ref()[blocks + start / 8..blocks + end.div_ceil(8)])
    }

    /// Checks whether every block of a nonempty fragment is already held.
    fn covers(&self, at: usize, start: usize, end: usize) -> bool {
        let blocks = self.base(at) + HEAD + self.data_max;
        all_marked(&self.memory.as_ref()[blocks + start / 8..blocks + end.div_ceil(8)])
    }

    /// Keeps `headers`, the headers of the fragment at offset zero, laid
    /// against slot `at`'s data.
    pub fn keep_headers(&mut self, at: usize, headers: &[u8]) {
        let end = self.base(at) + HEAD;
        let start = end - headers.len();
        self.memory.as_mut()[start..end].copy_from_slice(headers);
        self.slots.as_mut()[at].head = headers.len();
    }

    /// Whether slot `at` holds its whole datagram: its headers, its end,
    /// and every block up to the end.
    #[must_use]
    pub fn complete(&self, at: usize) -> bool {
        let slot = &self.slots.as_ref()[at];
        if slot.head == 0 {
            return false;
        }
        if slot.total == UNKNOWN {
            return false;
        }
        let blocks = self.base(at) + HEAD + self.data_max;
        all_marked(&self.memory.as_ref()[blocks..blocks + slot.total.div_ceil(8)])
    }

    /// The datagram slot `at` holds: its kept headers and its data up to
    /// the end (or up to the furthest end held, before the end is known).
    #[must_use]
    pub fn unit(&self, at: usize) -> &[u8] {
        let slot = &self.slots.as_ref()[at];
        let start = self.base(at) + HEAD - slot.head;
        let length = if slot.total == UNKNOWN {
            slot.reach
        } else {
            slot.total
        };
        &self.memory.as_ref()[start..self.base(at) + HEAD + length]
    }

    /// The same, to change.
    pub fn unit_mut(&mut self, at: usize) -> &mut [u8] {
        let (head, total, reach) = {
            let slot = &self.slots.as_ref()[at];
            (slot.head, slot.total, slot.reach)
        };
        let base = self.base(at);
        let length = if total == UNKNOWN { reach } else { total };
        &mut self.memory.as_mut()[base + HEAD - head..base + HEAD + length]
    }

    /// Hands slot `at` up: it is held until `release`.
    pub fn hold(&mut self, at: usize) {
        if self.holding < self.count {
            self.release();
        }
        self.slots.as_mut()[at].phase = Phase::Held;
        self.holding = at;
        self.recount();
    }

    /// The datagram handed up, or nothing.
    #[must_use]
    pub fn held(&self) -> &[u8] {
        if self.holding >= self.count {
            return &[];
        }
        self.unit(self.holding)
    }

    /// Lets the datagram handed up go.
    pub fn release(&mut self) {
        let at = self.holding;
        if at >= self.count {
            return;
        }
        self.holding = self.count;
        self.free(at);
    }

    /// Records the last fragment's end `end` in slot `at` (RFC 791 section
    /// 3.2: "IF MF = 0 THEN TDL <- TL-(IHL*4)+(FO*8)"), or a fragment
    /// with More Fragments set ending at `end`; answers whether the
    /// fragments still agree: one end, and nothing past it.
    pub fn ends(&mut self, at: usize, end: usize, more: bool) -> bool {
        let slot = &mut self.slots.as_mut()[at];
        if more {
            return (slot.total == UNKNOWN) | (end <= slot.total);
        }
        if (slot.total != UNKNOWN) & (slot.total != end) {
            return false;
        }
        if slot.reach > end {
            return false;
        }
        slot.total = end;
        true
    }

    /// Records the ECN codepoint `code` of a fragment of slot `at`;
    /// answers whether the fragments may still be reassembled: not CE with
    /// Not-ECT (RFC 3168 section 5.3: "If both CE and Not-ECT codepoints
    /// are present ... the packet MUST be dropped").
    pub fn mark_ecn(&mut self, at: usize, code: u8) -> bool {
        let slot = &mut self.slots.as_mut()[at];
        slot.ecn |= 1 << (code & 3);
        (slot.ecn & 9) != 9
    }
}

/// Moves the `len` octets at `from` of `memory` to `to`, where the two may
/// overlap: from the first on when they move down, else from the last on, so
/// none is read after it is overwritten.
const fn shift(memory: &mut [u8], from: usize, to: usize, len: usize) {
    let mut moved = 0;
    while moved < len {
        let octet = if to <= from { moved } else { len - 1 - moved };
        memory[to + octet] = memory[from + octet];
        moved += 1;
    }
}

/// Whether two keys are the same datagram's.
const fn same_key(a: &Key, b: &Key) -> bool {
    let version = matches!(
        (a.version, b.version),
        (Version::V4, Version::V4) | (Version::V6, Version::V6)
    );
    version
        & (a.source == b.source)
        & (a.destination == b.destination)
        & (a.protocol == b.protocol)
        & (a.id == b.id)
}

/// Whether any block of `blocks[from..]` is marked.
#[inline]
const fn any_marked_tail(blocks: &[u8], from: usize) -> bool {
    let mut at = from;
    while at < blocks.len() {
        if blocks[at] != 0 {
            return true;
        }
        at += 1;
    }
    false
}

/// Whether any block of `blocks` is marked.
#[inline]
const fn any_marked(blocks: &[u8]) -> bool {
    let mut at = 0;
    while at + 8 <= blocks.len() {
        let word = u64::from_le_bytes([
            blocks[at],
            blocks[at + 1],
            blocks[at + 2],
            blocks[at + 3],
            blocks[at + 4],
            blocks[at + 5],
            blocks[at + 6],
            blocks[at + 7],
        ]);
        if word != 0 {
            return true;
        }
        at += 8;
    }
    any_marked_tail(blocks, at)
}

/// Whether every block of `blocks[from..]` is marked.
#[inline]
const fn all_marked_tail(blocks: &[u8], from: usize) -> bool {
    let mut at = from;
    while at < blocks.len() {
        if blocks[at] == 0 {
            return false;
        }
        at += 1;
    }
    true
}

/// Whether every block of `blocks` is marked.
#[inline]
const fn all_marked(blocks: &[u8]) -> bool {
    let mut at = 0;
    while at + 8 <= blocks.len() {
        let word = u64::from_le_bytes([
            blocks[at],
            blocks[at + 1],
            blocks[at + 2],
            blocks[at + 3],
            blocks[at + 4],
            blocks[at + 5],
            blocks[at + 6],
            blocks[at + 7],
        ]);
        if word != 0x0101_0101_0101_0101 {
            return false;
        }
        at += 8;
    }
    all_marked_tail(blocks, at)
}

/// The ECN codepoint a reassembled datagram carries (RFC 3168 section
/// 5.3): CE when a fragment carried CE, else `first`'s, the codepoint of
/// the fragment at offset zero (every fragment's, when they agree).
#[must_use]
pub const fn ecn_of(seen: u8, first: u8) -> u8 {
    if seen & 8 != 0 { 3 } else { first & 3 }
}
