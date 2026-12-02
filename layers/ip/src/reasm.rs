//! Reassembly into the caller's memory (RFC 791 section 3.2, RFC 815, RFC
//! 1122 section 3.3.2, RFC 8200 section 4.5, RFC 5722).
//!
//! The memory is a pool of pages, each [`PAGE`] octets of data and one
//! octet per eight saying whether a fragment brought them (RFC 791 section
//! 3.2's fragment block bit table, RCVBT), and one assembly area. A
//! datagram in reassembly takes a slot (its key and the headers of the
//! fragment at offset zero) and the pages its fragments' data falls in, so
//! what it holds bounds what it costs, as Linux bounds reassembly by the
//! memory its fragments hold (`ipfrag_high_thresh`). A fragment that needs
//! a page when none is free is dropped and nothing is evicted for it, as
//! in Linux since 4.17; partial datagrams end at their timeout. A
//! datagram is complete when its total length is known (a fragment with
//! More Fragments clear came), its headers came, and every block up to the
//! end did; it is then copied into the assembly area, one run of octets.

use fictionet_interface_packets::LinkCast;

use crate::memory::{Layout, Memory};

/// How many datagrams of the largest size the default memory holds at
/// once (`Limits::new`).
pub const SLOTS: usize = 4;
/// The most octets of headers a slot keeps in front of the data: an IPv4
/// header (at most sixty) or an IPv6 packet's Per-Fragment headers.
pub const HEAD: usize = 128;
/// The most octets of data a datagram holds, whatever the memory: the
/// largest multiple of eight that leaves room for an IPv4 header within
/// Total Length's 65,535.
pub const DATA_MAX: usize = 65_472;
/// The data octets of one page.
pub const PAGE: usize = 512;
/// The octets one page takes: its place in its datagram's list (the next
/// page and its index there), its data, and an octet for each eight.
pub const PAGE_BYTES: usize = 4 + PAGE + PAGE / 8;
/// The end of a datagram whose last fragment has not come.
const UNKNOWN: usize = usize::MAX;
/// No page: a list's end, or a slot with no page.
const NO_PAGE: u16 = u16::MAX;
/// The index a free page carries.
const FREE_PAGE: u16 = u16::MAX - 1;

/// The pages the default memory has for datagrams of up to `data_max`
/// octets of data: [`SLOTS`] of the largest.
#[must_use]
pub const fn pages_for(data_max: usize) -> usize {
    SLOTS * data_max.div_ceil(PAGE)
}

/// The octets the reassembly memory takes for datagrams of up to
/// `data_max` octets of data and `pages` pages: the assembly area and the
/// pages.
#[must_use]
pub const fn arena_bytes(data_max: usize, pages: usize) -> usize {
    HEAD.saturating_add(data_max)
        .saturating_add(pages.saturating_mul(PAGE_BYTES))
}

/// The memory the layer needs to reassemble datagrams of up to `data_max`
/// octets of data, with the default pages ([`pages_for`]).
#[must_use]
pub const fn reassembly_bytes(data_max: usize) -> usize {
    arena_bytes(data_max, pages_for(data_max))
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
    /// IPv4: the first up to eight data octets of the offset-zero fragment,
    /// preserved unchanged for RFC 1122 section 3.3.2 reassembly timeout
    /// reporting even if later overlapping IPv4 fragments overwrite data.
    pub zero_quote: [u8; 8],
    /// The first of its pages, in the order of their place in the data;
    /// `NO_PAGE` for none.
    pub pages: u16,
    /// The headers of the fragment at offset zero, laid against the end.
    pub headers: [u8; HEAD],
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
    pages: NO_PAGE,
    headers: [0; HEAD],
};

/// What placing a fragment's data did.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Placed {
    /// The data is in.
    In,
    /// Some octet of it was already held.
    Overlap,
    /// It needs more pages than reassembly has, with every other
    /// datagram given up: dropped.
    Full,
}

/// The datagrams in reassembly, in the caller's memory: the slots, the
/// assembly area and the pages, the arenas `M` names.
pub struct Reassembly<M: Memory> {
    /// The octets: the assembly area, then `pages` pages of
    /// [`PAGE_BYTES`] each.
    pub memory: M::Reassembly,
    /// The slots, first `count`.
    pub slots: M::Slots,
    /// How many slots.
    pub count: usize,
    /// The most data octets a datagram holds.
    pub data_max: usize,
    /// How many pages.
    pub pages: usize,
    /// How many pages are free.
    pub free_pages: usize,
    /// The slot handed up, or `count` for none.
    pub holding: usize,
    /// The slot whose datagram the assembly area holds, or `count`.
    pub assembled: usize,
    /// The earliest deadline of a slot in use.
    pub earliest: u64,
}

/// The name the layer uses.
pub type Reasm<M> = Reassembly<M>;

impl<M: Memory> Reassembly<M> {
    /// Reassembly of `layout.slots` datagrams of up to `layout.data_max`
    /// data octets in `layout.pages` pages, in `octets` and `slots`, every
    /// slot and page freed. (Not `memory`: in the Lean translation a
    /// parameter named like a module hides the module.)
    #[must_use]
    pub fn new(octets: M::Reassembly, slots: M::Slots, layout: &Layout) -> Self {
        let mut reassembly = Self {
            memory: octets,
            slots,
            count: layout.slots,
            data_max: layout.data_max,
            pages: layout.pages,
            free_pages: layout.pages,
            holding: layout.slots,
            assembled: layout.slots,
            earliest: u64::MAX,
        };
        reassembly.slots.as_mut().fill(FREE);
        let mut page = 0;
        while page < layout.pages {
            reassembly.clear_page(page);
            page += 1;
        }
        reassembly
    }

    /// The slot at `at`.
    #[must_use]
    pub fn slot(&self, at: usize) -> Slot {
        self.slots.as_ref()[at]
    }

    /// Where page `page` starts in the memory.
    const fn page_base(&self, page: usize) -> usize {
        HEAD + self.data_max + page * PAGE_BYTES
    }

    /// The page after `page` in its datagram's list.
    fn next_page(&self, page: usize) -> u16 {
        let at = self.page_base(page);
        let m = self.memory.as_ref();
        u16::from_le_bytes([m[at], m[at + 1]])
    }

    /// Page `page`'s place in its datagram's data, `FREE_PAGE` when free.
    fn page_index(&self, page: usize) -> u16 {
        let at = self.page_base(page) + 2;
        let m = self.memory.as_ref();
        u16::from_le_bytes([m[at], m[at + 1]])
    }

    /// Sets page `page`'s next page and index.
    fn set_page(&mut self, page: usize, next: u16, index: u16) {
        let at = self.page_base(page);
        let m = self.memory.as_mut();
        m[at..at + 2].copy_from_slice(&next.to_le_bytes());
        m[at + 2..at + 4].copy_from_slice(&index.to_le_bytes());
    }

    /// Frees page `page`: no block marked.
    fn clear_page(&mut self, page: usize) {
        self.set_page(page, NO_PAGE, FREE_PAGE);
        let blocks = self.page_base(page) + 4 + PAGE;
        self.memory.as_mut()[blocks..blocks + PAGE / 8].fill(0);
    }

    /// The page of slot `at` holding its data page `index`, or `NO_PAGE`.
    fn page_of(&self, at: usize, index: usize) -> u16 {
        let mut page = self.slots.as_ref()[at].pages;
        while page != NO_PAGE {
            let i = self.page_index(page as usize) as usize;
            if i == index {
                return page;
            }
            if i > index {
                return NO_PAGE;
            }
            page = self.next_page(page as usize);
        }
        NO_PAGE
    }

    /// A free page given to slot `at` for its data page `index`, kept in
    /// order in its list. The caller has checked a page is free.
    fn take_page(&mut self, at: usize, index: usize) -> u16 {
        let mut free = 0;
        while (free < self.pages) && (self.page_index(free) != FREE_PAGE) {
            free += 1;
        }
        let page = free as u16;
        self.free_pages -= 1;
        let mut before = NO_PAGE;
        let mut after = self.slots.as_ref()[at].pages;
        while (after != NO_PAGE) && ((self.page_index(after as usize) as usize) < index) {
            before = after;
            after = self.next_page(after as usize);
        }
        self.set_page(free, after, index as u16);
        if before == NO_PAGE {
            self.slots.as_mut()[at].pages = page;
        } else {
            let i = self.page_index(before as usize);
            self.set_page(before as usize, page, i);
        }
        page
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

    /// The used slot, other than `except` and the one handed up, that
    /// started first, or `count` for none.
    fn oldest_other(&self, except: usize) -> usize {
        let slots = self.slots.as_ref();
        let mut oldest = self.count;
        let mut at = 0;
        while at < self.count {
            let slot = &slots[at];
            let used = matches!(slot.phase, Phase::Gathering | Phase::Abandoned);
            let older = if oldest == self.count {
                true
            } else {
                slot.first < slots[oldest].first
            };
            if used & (at != except) & (at != self.holding) & older {
                oldest = at;
            }
            at += 1;
        }
        oldest
    }

    /// Makes room by freeing the used slot, other than `except`, that
    /// started first, as Linux evicts the oldest queues when reassembly
    /// is full (`inet_frag_kill` on its LRU): a datagram's own fragments,
    /// not the others waiting, decide whether it is delivered (RFC 791
    /// section 3.2, per buffer identifier). `false` when there is none.
    fn evict_oldest(&mut self, except: usize) -> bool {
        let at = self.oldest_other(except);
        if at == self.count {
            return false;
        }
        self.free(at);
        true
    }

    /// A free slot opened for `key` at `now`, given up `timeout_ms` later,
    /// the oldest datagram in reassembly given up when no slot or page is
    /// free; or `count` when none can be.
    pub fn open(&mut self, key: Key, now: u64, timeout_ms: u64) -> usize {
        let deadline = now.saturating_add(timeout_ms);
        if (self.data_max == 0) | (self.pages == 0) {
            return self.count;
        }
        while (self.free_pages == 0) | (self.first_free() == self.count) {
            if !self.evict_oldest(self.count) {
                return self.count;
            }
        }
        let at = self.first_free();
        let slot = &mut self.slots.as_mut()[at];
        *slot = FREE;
        slot.phase = Phase::Gathering;
        slot.key = key;
        slot.deadline = deadline;
        slot.first = now;
        slot.timeout_ms = timeout_ms;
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

    /// Frees slot `at` and its pages.
    pub fn free(&mut self, at: usize) {
        let mut page = self.slots.as_ref()[at].pages;
        while page != NO_PAGE {
            let next = self.next_page(page as usize);
            self.clear_page(page as usize);
            self.free_pages += 1;
            page = next;
        }
        let slot = &mut self.slots.as_mut()[at];
        slot.pages = NO_PAGE;
        slot.phase = Phase::Free;
        if self.assembled == at {
            self.assembled = self.count;
        }
        self.recount();
    }

    /// Frees slot `at` when it holds nothing: no page and no headers.
    pub fn drop_if_empty(&mut self, at: usize) {
        let slot = &self.slots.as_ref()[at];
        if (slot.pages == NO_PAGE) & (slot.head == 0) {
            self.free(at);
        }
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
    /// in slot `at`, and marks its blocks: unless some octet of it is held
    /// already (overlaps are refused, RFC 5722 for IPv6 and Linux's rule
    /// for IPv4), or it needs more pages than are free.
    pub fn place(&mut self, at: usize, start: usize, data: &[u8]) -> Placed {
        let end = start + data.len();
        if end == start {
            // An empty fragment holds no octet but still reaches its offset.
            let slot = &mut self.slots.as_mut()[at];
            if end > slot.reach {
                slot.reach = end;
            }
            return Placed::In;
        }
        let first = start / PAGE;
        let last = (end - 1) / PAGE;
        let mut need = 0;
        let mut overlap = false;
        let mut index = first;
        while index <= last && !overlap {
            let page = self.page_of(at, index);
            if page == NO_PAGE {
                need += 1;
            } else {
                let (from, to) = span(index, start, end);
                let blocks = self.page_base(page as usize) + 4 + PAGE;
                overlap =
                    any_marked(&self.memory.as_ref()[blocks + from / 8..blocks + to.div_ceil(8)]);
            }
            index += 1;
        }
        if overlap {
            return Placed::Overlap;
        }
        while need > self.free_pages {
            if !self.evict_oldest(at) {
                return Placed::Full;
            }
        }
        let mut index = first;
        while index <= last {
            let mut page = self.page_of(at, index);
            if page == NO_PAGE {
                page = self.take_page(at, index);
            }
            let (from, to) = span(index, start, end);
            let base = self.page_base(page as usize) + 4;
            let source = index * PAGE + from - start;
            self.memory.as_mut()[base + from..base + to]
                .copy_from_slice(&data[source..source + to - from]);
            self.memory.as_mut()[base + PAGE + from / 8..base + PAGE + to.div_ceil(8)].fill(1);
            index += 1;
        }
        let slot = &mut self.slots.as_mut()[at];
        if end > slot.reach {
            slot.reach = end;
        }
        Placed::In
    }

    /// Whether slot `at` holds every octet of `start..end` already.
    #[must_use]
    pub fn covered(&self, at: usize, start: usize, end: usize) -> bool {
        if end <= start {
            return true;
        }
        let mut index = start / PAGE;
        let mut covered = true;
        while index <= (end - 1) / PAGE && covered {
            let page = self.page_of(at, index);
            covered = page != NO_PAGE;
            if covered {
                let (from, to) = span(index, start, end);
                let blocks = self.page_base(page as usize) + 4 + PAGE;
                covered =
                    all_marked(&self.memory.as_ref()[blocks + from / 8..blocks + to.div_ceil(8)]);
            }
            index += 1;
        }
        covered
    }

    /// Keeps `headers`, the headers of the fragment at offset zero, in
    /// slot `at`.
    pub fn keep_headers(&mut self, at: usize, headers: &[u8]) {
        let slot = &mut self.slots.as_mut()[at];
        slot.headers[HEAD - headers.len()..].copy_from_slice(headers);
        slot.head = headers.len();
    }

    /// Whether slot `at` holds its whole datagram: its headers, its end,
    /// and every block up to the end.
    #[must_use]
    pub fn complete(&self, at: usize) -> bool {
        let slot = &self.slots.as_ref()[at];
        slot.head != 0 && slot.total != UNKNOWN && self.covered(at, 0, slot.total)
    }

    /// Copies what slot `at` holds into the assembly area as one run: its
    /// kept headers and its data up to the end (or up to the furthest end
    /// held, before the end is known), octets no fragment brought zero. A
    /// datagram handed up before is let go first, as the area is its.
    pub fn assemble(&mut self, at: usize) {
        if (self.holding < self.count) & (self.holding != at) {
            self.release();
        }
        let slot = self.slots.as_ref()[at];
        let length = if slot.total == UNKNOWN {
            slot.reach
        } else {
            slot.total
        };
        let m = self.memory.as_mut();
        m[HEAD - slot.head..HEAD].copy_from_slice(&slot.headers[HEAD - slot.head..]);
        m[HEAD..HEAD + length].fill(0);
        let mut page = slot.pages;
        while page != NO_PAGE {
            let index = self.page_index(page as usize) as usize;
            let next = self.next_page(page as usize);
            if index * PAGE < length {
                let (_, to) = span(index, 0, length);
                let base = self.page_base(page as usize) + 4;
                self.memory
                    .as_mut()
                    .copy_within(base..base + to, HEAD + index * PAGE);
            }
            page = next;
        }
        self.assembled = at;
    }

    /// The datagram slot `at` holds, once assembled (`assemble`): its kept
    /// headers and its data up to the end; empty before.
    #[must_use]
    pub fn unit(&self, at: usize) -> &[u8] {
        if self.assembled != at {
            return &[];
        }
        let slot = &self.slots.as_ref()[at];
        let length = if slot.total == UNKNOWN {
            slot.reach
        } else {
            slot.total
        };
        &self.memory.as_ref()[HEAD - slot.head..HEAD + length]
    }

    /// The same, to change.
    pub fn unit_mut(&mut self, at: usize) -> &mut [u8] {
        let (from, to) = if self.assembled == at {
            let slot = &self.slots.as_ref()[at];
            let length = if slot.total == UNKNOWN {
                slot.reach
            } else {
                slot.total
            };
            (HEAD - slot.head, HEAD + length)
        } else {
            (0, 0)
        };
        &mut self.memory.as_mut()[from..to]
    }

    /// Hands slot `at`, assembled, up: it is held until `release`. Its
    /// pages go back to the pool, as the assembly area holds its octets.
    pub fn hold(&mut self, at: usize) {
        if (self.holding < self.count) & (self.holding != at) {
            self.release();
        }
        let mut page = self.slots.as_ref()[at].pages;
        while page != NO_PAGE {
            let next = self.next_page(page as usize);
            self.clear_page(page as usize);
            self.free_pages += 1;
            page = next;
        }
        let slot = &mut self.slots.as_mut()[at];
        slot.pages = NO_PAGE;
        slot.phase = Phase::Held;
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

/// The part of the data `[start, end)` in data page `index`, as offsets
/// within the page.
const fn span(index: usize, start: usize, end: usize) -> (usize, usize) {
    let low = index * PAGE;
    let from = start.saturating_sub(low);
    let to = if end < low + PAGE { end - low } else { PAGE };
    (from, to)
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
