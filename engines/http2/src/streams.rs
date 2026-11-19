//! Stream records (RFC 9113 section 5.1) and the table that keeps them,
//! the spec's `Stream` and `Records Stream`, with each stream's received
//! content (`Interface.State.content`).
//!
//! The table holds only records that differ from the default one. Each
//! stored record keeps its slot for as long as it is stored: an update
//! changes the record in place, and only the order array, slot numbers
//! ascending by identifier, moves. Lookups are a binary search over it; a
//! new identifier is almost always the largest, so opening a stream
//! appends. The spec's `Put` of the default record erases it.
//!
//! The table keeps counts the spec computes by scanning (active streams on
//! each side, reserved streams, records that may retire), so opening a
//! stream and sweeping an idle table cost no scan.

use crate::octets::{Arena, Octets};
use crate::ring::Ring;
use crate::{Event, Sweep};
use alloc::vec::Vec;

/// RFC 9113 section 5.1, Figure 2, and section 7 (REFUSED_STREAM): the
/// spec's `State`.
#[derive(Clone, Copy)]
pub enum State {
    Idle,
    ReservedLocal,
    ReservedRemote,
    Opened,
    HalfClosedLocal,
    HalfClosedRemote,
    Closed,
    Refused,
}

impl State {
    /// `RfcState s == .closed`: a refused stream is already closed.
    pub fn closed(self) -> bool {
        match self {
            State::Closed => true,
            State::Refused => true,
            _ => false,
        }
    }

    pub fn idle(self) -> bool {
        match self {
            State::Idle => true,
            _ => false,
        }
    }

    /// RFC 9113 section 5.1.2: the spec's `Active`. Reserved streams do not
    /// count toward concurrency.
    pub fn active(self) -> bool {
        match self {
            State::Opened => true,
            State::HalfClosedLocal => true,
            State::HalfClosedRemote => true,
            _ => false,
        }
    }

    /// RFC 9113 sections 5.1 and 8.4: reserved by the peer's PUSH_PROMISE.
    pub fn reserved_remote(self) -> bool {
        match self {
            State::ReservedRemote => true,
            _ => false,
        }
    }

    /// Exactly `State::Closed`, not a refused stream.
    pub fn same_as_closed(self) -> bool {
        match self {
            State::Closed => true,
            _ => false,
        }
    }
}

/// RFC 9113 section 8.1: the spec's `Phase`.
#[derive(Clone, Copy)]
pub enum Phase {
    Initial,
    Body,
    Ended,
}

impl Phase {
    pub fn ended(self) -> bool {
        match self {
            Phase::Ended => true,
            _ => false,
        }
    }

    pub(crate) fn initial(self) -> bool {
        match self {
            Phase::Initial => true,
            _ => false,
        }
    }
}

/// The initial stream window, 65,535 octets (RFC 9113 section 6.9.2).
pub const INITIAL_WINDOW: i64 = 65535;

/// One stream's record, the spec's `Stream`, field for field. Counters
/// are octets; the windows are signed (RFC 9113 section 6.9.2). An
/// optional count is a value with a flag saying it is present
/// (`declared` is `Some(declared)` when `has_declared`).
#[derive(Clone, Copy)]
pub struct Stream {
    pub send_window: i64,
    pub recv_window: i64,
    pub received: u64,
    pub delivered: u64,
    pub owed: u64,
    pub sent_content: u64,
    pub closed_at: u64,
    pub declared: u64,
    pub send_declared: u64,
    pub reset_at: u64,
    pub has_declared: bool,
    pub has_send_declared: bool,
    pub has_reset_at: bool,
    pub state: State,
    pub send_phase: Phase,
    pub recv_phase: Phase,
    pub send_awaits_positive: bool,
    pub requested: bool,
    pub responded: bool,
    pub failed: bool,
    pub end_delivered: bool,
    pub closed_delivered: bool,
    pub racing: bool,
    pub passed: bool,
    pub connect_requested: bool,
    pub head_requested: bool,
    pub tunnel: bool,
    pub no_content: bool,
    pub send_no_content: bool,
    pub connect_ready: bool,
    pub peer_saw: bool,
}

impl Stream {
    /// The spec's `{}`: a stream never used.
    pub const fn new() -> Stream {
        Stream {
            send_window: INITIAL_WINDOW,
            recv_window: INITIAL_WINDOW,
            received: 0,
            delivered: 0,
            owed: 0,
            sent_content: 0,
            closed_at: 0,
            declared: 0,
            send_declared: 0,
            reset_at: 0,
            has_declared: false,
            has_send_declared: false,
            has_reset_at: false,
            state: State::Idle,
            send_phase: Phase::Initial,
            recv_phase: Phase::Initial,
            send_awaits_positive: false,
            requested: false,
            responded: false,
            failed: false,
            end_delivered: false,
            closed_delivered: false,
            racing: false,
            passed: false,
            connect_requested: false,
            head_requested: false,
            tunnel: false,
            no_content: false,
            send_no_content: false,
            connect_ready: false,
            peer_saw: false,
        }
    }

    /// RFC 9113 section 8.1.1: the content-length received, if any.
    pub fn declared(&self) -> Option<u64> {
        if self.has_declared {
            Some(self.declared)
        } else {
            None
        }
    }

    /// The content-length sent, if any.
    pub fn send_declared(&self) -> Option<u64> {
        if self.has_send_declared {
            Some(self.send_declared)
        } else {
            None
        }
    }

    /// RFC 9113 section 5.4.2: when the last reset was sent, if one was.
    pub fn reset_at(&self) -> Option<u64> {
        if self.has_reset_at {
            Some(self.reset_at)
        } else {
            None
        }
    }

    /// Whether this record is the default one, which the table never keeps.
    pub fn is_default(&self) -> bool {
        if !self.state.idle() {
            return false;
        }
        let numbers = (self.send_window == INITIAL_WINDOW)
            & (self.recv_window == INITIAL_WINDOW)
            & (self.received == 0)
            & (self.delivered == 0)
            & (self.owed == 0)
            & (self.sent_content == 0)
            & (self.closed_at == 0);
        let options = self.has_declared | self.has_send_declared | self.has_reset_at;
        let phases = self.send_phase.initial() & self.recv_phase.initial();
        let flags = self.send_awaits_positive
            | self.requested
            | self.responded
            | self.failed
            | self.end_delivered
            | self.closed_delivered
            | self.racing
            | self.passed
            | self.connect_requested
            | self.head_requested
            | self.tunnel
            | self.no_content
            | self.send_no_content
            | self.connect_ready
            | self.peer_saw;
        numbers & !options & phases & !flags
    }
}

impl Default for Stream {
    fn default() -> Self {
        Self::new()
    }
}

/// The stored records. Slot `order[i]`, for `i < count`, holds the record
/// of `ids[order[i]]`, ascending by identifier; `free[..free_count]` are
/// the unused slots.
pub(crate) struct Streams {
    ids: Vec<u32>,
    records: Vec<Stream>,
    content: Vec<Octets>,
    order: Vec<usize>,
    count: usize,
    free: Vec<usize>,
    free_count: usize,
    server: bool,
    /// Stored active streams this endpoint opened, and the peer opened.
    active_local: usize,
    active_remote: usize,
    /// Stored streams in the reserved (remote) state.
    reserved_remote: usize,
    /// Stored streams not idle.
    live: usize,
    /// Stored streams not idle that are closed, failed or reported closed:
    /// the only ones that can retire while the transport is open.
    ending: usize,
}

/// Where an identifier is in the order array, or would go. Opening a
/// stream (HEADERS, PUSH_PROMISE) is the first reader of `Before`.
#[derive(Clone, Copy)]
pub(crate) enum Place {
    At(usize),
    Before(usize),
}

impl Streams {
    /// Room for `capacity` records, allocated now.
    pub(crate) fn with_capacity(capacity: usize, server: bool) -> Streams {
        let mut ids = Vec::with_capacity(capacity);
        let mut records = Vec::with_capacity(capacity);
        let mut content = Vec::with_capacity(capacity);
        let mut order = Vec::with_capacity(capacity);
        let mut free = Vec::with_capacity(capacity);
        let mut at = 0;
        while at < capacity {
            ids.push(0);
            records.push(Stream::new());
            content.push(Octets::empty());
            order.push(0);
            free.push(capacity - 1 - at);
            at += 1;
        }
        Streams {
            ids,
            records,
            content,
            order,
            count: 0,
            free,
            free_count: capacity,
            server,
            active_local: 0,
            active_remote: 0,
            reserved_remote: 0,
            live: 0,
            ending: 0,
        }
    }

    pub(crate) fn count(&self) -> usize {
        self.count
    }

    /// The slot of the record in position `at` of the order, below `count`.
    pub(crate) fn slot(&self, at: usize) -> usize {
        self.order[at]
    }

    /// The identifier in `slot`.
    pub(crate) fn id(&self, slot: usize) -> u32 {
        self.ids[slot]
    }

    /// The record in `slot`.
    pub(crate) fn record(&self, slot: usize) -> &Stream {
        &self.records[slot]
    }

    /// The record in `slot`, to change in place between `begin` and
    /// `finish`.
    pub(crate) fn record_mut(&mut self, slot: usize) -> &mut Stream {
        &mut self.records[slot]
    }

    /// Active streams this endpoint opened (`local`) or the peer opened.
    pub(crate) fn active(&self, local: bool) -> usize {
        if local {
            self.active_local
        } else {
            self.active_remote
        }
    }

    /// Stored streams the peer has reserved.
    pub(crate) fn reserved(&self) -> usize {
        self.reserved_remote
    }

    /// RFC 9113 section 5.1.1: identifiers this endpoint initiates.
    fn local(&self, id: u32) -> bool {
        let odd = id % 2 == 1;
        if self.server { !odd } else { odd }
    }

    /// Binary search for `id`.
    pub(crate) fn find(&self, id: u32) -> Place {
        let mut low = 0;
        let mut high = self.count;
        while low < high {
            let middle = low + (high - low) / 2;
            let key = self.ids[self.order[middle]];
            if key < id {
                low = middle + 1;
            } else if id < key {
                high = middle;
            } else {
                return Place::At(middle);
            }
        }
        Place::Before(low)
    }

    /// The stored record at `place` (from `find`), or the default one.
    pub(crate) fn stored(&self, place: Place) -> Stream {
        match place {
            Place::At(at) => self.records[self.order[at]],
            Place::Before(_) => Stream::new(),
        }
    }

    /// Adds (`up`) or removes the record in `slot` from the counts.
    fn tally(&mut self, slot: usize, up: bool) {
        let state = self.records[slot].state;
        let done = self.records[slot].failed | self.records[slot].closed_delivered;
        let local = self.local(self.ids[slot]);
        let active = state.active();
        let reserved = state.reserved_remote();
        let live = !state.idle();
        let ending = live & (state.closed() | done);
        if up {
            if active {
                if local {
                    self.active_local += 1;
                } else {
                    self.active_remote += 1;
                }
            }
            if reserved {
                self.reserved_remote += 1;
            }
            if live {
                self.live += 1;
            }
            if ending {
                self.ending += 1;
            }
        } else {
            if active {
                if local {
                    self.active_local -= 1;
                } else {
                    self.active_remote -= 1;
                }
            }
            if reserved {
                self.reserved_remote -= 1;
            }
            if live {
                self.live -= 1;
            }
            if ending {
                self.ending -= 1;
            }
        }
    }

    /// Starts changing the stored record in `slot`: it leaves the counts.
    pub(crate) fn begin(&mut self, slot: usize) {
        self.tally(slot, false);
    }

    /// Ends a change begun by `begin` (or `open`) of the record in position
    /// `at`, slot `slot`: the record rejoins the counts, or, if it is now
    /// the default record, the table erases it (the spec's `Put`).
    pub(crate) fn finish(&mut self, at: usize, slot: usize) {
        if self.records[slot].is_default() {
            self.remove(at);
        } else {
            self.tally(slot, true);
        }
    }

    /// Stores the default record of `id` in position `at` of the order
    /// (`Place::Before(at)` of `find`), to change between this and
    /// `finish`. None when every slot is taken. Opening a stream is the
    /// first caller outside the tests.
    #[allow(dead_code)]
    pub(crate) fn open(&mut self, at: usize, id: u32) -> Option<usize> {
        if self.free_count == 0 {
            return None;
        }
        self.free_count -= 1;
        let slot = self.free[self.free_count];
        self.ids[slot] = id;
        self.records[slot] = Stream::new();
        self.content[slot] = Octets::empty();
        let mut to = self.count;
        while to > at {
            self.order[to] = self.order[to - 1];
            to -= 1;
        }
        self.order[at] = slot;
        self.count += 1;
        Some(slot)
    }

    /// Erases the record in position `at`, which has left the counts and
    /// holds no content.
    fn remove(&mut self, at: usize) {
        let slot = self.order[at];
        let mut from = at + 1;
        while from < self.count {
            self.order[from - 1] = self.order[from];
            from += 1;
        }
        self.count -= 1;
        self.free[self.free_count] = slot;
        self.free_count += 1;
    }

    /// RFC 9113 sections 5.1 and 5.1.1 (`retirable`), with the queues
    /// already known to be empty and no field block open.
    fn retirable(&self, slot: usize, sweep: &Sweep) -> bool {
        let id = self.ids[slot];
        let record = &self.records[slot];
        let high = if self.local(id) {
            sweep.local_high
        } else {
            sweep.remote_high
        };
        let named = (0 < id) & (id <= high) & !record.state.idle();
        let done = record.failed | record.closed_delivered;
        let lost = sweep.transport_closed & (sweep.failed | done);
        let quiet = if record.has_reset_at {
            let sent = record.reset_at;
            if sent < sweep.now {
                sweep.rtt < sweep.now - sent
            } else {
                false
            }
        } else {
            true
        };
        let seen = record.peer_saw | (record.closed_at < sweep.settings_acked);
        let finished = record.state.closed() & seen & done & quiet;
        let discard = sweep.transport_closed & (sweep.failed | record.failed);
        let empty = self.content[slot].len() == 0;
        named & (lost | finished) & (discard | empty)
    }

    /// RFC 9113 sections 5.1 and 5.1.1 (`sweep`), with the queues known to
    /// be empty and no field block open: erases every retirable record and
    /// frees its content, in one pass that keeps the order of the rest. No
    /// record can retire while none is ending, unless the transport is lost
    /// to a connection error; then the pass is skipped. Returns the content
    /// octets freed.
    pub(crate) fn sweep(&mut self, arena: &mut Arena, sweep: &Sweep) -> u64 {
        if self.settled(sweep) {
            0
        } else {
            self.retire_all(arena, sweep)
        }
    }

    /// No stored record can be retirable: none is ending, and the
    /// transport is not lost to a connection error or no record is live.
    fn settled(&self, sweep: &Sweep) -> bool {
        let lost = sweep.transport_closed & sweep.failed;
        (self.ending == 0) & (!lost | (self.live == 0))
    }

    /// The sweep's pass: erases every retirable record in order.
    fn retire_all(&mut self, arena: &mut Arena, sweep: &Sweep) -> u64 {
        let mut freed = 0;
        let mut kept = 0;
        let mut at = 0;
        while at < self.count {
            let slot = self.order[at];
            if self.retirable(slot, sweep) {
                freed += self.retire(arena, slot);
            } else {
                self.order[kept] = slot;
                kept += 1;
            }
            at += 1;
        }
        self.count = kept;
        freed
    }

    /// Erases the record in `slot`, already out of the order: it leaves
    /// the counts, its content returns to the arena and the slot to the
    /// free list. Returns the content octets freed.
    fn retire(&mut self, arena: &mut Arena, slot: usize) -> u64 {
        self.tally(slot, false);
        let mut content = self.content[slot];
        let freed = content.len() as u64;
        arena.clear(&mut content);
        self.content[slot] = content;
        self.free[self.free_count] = slot;
        self.free_count += 1;
        freed
    }

    /// The spec's `Put`: `id` now has `stream`. The default record erases.
    /// False only when a new record finds the table full.
    #[cfg(test)]
    pub(crate) fn put(&mut self, id: u32, stream: Stream) -> bool {
        let (at, slot) = match self.find(id) {
            Place::At(at) => {
                let slot = self.order[at];
                self.begin(slot);
                (at, slot)
            }
            Place::Before(at) => match self.open(at, id) {
                Some(slot) => (at, slot),
                None => return stream.is_default(),
            },
        };
        self.records[slot] = stream;
        self.finish(at, slot);
        true
    }

    /// Whether the kept counts are those of the stored records.
    #[cfg(test)]
    pub(crate) fn counts_hold(&self) -> bool {
        let mut counts = [0usize; 5];
        for at in 0..self.count {
            let slot = self.order[at];
            let record = &self.records[slot];
            let state = record.state;
            if state.active() {
                counts[if self.local(self.ids[slot]) { 0 } else { 1 }] += 1;
            }
            if state.reserved_remote() {
                counts[2] += 1;
            }
            if !state.idle() {
                counts[3] += 1;
                if state.closed() | record.failed | record.closed_delivered {
                    counts[4] += 1;
                }
            }
        }
        counts
            == [
                self.active_local,
                self.active_remote,
                self.reserved_remote,
                self.live,
                self.ending,
            ]
    }

    /// RFC 9113 section 6.7: writes the identifiers of the stored streams
    /// that are closed (and not idle) to `out` from `base`, ascending, and
    /// returns how many.
    pub(crate) fn closed_ids(&self, out: &mut Vec<u32>, base: usize) -> usize {
        let mut closed = 0;
        let mut at = 0;
        while at < self.count {
            let slot = self.order[at];
            let state = self.records[slot].state;
            if !state.idle() & state.closed() {
                out[base + closed] = self.ids[slot];
                closed += 1;
            }
            at += 1;
        }
        closed
    }

    /// RFC 9113 section 8.5: the record in `slot` is an active tunnel.
    fn tunnel_active(&self, slot: usize) -> bool {
        self.records[slot].tunnel & self.records[slot].state.active()
    }

    /// RFC 9113 section 8.5: a tunnel reset for every active tunnel, in
    /// identifier order.
    pub(crate) fn tunnel_resets(&self, events: &mut Ring<Event>) {
        let mut at = 0;
        while at < self.count {
            let slot = self.order[at];
            if self.tunnel_active(slot) {
                let _ = events.push(Event::TunnelReset(self.ids[slot]));
            }
            at += 1;
        }
    }
}
