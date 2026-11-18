//! Stream records (RFC 9113 section 5.1) and the table that keeps them,
//! the spec's `Stream` and `Records Stream`.
//!
//! The table holds only records that differ from the default one, sorted by
//! identifier, in storage allocated at setup. Lookups are a binary search;
//! a new identifier is almost always the largest, so opening a stream
//! appends. The spec's `Put` of the default record erases it.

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

    fn same(self, other: State) -> bool {
        match (self, other) {
            (State::Idle, State::Idle) => true,
            (State::ReservedLocal, State::ReservedLocal) => true,
            (State::ReservedRemote, State::ReservedRemote) => true,
            (State::Opened, State::Opened) => true,
            (State::HalfClosedLocal, State::HalfClosedLocal) => true,
            (State::HalfClosedRemote, State::HalfClosedRemote) => true,
            (State::Closed, State::Closed) => true,
            (State::Refused, State::Refused) => true,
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

    fn same(self, other: Phase) -> bool {
        match (self, other) {
            (Phase::Initial, Phase::Initial) => true,
            (Phase::Body, Phase::Body) => true,
            (Phase::Ended, Phase::Ended) => true,
            _ => false,
        }
    }
}

/// The initial stream window, 65,535 octets (RFC 9113 section 6.9.2).
pub const INITIAL_WINDOW: i64 = 65535;

/// One stream's record, the spec's `Stream`, field for field. Counters
/// are octets; the windows are signed (RFC 9113 section 6.9.2).
#[derive(Clone, Copy)]
pub struct Stream {
    pub send_window: i64,
    pub recv_window: i64,
    pub received: u64,
    pub delivered: u64,
    pub owed: u64,
    pub sent_content: u64,
    pub closed_at: u64,
    pub declared: Option<u64>,
    pub send_declared: Option<u64>,
    pub reset_at: Option<u64>,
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

fn same_count(a: Option<u64>, b: Option<u64>) -> bool {
    match (a, b) {
        (None, None) => true,
        (Some(x), Some(y)) => x == y,
        _ => false,
    }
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
            declared: None,
            send_declared: None,
            reset_at: None,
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

    /// Whether this record is the default one, which the table never keeps.
    pub fn is_default(&self) -> bool {
        let numbers = (self.send_window == INITIAL_WINDOW)
            & (self.recv_window == INITIAL_WINDOW)
            & (self.received == 0)
            & (self.delivered == 0)
            & (self.owed == 0)
            & (self.sent_content == 0)
            & (self.closed_at == 0);
        let options = same_count(self.declared, None)
            & same_count(self.send_declared, None)
            & same_count(self.reset_at, None);
        let kinds = self.state.same(State::Idle)
            & self.send_phase.same(Phase::Initial)
            & self.recv_phase.same(Phase::Initial);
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
        numbers & options & kinds & !flags
    }
}

impl Default for Stream {
    fn default() -> Self {
        Self::new()
    }
}

/// One stored record.
#[derive(Clone, Copy)]
pub(crate) struct Row {
    pub(crate) id: u32,
    pub(crate) stream: Stream,
}

/// The stored records, ascending by identifier, in `rows[..count]`.
pub(crate) struct Streams {
    rows: Vec<Row>,
    count: usize,
}

/// Where an identifier is, or would go.
pub(crate) enum Place {
    At(usize),
    Before(usize),
}

impl Streams {
    /// Room for `capacity` records, allocated now.
    pub(crate) fn with_capacity(capacity: usize) -> Streams {
        let mut rows = Vec::with_capacity(capacity);
        let mut at = 0;
        while at < capacity {
            rows.push(Row {
                id: 0,
                stream: Stream::new(),
            });
            at += 1;
        }
        Streams { rows, count: 0 }
    }

    pub(crate) fn count(&self) -> usize {
        self.count
    }

    /// The record in position `at`, below `count`.
    pub(crate) fn row(&self, at: usize) -> Row {
        self.rows[at]
    }

    /// Binary search for `id`.
    pub(crate) fn find(&self, id: u32) -> Place {
        let mut low = 0;
        let mut high = self.count;
        while low < high {
            let middle = low + (high - low) / 2;
            let key = self.rows[middle].id;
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

    /// The stored record of `id`, or the default one.
    pub(crate) fn get(&self, id: u32) -> Stream {
        match self.find(id) {
            Place::At(at) => self.rows[at].stream,
            Place::Before(_) => Stream::new(),
        }
    }

    /// Inserts `id` before position `at`; false when the table is full.
    fn insert(&mut self, at: usize, id: u32, stream: Stream) -> bool {
        if self.count >= self.rows.len() {
            return false;
        }
        let mut to = self.count;
        while to > at {
            self.rows[to] = self.rows[to - 1];
            to -= 1;
        }
        self.rows[at] = Row { id, stream };
        self.count += 1;
        true
    }

    /// Removes the record in position `at`.
    pub(crate) fn remove(&mut self, at: usize) {
        let mut from = at + 1;
        while from < self.count {
            self.rows[from - 1] = self.rows[from];
            from += 1;
        }
        self.count -= 1;
    }

    /// The spec's `Put`: `id` now has `stream`. The default record erases.
    /// False only when a new record finds the table full.
    pub(crate) fn put(&mut self, id: u32, stream: Stream) -> bool {
        let gone = stream.is_default();
        match self.find(id) {
            Place::At(at) => {
                if gone {
                    self.remove(at);
                } else {
                    self.rows[at].stream = stream;
                }
                true
            }
            Place::Before(at) => {
                if gone {
                    true
                } else {
                    self.insert(at, id, stream)
                }
            }
        }
    }
}
