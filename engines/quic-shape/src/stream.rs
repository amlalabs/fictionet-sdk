//! Stream names and the decoded interface between connection, recovery, and
//! stream processing. Stream data and application deliveries keep their owners.

use fictionet_core::{Holds, Piece, Source};

pub mod control;
pub mod send;

const ID_LIMIT: u64 = 4611686018427387904;
const COUNT_LIMIT: u64 = 1152921504606846976;

#[derive(Clone, Copy)]
pub enum Direction {
    Bidi,
    Uni,
}

/// Frames after packet authentication and decoding.
pub enum Frame<B> {
    Stream {
        id: u64,
        offset: u64,
        data: Piece<B>,
        fin: bool,
    },
    ResetStream(u64, u64, u64),
    StopSending(u64, u64),
    MaxData(u64),
    MaxStreamData(u64, u64),
    MaxStreams(Direction, u64),
    DataBlocked(u64),
    StreamDataBlocked(u64, u64),
    StreamsBlocked(Direction, u64),
}

/// QUIC stream commands, recovery feedback, and internal scheduling actions.
pub enum Input<B> {
    Receive(Frame<B>),
    Transmit(Frame<B>),
    Priority(u64, u64),
    NotifyReadable(u64),
    NotifyWriteBlocked(u64),
    DeliveryMode(u64, bool),
    Write(u64, Piece<B>),
    Finish(u64),
    Reset(u64, u64),
    Stop(u64, u64),
    Deliver(u64, Piece<B>),
    DeliverAt(u64, u64, Piece<B>),
    EndRead(u64),
    ReadReset(u64),
    Acknowledge(u64, Frame<B>),
    Lost(u64, Frame<B>),
    Open(Direction),
    CancelOpen(Direction),
    Accept(Direction, u64),
    Tick(u64, u64),
    Closed,
    Retire(u64),
}

impl<B> Input<B> {
    /// Stream-specific frame inputs name either the receive or send half.
    /// Connection-wide inputs and local commands have no such peer name.
    pub fn peer_name(&self) -> Option<(u64, bool)> {
        match self {
            Input::Receive(frame) => match frame {
                Frame::Stream { id, .. }
                | Frame::ResetStream(id, ..)
                | Frame::StreamDataBlocked(id, _) => Some((*id, false)),
                Frame::StopSending(id, _) | Frame::MaxStreamData(id, _) => Some((*id, true)),
                _ => None,
            },
            _ => None,
        }
    }
}

/// Consecutive new peer names of one type. The pending sequence is held as
/// a pair of ID bounds so a single frame never allocates an event list.
#[derive(Clone, Copy)]
pub struct Openings {
    next: u64,
    last: u64,
}

impl Openings {
    /// The first name not yet pulled.
    pub fn first(&self) -> u64 {
        self.next
    }

    /// The name the frame named, the last of the batch.
    pub fn last(&self) -> u64 {
        self.last
    }

    fn pending(&self) -> bool {
        self.next <= self.last
    }

    fn pull(&mut self) -> Option<u64> {
        if self.next > self.last {
            return None;
        }
        let id = self.next;
        self.next += 4;
        Some(id)
    }
}

impl Holds<u64> for Openings {
    fn holds(&self) -> bool {
        self.pending()
    }
}

impl Source<u64> for Openings {
    fn next(&mut self) -> Option<u64> {
        self.pull()
    }
}

pub enum PeerAdmission {
    Existing,
    New(Openings),
    Encoding,
    StreamState,
    StreamLimit,
}

pub enum LocalOpen {
    Opened(u64),
    Blocked(u64),
    Closed,
}

/// One RFC 9000 section 2.1 stream type. The mark includes implicit and
/// retired names. Packet processing prepares a peer name before updating
/// state and commits new names only when the entire frame is accepted.
#[derive(Clone, Copy)]
pub struct Names {
    next: u64,
    limit: u64,
}

impl Names {
    /// Initial transport-parameter credit for this type.
    pub fn new(limit: u64) -> Option<Self> {
        if limit > COUNT_LIMIT {
            return None;
        }
        Some(Self { next: 0, limit })
    }

    /// A received or advertised MAX_STREAMS, after deciding which type it
    /// applies to. Credit can only increase (RFC 9000 section 4.6).
    pub fn extend(&mut self, limit: u64) -> bool {
        if limit > COUNT_LIMIT {
            return false;
        }
        if self.limit < limit {
            self.limit = limit;
        }
        true
    }

    /// Prepare a frame naming a stream using this stream type's credit.
    /// `sending` denotes a frame about our sending half. The caller selects
    /// this type with `id % 4` and must commit before any further name update.
    pub fn prepare(&self, server: bool, id: u64, sending: bool) -> PeerAdmission {
        if id >= ID_LIMIT {
            return PeerAdmission::Encoding;
        }
        let local = (id % 2 == 1) == server;
        let kind = id % 4;
        if (kind >= 2) & (local != sending) {
            return PeerAdmission::StreamState;
        }
        let number = id / 4;
        if number < self.next {
            return PeerAdmission::Existing;
        }
        if local {
            return PeerAdmission::StreamState;
        }
        if number >= self.limit {
            return PeerAdmission::StreamLimit;
        }
        PeerAdmission::New(Openings {
            next: 4 * self.next + kind,
            last: id,
        })
    }

    /// Commit names after a successful frame. Accept a batch only if it still
    /// starts at this type's mark and fits its advertised credit. The caller
    /// retains the batch as the ordered application output.
    pub fn commit(&mut self, opened: &Openings) -> bool {
        let last = opened.last / 4;
        if last < self.next {
            return false;
        }
        if last >= self.limit {
            return false;
        }
        if opened.next != 4 * self.next + opened.last % 4 {
            return false;
        }
        self.next = last + 1;
        true
    }

    /// Open the next local name, or report the blocking limit. The caller
    /// uses the credit for the selected direction and its own role.
    pub fn open(&mut self, server: bool, closed: bool, direction: Direction) -> LocalOpen {
        if closed {
            return LocalOpen::Closed;
        }
        if self.next >= self.limit {
            return LocalOpen::Blocked(self.limit);
        }
        let initiator = if server { 1 } else { 0 };
        let direction = match direction {
            Direction::Bidi => 0,
            Direction::Uni => 2,
        };
        let id = 4 * self.next + initiator + direction;
        self.next += 1;
        LocalOpen::Opened(id)
    }
}
