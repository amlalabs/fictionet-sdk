//! Connection-wide stream state. Stream rows and their payload owners live
//! separately so that credit and clock updates never touch that storage.

use super::{COUNT_LIMIT, Direction, ID_LIMIT, LocalOpen, Names, Openings, PeerAdmission};

#[derive(Clone, Copy)]
pub struct Parameters {
    pub max_data: u64,
    pub bidi_local: u64,
    pub bidi_remote: u64,
    pub uni: u64,
    pub streams_bidi: u64,
    pub streams_uni: u64,
}

impl Parameters {
    fn valid(&self) -> bool {
        (self.max_data < ID_LIMIT)
            & (self.bidi_local < ID_LIMIT)
            & (self.bidi_remote < ID_LIMIT)
            & (self.uni < ID_LIMIT)
            & (self.streams_bidi <= COUNT_LIMIT)
            & (self.streams_uni <= COUNT_LIMIT)
    }

    fn fits(&self, config: &Config) -> bool {
        (self.bidi_local <= config.receive_window)
            & (self.bidi_remote <= config.receive_window)
            & (self.uni <= config.receive_window)
            & (self.max_data <= config.connection_window)
            & config.send.valid()
            & (self.streams_bidi <= config.live_capacity[0])
            & (self.streams_bidi <= config.live_capacity[1])
            & (self.streams_uni <= config.live_capacity[2])
            & (self.streams_uni <= config.live_capacity[3])
    }
}

#[derive(Clone, Copy)]
pub struct SendLimits {
    pub slots: usize,
    pub bytes: usize,
    pub segment: usize,
    pub backing: usize,
}

impl SendLimits {
    pub fn valid(&self) -> bool {
        (self.slots > 0) & (self.segment > 0) & (self.segment <= self.bytes)
    }
}

#[derive(Clone, Copy)]
pub struct Config {
    pub receive_window: u64,
    pub connection_window: u64,
    pub send: SendLimits,
    /// The most live stream rows kept for each stream type (`id % 4`). The
    /// initial stream counts must fit it, and MAX_STREAMS never advertises
    /// a name that would have no row (RFC 9000 section 4.6).
    pub live_capacity: [u64; 4],
}

impl Direction {
    fn index(&self) -> usize {
        match self {
            Direction::Bidi => 0,
            Direction::Uni => 1,
        }
    }
}

#[derive(Clone, Copy)]
struct Lane {
    names: Names,
    known: u64,
    accept: u64,
}

impl Lane {
    fn initial(limit: u64) -> Self {
        Self {
            names: Names { next: 0, limit },
            known: limit,
            accept: limit,
        }
    }
}

fn raise(old: &mut u64, maximum: u64) {
    if *old < maximum {
        *old = maximum;
    }
}

pub enum Receive {
    Quiet,
    Opened(Openings),
    EncodingError,
    StreamStateError,
    StreamLimitError,
}

pub struct StreamLimits {
    pub send: u64,
    pub receive: u64,
    pub window: u64,
}

#[derive(Clone, Copy)]
pub struct Control {
    lanes: [Lane; 4],
    open_demand: [bool; 2],
    server: bool,
    closed: bool,
    local: Parameters,
    peer: Parameters,
    peer_max_data: u64,
    receive_max_data: u64,
    max_data_known: u64,
    now_ms: u64,
    in_flight: u64,
    blocked_period_ms: u64,
    config: Config,
}

impl Control {
    pub fn new(
        server: bool,
        local: Parameters,
        peer: Parameters,
        blocked_period_ms: u64,
        config: Config,
    ) -> Option<Self> {
        if !local.valid() {
            return None;
        }
        if !peer.valid() {
            return None;
        }
        if blocked_period_ms == 0 {
            return None;
        }
        if !local.fits(&config) {
            return None;
        }
        let lanes = if server {
            [
                Lane::initial(local.streams_bidi),
                Lane::initial(peer.streams_bidi),
                Lane::initial(local.streams_uni),
                Lane::initial(peer.streams_uni),
            ]
        } else {
            [
                Lane::initial(peer.streams_bidi),
                Lane::initial(local.streams_bidi),
                Lane::initial(peer.streams_uni),
                Lane::initial(local.streams_uni),
            ]
        };
        Some(Self {
            lanes,
            open_demand: [false, false],
            server,
            closed: false,
            peer_max_data: peer.max_data,
            receive_max_data: local.max_data,
            max_data_known: local.max_data,
            local,
            peer,
            now_ms: 0,
            in_flight: 0,
            blocked_period_ms,
            config,
        })
    }

    fn kind(&self, dir: &Direction, local: bool) -> usize {
        let initiator = (self.server == local) as usize;
        2 * dir.index() + initiator
    }

    /// Flow-control settings for a newly created stream (RFC 9000 §18.2).
    pub fn initial_limits(&self, id: u64) -> StreamLimits {
        let local = (id % 2 == 1) == self.server;
        let window = self.config.receive_window;
        if id % 4 >= 2 {
            if local {
                return StreamLimits {
                    send: self.peer.uni,
                    receive: 0,
                    window,
                };
            }
            return StreamLimits {
                send: 0,
                receive: self.local.uni,
                window,
            };
        }
        if local {
            return StreamLimits {
                send: self.peer.bidi_remote,
                receive: self.local.bidi_local,
                window,
            };
        }
        StreamLimits {
            send: self.peer.bidi_local,
            receive: self.local.bidi_remote,
            window,
        }
    }

    pub fn blocked_period_ms(&self) -> u64 {
        self.blocked_period_ms
    }

    /// RFC 9000 sections 4.1 and 19.9: the peer's MAX_DATA, the connection
    /// credit for sending.
    pub fn peer_max_data(&self) -> u64 {
        self.peer_max_data
    }

    /// RFC 9000 sections 4.1 and 19.9: the MAX_DATA this endpoint advertised,
    /// the connection credit for receiving.
    pub fn local_max_data(&self) -> u64 {
        self.receive_max_data
    }

    /// RFC 9000 section 4.6: the cumulative stream limit of a type: the
    /// peer's for the streams this endpoint opens (`local`), this endpoint's
    /// for the streams the peer opens.
    pub fn name_limit(&self, dir: Direction, local: bool) -> u64 {
        self.lanes[self.kind(&dir, local)].names.limit
    }

    /// RFC 9000 section 2.1: whether this endpoint initiates stream `id`.
    pub fn local(&self, id: u64) -> bool {
        (id % 2 == 1) == self.server
    }

    /// RFC 9000 section 4.6: the peer stream names this endpoint's limits
    /// still allow, each of which may need a row.
    pub fn peer_unused(&self) -> u64 {
        let bidi = &self.lanes[self.kind(&Direction::Bidi, false)].names;
        let uni = &self.lanes[self.kind(&Direction::Uni, false)].names;
        let mut unused = 0;
        if bidi.limit > bidi.next {
            unused += bidi.limit - bidi.next;
        }
        if uni.limit > uni.next {
            unused += uni.limit - uni.next;
        }
        unused
    }

    /// RFC 9000 sections 2.1, 3.2 and 4.6 (the stream spec's `prepare`): the
    /// admission of a peer frame naming stream `id`, with `sending` true for
    /// frames about this endpoint's sending part (STOP_SENDING,
    /// MAX_STREAM_DATA). A new name is committed with `commit` once the
    /// frame is accepted.
    pub fn admit(&self, id: u64, sending: bool) -> PeerAdmission {
        let kind = (id % 4) as usize;
        self.lanes[kind].names.prepare(self.server, id, sending)
    }

    /// RFC 9000 sections 2.1 and 4.6: the names a local open of stream `id`
    /// creates, every unused name of its type through `id`, or none when the
    /// connection is closed, `id` is not this endpoint's or is already used,
    /// or the peer's credit does not reach it. Committed with `commit`.
    pub fn prepare_open(&self, id: u64) -> Option<Openings> {
        if self.closed {
            return None;
        }
        if id >= ID_LIMIT {
            return None;
        }
        if (id % 2 == 1) != self.server {
            return None;
        }
        let kind = id % 4;
        let names = &self.lanes[kind as usize].names;
        let number = id / 4;
        if number < names.next {
            return None;
        }
        if number >= names.limit {
            return None;
        }
        Some(Openings {
            next: 4 * names.next + kind,
            last: id,
        })
    }

    /// Commit names that `admit` or `prepare_open` prepared, on the lane of
    /// their type (`Names::commit`).
    pub fn commit(&mut self, opened: &Openings) -> bool {
        let kind = (opened.last % 4) as usize;
        self.lanes[kind].names.commit(opened)
    }

    /// A successful open returns the name of a new stream in its initial
    /// state. Blocked sets the demand flag for future STREAMS_BLOCKED frames.
    pub fn open(&mut self, dir: Direction) -> LocalOpen {
        let kind = self.kind(&dir, true);
        let index = dir.index();
        let outcome = self.lanes[kind].names.open(self.server, self.closed, dir);
        match &outcome {
            LocalOpen::Opened(_) => self.open_demand[index] = false,
            LocalOpen::Blocked(_) => self.open_demand[index] = true,
            LocalOpen::Closed => {}
        }
        outcome
    }

    pub fn cancel_open(&mut self, dir: Direction) {
        self.open_demand[dir.index()] = false;
    }

    pub fn accept(&mut self, dir: Direction, count: u64) -> bool {
        if self.closed {
            return false;
        }
        let kind = self.kind(&dir, false);
        raise(&mut self.lanes[kind].accept, count);
        true
    }

    /// Returns true on the first close, when the application needs a
    /// connectionClosed notification. Every close input is consumed.
    pub fn close(&mut self) -> bool {
        let first = !self.closed;
        self.closed = true;
        first
    }

    /// Recovery supplies elapsed milliseconds and the current flight count.
    /// Its monotonic clock must stay within the u64 millisecond horizon.
    pub fn tick(&mut self, elapsed_ms: u64, in_flight: u64) -> bool {
        if elapsed_ms > u64::MAX - self.now_ms {
            return false;
        }
        self.now_ms += elapsed_ms;
        self.in_flight = in_flight;
        true
    }

    /// Authorize and account for transmitting MAX_DATA. The row owner
    /// supplies its running total of released receive offsets.
    pub fn transmit_max_data(&mut self, maximum: u64, released: u64) -> bool {
        if self.closed | (maximum >= ID_LIMIT) {
            return false;
        }
        if maximum.saturating_sub(self.config.connection_window) > released {
            return false;
        }
        raise(&mut self.receive_max_data, maximum);
        true
    }

    /// The most credit that can be advertised with the current release total.
    pub fn max_data_cap(&self, released: u64) -> u64 {
        (ID_LIMIT - 1).min(released.saturating_add(self.config.connection_window))
    }

    /// Authorize and account for transmitting MAX_STREAMS. The limit stays
    /// within what the application accepts, and every name it adds has a
    /// free row: the row owner supplies its count of live rows of the type.
    /// The limit is cumulative, so a retired row frees a row and no credit
    /// (RFC 9000 sections 4.6 and 19.11).
    pub fn transmit_max_streams(&mut self, dir: Direction, maximum: u64, live: u64) -> bool {
        if self.closed {
            return false;
        }
        let kind = self.kind(&dir, false);
        let lane = &self.lanes[kind];
        if maximum > lane.accept {
            return false;
        }
        let capacity = self.config.live_capacity[kind];
        if live > capacity {
            return false;
        }
        if maximum.saturating_sub(lane.names.next) > capacity - live {
            return false;
        }
        self.lanes[kind].names.extend(maximum)
    }

    /// Authorize retransmission of the blocked limit while the application
    /// still wants a stream and the peer has yet to grant enough credit.
    pub fn transmit_streams_blocked(&self, dir: Direction, limit: u64) -> bool {
        if self.closed {
            return false;
        }
        let kind = self.kind(&dir, true);
        let lane = &self.lanes[kind];
        (lane.names.next == lane.names.limit)
            & (limit == lane.names.limit)
            & self.open_demand[dir.index()]
    }

    pub fn acknowledge_max_data(&mut self, maximum: u64) {
        if !self.closed {
            raise(&mut self.max_data_known, maximum);
        }
    }

    pub fn acknowledge_max_streams(&mut self, dir: Direction, maximum: u64) {
        if !self.closed {
            let kind = self.kind(&dir, false);
            raise(&mut self.lanes[kind].known, maximum);
        }
    }

    fn encoding_error(&mut self) -> Receive {
        self.closed = true;
        Receive::EncodingError
    }

    pub fn receive_max_data(&mut self, maximum: u64) -> Receive {
        if self.closed {
            return Receive::Quiet;
        }
        if maximum >= ID_LIMIT {
            return self.encoding_error();
        }
        raise(&mut self.peer_max_data, maximum);
        Receive::Quiet
    }

    pub fn receive_max_streams(&mut self, dir: Direction, maximum: u64) -> Receive {
        if self.closed {
            return Receive::Quiet;
        }
        if maximum > COUNT_LIMIT {
            return self.encoding_error();
        }
        let kind = self.kind(&dir, true);
        raise(&mut self.lanes[kind].names.limit, maximum);
        Receive::Quiet
    }

    pub fn receive_data_blocked(&mut self, maximum: u64) -> Receive {
        if self.closed {
            return Receive::Quiet;
        }
        if maximum >= ID_LIMIT {
            return self.encoding_error();
        }
        Receive::Quiet
    }

    pub fn receive_streams_blocked(&mut self, maximum: u64) -> Receive {
        if self.closed {
            return Receive::Quiet;
        }
        if maximum > COUNT_LIMIT {
            return self.encoding_error();
        }
        Receive::Quiet
    }

    /// An authenticated STREAM_DATA_BLOCKED creates any newly named peer
    /// streams. It never changes a stream's data limits.
    pub fn receive_stream_data_blocked(&mut self, id: u64, maximum: u64) -> Receive {
        if self.closed {
            return Receive::Quiet;
        }
        if maximum >= ID_LIMIT {
            return self.encoding_error();
        }
        let kind = (id % 4) as usize;
        match self.lanes[kind].names.prepare(self.server, id, false) {
            PeerAdmission::Existing => Receive::Quiet,
            PeerAdmission::New(openings) => {
                self.lanes[kind].names.next = id / 4 + 1;
                Receive::Opened(openings)
            }
            PeerAdmission::Encoding => self.encoding_error(),
            PeerAdmission::StreamState => {
                self.closed = true;
                Receive::StreamStateError
            }
            PeerAdmission::StreamLimit => {
                self.closed = true;
                Receive::StreamLimitError
            }
        }
    }
}
