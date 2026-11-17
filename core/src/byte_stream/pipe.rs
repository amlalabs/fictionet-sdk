//! A bounded in-memory duplex pipe: two providers of the byte-stream
//! service (`service`), one at each end, joined by a link that delivers in
//! order and invents nothing. Each way holds at most `capacity` octets
//! (queued, delivered and not yet released, and promised by a grant) in at
//! most `SLOTS` writes. The pipe holds the writer's buffers and copies no
//! octet.

// `match` in place of `?`: Aeneas turns `?` on an Option into an axiom.
#![allow(clippy::question_mark)]

use super::service::{Command, Event, Failure, Lease, Octets, ReceiveEnd};
use crate::{Down, Queue, SM, Source, Time, Up};

/// The cause an end sees when the other end closed while this one could
/// still write.
pub const PEER_GONE: Failure = Failure { code: 1 };

/// The cause an end sees when the other end aborted.
pub const ABORTED: Failure = Failure { code: 2 };

/// One way of the pipe: the send half of one end and the receive half of
/// the other.
struct Way<B, const SLOTS: usize> {
    /// The most octets charged at once.
    capacity: usize,
    /// The most octets in one delivered segment.
    limit: usize,
    /// The writes not yet delivered, oldest first, each with its grant.
    queue: Queue<(Lease, Octets<B>), SLOTS>,
    /// The rest of a write that was delivered in part.
    front: Option<(Lease, Octets<B>)>,
    /// Octets in `queue` and `front`.
    pending: usize,
    /// The delivered segment the reader has not released: its lease, its
    /// length, and the write's grant when it is the last of that write.
    held: Option<(Lease, usize, Option<Lease>)>,
    grant: Option<(Lease, usize)>,
    /// The writer has been given the grant.
    grant_told: bool,
    /// Octets the writer asked room for and has no grant for yet.
    wanted: usize,
    /// Grants, writes and release notices outstanding: at most `SLOTS`.
    used: usize,
    /// The grants of writes that left the pipe, for the writer.
    notices: Queue<Lease, SLOTS>,
    /// The writer finished.
    sealed: bool,
    /// The writer has been told its end of writing went out.
    finished_told: bool,
    failed: bool,
    /// The reader has been given the end, or is gone.
    end_told: bool,
    /// Writes that broke the service's rules: no such grant, none or too
    /// many octets. They are dropped.
    refused: u64,
}

impl<B: AsRef<[u8]> + Clone, const SLOTS: usize> Way<B, SLOTS> {
    fn new(capacity: usize, limit: usize) -> Self {
        Self {
            capacity,
            limit,
            queue: Queue::new(),
            front: None,
            pending: 0,
            held: None,
            grant: None,
            grant_told: false,
            wanted: 0,
            used: 0,
            notices: Queue::new(),
            sealed: false,
            finished_told: false,
            failed: false,
            end_told: false,
            refused: 0,
        }
    }

    /// Octets charged against the capacity.
    fn charged(&self) -> usize {
        let held = match self.held {
            Some((_, length, _)) => length,
            None => 0,
        };
        let promised = match self.grant {
            Some((_, amount)) => amount,
            None => 0,
        };
        self.pending + held + promised
    }

    /// How many octets a grant made now would promise; zero for none.
    fn grantable(&self) -> usize {
        if self.sealed | self.failed | self.grant.is_some() | (self.used >= SLOTS) {
            return 0;
        }
        let charged = self.charged();
        if charged >= self.capacity {
            return 0;
        }
        let space = self.capacity - charged;
        if self.wanted < space {
            self.wanted
        } else {
            space
        }
    }

    /// Reserves `amount` octets and a slot under `lease`.
    fn promise(&mut self, lease: Lease, amount: usize) {
        self.grant = Some((lease, amount));
        self.grant_told = false;
        self.wanted = 0;
        self.used += 1;
    }

    /// One slot is free again.
    fn vacate(&mut self) {
        if self.used != 0 {
            self.used -= 1;
        }
    }

    /// A write under a grant. After the end of writing the grant is
    /// retired and the octets are not sent.
    fn write(&mut self, lease: Lease, span: Octets<B>) {
        let amount = match self.grant {
            Some((granted, amount)) => {
                if !granted.same(&lease) {
                    self.refused += 1;
                    return;
                }
                amount
            }
            None => {
                self.refused += 1;
                return;
            }
        };
        if self.sealed | self.failed {
            self.grant = None;
            self.vacate();
            return;
        }
        let length = span.len();
        if (length == 0) | (length > amount) {
            self.refused += 1;
            return;
        }
        self.grant = None;
        match self.queue.push((lease, span)) {
            Ok(()) => self.pending += length,
            Err(_) => self.refused += 1,
        }
    }

    fn give_back(&mut self, lease: Lease) {
        if let Some((granted, _)) = self.grant {
            if granted.same(&lease) {
                self.grant = None;
                self.vacate();
            }
        }
    }

    /// The reader releases the segment it holds. The write it completed
    /// has then left the pipe.
    fn release(&mut self, lease: Lease) {
        if let Some((held, _, done)) = self.held {
            if held.same(&lease) {
                self.held = None;
                if let Some(grant) = done {
                    if self.notices.push(grant).is_err() {
                        self.refused += 1;
                    }
                }
            }
        }
    }

    fn finish(&mut self) {
        self.sealed = true;
        self.wanted = 0;
    }

    /// Drops every octet not yet delivered.
    fn drop_pending(&mut self) {
        let mut left = self.queue.len();
        while left != 0 {
            let _ = self.queue.pop();
            left -= 1;
        }
        self.front = None;
        self.pending = 0;
    }

    fn fail(&mut self) {
        self.sealed = true;
        self.failed = true;
        self.wanted = 0;
        self.drop_pending();
    }

    /// The reader is gone: what it has not read is dropped and it is given
    /// no end.
    fn stop_reading(&mut self) {
        self.drop_pending();
        self.held = None;
        self.end_told = true;
    }

    /// The grant, once.
    fn granted(&mut self) -> Option<(Lease, usize)> {
        if self.grant_told {
            return None;
        }
        match self.grant {
            Some(grant) => {
                self.grant_told = true;
                Some(grant)
            }
            None => None,
        }
    }

    /// The grant of a write that left the pipe.
    fn released(&mut self) -> Option<Lease> {
        match self.notices.pop() {
            Some(grant) => {
                self.vacate();
                Some(grant)
            }
            None => None,
        }
    }

    /// Whether the reader can be given a segment now.
    fn deliverable(&self) -> bool {
        if self.failed | self.end_told | self.held.is_some() {
            return false;
        }
        self.pending != 0
    }

    /// The next segment, under `lease`: the oldest write, or its first
    /// `limit` octets.
    fn deliver(&mut self, lease: Lease) -> Option<Octets<B>> {
        let (grant, whole) = match self.front.take() {
            Some(front) => front,
            None => match self.queue.pop() {
                Some(next) => next,
                None => return None,
            },
        };
        let length = whole.len();
        let (span, done) = if length > self.limit {
            self.front = Some((grant, whole.part(self.limit, length)));
            (whole.part(0, self.limit), None)
        } else {
            (whole, Some(grant))
        };
        let count = span.len();
        self.held = Some((lease, count, done));
        self.pending = if count < self.pending {
            self.pending - count
        } else {
            0
        };
        Some(span)
    }

    /// The clean end, once, after every octet.
    fn ended(&mut self) -> bool {
        if self.end_told | self.failed | !self.sealed | (self.pending != 0) {
            return false;
        }
        self.end_told = true;
        true
    }

    /// The end of writing went out, once.
    fn finished(&mut self) -> bool {
        if self.finished_told | self.failed | !self.sealed {
            return false;
        }
        self.finished_told = true;
        true
    }
}

/// What the pipe keeps for one end.
struct Side {
    incarnation: u64,
    /// The id of the next lease this end is given.
    next_id: u64,
    /// The failure this end has not been told of.
    failure: Option<Failure>,
    /// This end closed or aborted.
    closing: bool,
    closed_told: bool,
}

impl Side {
    fn new(incarnation: u64) -> Self {
        Self {
            incarnation,
            next_id: 0,
            failure: None,
            closing: false,
            closed_told: false,
        }
    }

    /// Whether this end can still be given a lease. Ids are never reused;
    /// at the last one the end is given no more grants or data.
    fn has_lease(&self) -> bool {
        self.next_id != u64::MAX
    }

    fn lease(&mut self) -> Lease {
        let lease = Lease {
            incarnation: self.incarnation,
            id: self.next_id,
        };
        self.next_id = self.next_id.wrapping_add(1);
        lease
    }
}

/// A duplex pipe between two ends, `false` and `true`. `SLOTS` is the
/// number of writes one way holds.
pub struct Pipe<B, const SLOTS: usize> {
    /// The way written by end `false`, then the way written by end `true`.
    ways: [Way<B, SLOTS>; 2],
    sides: [Side; 2],
    failed: bool,
}

impl<B: AsRef<[u8]> + Clone, const SLOTS: usize> Pipe<B, SLOTS> {
    /// A pipe that holds at most `capacity` octets each way and delivers
    /// at most `limit` octets in one segment. There is none for a capacity
    /// or a limit of zero, or with no slot.
    pub fn new(incarnation: u64, capacity: usize, limit: usize) -> Option<Self> {
        if (capacity == 0) | (limit == 0) | (SLOTS == 0) {
            return None;
        }
        let first = incarnation.wrapping_mul(2);
        Some(Self {
            ways: [Way::new(capacity, limit), Way::new(capacity, limit)],
            sides: [Side::new(first), Side::new(first.wrapping_add(1))],
            failed: false,
        })
    }

    /// The connection is lost both ways, for this cause.
    pub fn fail(&mut self, cause: Failure) {
        if self.failed {
            return;
        }
        self.failed = true;
        self.ways[0].fail();
        self.ways[1].fail();
        self.sides[0].failure = Some(cause);
        self.sides[1].failure = Some(cause);
    }

    /// Octets charged against the capacity of the way `end` writes.
    pub fn charged(&self, end: bool) -> usize {
        self.ways[end as usize].charged()
    }

    /// Writes that broke the service's rules, both ways.
    pub fn refused(&self) -> u64 {
        self.ways[0].refused + self.ways[1].refused
    }

    /// This end of the pipe, as a machine.
    pub fn port(&mut self, end: bool) -> Port<'_, B, SLOTS> {
        Port { pipe: self, end }
    }

    /// Grants what `end` waits for, as far as there is room.
    fn grant(&mut self, out: usize) {
        if !self.sides[out].has_lease() {
            return;
        }
        let amount = self.ways[out].grantable();
        if amount == 0 {
            return;
        }
        let lease = self.sides[out].lease();
        self.ways[out].promise(lease, amount);
    }

    /// Carries out one command from `end`.
    pub fn take(&mut self, end: bool, command: Command<B>) {
        let out = end as usize;
        let inn = 1 - out;
        match command {
            Command::RequestWrite { maximum } => {
                self.ways[out].wanted = maximum;
                self.grant(out);
            }
            Command::Write { span, grant } => self.ways[out].write(grant, span),
            Command::ReturnWrite(lease) => self.ways[out].give_back(lease),
            Command::ReleaseRx(lease) => {
                self.ways[inn].release(lease);
                self.grant(inn);
            }
            Command::FinishWrite => self.ways[out].finish(),
            Command::Close => {
                self.ways[out].finish();
                self.sides[out].closing = true;
                if self.ways[inn].sealed {
                    self.ways[inn].stop_reading();
                } else {
                    // The other end can still write, to an end that is
                    // gone.
                    self.fail(PEER_GONE);
                    self.sides[out].failure = None;
                }
            }
            Command::Abort => {
                self.sides[out].closing = true;
                self.fail(ABORTED);
                self.sides[out].failure = None;
            }
        }
    }

    /// The next event for `end`, if there is one.
    pub fn give(&mut self, end: bool) -> Option<Event<B>> {
        let out = end as usize;
        let inn = 1 - out;
        if let Some(cause) = self.sides[out].failure.take() {
            return Some(Event::Failed(cause));
        }
        if !self.failed {
            if let Some((lease, capacity)) = self.ways[out].granted() {
                return Some(Event::WriteGrant { lease, capacity });
            }
            if let Some(lease) = self.ways[out].released() {
                self.grant(out);
                return Some(Event::WriteReleased(lease));
            }
            if self.ways[inn].deliverable() & self.sides[out].has_lease() {
                let lease = self.sides[out].lease();
                if let Some(span) = self.ways[inn].deliver(lease) {
                    return Some(Event::Data { span, lease });
                }
            }
            if self.ways[inn].ended() {
                return Some(Event::Ended(ReceiveEnd::Normal));
            }
            if self.ways[out].finished() {
                return Some(Event::WriteFinished);
            }
        }
        let side = &mut self.sides[out];
        if side.closing & !side.closed_told {
            side.closed_told = true;
            return Some(Event::Closed);
        }
        None
    }
}

/// One end of a pipe: it takes that end's commands and gives its events.
pub struct Port<'a, B, const SLOTS: usize> {
    pipe: &'a mut Pipe<B, SLOTS>,
    end: bool,
}

/// Every command has its place (one demand, one grant, the leases given
/// out), so all are taken.
impl<B: AsRef<[u8]> + Clone, const SLOTS: usize> SM<Down<Command<B>>> for Port<'_, B, SLOTS> {
    fn step<I: Source<Down<Command<B>>>>(&mut self, now: Time, inputs: &mut I) -> Option<Time> {
        let mut took = false;
        while let Some(Down(command)) = inputs.next() {
            self.pipe.take(self.end, command);
            took = true;
        }
        if took { Some(now) } else { None }
    }
}

impl<B: AsRef<[u8]> + Clone, const SLOTS: usize> Source<Up<Event<B>>> for Port<'_, B, SLOTS> {
    fn next(&mut self) -> Option<Up<Event<B>>> {
        match self.pipe.give(self.end) {
            Some(event) => Some(Up(event)),
            None => None,
        }
    }
}
