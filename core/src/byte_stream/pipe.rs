//! A bounded in-memory duplex pipe: two providers of the byte-stream
//! service (`service`), one at each end, joined by a link that delivers in
//! order and invents nothing. Each way holds at most `capacity` octets
//! (queued, delivered and not yet released, and promised by a grant) in at
//! most `SLOTS` writes. The pipe holds the writer's buffers and copies no
//! octet.

// `match` in place of `?`: Aeneas turns `?` on an Option into an axiom.
#![allow(clippy::question_mark, clippy::redundant_pattern_matching)]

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
    writes: Queue<(Lease, Octets<B>), SLOTS>,
    /// The rest of a write that was delivered in part.
    front: Option<(Lease, Octets<B>)>,
    /// Octets in `writes` and `front`.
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
            writes: Queue::new(),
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
        match self.writes.push((lease, span)) {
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
                    if let Err(_) = self.notices.push(grant) {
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
        let mut left = self.writes.len();
        while left != 0 {
            let _ = self.writes.pop();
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
            None => match self.writes.pop() {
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

/// An item of the pipe's end `false`.
pub struct First<T>(pub T);

/// An item of the pipe's end `true`.
pub struct Second<T>(pub T);

/// The commands of end `false`. Every command has its place (one demand,
/// one grant, the leases given out), so all are taken.
impl<B: AsRef<[u8]> + Clone, const SLOTS: usize> SM<Down<First<Command<B>>>> for Pipe<B, SLOTS> {
    fn step<I: Source<Down<First<Command<B>>>>>(
        &mut self,
        now: Time,
        inputs: &mut I,
    ) -> Option<Time> {
        let mut took = false;
        while let Some(Down(First(command))) = inputs.next() {
            self.take(false, command);
            took = true;
        }
        if took { Some(now) } else { None }
    }
}

/// The commands of end `true`.
impl<B: AsRef<[u8]> + Clone, const SLOTS: usize> SM<Down<Second<Command<B>>>> for Pipe<B, SLOTS> {
    fn step<I: Source<Down<Second<Command<B>>>>>(
        &mut self,
        now: Time,
        inputs: &mut I,
    ) -> Option<Time> {
        let mut took = false;
        while let Some(Down(Second(command))) = inputs.next() {
            self.take(true, command);
            took = true;
        }
        if took { Some(now) } else { None }
    }
}

/// The events of end `false`.
impl<B: AsRef<[u8]> + Clone, const SLOTS: usize> Source<Up<First<Event<B>>>> for Pipe<B, SLOTS> {
    fn next(&mut self) -> Option<Up<First<Event<B>>>> {
        match self.give(false) {
            Some(event) => Some(Up(First(event))),
            None => None,
        }
    }
}

/// The events of end `true`.
impl<B: AsRef<[u8]> + Clone, const SLOTS: usize> Source<Up<Second<Event<B>>>> for Pipe<B, SLOTS> {
    fn next(&mut self) -> Option<Up<Second<Event<B>>>> {
        match self.give(true) {
            Some(event) => Some(Up(Second(event))),
            None => None,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use alloc::rc::Rc;
    use alloc::vec::Vec;

    #[derive(Clone)]
    struct Buf(Rc<[u8]>);

    impl AsRef<[u8]> for Buf {
        fn as_ref(&self) -> &[u8] {
            &self.0
        }
    }

    /// The writes one end still has to make.
    struct Writer {
        left: Vec<Vec<u8>>,
        asked: bool,
        finish: bool,
    }

    /// Moves everything `writer` has from end `false` to end `true`, the
    /// reader releasing each segment `lag` rounds after it gets it. Gives
    /// the octets read and whether the clean end came after them.
    fn carry(
        pipe: &mut Pipe<Buf, 4>,
        mut writer: Writer,
        capacity: usize,
        lag: usize,
    ) -> (Vec<u8>, bool) {
        let mut got = Vec::new();
        let mut ended = false;
        let mut held: Option<(Lease, usize)> = None;
        for _ in 0..10_000 {
            if !writer.asked {
                if let Some(next) = writer.left.first() {
                    pipe.take(
                        false,
                        Command::RequestWrite {
                            maximum: next.len(),
                        },
                    );
                    writer.asked = true;
                } else if writer.finish {
                    writer.finish = false;
                    pipe.take(false, Command::FinishWrite);
                }
            }
            while let Some(Up(First(event))) = Source::<Up<First<Event<Buf>>>>::next(pipe) {
                if let Event::WriteGrant { lease, capacity } = event {
                    let next = writer.left.remove(0);
                    let count = capacity.min(next.len());
                    if count < next.len() {
                        writer.left.insert(0, next[count..].to_vec());
                    }
                    let span = Octets::new(Buf(Rc::from(&next[..count])));
                    pipe.take(false, Command::Write { span, grant: lease });
                    writer.asked = false;
                }
            }
            if let Some((lease, age)) = held {
                if age >= lag {
                    pipe.take(true, Command::ReleaseRx(lease));
                    held = None;
                } else {
                    held = Some((lease, age + 1));
                }
            }
            while let Some(Up(Second(event))) = Source::<Up<Second<Event<Buf>>>>::next(pipe) {
                match event {
                    Event::Data { span, lease } => {
                        assert!(held.is_none(), "one segment at a time");
                        assert!(!ended, "no octets after the end");
                        got.extend_from_slice(span.bytes());
                        held = Some((lease, 0));
                    }
                    Event::Ended(_) => ended = true,
                    _ => {}
                }
            }
            assert!(pipe.charged(false) <= capacity);
        }
        assert_eq!(pipe.refused(), 0);
        (got, ended)
    }

    fn text(length: usize) -> Vec<u8> {
        (0..length).map(|i| (i * 31 % 251) as u8).collect()
    }

    /// What one end writes is what the other reads, in order, then the
    /// end: for every size of segment, write and capacity tried, and a
    /// reader that is slow to release.
    #[test]
    fn octets_arrive_in_order_then_the_end() {
        let all = text(700);
        for capacity in [1, 7, 64, 1000] {
            for limit in [1, 3, 64, usize::MAX] {
                for size in [1, 5, 100, 700] {
                    for lag in [0, 3] {
                        let mut pipe: Pipe<Buf, 4> = Pipe::new(1, capacity, limit).unwrap();
                        let writer = Writer {
                            left: all.chunks(size).map(<[u8]>::to_vec).collect(),
                            asked: false,
                            finish: true,
                        };
                        let (got, ended) = carry(&mut pipe, writer, capacity, lag);
                        assert_eq!(got, all, "capacity {capacity}, limit {limit}, size {size}");
                        assert!(ended);
                    }
                }
            }
        }
    }

    /// A reader that never releases stops the writer at the capacity:
    /// nothing more is granted, and nothing is lost.
    #[test]
    fn a_reader_that_holds_its_segment_stops_the_writer() {
        let mut pipe: Pipe<Buf, 4> = Pipe::new(1, 10, usize::MAX).unwrap();
        let writer = Writer {
            left: text(40).chunks(4).map(<[u8]>::to_vec).collect(),
            asked: false,
            finish: false,
        };
        let (got, ended) = carry(&mut pipe, writer, 10, usize::MAX);
        assert_eq!(got, &text(40)[..4]);
        assert!(!ended);
        assert_eq!(pipe.charged(false), 10);
    }

    /// An end that closes while the other can still write fails the
    /// connection for the other end and is itself told only that it closed.
    #[test]
    fn closing_under_a_writer_fails_the_other_end() {
        let mut pipe: Pipe<Buf, 4> = Pipe::new(1, 10, usize::MAX).unwrap();
        pipe.take(true, Command::Close);
        assert!(matches!(pipe.give(true), Some(Event::Closed)));
        assert!(pipe.give(true).is_none());
        assert!(matches!(pipe.give(false), Some(Event::Failed(_))));
        pipe.take(false, Command::RequestWrite { maximum: 5 });
        assert!(pipe.give(false).is_none());
    }

    /// After both ends finish and close, each is told the end and that it
    /// closed, and nothing stays charged.
    #[test]
    fn a_clean_close_from_both_ends() {
        let mut pipe: Pipe<Buf, 4> = Pipe::new(1, 10, usize::MAX).unwrap();
        pipe.take(false, Command::FinishWrite);
        assert!(matches!(
            pipe.give(true),
            Some(Event::Ended(ReceiveEnd::Normal))
        ));
        pipe.take(true, Command::Close);
        let mut first = Vec::new();
        while let Some(event) = pipe.give(false) {
            first.push(event);
        }
        assert!(
            first
                .iter()
                .any(|event| matches!(event, Event::Ended(ReceiveEnd::Normal)))
        );
        assert!(
            first
                .iter()
                .any(|event| matches!(event, Event::WriteFinished))
        );
        pipe.take(false, Command::Close);
        assert!(matches!(pipe.give(false), Some(Event::Closed)));
        assert_eq!(pipe.charged(false) + pipe.charged(true), 0);
    }
}
