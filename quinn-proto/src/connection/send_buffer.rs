use std::{
    collections::VecDeque,
    ops::{Deref, Range},
};

use bytes::{Buf, Bytes};
use fictionet_buf::{Budget, Charge, Chunk};

use super::places::make_room;
use crate::{range_set::RangeSet, VarInt};

/// An owned send range. Charged chunks keep their backing and leases through
/// retransmission; ordinary byte buffers remain supported by the upstream API.
#[derive(Debug)]
pub(super) enum Segment {
    Bytes(Bytes),
    Chunk(Chunk),
}

impl Segment {
    fn advance(&mut self, n: usize) {
        match self {
            Self::Bytes(bytes) => bytes.advance(n),
            Self::Chunk(chunk) => chunk.advance(n),
        }
    }
}

impl Deref for Segment {
    type Target = [u8];

    fn deref(&self) -> &[u8] {
        match self {
            Self::Bytes(bytes) => bytes,
            Self::Chunk(chunk) => chunk,
        }
    }
}

impl From<Bytes> for Segment {
    fn from(bytes: Bytes) -> Self {
        Self::Bytes(bytes)
    }
}

impl From<&'static [u8]> for Segment {
    fn from(bytes: &'static [u8]) -> Self {
        Self::Bytes(Bytes::from_static(bytes))
    }
}

/// Buffer of outgoing retransmittable stream data
///
/// Its descriptors are charged to the budget it is made with before they
/// are allocated, and kept for reuse once acknowledged.
#[derive(Debug)]
pub(super) struct SendBuffer {
    /// Data queued by the application but not yet acknowledged. May or may not have been sent.
    unacked_segments: VecDeque<Segment>,
    /// Pays for `unacked_segments`' allocation; declared after it, so it is
    /// released after the descriptors are freed
    charge: Charge,
    /// Total size of `unacked_segments`
    unacked_len: usize,
    /// Acknowledged bytes removed from the first segment's view but still held by its allocation
    front_trimmed: usize,
    /// The first offset that hasn't been written by the application, i.e. the offset past the end of `unacked`
    offset: u64,
    /// The first offset that hasn't been sent
    ///
    /// Always lies in (offset - unacked.len())..offset
    unsent: u64,
    /// Acknowledged ranges which couldn't be discarded yet as they don't include the earliest
    /// offset in `unacked`
    // TODO: Recover storage from these by compacting (#700)
    acks: RangeSet,
    /// Previously transmitted ranges deemed lost
    retransmits: RangeSet,
}

impl SendBuffer {
    /// Construct an empty buffer at the initial offset
    pub(super) fn new(budget: &Budget) -> Self {
        Self {
            unacked_segments: VecDeque::new(),
            charge: Charge::nothing(budget),
            unacked_len: 0,
            front_trimmed: 0,
            offset: 0,
            unsent: 0,
            acks: RangeSet::new(),
            retransmits: RangeSet::new(),
        }
    }

    /// Room for one more write, its descriptor paid for, so the caller
    /// takes bytes from the application only once they have a place.
    /// `None` when the budget refuses.
    pub(super) fn place(&mut self) -> Option<Place<'_>> {
        make_room(&mut self.unacked_segments, &mut self.charge).then_some(Place(self))
    }

    /// Discard a range of acknowledged stream data
    pub(super) fn ack(&mut self, mut range: Range<u64>) {
        // Clamp the range to data which is still tracked
        let base_offset = self.offset - self.unacked_len as u64;
        range.start = base_offset.max(range.start);
        range.end = base_offset.max(range.end);

        self.acks.insert(range);

        while self.acks.min() == Some(self.offset - self.unacked_len as u64) {
            let prefix = self.acks.pop_min().unwrap();
            let mut to_advance = (prefix.end - prefix.start) as usize;

            self.unacked_len -= to_advance;
            while to_advance > 0 {
                let front = self
                    .unacked_segments
                    .front_mut()
                    .expect("Expected buffered data");

                if front.len() <= to_advance {
                    to_advance -= front.len();
                    self.unacked_segments.pop_front();
                    self.front_trimmed = 0;
                } else {
                    front.advance(to_advance);
                    self.front_trimmed += to_advance;
                    to_advance = 0;
                }
            }
        }
    }

    /// Compute the next range to transmit on this stream and update state to account for that
    /// transmission.
    ///
    /// `max_len` here includes the space which is available to transmit the
    /// offset and length of the data to send. The caller has to guarantee that
    /// there is at least enough space available to write maximum-sized metadata
    /// (8 byte offset + 8 byte length).
    ///
    /// The method returns a tuple:
    /// - The first return value indicates the range of data to send
    /// - The second return value indicates whether the length needs to be encoded
    ///   in the STREAM frames metadata (`true`), or whether it can be omitted
    ///   since the selected range will fill the whole packet.
    pub(super) fn poll_transmit(&mut self, mut max_len: usize) -> (Range<u64>, bool) {
        debug_assert!(max_len >= 8 + 8);
        let mut encode_length = false;

        if let Some(range) = self.retransmits.pop_min() {
            // Retransmit sent data

            // When the offset is known, we know how many bytes are required to encode it.
            // Offset 0 requires no space
            if range.start != 0 {
                max_len -= VarInt::size(unsafe { VarInt::from_u64_unchecked(range.start) });
            }
            if range.end - range.start < max_len as u64 {
                encode_length = true;
                max_len -= 8;
            }

            let end = range.end.min((max_len as u64).saturating_add(range.start));
            if end != range.end {
                self.retransmits.insert(end..range.end);
            }
            return (range.start..end, encode_length);
        }

        // Transmit new data

        // When the offset is known, we know how many bytes are required to encode it.
        // Offset 0 requires no space
        if self.unsent != 0 {
            max_len -= VarInt::size(unsafe { VarInt::from_u64_unchecked(self.unsent) });
        }
        if self.offset - self.unsent < max_len as u64 {
            encode_length = true;
            max_len -= 8;
        }

        let end = self
            .offset
            .min((max_len as u64).saturating_add(self.unsent));
        let result = self.unsent..end;
        self.unsent = end;
        (result, encode_length)
    }

    /// Returns data which is associated with a range
    ///
    /// This function can return a subset of the range, if the data is stored
    /// in noncontiguous fashion in the send buffer. In this case callers
    /// should call the function again with an incremented start offset to
    /// retrieve more data.
    pub(super) fn get(&self, offsets: Range<u64>) -> &[u8] {
        let base_offset = self.offset - self.unacked_len as u64;

        let mut segment_offset = base_offset;
        for segment in self.unacked_segments.iter() {
            if offsets.start >= segment_offset
                && offsets.start < segment_offset + segment.len() as u64
            {
                let start = (offsets.start - segment_offset) as usize;
                let end = (offsets.end - segment_offset) as usize;

                return &segment[start..end.min(segment.len())];
            }
            segment_offset += segment.len() as u64;
        }

        &[]
    }

    /// Release abandoned data while preserving the final offset for RESET_STREAM
    pub(super) fn discard(&mut self) {
        self.unacked_segments = VecDeque::new();
        self.charge.shrink_to(0);
        self.unacked_len = 0;
        self.front_trimmed = 0;
        self.unsent = self.offset;
        self.acks = RangeSet::new();
        self.retransmits = RangeSet::new();
    }

    /// Queue a range of sent but unacknowledged data to be retransmitted
    pub(super) fn retransmit(&mut self, range: Range<u64>) {
        debug_assert!(range.end <= self.unsent, "unsent data can't be lost");
        self.retransmits.insert(range);
    }

    pub(super) fn retransmit_all_for_0rtt(&mut self) {
        debug_assert_eq!(self.offset, self.unacked_len as u64);
        self.unsent = 0;
    }

    /// First stream offset unwritten by the application, i.e. the offset that the next write will
    /// begin at
    pub(super) fn offset(&self) -> u64 {
        self.offset
    }

    /// Whether all sent data has been acknowledged
    pub(super) fn is_fully_acked(&self) -> bool {
        self.unacked_len == 0
    }

    /// Whether there's data to send
    ///
    /// There may be sent unacknowledged data even when this is false.
    pub(super) fn has_unsent_data(&self) -> bool {
        self.unsent != self.offset || !self.retransmits.is_empty()
    }

    /// Bytes still retained from application writes, including acknowledged data
    pub(super) fn buffered(&self) -> u64 {
        (self.unacked_len + self.front_trimmed) as u64
    }
}

/// A place in a [`SendBuffer`] for one write
pub(super) struct Place<'a>(&'a mut SendBuffer);

/// Observation of production send descriptor calls without connection machinery.
#[cfg(feature = "explore")]
pub mod explore {
    use super::*;
    use fictionet_buf::BudgetSnapshot;

    /// A production send buffer and the budget it charges.
    pub struct Descriptors {
        buffer: SendBuffer,
        budget: Budget,
    }

    /// Every mutable field of the buffer, with bytes represented by their contents.
    /// This fixture admits static byte slices only, so no backing can have a lease,
    /// charge or mutable owner omitted by this snapshot.
    #[derive(Clone, Debug, PartialEq, Eq, Hash)]
    pub struct Snapshot {
        /// Payloads retained by each descriptor, in send order.
        pub segments: Vec<Vec<u8>>,
        /// Reserved descriptor slots.
        pub capacity: usize,
        first_slice: usize,
        /// Charge that covers the descriptor allocation.
        pub charged: usize,
        /// The full budget counters.
        pub budget: BudgetSnapshot,
        /// Retained bytes not yet acknowledged.
        pub unacked_len: usize,
        front_trimmed: usize,
        /// The next offset to write.
        pub offset: u64,
        unsent: u64,
        acks: Vec<Range<u64>>,
        retransmits: Vec<Range<u64>>,
    }

    impl Descriptors {
        /// Construct with room for this many descriptor units, including moves.
        pub fn new(units: usize) -> Self {
            let budget = Budget::new(units * size_of::<Segment>());
            Self {
                buffer: SendBuffer::new(&budget),
                budget,
            }
        }

        /// Admit one byte using the production reservation and write path.
        pub fn write(&mut self) -> bool {
            let Some(place) = self.buffer.place() else {
                return false;
            };
            place.write(b"x".as_slice().into());
            true
        }

        /// Acknowledge a prefix already written by the application.
        pub fn ack(&mut self, end: u64) {
            assert!(end <= self.buffer.offset);
            self.buffer.ack(0..end);
        }

        /// Discard descriptors and release their reservation.
        pub fn discard(&mut self) {
            self.buffer.discard();
        }

        /// Bytes required for a descriptor allocation of this many slots.
        pub fn allocation(capacity: usize) -> usize {
            capacity * size_of::<Segment>()
        }

        /// Read every production field used by subsequent calls.
        pub fn snapshot(&self) -> Snapshot {
            let buffer = &self.buffer;
            Snapshot {
                segments: buffer
                    .unacked_segments
                    .iter()
                    .map(|segment| {
                        let Segment::Bytes(bytes) = segment else {
                            panic!("fixture admitted a charged chunk")
                        };
                        bytes.to_vec()
                    })
                    .collect(),
                capacity: buffer.unacked_segments.capacity(),
                first_slice: buffer.unacked_segments.as_slices().0.len(),
                charged: buffer.charge.bytes(),
                budget: self.budget.explore_snapshot(),
                unacked_len: buffer.unacked_len,
                front_trimmed: buffer.front_trimmed,
                offset: buffer.offset,
                unsent: buffer.unsent,
                acks: buffer.acks.iter().collect(),
                retransmits: buffer.retransmits.iter().collect(),
            }
        }
    }
}

impl Place<'_> {
    /// Append application data to the end of the stream
    pub(super) fn write(self, data: Segment) {
        let buffer = self.0;
        buffer.unacked_len += data.len();
        buffer.offset += data.len() as u64;
        buffer.unacked_segments.push_back(data);
    }
}

#[cfg(kani)]
#[path = "../../../verification/quic/kani/send_descriptors.rs"]
mod descriptor_proofs;

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn send_descriptors_grow_only_after_reservation() {
        use crate::cost::{Charged, Costs, Linear};
        let budget = Budget::unlimited();
        let mut buffer = SendBuffer::new(&budget);
        let mut costs = Costs::new("QUIC send descriptors");
        for _ in 0..64 {
            let before = budget.used();
            costs.step(
                1,
                before,
                Linear {
                    num: 0,
                    den: 1,
                    fixed: 0,
                },
                || {
                    buffer.place().unwrap().write(b"x".as_slice().into());
                    // A growth moves the old descriptors into the new allocation.
                    let moved = if budget.used() > before { before } else { 0 };
                    Charged::new((), budget.used() - before).moved(moved)
                },
            );
        }
        let reserved = budget.used();
        buffer.ack(0..64);
        assert!(buffer.is_fully_acked());
        assert_eq!(budget.used(), reserved);
        // The acknowledged descriptors remain available without growing again.
        for _ in 0..64 {
            buffer.place().unwrap().write(b"y".as_slice().into());
        }
        assert_eq!(budget.used(), reserved);
        buffer.discard();
        assert_eq!(budget.used(), 0);
        assert_eq!(buffer.offset(), 128);
        costs.print();
    }

    #[test]
    fn send_descriptor_refusal_allocates_nothing() {
        use crate::cost::{Charged, Costs, Linear};
        let budget = Budget::new(0);
        let mut buffer = SendBuffer::new(&budget);
        let mut costs = Costs::new("QUIC send descriptor refusal");
        let admitted = costs.step(
            1,
            0,
            Linear {
                num: 0,
                den: 1,
                fixed: 0,
            },
            || Charged::new(buffer.place().is_some(), budget.used()),
        );
        assert!(!admitted);
        assert_eq!(buffer.unacked_segments.capacity(), 0);
        assert_eq!(buffer.offset(), 0);
        assert_eq!(budget.used(), 0);
    }

    #[test]
    fn charged_backing_survives_loss_and_partial_acknowledgment() {
        use fictionet_buf::Budget;
        use std::sync::{
            atomic::{AtomicUsize, Ordering},
            Arc,
        };

        struct Lease(Arc<AtomicUsize>);
        impl fictionet_buf::Lease for Lease {}
        impl Drop for Lease {
            fn drop(&mut self) {
                self.0.fetch_add(1, Ordering::SeqCst);
            }
        }

        for reset in [false, true] {
            let budget = Budget::new(8);
            let released = Arc::new(AtomicUsize::new(0));
            let mut chunk = Chunk::copy_of(&budget, b"abcdefgh").unwrap();
            assert!(chunk.hold(Lease(released.clone())).is_ok());
            let pointer = chunk.as_ptr();
            let mut buffer = SendBuffer::new(&Budget::unlimited());
            buffer.place().unwrap().write(Segment::Chunk(chunk));
            assert_eq!(buffer.get(0..8).as_ptr(), pointer);
            assert_eq!(buffer.poll_transmit(64).0, 0..8);
            buffer.retransmit(2..6);
            assert_eq!(buffer.poll_transmit(64).0, 2..6);
            assert_eq!(buffer.get(2..6), b"cdef");
            buffer.ack(4..8);
            buffer.ack(0..3);
            assert_eq!(buffer.get(3..8), b"defgh");
            assert_eq!(budget.used(), 8);
            assert_eq!(released.load(Ordering::SeqCst), 0);
            if reset {
                buffer.discard();
            } else {
                buffer.ack(3..4);
            }
            assert_eq!(buffer.offset(), 8);
            assert!(buffer.is_fully_acked());
            assert_eq!(budget.used(), 0);
            assert_eq!(released.load(Ordering::SeqCst), 1);
            drop(buffer);
            assert_eq!(released.load(Ordering::SeqCst), 1);
        }
    }

    #[test]
    fn fragment_with_length() {
        let mut buf = SendBuffer::new(&Budget::unlimited());
        const MSG: &[u8] = b"Hello, world!";
        buf.place().unwrap().write(MSG.into());
        // 0 byte offset => 19 bytes left => 13 byte data isn't enough
        // with 8 bytes reserved for length 11 payload bytes will fit
        assert_eq!(buf.poll_transmit(19), (0..11, true));
        assert_eq!(
            buf.poll_transmit(MSG.len() + 16 - 11),
            (11..MSG.len() as u64, true)
        );
        assert_eq!(
            buf.poll_transmit(58),
            (MSG.len() as u64..MSG.len() as u64, true)
        );
    }

    #[test]
    fn fragment_without_length() {
        let mut buf = SendBuffer::new(&Budget::unlimited());
        const MSG: &[u8] = b"Hello, world with some extra data!";
        buf.place().unwrap().write(MSG.into());
        // 0 byte offset => 19 bytes left => can be filled by 34 bytes payload
        assert_eq!(buf.poll_transmit(19), (0..19, false));
        assert_eq!(
            buf.poll_transmit(MSG.len() - 19 + 1),
            (19..MSG.len() as u64, false)
        );
        assert_eq!(
            buf.poll_transmit(58),
            (MSG.len() as u64..MSG.len() as u64, true)
        );
    }

    #[test]
    fn reserves_encoded_offset() {
        let mut buf = SendBuffer::new(&Budget::unlimited());

        // Pretend we have more than 1 GB of data in the buffer
        let chunk: Bytes = Bytes::from_static(&[0; 1024 * 1024]);
        for _ in 0..1025 {
            buf.place().unwrap().write(chunk.clone().into());
        }

        const SIZE1: u64 = 64;
        const SIZE2: u64 = 16 * 1024;
        const SIZE3: u64 = 1024 * 1024 * 1024;

        // Offset 0 requires no space
        assert_eq!(buf.poll_transmit(16), (0..16, false));
        buf.retransmit(0..16);
        assert_eq!(buf.poll_transmit(16), (0..16, false));
        let mut transmitted = 16u64;

        // Offset 16 requires 1 byte
        assert_eq!(
            buf.poll_transmit((SIZE1 - transmitted + 1) as usize),
            (transmitted..SIZE1, false)
        );
        buf.retransmit(transmitted..SIZE1);
        assert_eq!(
            buf.poll_transmit((SIZE1 - transmitted + 1) as usize),
            (transmitted..SIZE1, false)
        );
        transmitted = SIZE1;

        // Offset 64 requires 2 bytes
        assert_eq!(
            buf.poll_transmit((SIZE2 - transmitted + 2) as usize),
            (transmitted..SIZE2, false)
        );
        buf.retransmit(transmitted..SIZE2);
        assert_eq!(
            buf.poll_transmit((SIZE2 - transmitted + 2) as usize),
            (transmitted..SIZE2, false)
        );
        transmitted = SIZE2;

        // Offset 16384 requires requires 4 bytes
        assert_eq!(
            buf.poll_transmit((SIZE3 - transmitted + 4) as usize),
            (transmitted..SIZE3, false)
        );
        buf.retransmit(transmitted..SIZE3);
        assert_eq!(
            buf.poll_transmit((SIZE3 - transmitted + 4) as usize),
            (transmitted..SIZE3, false)
        );
        transmitted = SIZE3;

        // Offset 1GB requires 8 bytes
        assert_eq!(
            buf.poll_transmit(chunk.len() + 8),
            (transmitted..transmitted + chunk.len() as u64, false)
        );
        buf.retransmit(transmitted..transmitted + chunk.len() as u64);
        assert_eq!(
            buf.poll_transmit(chunk.len() + 8),
            (transmitted..transmitted + chunk.len() as u64, false)
        );
    }

    #[test]
    fn multiple_segments() {
        let mut buf = SendBuffer::new(&Budget::unlimited());
        const MSG: &[u8] = b"Hello, world!";
        const MSG_LEN: u64 = MSG.len() as u64;

        const SEG1: &[u8] = b"He";
        buf.place().unwrap().write(SEG1.into());
        const SEG2: &[u8] = b"llo,";
        buf.place().unwrap().write(SEG2.into());
        const SEG3: &[u8] = b" w";
        buf.place().unwrap().write(SEG3.into());
        const SEG4: &[u8] = b"o";
        buf.place().unwrap().write(SEG4.into());
        const SEG5: &[u8] = b"rld!";
        buf.place().unwrap().write(SEG5.into());

        assert_eq!(aggregate_unacked(&buf), MSG);

        assert_eq!(buf.poll_transmit(16), (0..8, true));
        assert_eq!(buf.get(0..5), SEG1);
        assert_eq!(buf.get(2..8), SEG2);
        assert_eq!(buf.get(6..8), SEG3);

        assert_eq!(buf.poll_transmit(16), (8..MSG_LEN, true));
        assert_eq!(buf.get(8..MSG_LEN), SEG4);
        assert_eq!(buf.get(9..MSG_LEN), SEG5);

        assert_eq!(buf.poll_transmit(42), (MSG_LEN..MSG_LEN, true));

        // Now drain the segments
        buf.ack(0..1);
        assert_eq!(aggregate_unacked(&buf), &MSG[1..]);
        buf.ack(0..3);
        assert_eq!(aggregate_unacked(&buf), &MSG[3..]);
        buf.ack(3..5);
        assert_eq!(aggregate_unacked(&buf), &MSG[5..]);
        buf.ack(7..9);
        assert_eq!(aggregate_unacked(&buf), &MSG[5..]);
        buf.ack(4..7);
        assert_eq!(aggregate_unacked(&buf), &MSG[9..]);
        buf.ack(0..MSG_LEN);
        assert_eq!(aggregate_unacked(&buf), &[] as &[u8]);
    }

    #[test]
    fn retransmit() {
        let mut buf = SendBuffer::new(&Budget::unlimited());
        const MSG: &[u8] = b"Hello, world with extra data!";
        buf.place().unwrap().write(MSG.into());
        // Transmit two frames
        assert_eq!(buf.poll_transmit(16), (0..16, false));
        assert_eq!(buf.poll_transmit(16), (16..23, true));
        // Lose the first, but not the second
        buf.retransmit(0..16);
        // Ensure we only retransmit the lost frame, then continue sending fresh data
        assert_eq!(buf.poll_transmit(16), (0..16, false));
        assert_eq!(buf.poll_transmit(16), (23..MSG.len() as u64, true));
        // Lose the second frame
        buf.retransmit(16..23);
        assert_eq!(buf.poll_transmit(16), (16..23, true));
    }

    #[test]
    fn ack() {
        let mut buf = SendBuffer::new(&Budget::unlimited());
        const MSG: &[u8] = b"Hello, world!";
        buf.place().unwrap().write(MSG.into());
        assert_eq!(buf.poll_transmit(16), (0..8, true));
        buf.ack(0..8);
        assert_eq!(aggregate_unacked(&buf), &MSG[8..]);
    }

    #[test]
    fn reordered_ack() {
        let mut buf = SendBuffer::new(&Budget::unlimited());
        const MSG: &[u8] = b"Hello, world with extra data!";
        buf.place().unwrap().write(MSG.into());
        assert_eq!(buf.poll_transmit(16), (0..16, false));
        assert_eq!(buf.poll_transmit(16), (16..23, true));
        buf.ack(16..23);
        assert_eq!(aggregate_unacked(&buf), MSG);
        buf.ack(0..16);
        assert_eq!(aggregate_unacked(&buf), &MSG[23..]);
        assert!(buf.acks.is_empty());
    }

    fn aggregate_unacked(buf: &SendBuffer) -> Vec<u8> {
        let mut result = Vec::new();
        for segment in buf.unacked_segments.iter() {
            result.extend_from_slice(&segment[..]);
        }
        result
    }
}
