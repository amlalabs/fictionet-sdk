//! Owned byte ranges waiting at a stream boundary. The queue reserves room
//! before a pull, and returning a refused push preserves its ownership.

use crate::Refusal;
use fictionet_core::Queue;
use fictionet_core::byte_stream::octets::Octets;

/// A bounded queue of owned ranges.
///
/// `capacity` counts visible octets;
/// `backing` bounds the full exposed buffer of each retained range. Together
/// with `SLOTS` this bounds both queued bytes and pinned backing storage.
/// The world's buffer contract accounts for allocation overhead and storage
/// not exposed by `AsRef`, as described by `Octets::backing_len`.
#[derive(Clone)]
pub struct Buffers<B, const SLOTS: usize> {
    queue: Queue<Octets<B>, SLOTS>,
    capacity: usize,
    segment: usize,
    backing: usize,
    charged: usize,
}

impl<B: AsRef<[u8]>, const SLOTS: usize> Buffers<B, SLOTS> {
    /// An empty queue. One maximum-size segment must fit its byte budget.
    #[must_use]
    pub fn new(capacity: usize, segment: usize, backing: usize) -> Option<Self> {
        if (SLOTS == 0) | (segment == 0) | (segment > capacity) {
            return None;
        }
        Some(Self {
            queue: Queue::new(),
            capacity,
            segment,
            backing,
            charged: 0,
        })
    }

    /// Reserves enough room for any next range within the configured
    /// segment and backing limits, without inspecting that range.
    pub const fn room(&self) -> bool {
        (self.queue.len() < SLOTS) & (self.charged <= self.capacity - self.segment)
    }

    /// The number of retained ranges.
    pub const fn len(&self) -> usize {
        self.queue.len()
    }

    /// Whether no range is retained.
    pub const fn is_empty(&self) -> bool {
        self.queue.is_empty()
    }

    /// Visible octets retained by this queue.
    pub const fn charged(&self) -> usize {
        self.charged
    }

    /// The largest range the neighboring producer may offer.
    pub const fn segment_limit(&self) -> usize {
        self.segment
    }

    /// Accepts a whole range or returns it unchanged. The exact size check
    /// can admit a short range even when `room` cannot promise the largest
    /// permitted next range. Empty ranges consume no descriptor.
    ///
    /// # Errors
    ///
    /// Returns `span` unchanged, and the queue unchanged, when it is empty,
    /// longer than the segment limit, keeps alive more backing storage than
    /// the backing limit, does not fit in the capacity left, or finds all
    /// `SLOTS` slots taken.
    pub fn push(&mut self, span: Octets<B>) -> Result<(), Octets<B>> {
        let size = span.len();
        if (size == 0)
            | (size > self.segment)
            | (span.backing_len() > self.backing)
            | (size > self.capacity - self.charged)
        {
            return Err(span);
        }
        match self.queue.push(span) {
            Ok(()) => {
                self.charged += size;
                Ok(())
            }
            Err(span) => Err(span),
        }
    }

    /// Why [`push`](Self::push) refuses `span` now.
    pub(crate) fn refusal(&self, span: &Octets<B>) -> Refusal {
        let bytes = span.len();
        let backing_bytes = span.backing_len();
        if bytes == 0 {
            Refusal::Empty
        } else if bytes > self.segment {
            Refusal::Segment {
                bytes,
                most: self.segment,
            }
        } else if backing_bytes > self.backing {
            Refusal::Backing {
                bytes: backing_bytes,
                most: self.backing,
            }
        } else {
            Refusal::Full
        }
    }

    /// The oldest range, read where it sits; `pop` would give it.
    pub const fn front(&self) -> Option<&Octets<B>> {
        self.queue.front()
    }

    /// Moves the oldest range to its next owner, without copying its bytes.
    /// That owner is responsible for charging the retained backing storage.
    pub fn pop(&mut self) -> Option<Octets<B>> {
        match self.queue.pop() {
            Some(span) => {
                self.charged -= span.len();
                Some(span)
            }
            None => None,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use alloc::rc::Rc;

    #[test]
    fn failed_push_returns_the_same_buffer_and_keeps_the_queue() {
        let mut queue: Buffers<Rc<[u8]>, 1> = Buffers::new(4, 4, 8).unwrap();
        let first: Rc<[u8]> = Rc::from([1, 2, 3, 4]);
        assert!(queue.room());
        assert!(queue.push(Octets::new(first.clone())).is_ok());
        assert!(!queue.room());
        let second: Rc<[u8]> = Rc::from([5]);
        let Err(Octets::Range(returned)) = queue.push(Octets::new(second.clone())) else {
            panic!("full queue must return its input")
        };
        assert!(Rc::ptr_eq(returned.buffer(), &second));
        assert_eq!(queue.charged(), 4);
        let Some(Octets::Range(read)) = queue.pop() else {
            panic!("first range")
        };
        assert!(Rc::ptr_eq(read.buffer(), &first));
        assert_eq!(read.as_ref(), &[1, 2, 3, 4]);
        assert!(queue.is_empty());
        assert_eq!(queue.charged(), 0);
        assert!(queue.room());
    }

    #[test]
    fn visible_space_does_not_authorize_unbounded_backing_storage() {
        let mut queue: Buffers<Rc<[u8]>, 4> = Buffers::new(8, 4, 8).unwrap();
        let big: Rc<[u8]> = Rc::from([7; 4096]);
        assert!(queue.push(Octets::new(big).part(0, 1)).is_err());
        assert!(queue.is_empty());
        assert_eq!(queue.charged(), 0);
    }
}
