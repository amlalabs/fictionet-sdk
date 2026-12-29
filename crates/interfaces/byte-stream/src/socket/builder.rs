use core::fmt;
use core::marker::PhantomData;

use super::{SocketStream, State};
use crate::Segment;

/// Why a [`SocketStream`] was not made.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SizeError {
    /// `N` is 0.
    NoSlots,
    /// The largest segment has no octets.
    NoSegment,
    /// The largest buffer is smaller than the largest segment.
    Backing {
        /// The buffer's size.
        bytes: usize,
        /// The least that would do.
        least: usize,
    },
    /// The queue has no room for the largest segment.
    Queue {
        /// The queue's size.
        bytes: usize,
        /// The least that would do.
        least: usize,
    },
}

impl fmt::Display for SizeError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::NoSlots => f.write_str("a stream with no slots"),
            Self::NoSegment => f.write_str("segments of 0 octets"),
            Self::Backing { bytes, least } => {
                write!(f, "a buffer of {bytes} octets, and a segment needs {least}")
            }
            Self::Queue { bytes, least } => {
                write!(f, "a queue of {bytes} octets, and a segment needs {least}")
            }
        }
    }
}

impl core::error::Error for SizeError {}

/// The settings of a [`SocketStream`] that is still to be made: see [`SocketStream::builder`].
#[must_use = "a builder makes nothing until build"]
pub struct Builder<B, const N: usize> {
    largest: Segment,
    queue_bytes: Option<usize>,
    made: PhantomData<B>,
}

impl<B, const N: usize> fmt::Debug for Builder<B, N> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Builder")
            .field("largest", &self.largest)
            .field("queue_bytes", &self.queue_bytes)
            .finish_non_exhaustive()
    }
}

impl<B: AsRef<[u8]>, const N: usize> SocketStream<B, N> {
    /// A stream that takes and gives segments of up to `largest`.
    ///
    /// Take `largest` from what stands above the stream, so that the two agree: a TLS server
    /// says it as `largest_segment`. A write that is larger is refused by
    /// [`take`](Self::take), with its size.
    ///
    /// `N` is how many segments can wait in each direction.
    pub const fn builder(largest: Segment) -> Builder<B, N> {
        Builder {
            largest,
            queue_bytes: None,
            made: PhantomData,
        }
    }
}

impl<B: AsRef<[u8]>, const N: usize> Builder<B, N> {
    /// The most octets that wait in each direction. The default is two of the largest segments.
    ///
    /// Measured with TLS above, in segments of 8,192 octets: with room for one segment a bulk
    /// transfer was 10 % slower than with two, and four or eight were no faster. Short answers
    /// took the same time with each.
    pub const fn queue_bytes(mut self, bytes: usize) -> Self {
        self.queue_bytes = Some(bytes);
        self
    }

    /// Makes the stream, open and empty.
    ///
    /// # Errors
    ///
    /// [`SizeError`] when the sizes do not fit each other.
    pub fn build(self) -> Result<SocketStream<B, N>, SizeError> {
        let Segment {
            bytes: segment,
            backing_bytes: backing,
        } = self.largest;
        if N == 0 {
            return Err(SizeError::NoSlots);
        }
        if segment == 0 {
            return Err(SizeError::NoSegment);
        }
        if backing < segment {
            return Err(SizeError::Backing {
                bytes: backing,
                least: segment,
            });
        }
        let queue = match self.queue_bytes {
            Some(bytes) => bytes,
            None => segment.saturating_add(segment),
        };
        match State::new(queue, segment, backing) {
            Some(state) => Ok(SocketStream { state }),
            None => Err(SizeError::Queue {
                bytes: queue,
                least: segment,
            }),
        }
    }
}
