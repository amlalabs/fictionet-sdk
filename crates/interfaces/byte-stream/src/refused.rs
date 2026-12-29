use core::fmt;

use crate::Command;

/// A command that was not taken, given back as it was. Nothing else changed.
///
/// `why` says whether to try again. After [`Refusal::Full`] the same command is taken once
/// there is room. After any other reason it is refused for good.
pub struct Refused<B> {
    /// The command.
    pub command: Command<B>,
    /// Why it was not taken.
    pub why: Refusal,
}

/// Why a write was refused.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Refusal {
    /// There is no room now. **Try again** when there is.
    Full,
    /// The stream has closed or failed, or was told to finish writing. It takes no more writes.
    ///
    /// This can happen to a correct program: the other side may end the connection at any time.
    /// Drop the write. [`Event::Failed`](crate::Event::Failed) says that the connection failed.
    Ended,
    /// The write has no octets.
    Empty,
    /// The segment is too long.
    Segment {
        /// Its length.
        bytes: usize,
        /// The longest that is taken.
        most: usize,
    },
    /// The segment's buffer is too large, however short the segment.
    Backing {
        /// The size of the buffer.
        bytes: usize,
        /// The largest that is taken.
        most: usize,
    },
}

impl<B> fmt::Debug for Refused<B> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Refused")
            .field("why", &self.why)
            .finish_non_exhaustive()
    }
}

impl<B> fmt::Display for Refused<B> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.why.fmt(f)
    }
}

impl<B> core::error::Error for Refused<B> {}

impl fmt::Display for Refusal {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Full => f.write_str("the stream has no room now"),
            Self::Ended => f.write_str("the stream takes no more writes"),
            Self::Empty => f.write_str("the write has no octets"),
            Self::Segment { bytes, most } => {
                write!(
                    f,
                    "a segment of {bytes} octets, and the stream takes {most}"
                )
            }
            Self::Backing { bytes, most } => {
                write!(f, "a buffer of {bytes} octets, and the stream takes {most}")
            }
        }
    }
}
