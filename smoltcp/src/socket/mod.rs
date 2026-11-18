//! TCP sockets with explicit receive and send buffers.

use crate::time::Instant;

/// The TCP socket, its state and its options.
pub mod tcp;

/// Gives an indication on the next time the socket should be polled.
#[derive(Debug, PartialOrd, Ord, PartialEq, Eq, Clone, Copy)]
pub enum PollAt {
    /// The socket needs to be polled immediately.
    Now,
    /// The socket needs to be polled at the given [`Instant`].
    Time(Instant),
    /// The socket does not need to be polled unless there are external changes.
    Ingress,
}
