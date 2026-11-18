//! The owned byte-stream boundary.
//!
//! A producer keeps a write until the consumer has Room; a pull transfers
//! its buffer owner without copying.
//! Both sides agree on the largest segment and backing buffer beforehand.
//! Received ranges remain valid independently of the provider's lifetime.

pub use super::octets::{Octets, SHORT, Short};

/// How the receiving direction ended.
#[derive(Clone, Copy)]
pub enum ReceiveEnd {
    /// TCP FIN, QUIC FIN after all bytes, or authenticated TLS `close_notify`.
    Normal,
    /// Transport EOF without an authenticated TLS `close_notify`.
    Truncated,
}

/// The provider's transport error code.
#[derive(Clone, Copy)]
pub struct Failure {
    /// The code; the provider gives it its meaning.
    pub code: u64,
}

/// A command that uses no data slot.
///
/// Control has its own input and Room, independent of the data budget.
/// A finish seals only writes already accepted. A producer with queued
/// bytes uses the ordered Command stream to finish after those bytes.
#[derive(Clone, Copy)]
pub enum Control {
    /// Shut the send half after the writes already accepted.
    FinishWrite,
    /// Finish writing and dispose of the connection.
    Close,
    /// Destroy the connection immediately.
    Abort,
}

/// Ordered input from the user. A refused direct call returns this owner.
pub enum Command<B> {
    /// A nonempty range within the joint segment and backing limits.
    Write {
        /// The octets to send.
        span: Octets<B>,
    },
    /// Shut the send half after all previously accepted writes.
    FinishWrite,
    /// Finish writing and dispose of the connection.
    Close,
    /// Destroy the connection immediately.
    Abort,
}

/// Output to the user. There are no buffer identifiers or release messages.
pub enum Event<B> {
    /// Received octets in order. The next owner accounts for their storage.
    Data {
        /// The octets received.
        span: Octets<B>,
    },
    /// The receiving direction ended after its last octet.
    Ended(ReceiveEnd),
    /// Only reception failed, such as QUIC `RESET_STREAM`. The send half
    /// remains independent; already transferred ranges remain valid.
    ReadFailed(Failure),
    /// Only sending failed, such as QUIC `STOP_SENDING` followed by reset.
    /// This never certifies delivery of the accepted writes.
    WriteFailed(Failure),
    /// Both directions failed, such as TCP reset or a connection error.
    Failed(Failure),
    /// The accepted writes and their end left the send queue, not an ACK.
    WriteFinished,
    /// The connection is disposed of after `Close` or `Abort`. No event
    /// follows.
    Closed,
}
