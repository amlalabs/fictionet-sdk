#![no_std]

//! A byte stream: one connection, between a provider (one TCP connection,
//! TLS, one QUIC stream) and a user (HTTP/1, HTTP/2, TLS, SSH, Modbus, DNS
//! over TCP).
//!
//! Down: write a span, finish writing, close, abort ([`Command`]). Up: data,
//! ended (normal or truncated), read failed, write failed, failed, write
//! finished, closed ([`Event`]). It is the only interface with laws of its
//! own, from RFC 9293 2.2 and 3.6, RFC 8446 6.1, and RFC 9000 3.1, 3.2 and
//! 4.5.
//!
//! A producer keeps a write until the consumer has room; a pull transfers
//! its buffer owner without copying. Both sides agree on the largest segment
//! and backing buffer beforehand. Received ranges remain valid independently
//! of the provider's lifetime. A span is core's [`Octets`], the owned range
//! every layer moves.
//!
//! [`pipe`] is a provider of this interface on both ends: a bounded duplex
//! pipe, proved to keep those laws. [`socket`] adapts one TCP socket facade to
//! the same interface.

// The laws are `ByteStream.Service` in `rfc/byte-stream/ByteStream/Service.lean`;
// the proofs of `pipe` are in this crate's `verification`.

#[cfg(test)]
extern crate alloc;

mod buffers;
pub mod pipe;
mod refused;
pub mod socket;

pub use buffers::Buffers;
use fictionet_core::byte_stream::octets::Octets;
pub use refused::{Refusal, Refused};

/// The largest segment that one side hands to the other. A segment is the range of octets in
/// one [`Command::Write`] or [`Event::Data`].
///
/// The provider and the user of a stream must agree on it. Set it at one of them, and make the
/// other with what the first one says.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Segment {
    /// The most octets of one segment.
    pub bytes: usize,
    /// The largest buffer that one segment keeps in memory. A segment can be a part of a buffer.
    pub backing_bytes: usize,
}

impl Segment {
    /// Segments of up to `bytes` octets, in buffers of up to `bytes` octets.
    #[must_use]
    pub const fn new(bytes: usize) -> Self {
        Self {
            bytes,
            backing_bytes: bytes,
        }
    }
}

/// How the receiving direction ended.
#[derive(Clone, Copy, Debug)]
pub enum ReceiveEnd {
    /// TCP FIN, QUIC FIN after all bytes, or authenticated TLS `close_notify`.
    Normal,
    /// Transport EOF without an authenticated TLS `close_notify`.
    Truncated,
}

/// The provider's transport error code.
#[derive(Clone, Copy, Debug)]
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
#[derive(Debug)]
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
#[derive(Debug)]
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
