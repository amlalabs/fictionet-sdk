//! The byte-stream service as items: what a provider (a memory pipe, TCP,
//! TLS over TCP, a QUIC stream) takes from the protocol above it and gives
//! it. The names are those of `ByteStream.Service` in
//! `core/verification/byte-stream-spec`: `Command`, `Event`, `Lease`,
//! `ReceiveEnd`, `Failure`. A span is `Octets<B>`: the provider and its
//! user pass buffer handles, never copies.

pub use super::octets::{Octets, SHORT, Short};

/// Names one write grant or one received span of one provider instance
/// (`Lease`).
#[derive(Clone, Copy)]
pub struct Lease {
    pub incarnation: u64,
    pub id: u64,
}

impl Lease {
    /// The same lease.
    pub fn same(&self, other: &Lease) -> bool {
        (self.incarnation == other.incarnation) & (self.id == other.id)
    }
}

/// How the receiving direction ended (`ReceiveEnd`).
#[derive(Clone, Copy)]
pub enum ReceiveEnd {
    /// The peer finished cleanly: TCP FIN, or TLS close_notify.
    Normal,
    /// It ended without proof of a clean end, such as TCP FIN under TLS
    /// without close_notify (RFC 8446 section 6.1).
    Truncated,
}

/// A transport failure: the provider's cause, which its user does not
/// interpret (`Failure`).
#[derive(Clone, Copy)]
pub struct Failure {
    pub code: u64,
}

/// What the user above gives the provider (`Command`).
pub enum Command<B> {
    /// Asks for a write grant of at most `maximum` octets. The user holds
    /// at most one such demand.
    RequestWrite { maximum: usize },
    /// Writes `span` under `grant`: never empty, never more than granted.
    Write { span: Octets<B>, grant: Lease },
    /// Gives back an unused grant.
    ReturnWrite(Lease),
    /// Releases a received span.
    ReleaseRx(Lease),
    /// Shuts the send half after every octet written so far. The receive
    /// half stays.
    FinishWrite,
    /// Finishes writing, then disposes of the connection.
    Close,
    /// Destroys the connection now.
    Abort,
}

/// What the provider gives the user above (`Event`).
pub enum Event<B> {
    /// Received octets, in order, held under `lease` until `ReleaseRx`.
    Data { span: Octets<B>, lease: Lease },
    /// Room for one write of at most `capacity` octets, reserved under
    /// `lease`.
    WriteGrant { lease: Lease, capacity: usize },
    /// The receiving direction ended, after all its octets.
    Ended(ReceiveEnd),
    /// The transport failed.
    Failed(Failure),
    /// The span written under this grant left the provider's storage.
    /// This is not an acknowledgment.
    WriteReleased(Lease),
    /// Every octet written and the end of writing went to the transport.
    WriteFinished,
    /// The connection is closed. Live leases stay live.
    Closed,
}
