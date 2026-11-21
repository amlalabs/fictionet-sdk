//! What the engine keeps in the caller's pools: a row per receive port, the
//! datagrams it holds for each, threaded through the entry pool, and the
//! ICMP errors waiting to go up, threaded through the report pool. Nothing
//! the engine owes is built until it is pulled: an entry keeps the octets
//! where they arrived and the few facts the record is made from.

use crate::{Address, IcmpMessage, ReceivePort, SendResult, TransportError};
use fictionet_core::pool::Id;

/// One receive port's row: the port, what its unread datagrams take, its
/// queue of them, and its link in the port index.
///
/// The oldest unread datagram sits in the row itself; the rest wait in
/// entries.
pub struct Row<B> {
    /// The receive port (`Udp.ReceivePort`).
    pub(crate) port: ReceivePort,
    /// Octets of unread datagrams, headers included.
    pub(crate) used: usize,
    /// ICMP error reports for this port waiting to go up.
    pub(crate) reports: usize,
    /// The oldest unread datagram.
    pub(crate) first: Option<Owed<B>>,
    /// The entry of the second oldest unread datagram.
    pub(crate) head: Option<Id>,
    /// The entry of the newest unread datagram, when there are two or more.
    pub(crate) tail: Option<Id>,
    /// The next row in the same bucket of the port index.
    pub(crate) bucket_next: Option<Id>,
}

impl<B> Row<B> {
    /// A new row for `port`, ahead of `bucket_next` in its bucket, with
    /// nothing unread.
    pub(crate) const fn new(port: ReceivePort, bucket_next: Option<Id>) -> Self {
        Self {
            port,
            used: 0,
            reports: 0,
            first: None,
            head: None,
            tail: None,
            bucket_next,
        }
    }
}

/// A datagram held for a receive port until a receive request takes it.
///
/// It keeps its data (the part of the packet after the header), its IP
/// options, and the facts `Udp.Held` is made from.
pub struct Owed<B> {
    /// The data, read where it arrived.
    pub(crate) data: B,
    /// The IP options received with it.
    pub(crate) options: B,
    /// The rest of what `Udp.Held` is made from.
    pub(crate) facts: Facts,
}

/// What a held datagram's record is made from besides its octets.
#[derive(Copy)]
pub struct Facts {
    /// The source in the IP header.
    pub(crate) source: Address,
    /// The destination in the IP header.
    pub(crate) destination: Address,
    /// IP's specific destination.
    pub(crate) specific: Option<Address>,
    /// The Source Port field.
    pub(crate) src_port: u16,
    /// The Destination Port field.
    pub(crate) dst_port: u16,
    /// The Length field: the octets the datagram takes of its row's receive
    /// buffer, header included.
    pub(crate) length: u16,
    /// The received TOS.
    pub(crate) tos: u8,
    /// The datagram carried a checksum.
    pub(crate) checksummed: bool,
}

// Written out: a derived clone translates to an axiom.
#[allow(clippy::expl_impl_clone_on_copy)]
impl Clone for Facts {
    fn clone(&self) -> Self {
        *self
    }
}

/// One queue entry: a held datagram, and the next entry of its queue.
pub struct Entry<B> {
    /// The datagram.
    pub(crate) owed: Owed<B>,
    /// The next entry of the same queue.
    pub(crate) next: Option<Id>,
}

/// An ICMP error waiting to go up to the receive port it is for, and the
/// next report waiting after it.
pub struct Report<B> {
    /// The error.
    pub(crate) e: TransportError<B, IcmpMessage>,
    /// The handle of the receive port it is for.
    pub(crate) row: Id,
    /// That receive port.
    pub(crate) port: ReceivePort,
    /// The next report waiting.
    pub(crate) next: Option<Id>,
}

/// The place of a SEND given to IP: its sender's handle, and IP's result
/// once it has come.
#[derive(Copy)]
pub struct Waiting {
    /// The sending receive port's handle.
    pub(crate) handle: Option<Id>,
    /// The result, once it has come.
    pub(crate) result: SendResult,
}

// Written out: a derived clone translates to an axiom.
#[allow(clippy::expl_impl_clone_on_copy)]
impl Clone for Waiting {
    fn clone(&self) -> Self {
        *self
    }
}

impl Waiting {
    /// An empty place, for the caller's ring.
    pub const EMPTY: Self = Self {
        handle: None,
        result: SendResult::Sent,
    };
}
