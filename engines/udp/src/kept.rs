//! What the engine keeps in the caller's pools: a row per receive port, and
//! what it owes the layer above, threaded through the entry pool. Nothing
//! the engine owes is built until it is pulled: an entry keeps the octets
//! where they arrived and the few facts the record is made from.

use crate::{Address, ReceivePort, SendResult};
use fictionet_core::pool::Id;

/// One receive port's row: the port, what its unread deliveries take, its
/// queue of them, and its links in the port index and the ready list.
///
/// The oldest unread delivery sits in the row itself; the rest wait in
/// entries.
pub struct Row<B> {
    /// The receive port (`Udp.ReceivePort`).
    pub(crate) port: ReceivePort,
    /// Octets of unread datagrams, headers included.
    pub(crate) used: usize,
    /// Unread ICMP error reports.
    pub(crate) reports: usize,
    /// The oldest unread delivery.
    pub(crate) first: Option<Owed<B>>,
    /// The entry of the second oldest unread delivery.
    pub(crate) head: Option<Id>,
    /// The entry of the newest unread delivery, when there are two or more.
    pub(crate) tail: Option<Id>,
    /// The next row in the same bucket of the port index.
    pub(crate) bucket_next: Option<Id>,
    /// The next row in the ready list.
    pub(crate) ready_next: Option<Id>,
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
            ready_next: None,
        }
    }
}

/// What the engine owes the layer above, kept until it is pulled.
pub enum Owed<B> {
    /// A datagram for the row whose queue this is: its data (the part of the
    /// packet after the header), its IP options, and the facts `Udp.Held`
    /// is made from.
    Datagram {
        /// The data, read where it arrived.
        data: B,
        /// The IP options received with it.
        options: B,
        /// The source in the IP header.
        source: Address,
        /// The destination in the IP header.
        destination: Address,
        /// IP's specific destination.
        specific: Option<Address>,
        /// The Source Port field.
        src_port: u16,
        /// The Destination Port field.
        dst_port: u16,
        /// The received TOS.
        tos: u8,
        /// The datagram carried a checksum.
        checksummed: bool,
    },
    /// An ICMP error for the row whose queue this is, kept in the report
    /// pool under this handle.
    Icmp(Id),
}

/// One queue entry: what is owed, and the next entry of its queue.
pub struct Entry<B> {
    /// What is owed.
    pub(crate) owed: Owed<B>,
    /// The next entry of the same queue.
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
