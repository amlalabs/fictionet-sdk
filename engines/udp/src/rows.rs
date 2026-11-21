//! What the engine keeps in the caller's pools: a row per receive port, and
//! the queue entries threaded through the entry pool.

use crate::{HostUp, ReceivePort};
use fictionet_core::Up;
use fictionet_core::pool::Id;

/// One receive port's row: the port, what its unread deliveries take, its
/// queue of them, and its links in the port index and the ready list.
pub struct Row {
    /// The receive port (`Udp.ReceivePort`).
    pub(crate) port: ReceivePort,
    /// Octets of unread datagrams, headers included.
    pub(crate) used: usize,
    /// Unread ICMP error reports.
    pub(crate) reports: usize,
    /// The oldest unread delivery.
    pub(crate) head: Option<Id>,
    /// The newest unread delivery.
    pub(crate) tail: Option<Id>,
    /// The next row in the same bucket of the port index.
    pub(crate) bucket_next: Option<Id>,
    /// The next row in the ready list.
    pub(crate) ready_next: Option<Id>,
}

impl Row {
    /// A new row for `port`, ahead of `bucket_next` in its bucket, with
    /// nothing unread.
    pub(crate) const fn new(port: ReceivePort, bucket_next: Option<Id>) -> Self {
        Self {
            port,
            used: 0,
            reports: 0,
            head: None,
            tail: None,
            bucket_next,
            ready_next: None,
        }
    }
}

/// One queue entry: what goes up, whether it is still the place of a SEND
/// result that has not come, and the next entry of its queue.
pub struct Entry<B> {
    /// What goes up.
    pub(crate) item: Up<HostUp<B>>,
    /// A SEND's place, taken when the SEND was, its result not yet come.
    pub(crate) awaiting: bool,
    /// The next entry of the same queue.
    pub(crate) next: Option<Id>,
}
