//! The layer's memory: one type parameter, `M: Memory`, names every arena.
//!
//! The caller computes what a configuration needs with [`layout`], makes
//! each arena once, and hands them to [`Udp::new`](crate::Udp::new) as
//! [`Arenas`]. The layer allocates nothing after: the sockets (its ports)
//! and their two queues each live in the caller's memory for the layer's
//! whole life. A received datagram's data is copied once, into the receive
//! queue of its socket, because the socket keeps it; a datagram sent is
//! written straight into the caller's frame from the send queue.

use fictionet_core::layer::Rows;

use crate::{Meta, Socket};

/// Every arena of the layer, named by one type.
pub trait Memory: Sized {
    /// A table arena: the entries of one queue, one per datagram it holds.
    type Meta: AsRef<[Meta]> + AsMut<[Meta]>;
    /// A byte arena: the octets of one queue's datagrams.
    type Payload: AsRef<[u8]> + AsMut<[u8]>;
    /// The sockets: a table arena of one row per receive port, each with
    /// its receive and send queues.
    type Rows: Rows<Socket<Self::Meta, Self::Payload>>;
}

/// The limits the user sets.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Config {
    /// How many sockets the layer holds at once.
    pub sockets: usize,
    /// How many datagrams each queue holds at once.
    pub entries: usize,
    /// The octets of each queue: the datagrams it holds together.
    pub payload_bytes: usize,
}

/// What a configuration needs: one count per arena.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Layout {
    /// Places in the rows arena.
    pub rows: usize,
    /// Places in each queue's entries.
    pub entries: usize,
    /// Octets of each queue.
    pub payload_bytes: usize,
    /// Entries of every queue together (two queues a socket), for a
    /// caller that cuts them from one table.
    pub entries_total: usize,
    /// Octets of every queue together, for a caller that cuts them from
    /// one buffer.
    pub payload_total: usize,
}

/// What `config` needs.
#[must_use]
pub const fn layout(config: &Config) -> Layout {
    Layout {
        rows: config.sockets,
        entries: config.entries,
        payload_bytes: config.payload_bytes,
        entries_total: 2 * config.sockets * config.entries,
        payload_total: 2 * config.sockets * config.payload_bytes,
    }
}

/// One value of each arena of `M`, handed to the layer once, when it is
/// made.
pub struct Arenas<M: Memory> {
    /// The sockets, each with its queues.
    pub rows: M::Rows,
}

/// Whether every row of `rows` that holds a socket has queues at least as
/// large as `layout` says.
pub fn queues_fit<E, P, R>(rows: &R, layout: &Layout) -> bool
where
    E: AsRef<[Meta]> + AsMut<[Meta]>,
    P: AsRef<[u8]> + AsMut<[u8]>,
    R: Rows<Socket<E, P>>,
{
    let count = rows.count();
    let mut at = 0;
    while at < count {
        if let Some(row) = rows.row(at) {
            if row.rx.meta.as_ref().len() < layout.entries {
                return false;
            }
            if row.tx.meta.as_ref().len() < layout.entries {
                return false;
            }
            if row.rx.payload.as_ref().len() < layout.payload_bytes {
                return false;
            }
            if row.tx.payload.as_ref().len() < layout.payload_bytes {
                return false;
            }
        }
        at += 1;
    }
    true
}
