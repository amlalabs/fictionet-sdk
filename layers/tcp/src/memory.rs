//! The host's memory: one type parameter, `M: Memory`, names every arena.
//!
//! The caller computes what a configuration needs with [`layout`], makes
//! each arena once, and hands them to [`Tcp::new`](crate::Tcp::new) as
//! [`Arenas`]. The host allocates nothing after: the connection rows and
//! their buffers, and the resets it owes, live in the caller's memory for
//! the host's whole life. A segment's text is read where it lies in the
//! frame and copied once, into the receive buffer of its row, because the
//! row keeps it; a segment sent is written straight into the caller's
//! frame from the send buffer.

use fictionet_core::layer::Rows;

use crate::{Conn, Owed};

/// Every arena of one host, named by one type.
pub trait Memory: Sized {
    /// A byte arena: one direction of one connection, the receive buffer
    /// or the send buffer of a row. Its length is the buffer's capacity.
    type Buffer: AsRef<[u8]> + AsMut<[u8]>;
    /// The connection rows: a table arena of one row per connection, each
    /// CLOSED, in LISTEN, or a connection, on two buffers of its own.
    type Rows: Rows<Conn<Self::Buffer>>;
    /// The resets owed: a table arena, a ring of the resets the host owes
    /// for segments no connection took (RFC 9293 section 3.10.7.1).
    type Owed: AsRef<[Owed]> + AsMut<[Owed]>;
}

/// The limits the user sets.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Config {
    /// How many connections the host holds at once (rows, each a
    /// connection or a LISTEN).
    pub connections: usize,
    /// The octets of each connection's receive buffer: the largest window
    /// it offers.
    pub receive_bytes: usize,
    /// The octets of each connection's send buffer.
    pub send_bytes: usize,
    /// How many resets the host holds for sending at once. One more is not
    /// sent, as if lost (RFC 9293 section 3.10.7.1 makes no promise of
    /// delivery).
    pub resets: usize,
}

/// What a configuration needs: one count per arena.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Layout {
    /// Places in the rows arena.
    pub rows: usize,
    /// Octets of each row's receive buffer.
    pub receive_bytes: usize,
    /// Octets of each row's send buffer.
    pub send_bytes: usize,
    /// Octets of every row's buffers together, for a caller that cuts them
    /// from one buffer.
    pub buffer_bytes: usize,
    /// Places in the owed arena.
    pub owed: usize,
}

/// What `config` needs.
#[must_use]
pub const fn layout(config: &Config) -> Layout {
    Layout {
        rows: config.connections,
        receive_bytes: config.receive_bytes,
        send_bytes: config.send_bytes,
        buffer_bytes: config.connections * (config.receive_bytes + config.send_bytes),
        owed: config.resets,
    }
}

/// One value of each arena of `M`, handed to the host once, when it is
/// made.
pub struct Arenas<M: Memory> {
    /// The connection rows, each with its buffers.
    pub rows: M::Rows,
    /// The places of the resets owed.
    pub owed: M::Owed,
}

/// Whether every row of `rows` that holds one has buffers at least as large
/// as `layout` says.
pub fn buffers_fit<B: AsRef<[u8]> + AsMut<[u8]>, R: Rows<Conn<B>>>(
    rows: &R,
    layout: &Layout,
) -> bool {
    let count = rows.count();
    let mut at = 0;
    while at < count {
        if let Some(row) = rows.row(at) {
            if row.recv.buffer.capacity() < layout.receive_bytes {
                return false;
            }
            if row.send.buffer.capacity() < layout.send_bytes {
                return false;
            }
        }
        at += 1;
    }
    true
}
