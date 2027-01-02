//! The host's memory: one type parameter, `M: Memory`, names every arena.
//!
//! The caller makes each arena once and hands them to
//! [`Tcp::new`](crate::Tcp::new) as [`Arenas`]. After that it asks
//! for memory only through [`Memory::more_sent`], for a row's table of sent
//! packets, and goes on without if there is none. The connection rows and their
//! buffers, and the resets it owes, live in the caller's memory for the host's
//! whole life. A segment's text
//! is read where it lies in the frame and copied once, into the receive
//! buffer of its row, because the row keeps it; a segment sent is written
//! straight into the caller's frame from the send buffer.
//!
//! One table is not in the caller's arenas: the flow table (`Tcp::flows`),
//! 256 buckets of 4 row numbers keyed by a connection's two ports, 2,048
//! octets inside the host value whatever the configuration. It lets a
//! predicted segment (header prediction) find its row without scanning. A
//! bucket holds 4 rows, so with connections spread evenly 0.4% of 256
//! connections, 3.8% of 512, 19.5% of 1,024 and 75% of 4,096 find their
//! bucket full and are found by the scan, as every segment was without
//! the table. The table is a hint: a row it names is used only when it
//! holds the segment's connection.

use fictionet_core::layer::{Places, Rows};

use crate::{Conn, Owed, Run};

/// Every arena of one host, named by one type.
pub trait Memory: Sized {
    /// A byte arena: one direction of one connection, the receive buffer
    /// or the send buffer of a row. Its length is the buffer's capacity.
    type Buffer: AsRef<[u8]> + AsMut<[u8]>;
    /// A table arena: the runs of one direction of one connection, the
    /// early text a row holds or the ranges its peer selectively
    /// acknowledged. Its length is the most runs the table holds.
    type Runs: AsRef<[Run]> + AsMut<[Run]>;
    /// The connection rows: a table arena of one row per connection, each
    /// CLOSED, in LISTEN, or a connection, on two buffers and two run
    /// tables of its own. Every place below [`Rows::count`] holds a row;
    /// [`Tcp::new`](crate::Tcp::new) refuses a table with an empty place.
    /// No call of the host puts a row in or takes one out.
    type Rows: Places<Conn<Self::Buffer, Self::Runs>>;
    /// The resets owed: a table arena, a ring of the resets the host owes
    /// for segments no connection took (RFC 9293 section 3.10.7.1).
    type Owed: AsRef<[Owed]> + AsMut<[Owed]>;

    /// A table of `runs` runs for the packets that one row has sent, from what
    /// `rows` keep to grow from; `None` when it is refused. By default there is
    /// none: each row keeps the table it was given.
    ///
    /// The host asks for it after a segment with text, when the row's table may
    /// have no place for the next one. The rows and their memory stay as they are.
    ///
    /// When it is refused, the row keeps its table and asks again after the next
    /// such segment. A full table gives up the packets that fit every path first: their
    /// round trip is then not measured after a resend. With as many runs as
    /// [`first_flight_runs_for`](crate::first_flight_runs_for) says, it keeps each
    /// packet that has to go again for a smaller path MTU.
    fn more_sent(_rows: &mut Self::Rows, _runs: usize) -> Option<Self::Runs> {
        None
    }
}

/// The limits the user sets. The sizes are not among them: a connection's
/// buffers and run tables are as long as the ones its row holds, and two
/// rows may differ.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Config {
    /// How many connections the host holds at once (rows, each a
    /// connection or a LISTEN).
    pub connections: usize,
    /// How many resets the host holds for sending at once, at least one.
    /// While it holds this many it leaves a segment that needs a place
    /// among them, and any for no connection and no listener, so no reset it
    /// owes is lost. It takes every other segment: one of a connection past
    /// SYN-RECEIVED always, unless a timer has just ended that connection.
    pub resets: usize,
}

/// The sizes of one connection's two buffers, and how many runs of early text
/// it holds ([`Tcp::buffer_sizes`](crate::Tcp::buffer_sizes)).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct BufferSizes {
    /// The octets of its receive buffer: the largest window it offers.
    pub receive_bytes: usize,
    /// The octets of its send buffer.
    pub send_bytes: usize,
    /// The places for runs of early text.
    pub early_runs: usize,
}

/// Maximum supported buffer or owed-queue length: half of `usize::MAX`, so
/// ring index additions (`start + len`) never overflow `usize`.
pub const MAX_HALF: usize = usize::MAX / 2;

/// The default cap on the runs of out-of-order text a connection holds.
///
/// A segment that would open one more run is not held: it is never
/// selectively acknowledged, nothing already held is dropped for it, and the
/// sender sends it again.
pub const EARLY_RUNS: usize = 256;

/// The runs a scoreboard for a send buffer of `bytes` octets keeps.
///
/// One per two segments of 536 octets (RFC 9293's default send MSS,
/// section 3.7.1). A range past them is dropped and remembered as dropped,
/// which only makes the sender resend more.
#[must_use]
pub const fn runs_for(bytes: usize) -> usize {
    bytes / (2 * 536) + 1
}

/// One value of each arena of `M`, handed to the host once, when it is
/// made.
pub struct Arenas<M: Memory> {
    /// The connection rows, each with its buffers and its run tables.
    pub rows: M::Rows,
    /// The places of the resets owed.
    pub owed: M::Owed,
}

/// The memory of one connection row: its two buffers and its run tables.
pub struct RowMemory<B, E> {
    /// The receive buffer.
    pub receive: B,
    /// The send buffer.
    pub send: B,
    /// The runs of out-of-order text it holds.
    pub early: E,
    /// The scoreboard ([`runs_for`]).
    pub scoreboard: E,
    /// The boundaries of the packets sent: [`flight_runs_for`](crate::flight_runs_for)
    /// runs, or, for a table that grows,
    /// [`first_flight_runs_for`](crate::first_flight_runs_for).
    pub flights: E,
}

/// Whether every place of `rows` below `count()` holds a row that
/// [`row_fits`].
pub fn buffers_fit<B, E, R>(rows: &R) -> bool
where
    B: AsRef<[u8]> + AsMut<[u8]>,
    E: AsRef<[Run]> + AsMut<[Run]>,
    R: Rows<Conn<B, E>>,
{
    let count = rows.count();
    let mut at = 0;
    while at < count {
        let Some(row) = rows.row(at) else {
            return false;
        };
        if !row_fits(row) {
            return false;
        }
        at += 1;
    }
    true
}

/// Whether the two buffers of `row` are each at most [`MAX_HALF`] octets
/// long.
pub fn row_fits<B, E>(row: &Conn<B, E>) -> bool
where
    B: AsRef<[u8]> + AsMut<[u8]>,
    E: AsRef<[Run]> + AsMut<[Run]>,
{
    lengths_fit(
        row.recv_buffer.storage.as_ref().len(),
        row.send_buffer.storage.as_ref().len(),
    )
}

/// Whether buffers of `receive` and `send` octets are each at most
/// [`MAX_HALF`] octets long.
pub const fn lengths_fit(receive: usize, send: usize) -> bool {
    (receive <= MAX_HALF) & (send <= MAX_HALF)
}

/// Resets every present row in `rows` to clean CLOSED defaults while keeping
/// its receive/send buffer and run-table storage intact.
pub fn reset_rows<B, E, R>(rows: &mut R)
where
    B: AsRef<[u8]> + AsMut<[u8]>,
    E: AsRef<[Run]> + AsMut<[Run]>,
    R: Rows<Conn<B, E>>,
{
    let count = rows.count();
    let mut at = 0;
    while at < count {
        if let Some(row) = rows.row_mut(at) {
            row.reset_closed_in_place();
        }
        at += 1;
    }
}
