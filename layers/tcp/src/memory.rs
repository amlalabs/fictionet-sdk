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
//!
//! One table is not in the caller's arenas: the flow table (`Tcp::flows`),
//! 256 buckets of 4 row numbers keyed by a connection's two ports, 4,096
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
    /// tables of its own. A place may be empty ([`Rows::row`] answers
    /// `None`): the host skips it and refuses an OPEN there. No call of the
    /// host puts a row in or takes one out.
    type Rows: Places<Conn<Self::Buffer, Self::Runs>>;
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
    /// How many runs each connection's scoreboard holds: the `SACKed`
    /// ranges it tracks ([`runs_for`] gives the count a send buffer can
    /// need).
    pub runs: usize,
    /// How many runs of out-of-order text each connection holds at most
    /// ([`EARLY_RUNS`] by default). A segment that would open one more run
    /// is not held: it is never selectively acknowledged, nothing already
    /// held is dropped for it, and the sender sends it again.
    pub early_runs: usize,
    /// How many resets the host holds for sending at once, at least one.
    /// While it holds this many it takes no segment, so no reset it owes
    /// is lost.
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
    /// Places of each row's scoreboard.
    pub runs: usize,
    /// Places of each row's table of held out-of-order runs.
    pub early: usize,
    /// Places of every row's two run tables together, for a caller that
    /// cuts them from one arena.
    pub run_places: usize,
    /// Places in the owed arena.
    pub owed: usize,
}

/// Maximum supported buffer or owed-queue length: half of `usize::MAX`, so
/// ring index additions (`start + len`) never overflow `usize`.
pub const MAX_HALF: usize = usize::MAX / 2;

/// Overflow-safe saturating multiplication of two `usize` values, written
/// without `usize::saturating_mul` so Aeneas translates it with zero axioms.
const fn sat_mul_usize(a: usize, b: usize) -> usize {
    if (a == 0) | (b == 0) {
        0
    } else if a > usize::MAX / b {
        usize::MAX
    } else {
        a * b
    }
}

/// What `config` needs.
#[must_use]
pub const fn layout(config: &Config) -> Layout {
    let per_row = config.receive_bytes.saturating_add(config.send_bytes);
    Layout {
        rows: config.connections,
        receive_bytes: config.receive_bytes,
        send_bytes: config.send_bytes,
        buffer_bytes: sat_mul_usize(config.connections, per_row),
        runs: config.runs,
        early: config.early_runs,
        run_places: sat_mul_usize(
            config.connections,
            config.runs.saturating_add(config.early_runs),
        ),
        owed: config.resets,
    }
}

/// The default cap on the runs of out-of-order text a connection holds.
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

/// Whether every row of `rows` that holds one has buffers at least as large
/// as `layout` says and at most [`MAX_HALF`], and run tables at least as large
/// as `layout` says.
pub fn buffers_fit<B, E, R>(rows: &R, layout: &Layout) -> bool
where
    B: AsRef<[u8]> + AsMut<[u8]>,
    E: AsRef<[Run]> + AsMut<[Run]>,
    R: Rows<Conn<B, E>>,
{
    let count = rows.count();
    let mut at = 0;
    while at < count {
        if let Some(row) = rows.row(at)
            && !row_fits(row, layout)
        {
            return false;
        }
        at += 1;
    }
    true
}

/// Whether `row` has buffers at least as large as `layout` says and at
/// most [`MAX_HALF`], a receive buffer whose window scale is the one
/// `layout`'s gives, and run tables at least as large as `layout` says.
pub fn row_fits<B, E>(row: &Conn<B, E>, layout: &Layout) -> bool
where
    B: AsRef<[u8]> + AsMut<[u8]>,
    E: AsRef<[Run]> + AsMut<[Run]>,
{
    let rx_cap = row.recv_buffer.capacity();
    let tx_cap = row.send_buffer.capacity();
    if (rx_cap < layout.receive_bytes)
        | (rx_cap > MAX_HALF)
        | (tx_cap < layout.send_bytes)
        | (tx_cap > MAX_HALF)
    {
        return false;
    }
    if crate::output::shift_for(rx_cap) != crate::output::shift_for(layout.receive_bytes) {
        return false;
    }
    (row.early.capacity() >= layout.early) & (row.sacked.capacity() >= layout.runs)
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
