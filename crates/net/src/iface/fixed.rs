//! The socket set on the caller's memory: typed arenas, each of the length
//! [`socket_layout`] gives, borrowed for the set's life. Every row's
//! buffers, run tables and queues are cut from them and paired with the row
//! for good; nothing here is `unsafe`.
//!
//! This module is not translated: Aeneas has no rows of borrowed buffers
//! inside a borrow. It only cuts the arenas; [`set_of`] makes the set.

use fictionet_layer_tcp::{Conn, Owed, Run, flight_runs_for};
use fictionet_layer_udp::{Addresses as UdpAddresses, Meta, Queue};
use fictionet_stack::sockets::{
    SocketConfig, SocketLayout, SocketSet, TcpEntry, UdpEntry, socket_layout,
};

use super::arenas::{Arena, BorrowTcp, BorrowUdp, InitError, TcpRow, UdpRow};
use super::build::{SetKeys, SetMemory, set_of, unbound};

/// A TCP row to fill a rows arena with before the network takes it: a
/// CLOSED row on no buffers, which the constructor replaces.
#[must_use]
pub const fn tcp_row<'a>() -> TcpRow<'a> {
    Conn::closed(&mut [], &mut [], &mut [], &mut [])
}

/// A UDP row to fill a rows arena with before the network takes it: an
/// unbound socket on no queues, which the constructor replaces.
#[must_use]
pub const fn udp_row<'a>() -> UdpRow<'a> {
    unbound(Queue::new(&mut [], &mut []), Queue::new(&mut [], &mut []))
}

/// The caller's memory for a socket set, one arena per use, each at least
/// as long as [`socket_layout`] says.
pub struct SocketArenas<'a> {
    /// TCP rows, filled with [`tcp_row`].
    pub tcp_rows: &'a mut [TcpRow<'a>],
    /// TCP entries, filled with [`TcpEntry::EMPTY`].
    pub tcp_entries: &'a mut [TcpEntry],
    /// Octets of the TCP buffers.
    pub tcp_bytes: &'a mut [u8],
    /// Runs of the TCP run tables.
    pub tcp_runs: &'a mut [Run],
    /// Places for the resets TCP owes, filled with
    /// [`fictionet_layer_tcp::NO_RESET`].
    pub tcp_owed: &'a mut [Owed],
    /// UDP rows, filled with [`udp_row`].
    pub udp_rows: &'a mut [UdpRow<'a>],
    /// UDP entries, filled with [`UdpEntry::EMPTY`].
    pub udp_entries: &'a mut [UdpEntry],
    /// Entries of the UDP queues.
    pub udp_meta: &'a mut [Meta],
    /// Octets of the UDP queues.
    pub udp_bytes: &'a mut [u8],
}

/// An arena cut from the front.
struct Cut<'a, T>(&'a mut [T]);

impl<'a, T> Cut<'a, T> {
    /// The front `n` of what is left.
    fn take(&mut self, n: usize) -> &'a mut [T] {
        let whole = core::mem::take(&mut self.0);
        let (head, tail) = whole.split_at_mut(n.min(whole.len()));
        self.0 = tail;
        head
    }
}

/// The front `n` of `arena`.
fn cut<T>(arena: &mut [T], n: usize) -> &mut [T] {
    let len = n.min(arena.len());
    arena.split_at_mut(len).0
}

/// Checks that `len` is at least `needed`.
const fn fits(arena: Arena, needed: usize, len: usize) -> Result<(), InitError> {
    if len < needed {
        Err(InitError::TooSmall {
            arena,
            needed,
            available: len,
        })
    } else {
        Ok(())
    }
}

/// Checks every arena against `need` before any is written.
fn check(a: &SocketArenas<'_>, need: &SocketLayout) -> Result<(), InitError> {
    fits(Arena::TcpRows, need.tcp_rows, a.tcp_rows.len())?;
    fits(Arena::TcpEntries, need.tcp_entries, a.tcp_entries.len())?;
    fits(Arena::TcpBytes, need.tcp_bytes, a.tcp_bytes.len())?;
    fits(Arena::TcpRuns, need.tcp_runs, a.tcp_runs.len())?;
    fits(Arena::TcpOwed, need.tcp_owed, a.tcp_owed.len())?;
    fits(Arena::UdpRows, need.udp_rows, a.udp_rows.len())?;
    fits(Arena::UdpEntries, need.udp_entries, a.udp_entries.len())?;
    fits(Arena::UdpMeta, need.udp_meta, a.udp_meta.len())?;
    fits(Arena::UdpBytes, need.udp_bytes, a.udp_bytes.len())
}

/// Each TCP row on its own buffers and run tables.
fn cut_tcp<'a>(
    cfg: &fictionet_layer_tcp::Config,
    rows: &mut [TcpRow<'a>],
    bytes: &'a mut [u8],
    runs: &'a mut [Run],
) {
    let flights = flight_runs_for(cfg.send_bytes);
    let (mut bytes, mut runs) = (Cut(bytes), Cut(runs));
    for row in rows {
        let rx = bytes.take(cfg.receive_bytes);
        let tx = bytes.take(cfg.send_bytes);
        let early = runs.take(cfg.early_runs);
        let sacked = runs.take(cfg.runs);
        let sent = runs.take(flights);
        *row = Conn::closed_with_flight(rx, tx, early, sacked, sent);
    }
}

/// Each UDP row on its own two queues.
fn cut_udp<'a>(
    cfg: &fictionet_layer_udp::Config,
    rows: &mut [UdpRow<'a>],
    meta: &'a mut [Meta],
    bytes: &'a mut [u8],
) {
    let (mut meta, mut bytes) = (Cut(meta), Cut(bytes));
    for row in rows {
        let rx = Queue::new(meta.take(cfg.entries), bytes.take(cfg.payload_bytes));
        let tx = Queue::new(meta.take(cfg.entries), bytes.take(cfg.payload_bytes));
        *row = unbound(rx, tx);
    }
}

/// A socket set for `cfg` on `arenas`; its UDP sockets may acquire the
/// interface's IPv4 address when `ACQUIRE`. Each arena is cut to its
/// layout's length.
///
/// # Errors
///
/// `Layout` for a configuration with none, `TooSmall` for an arena shorter
/// than its layout; nothing is written then.
pub fn set_on<'a, const ACQUIRE: bool>(
    cfg: &SocketConfig,
    arenas: SocketArenas<'a>,
    keys: SetKeys,
) -> Result<SocketSet<BorrowTcp<'a>, BorrowUdp<'a, ACQUIRE>>, InitError> {
    let need = match socket_layout(cfg) {
        Ok(need) => need,
        Err(e) => return Err(InitError::Layout(e)),
    };
    check(&arenas, &need)?;
    let SocketArenas {
        tcp_rows,
        tcp_entries,
        tcp_bytes,
        tcp_runs,
        tcp_owed,
        udp_rows,
        udp_entries,
        udp_meta,
        udp_bytes,
    } = arenas;
    let tcp_rows = cut(tcp_rows, need.tcp_rows);
    cut_tcp(&cfg.tcp, tcp_rows, tcp_bytes, tcp_runs);
    let udp_rows = cut(udp_rows, need.udp_rows);
    cut_udp(&cfg.udp, udp_rows, udp_meta, udp_bytes);
    let memory = SetMemory {
        tcp_rows,
        tcp_owed: cut(tcp_owed, need.tcp_owed),
        tcp_entries: cut(tcp_entries, need.tcp_entries),
        udp_rows,
        udp_addresses: UdpAddresses::NONE,
        udp_entries: cut(udp_entries, need.udp_entries),
    };
    match set_of(cfg, memory, keys) {
        Some(set) => Ok(set),
        None => Err(InitError::Refused),
    }
}
