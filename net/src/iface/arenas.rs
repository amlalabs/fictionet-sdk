//! The socket set on the caller's memory: typed arenas, each of the length
//! [`socket_layout`] gives, borrowed for the set's life. The constructor
//! cuts every row's buffers, run tables and queues from them and pairs them
//! with the row for good; nothing here is `unsafe`.

use core::marker::PhantomData;

use fictionet_core::CookieKey;
use fictionet_layer_tcp::{Conn, Owed, Run, Tcp, flight_runs_for};
use fictionet_layer_udp::{
    Addresses as UdpAddresses, Bootstrap, HostConfig, Meta, Queue, Socket as UdpSocketRow,
    SourceCheck, Udp, WaitV6,
};
use fictionet_stack::sockets::{
    Capacities, LayoutError, SocketConfig, SocketLayout, TcpEntry, TcpMemory, UdpEntry, UdpMemory,
    socket_layout,
};

use super::InterfaceOf;
use crate::iface::UdpPortSource;

/// One direction of a TCP connection's octets, or of a UDP queue's.
pub type Buf<'a> = &'a mut [u8];
/// One of a TCP row's run tables.
pub type Runs<'a> = &'a mut [Run];
/// A TCP row: a connection on its two buffers and three run tables.
pub type TcpRow<'a> = Conn<Buf<'a>, Runs<'a>>;
/// A UDP row: a socket on its two queues.
pub type UdpRow<'a> = UdpSocketRow<&'a mut [Meta], Buf<'a>>;

/// TCP memory borrowed for `'a`.
pub struct BorrowTcp<'a>(PhantomData<&'a mut ()>);

impl<'a> fictionet_layer_tcp::Memory for BorrowTcp<'a> {
    type Buffer = Buf<'a>;
    type Runs = Runs<'a>;
    type Rows = &'a mut [TcpRow<'a>];
    type Owed = &'a mut [Owed];
}

impl<'a> TcpMemory for BorrowTcp<'a> {
    type Entries = &'a mut [TcpEntry];
}

/// UDP memory borrowed for `'a`.
pub struct BorrowUdp<'a, const ACQUIRE: bool>(PhantomData<&'a mut ()>);

impl<'a, const ACQUIRE: bool> fictionet_layer_udp::Memory for BorrowUdp<'a, ACQUIRE> {
    type Meta = &'a mut [Meta];
    type Payload = Buf<'a>;
    type Rows = &'a mut [UdpRow<'a>];
    type Addresses = UdpAddresses;
    const BOOTSTRAP: Bootstrap = if ACQUIRE {
        Bootstrap::Acquiring
    } else {
        Bootstrap::Off
    };
}

impl<'a, const ACQUIRE: bool> UdpMemory for BorrowUdp<'a, ACQUIRE> {
    type Entries = &'a mut [UdpEntry];

    fn set_addresses(held: &mut UdpAddresses, addresses: UdpAddresses) {
        *held = addresses;
    }
}

/// A socket set on memory borrowed for `'a`, whose UDP sockets may
/// acquire the interface's IPv4 address when `ACQUIRE`.
pub type SetOn<'a, const ACQUIRE: bool> =
    fictionet_stack::sockets::SocketSet<BorrowTcp<'a>, BorrowUdp<'a, ACQUIRE>>;

/// A socket set on memory borrowed for `'a`. No UDP socket acquires an
/// IPv4 address (`permit_ipv4_bootstrap` refuses): for a program with no
/// DHCP client.
pub type SocketSet<'a> = SetOn<'a, false>;

/// A socket set on memory borrowed for `'a` whose UDP sockets may acquire
/// the interface's IPv4 address: for a program that runs a DHCP client.
pub type AcquiringSocketSet<'a> = SetOn<'a, true>;

/// A TCP row to fill a rows arena with before [`socket_set`] takes it: a
/// CLOSED row on no buffers, which the constructor replaces.
#[must_use]
pub const fn tcp_row<'a>() -> TcpRow<'a> {
    Conn::closed(&mut [], &mut [], &mut [], &mut [])
}

/// A UDP row to fill a rows arena with before [`socket_set`] takes it: an
/// unbound socket on no queues, which the constructor replaces.
#[must_use]
pub const fn udp_row<'a>() -> UdpRow<'a> {
    udp_row_on(Queue::new(&mut [], &mut []), Queue::new(&mut [], &mut []))
}

/// An unbound UDP row on the queues `rx` and `tx`.
const fn udp_row_on<'a>(
    rx: Queue<&'a mut [Meta], Buf<'a>>,
    tx: Queue<&'a mut [Meta], Buf<'a>>,
) -> UdpRow<'a> {
    unbound(rx, tx)
}

/// An unbound UDP row on the queues `rx` and `tx`.
pub const fn unbound<M, P>(rx: Queue<M, P>, tx: Queue<M, P>) -> UdpSocketRow<M, P> {
    UdpSocketRow {
        port: 0,
        deferred: false,
        wait_v6: WaitV6::None,
        address: None,
        checked4: SourceCheck::Unchecked,
        checked6: SourceCheck::Unchecked,
        remote: None,
        bootstrap: Bootstrap::Off,
        rx,
        tx,
    }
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

/// Which arena.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Arena {
    /// [`SocketArenas::tcp_rows`].
    TcpRows,
    /// [`SocketArenas::tcp_entries`].
    TcpEntries,
    /// [`SocketArenas::tcp_bytes`].
    TcpBytes,
    /// [`SocketArenas::tcp_runs`].
    TcpRuns,
    /// [`SocketArenas::tcp_owed`].
    TcpOwed,
    /// [`SocketArenas::udp_rows`].
    UdpRows,
    /// [`SocketArenas::udp_entries`].
    UdpEntries,
    /// [`SocketArenas::udp_meta`].
    UdpMeta,
    /// [`SocketArenas::udp_bytes`].
    UdpBytes,
}

/// Why a socket set was not made.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum InitError {
    /// The configuration has no layout.
    Layout(LayoutError),
    /// An arena is shorter than the layout says.
    TooSmall {
        /// Which.
        arena: Arena,
        /// The length the layout says.
        needed: usize,
        /// The length given.
        available: usize,
    },
    /// A layer refused its arenas.
    Refused,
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

/// The TCP layer on its arenas, every row on its own buffers and tables.
fn tcp_layer<'a>(
    cfg: &fictionet_layer_tcp::Config,
    rows: &'a mut [TcpRow<'a>],
    bytes: &'a mut [u8],
    runs: &'a mut [Run],
    owed: &'a mut [Owed],
    keys: ([u8; 32], Option<[u8; 32]>),
) -> Option<Tcp<BorrowTcp<'a>>> {
    let flights = flight_runs_for(cfg.send_bytes);
    let (mut bytes, mut runs) = (Cut(bytes), Cut(runs));
    for row in rows.iter_mut() {
        let rx = bytes.take(cfg.receive_bytes);
        let tx = bytes.take(cfg.send_bytes);
        let early = runs.take(cfg.early_runs);
        let sacked = runs.take(cfg.runs);
        let sent = runs.take(flights);
        *row = Conn::closed_with_flight(rx, tx, early, sacked, sent);
    }
    let arenas = fictionet_layer_tcp::Arenas { rows, owed };
    let mut tcp = Tcp::new(cfg, arenas, keys.0)?;
    if let Some(k) = keys.1 {
        tcp.set_cookie_key(CookieKey::new(k));
    }
    Some(tcp)
}

/// The UDP layer on its arenas, every row on its own two queues.
fn udp_layer<'a, const ACQUIRE: bool>(
    cfg: &fictionet_layer_udp::Config,
    rows: &'a mut [UdpRow<'a>],
    meta: &'a mut [Meta],
    bytes: &'a mut [u8],
    ports: UdpPortSource,
) -> Option<Udp<BorrowUdp<'a, ACQUIRE>>> {
    let (mut meta, mut bytes) = (Cut(meta), Cut(bytes));
    for row in rows.iter_mut() {
        let rx = Queue::new(meta.take(cfg.entries), bytes.take(cfg.payload_bytes));
        let tx = Queue::new(meta.take(cfg.entries), bytes.take(cfg.payload_bytes));
        *row = udp_row_on(rx, tx);
    }
    let host = HostConfig {
        ephemeral_key: ports.into_key(),
        ..HostConfig::ZERO
    };
    let arenas = fictionet_layer_udp::Arenas {
        rows,
        addresses: UdpAddresses::NONE,
    };
    Udp::new(cfg, &host, arenas)
}

/// A socket set for `cfg` on `arenas`, for sockets on `iface`, its UDP
/// ephemeral ports from `ports`. Each arena is cut to its layout's length.
///
/// # Errors
///
/// `Layout` for a configuration with none, `TooSmall` for an arena shorter
/// than its layout; nothing is written then.
pub fn socket_set<'a, const R: usize, const MB: usize>(
    cfg: &SocketConfig,
    arenas: SocketArenas<'a>,
    iface: &InterfaceOf<R, MB>,
    ports: UdpPortSource,
) -> Result<SocketSet<'a>, InitError> {
    set_on(cfg, arenas, iface, ports)
}

/// The same as [`socket_set`], for a set whose UDP sockets may acquire the
/// interface's IPv4 address.
///
/// # Errors
///
/// As [`socket_set`].
pub fn acquiring_socket_set<'a, const R: usize, const MB: usize>(
    cfg: &SocketConfig,
    arenas: SocketArenas<'a>,
    iface: &InterfaceOf<R, MB>,
    ports: UdpPortSource,
) -> Result<AcquiringSocketSet<'a>, InitError> {
    set_on(cfg, arenas, iface, ports)
}

/// The set of either kind.
pub fn set_on<'a, const R: usize, const MB: usize, const ACQUIRE: bool>(
    cfg: &SocketConfig,
    arenas: SocketArenas<'a>,
    iface: &InterfaceOf<R, MB>,
    ports: UdpPortSource,
) -> Result<SetOn<'a, ACQUIRE>, InitError> {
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
    let rows = cut(tcp_rows, need.tcp_rows);
    let owed = cut(tcp_owed, need.tcp_owed);
    let keys = (iface.tcp_key, iface.cookie_key);
    let Some(tcp) = tcp_layer(&cfg.tcp, rows, tcp_bytes, tcp_runs, owed, keys) else {
        return Err(InitError::Refused);
    };
    let rows = cut(udp_rows, need.udp_rows);
    let Some(udp) = udp_layer(&cfg.udp, rows, udp_meta, udp_bytes, ports) else {
        return Err(InitError::Refused);
    };
    let capacities = Capacities {
        tcp_receive: cfg.tcp.receive_bytes,
        tcp_send: cfg.tcp.send_bytes,
        udp_entries: cfg.udp.entries,
        udp_payload: cfg.udp.payload_bytes,
    };
    let tcp_entries = cut(tcp_entries, need.tcp_entries);
    let udp_entries = cut(udp_entries, need.udp_entries);
    match SetOn::<'a, ACQUIRE>::new(cfg.id, (tcp, tcp_entries), (udp, udp_entries), capacities) {
        Ok(set) => Ok(set),
        Err(_) => Err(InitError::Refused),
    }
}
