//! The socket set's memory when the caller lends it: the types its rows and
//! entries are, and what can be wrong with an arena. `fixed` cuts the rows.

use core::marker::PhantomData;

use fictionet_layer_tcp::{Conn, Owed, Run};
use fictionet_layer_udp::{Addresses as UdpAddresses, Bootstrap, Meta, Socket as UdpSocketRow};
use fictionet_stack::sockets::{LayoutError, TcpEntry, TcpMemory, UdpEntry, UdpMemory};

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

/// Which arena.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Arena {
    /// [`SocketArenas::tcp_rows`](crate::memory::SocketArenas::tcp_rows).
    TcpRows,
    /// [`SocketArenas::tcp_entries`](crate::memory::SocketArenas::tcp_entries).
    TcpEntries,
    /// [`SocketArenas::tcp_bytes`](crate::memory::SocketArenas::tcp_bytes).
    TcpBytes,
    /// [`SocketArenas::tcp_runs`](crate::memory::SocketArenas::tcp_runs).
    TcpRuns,
    /// [`SocketArenas::tcp_owed`](crate::memory::SocketArenas::tcp_owed).
    TcpOwed,
    /// [`SocketArenas::udp_rows`](crate::memory::SocketArenas::udp_rows).
    UdpRows,
    /// [`SocketArenas::udp_entries`](crate::memory::SocketArenas::udp_entries).
    UdpEntries,
    /// [`SocketArenas::udp_meta`](crate::memory::SocketArenas::udp_meta).
    UdpMeta,
    /// [`SocketArenas::udp_bytes`](crate::memory::SocketArenas::udp_bytes).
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
    /// The allocator refused a request for memory.
    Allocation,
    /// A layer refused its arenas.
    Refused,
}
