//! The memory a network runs on.
//!
//! A program that calls [`Builder::build`](crate::Builder::build) needs
//! nothing here but [`reassembly_arena`] and [`message_arena`], for a link MTU
//! past 1500 octets. The rest is what [`net_storage!`](crate::net_storage)
//! declares for [`Builder::build_in`](crate::Builder::build_in), and what
//! code over any network's memory names ([`TcpMemory`], [`UdpMemory`]).

pub use crate::iface::arenas::{Arena, BorrowTcp, BorrowUdp, Buf, Runs, TcpRow, UdpRow};
pub use crate::iface::fixed::{SocketArenas, tcp_row, udp_row};
pub use crate::iface::owned::{OwnedTcp, OwnedUdp};
/// The allocator of a network that was given none
/// ([`Builder::allocator`](crate::Builder::allocator)): the global one.
#[cfg(feature = "alloc")]
pub type DefaultAllocator = alloc::alloc::Global;
#[cfg(feature = "alloc")]
pub(crate) const DEFAULT_ALLOCATOR: DefaultAllocator = alloc::alloc::Global;
/// The allocator of a network that was given none: without the feature
/// `alloc` there is no global one, so
/// [`Builder::build`](crate::Builder::build) needs
/// [`Builder::allocator`](crate::Builder::allocator) first.
#[cfg(not(feature = "alloc"))]
#[derive(Clone, Copy, Debug)]
pub struct DefaultAllocator(());
#[cfg(not(feature = "alloc"))]
pub(crate) const DEFAULT_ALLOCATOR: DefaultAllocator = DefaultAllocator(());
/// The element types of the TCP run and reset arenas, and the empty reset.
pub use fictionet_layer_tcp::{NO_RESET, Owed as TcpOwed, Run as TcpRun};
/// The element type of the UDP queue entry arena.
pub use fictionet_layer_udp::Meta as UdpMeta;
pub use fictionet_stack::sockets::{
    LayoutError, SocketLayout, TcpEntry, TcpMemory, UdpEntry, UdpMemory,
};
pub use fictionet_stack::{
    STANDARD_MESSAGES, STANDARD_REASSEMBLY, message_arena, reassembly_arena,
};
