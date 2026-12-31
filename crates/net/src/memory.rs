//! The memory a network runs on.
//!
//! A program that calls [`Builder::build`](crate::Builder::build) needs
//! nothing here. For [`Builder::build_in`](crate::Builder::build_in) it
//! needs an array of [`Limits::memory_bytes`](crate::Limits::memory_bytes)
//! octets. The rest is what code over any network's memory names
//! ([`TcpMemory`], [`UdpMemory`], [`LinkMemory`], [`IpMemory`]), and [`Capacity`], a
//! part of the type of a [`Builder`](crate::Builder).

pub use crate::iface::heap::NoHeap;
pub use crate::iface::owned::{OwnedTcp, OwnedUdp};
pub use crate::net::Capacity;
/// In place of an allocator, in the type of a network on memory you lend.
pub use fictionet_block::Borrowed;
#[doc(no_inline)]
pub use fictionet_layer_ip::Memory as IpMemory;
/// Link memory whose places for neighbors the link owns, from the allocator
/// `A`.
pub type OwnedLink<A = DefaultAllocator> = fictionet_layer_link::OwnedLink<A>;
/// IP's memory whose room for datagrams and ICMP messages IP owns, from the
/// allocator `A`.
pub type OwnedIp<A = DefaultAllocator> = fictionet_layer_ip::OwnedIp<A>;
/// The allocator of a network that was given none
/// ([`Builder::allocator`](crate::Builder::allocator)): the global one.
/// Without the feature `alloc` there is none, and
/// [`Builder::build`](crate::Builder::build) needs
/// [`Builder::allocator`](crate::Builder::allocator) first.
pub use fictionet_block::DefaultAllocator;
pub use fictionet_layer_link::Memory as LinkMemory;
pub use fictionet_stack::sockets::{LayoutError, TcpMemory, UdpMemory};
