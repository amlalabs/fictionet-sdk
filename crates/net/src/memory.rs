//! The memory a network runs on.
//!
//! A program that calls [`Builder::build`](crate::Builder::build) needs
//! nothing here but [`reassembly_arena`] and [`message_arena`], for a link MTU
//! past 1500 octets. For [`Builder::build_in`](crate::Builder::build_in) it
//! needs an array of [`Limits::memory_bytes`](crate::Limits::memory_bytes)
//! octets. The rest is what code over any network's memory names
//! ([`TcpMemory`], [`UdpMemory`], [`LinkMemory`]).

pub use crate::iface::owned::{OwnedTcp, OwnedUdp};
/// In place of an allocator, in the type of a network on memory you lend.
pub use fictionet_block::Borrowed;
/// Link memory whose places for neighbours the link owns, from the allocator
/// `A`.
pub type OwnedLink<A = DefaultAllocator> = fictionet_layer_link::OwnedLink<A>;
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
pub use fictionet_layer_link::Memory as LinkMemory;
pub use fictionet_stack::sockets::{LayoutError, TcpMemory, UdpMemory};
pub use fictionet_stack::{
    STANDARD_MESSAGES, STANDARD_REASSEMBLY, message_arena, reassembly_arena,
};
