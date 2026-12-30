//! Memory a resolver owns, from an allocator.

use core::alloc::{AllocError, Allocator};
use core::marker::PhantomData;

use fictionet_block::{Block, DefaultAllocator};
use fictionet_core::Address;

use crate::{
    Arenas, Attempt, ConnectionRow, Layout, LookupRow, Memory, NO_ENDPOINT, RoundTrip, ServerRow,
};

/// Memory the resolver owns, from the allocator `A`: that of the resolver
/// [`Builder::build`](crate::Builder::build) makes.
pub struct Owned<A = DefaultAllocator>(PhantomData<A>);

impl<A: Allocator> Memory for Owned<A> {
    type Lookups = Block<LookupRow, A>;
    type Servers = Block<ServerRow, A>;
    type Attempts = Block<Attempt, A>;
    type Connections = Block<ConnectionRow, A>;
    type RoundTrips = Block<RoundTrip, A>;
    type Addresses = Block<Address, A>;
    type Ports = Block<u16, A>;
}

/// Memory of these lengths. When `allocator` refuses a part, those before
/// it go back.
pub(crate) fn arenas<A: Allocator + Clone>(
    layout: &Layout,
    allocator: &A,
) -> Result<Arenas<Owned<A>>, AllocError> {
    Ok(Arenas {
        lookups: Block::repeat(LookupRow::EMPTY, layout.lookups, allocator.clone())?,
        servers: Block::repeat(ServerRow::EMPTY, layout.servers, allocator.clone())?,
        attempts: Block::repeat(Attempt::EMPTY, layout.attempts, allocator.clone())?,
        connections: Block::repeat(ConnectionRow::EMPTY, layout.connections, allocator.clone())?,
        round_trips: Block::repeat(RoundTrip::EMPTY, layout.round_trips, allocator.clone())?,
        addresses: Block::repeat(NO_ENDPOINT.address, layout.addresses, allocator.clone())?,
        ports: Block::repeat(0, layout.ports, allocator.clone())?,
    })
}
