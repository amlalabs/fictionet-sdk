//! Memory a server owns, from an allocator.

use core::alloc::{AllocError, Allocator};
use core::marker::PhantomData;

use fictionet_block::{Block, DefaultAllocator};

use super::{
    Arenas, Binding, ClassParamRow, ClientParamRow, Declined, Layout, Memory, Offer, ParamRow,
    Place, PoolRow, SubnetParamRow,
};

/// Memory the server owns, from the allocator `A`: that of the server
/// [`Builder::build`](super::Builder::build) makes.
pub struct Owned<A = DefaultAllocator>(PhantomData<A>);

impl<A: Allocator> Memory for Owned<A> {
    type Bindings = Block<Binding, A>;
    type Offers = Block<Offer, A>;
    type Declined = Block<Declined, A>;
    type Places = Block<Place, A>;
    type Joined = Block<u8, A>;
    type Pools = Block<PoolRow, A>;
    type Values = Block<u8, A>;
    type Parameters = Block<ParamRow, A>;
    type ClientParameters = Block<ClientParamRow, A>;
    type ClassParameters = Block<ClassParamRow, A>;
    type SubnetParameters = Block<SubnetParamRow, A>;
}

/// Memory of these lengths. When `allocator` refuses a part, those before it
/// go back.
pub(super) fn arenas<A: Allocator + Clone>(
    layout: &Layout,
    allocator: &A,
) -> Result<Arenas<Owned<A>>, AllocError> {
    let a = allocator;
    Ok(Arenas {
        bindings: Block::repeat(Binding::EMPTY, layout.bindings, a.clone())?,
        offers: Block::repeat(Offer::EMPTY, layout.offers, a.clone())?,
        declined: Block::repeat(Declined::EMPTY, layout.declined, a.clone())?,
        places: Block::repeat(Place::EMPTY, layout.places, a.clone())?,
        joined: Block::repeat(0, layout.joined, a.clone())?,
        pools: Block::repeat(PoolRow::EMPTY, layout.pools, a.clone())?,
        values: Block::repeat(0, layout.values, a.clone())?,
        parameters: Block::repeat(ParamRow::EMPTY, layout.parameters, a.clone())?,
        client_parameters: Block::repeat(
            ClientParamRow::EMPTY,
            layout.client_parameters,
            a.clone(),
        )?,
        class_parameters: Block::repeat(ClassParamRow::EMPTY, layout.class_parameters, a.clone())?,
        subnet_parameters: Block::repeat(
            SubnetParamRow::EMPTY,
            layout.subnet_parameters,
            a.clone(),
        )?,
    })
}
