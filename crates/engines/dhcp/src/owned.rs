//! Memory a client owns, from an allocator.

use core::alloc::{AllocError, Allocator};
use core::marker::PhantomData;

use fictionet_block::{Block, DefaultAllocator};

use crate::server::Span;
use crate::{Arenas, Layout, Memory, Offer, Output};

/// Memory the client owns, from the allocator `A`: that of the client
/// [`Builder::build`](crate::Builder::build) makes.
pub struct Owned<A = DefaultAllocator>(PhantomData<A>);

impl<B, A: Allocator> Memory<B> for Owned<A> {
    type Offers = Block<Option<Offer<B>>, A>;
    type Outputs = Block<Option<Output<B>>, A>;
    type Values = Block<u8, A>;
    type Vendors = Block<Span, A>;
    type Scratch = Block<u8, A>;
}

const EMPTY: Span = Span {
    start: 0,
    length: 0,
};

/// Memory of these lengths. When `allocator` refuses a part, those before
/// it go back.
pub(crate) fn arenas<B: Clone, A: Allocator + Clone>(
    layout: &Layout,
    allocator: &A,
) -> Result<Arenas<B, Owned<A>>, AllocError> {
    Ok(Arenas {
        offers: Block::repeat(None, layout.offers, allocator.clone())?,
        outputs: Block::repeat(None, layout.outputs, allocator.clone())?,
        values: Block::repeat(0, layout.values, allocator.clone())?,
        vendors: Block::repeat(EMPTY, layout.vendors, allocator.clone())?,
        scratch: Block::repeat(0, layout.scratch, allocator.clone())?,
    })
}
