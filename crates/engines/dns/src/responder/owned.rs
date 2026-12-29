//! Tables a server owns, from an allocator.

use core::alloc::{AllocError, Allocator};
use core::marker::PhantomData;

use fictionet_block::{Block, DefaultAllocator};
use fictionet_proto_dns::dns_message::Record;

use super::{Arenas, BlockedRow, Layout, Memory, RecordRow, ZoneRow};

/// Tables the server owns, from the allocator `A`: the memory of the server
/// that [`Builder::build`](super::Builder::build) makes.
pub struct Owned<A = DefaultAllocator>(PhantomData<A>);

impl<A: Allocator> Memory for Owned<A> {
    type Zones = Block<ZoneRow, A>;
    type Records = Block<RecordRow, A>;
    type Blocked = Block<BlockedRow, A>;
    type Octets = Block<u8, A>;
    type Stage = Block<u8, A>;
    type Sections = Block<Record, A>;
}

/// The tables `need` asks for. When `allocator` refuses one, those before it
/// go back.
pub(super) fn tables<A: Allocator + Clone>(
    need: &Layout,
    allocator: &A,
) -> Result<Arenas<Owned<A>>, AllocError> {
    Ok(Arenas {
        zones: Block::repeat(ZoneRow::EMPTY, need.zones, allocator.clone())?,
        records: Block::repeat(RecordRow::EMPTY, need.records, allocator.clone())?,
        blocked: Block::repeat(BlockedRow::EMPTY, need.blocked, allocator.clone())?,
        octets: Block::repeat(0, need.octets, allocator.clone())?,
        stage: Block::repeat(0, need.stage, allocator.clone())?,
        sections: Block::repeat(Record::EMPTY, need.sections, allocator.clone())?,
    })
}
