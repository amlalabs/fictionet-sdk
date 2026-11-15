//! [`PacketBlocks`]: the blocks the network's procs write the packets they
//! post in.

use fictionet::stdlib::layer::{Budget, Chunk, Pool};
use fictionet_buf::Fork;

/// The bytes of a small block: room for a segment with no data, its
/// options included, or a short datagram.
const SMALL: usize = 128;

/// The bytes of a large block: room for a packet of an Ethernet MTU.
const LARGE: usize = 1536;

/// The most free blocks of each size the network keeps for reuse.
const MOST: usize = 1024;

/// The blocks a connection's or a socket's proc writes the packets it
/// posts in: two pools for the network, of small and large blocks, paid by
/// a budget of the network's own with no limit. Once posted, a packet's
/// bytes are the network's, so its block comes back here whoever drops
/// it, and what a proc counts never moves outside its own step. A steady
/// exchange takes the same blocks again and allocates nothing.
///
/// A link counts a packet by its capacity, as Linux counts a buffer by
/// its true size, so an acknowledgment goes in a small block and does not
/// take a large block's room.
///
/// Free blocks are no part of the world's state: any two are equal and
/// hash alike, and a fork gets empty pools of its own, so a world and its
/// fork share no block. A clone shares the pools: it is the same
/// network's blocks, for a proc that writes while it holds the network's
/// state for something else.
#[derive(Clone)]
pub(crate) struct PacketBlocks {
    budget: Budget,
    small: Pool,
    large: Pool,
}

impl PacketBlocks {
    /// Transfers a posted packet to the network's backing budget.
    pub(crate) fn repay(&self, packet:&mut fictionet::Packet) { assert!(packet.repay(&self.budget)); }
    /// The capacity of the packet [`write`](Self::write) makes of `len`
    /// bytes: the smallest block it fits, or its length if it fits none.
    /// It is what the proc that holds the packet counts until it posts it.
    pub(crate) const fn capacity(len: usize) -> usize {
        if len <= SMALL {
            SMALL
        } else if len <= LARGE {
            LARGE
        } else {
            len
        }
    }

    /// A packet of `len` bytes, which `write` writes in full, in the
    /// smallest block it fits, or in an allocation of its own when it fits
    /// none.
    pub(crate) fn write(&self, len: usize, write: impl FnOnce(&mut [u8])) -> Chunk {
        let pool = if len <= SMALL {
            &self.small
        } else if len <= LARGE {
            &self.large
        } else {
            let mut bytes = vec![0; len];
            write(&mut bytes);
            return Chunk::unpaid(bytes);
        };
        let mut block =
            (pool.take(&self.budget, 0)).expect("a budget with no limit pays for every block");
        block
            .fill(|room| {
                write(&mut room[..len]);
                len
            })
            .expect("an empty block has room for a packet that fits it");
        block
    }
}

impl Default for PacketBlocks {
    fn default() -> PacketBlocks {
        let budget = Budget::unlimited();
        let small = Pool::new(&budget, SMALL, MOST);
        let large = Pool::new(&budget, LARGE, MOST);
        PacketBlocks {
            budget,
            small,
            large,
        }
    }
}

impl Fork for PacketBlocks {
    fn fork(&self) -> PacketBlocks {
        PacketBlocks::default()
    }
}

impl PartialEq for PacketBlocks {
    fn eq(&self, _: &PacketBlocks) -> bool {
        true
    }
}

impl Eq for PacketBlocks {}

impl std::hash::Hash for PacketBlocks {
    fn hash<H: std::hash::Hasher>(&self, _: &mut H) {}
}
