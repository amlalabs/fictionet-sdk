use std::alloc::Global;

use fictionet_block::{Block, Boxed};

mod far_clock;
mod link;
mod nd;
mod no_hangs;
mod tables;

/// The link's entropy sources for the test number `seed`, each seeded
/// independently.
pub fn link_sources(seed: u64) -> fictionet_layer_link::Sources {
    let mut nd = [3; 32];
    nd[..8].copy_from_slice(&seed.to_le_bytes());
    let mut dad = [6; 32];
    dad[..8].copy_from_slice(&seed.to_le_bytes());
    fictionet_layer_link::Sources {
        nd: fictionet_core::NdSource::new(nd),
        dad: fictionet_core::DadSource::new(dad),
    }
}

/// The arenas of a host's link with places for eight IPv4 and eight IPv6
/// neighbours and 32 notices.
pub fn arenas() -> fictionet_layer_link::Arenas<fictionet_layer_link::OwnedLink<Global>> {
    fictionet_layer_link::Arenas::on(
        Block::repeat(fictionet_layer_link::NO_NEIGHBOUR, 8, Global).unwrap(),
        Block::repeat(fictionet_layer_link::nd::NO_NEIGHBOUR6, 8, Global).unwrap(),
        Block::repeat(fictionet_layer_link::NOTHING_UP, 32, Global).unwrap(),
        Boxed::new(
            [fictionet_layer_link::nd::NO_OWN; fictionet_layer_link::nd::ADDRESSES6],
            Global,
        )
        .unwrap(),
        Boxed::new(
            [fictionet_layer_link::nd::NO_DEST6; fictionet_layer_link::nd::DESTS6],
            Global,
        )
        .unwrap(),
        Boxed::new(
            [fictionet_layer_link::NOTHING_OWED; fictionet_layer_link::OWED],
            Global,
        )
        .unwrap(),
    )
}
