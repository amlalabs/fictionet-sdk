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
