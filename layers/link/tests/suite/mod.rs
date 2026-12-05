mod far_clock;
mod link;
mod nd;

/// The ND source of the test number `seed`.
pub fn nd_source(seed: u64) -> fictionet_core::NdSource {
    let mut bytes = [3; 32];
    bytes[..8].copy_from_slice(&seed.to_le_bytes());
    fictionet_core::NdSource::new(bytes)
}
