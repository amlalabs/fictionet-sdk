//! Identifications of the IPv6 packets sent in fragments.
//!
//! RFC 8200 section 4.5: "The Identification must be different than that of
//! any other fragmented packet sent recently with the same Source Address and
//! Destination Address." One counter serves every pair, from an offset that
//! is secret and the pair's own (RFC 7739 section 5.3), so none comes again
//! before 2^32 packets went in fragments.

use fictionet_core::endpoints::ipv6_id_offset;

/// The counter.
#[derive(Clone)]
pub struct Identifications {
    /// The folded secret key of the offsets.
    key: (u64, u64),
    /// How many Identifications were taken.
    taken: u32,
}

impl Identifications {
    /// The counter under the folded `key`, none taken.
    pub(crate) const fn new(key: (u64, u64)) -> Self {
        Self { key, taken: 0 }
    }

    /// The Identification of the next packet from `source` to `destination`.
    pub(crate) const fn take(&mut self, source: u128, destination: u128) -> u32 {
        let taken = self.taken;
        self.taken = taken.wrapping_add(1);
        ipv6_id_offset(self.key, source, destination).wrapping_add(taken)
    }
}
