//! What the difftest's host and guest agree on: the bytes a stream carries
//! and the fixed addresses of the guest.
//!
//! Every stream in a scenario carries [`pattern`] bytes from a seed, so the
//! receiving side checks each octet at its offset: a lost, repeated or
//! reordered octet shows as the first offset that differs.

/// The guest's Ethernet address on the test link.
pub const GUEST_MAC: [u8; 6] = [0x52, 0x54, 0x00, 0x12, 0x34, 0x02];
/// The guest's IPv4 address on the test link (a /24).
pub const GUEST_V4: [u8; 4] = [10, 0, 0, 2];
/// The guest's IPv6 address on the test link (a /64, no duplicate test).
pub const GUEST_V6: [u8; 16] = [0xfd, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2];
/// The name of the guest's command port (virtio serial).
pub const COMMAND_PORT: &str = "ctl";

const fn mix(mut z: u64) -> u64 {
    z = z.wrapping_add(0x9e37_79b9_7f4a_7c15);
    z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
    z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
    z ^ (z >> 31)
}

/// The octet at `offset` of the stream with `seed`.
#[must_use]
pub const fn pattern(seed: u64, offset: u64) -> u8 {
    let word = mix(seed.wrapping_mul(0x1000_0000_01b3) ^ (offset / 8));
    (word >> ((offset % 8) * 8)) as u8
}

/// Fills `out` with the stream with `seed` from `offset`.
pub fn fill(seed: u64, offset: u64, out: &mut [u8]) {
    for (i, byte) in out.iter_mut().enumerate() {
        *byte = pattern(seed, offset + i as u64);
    }
}

/// The first index in `data` whose octet is not the stream's at
/// `offset + index`, if any.
#[must_use]
pub fn mismatch(seed: u64, offset: u64, data: &[u8]) -> Option<usize> {
    data.iter()
        .enumerate()
        .find(|(i, byte)| **byte != pattern(seed, offset + *i as u64))
        .map(|(i, _)| i)
}

#[cfg(test)]
mod tests {
    use super::{fill, mismatch, pattern};

    #[test]
    fn streams_differ_by_seed_and_check_offsets() {
        let mut a = [0u8; 64];
        fill(1, 100, &mut a);
        assert_eq!(mismatch(1, 100, &a), None);
        assert!(mismatch(1, 101, &a).is_some());
        assert_ne!(pattern(1, 0), pattern(2, 0));
        a[10] ^= 1;
        assert_eq!(mismatch(1, 100, &a), Some(10));
    }
}
