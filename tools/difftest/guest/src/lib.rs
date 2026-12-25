//! What the difftest's host and guest agree on: the bytes a stream carries
//! and the fixed addresses of the guest.
//!
//! Every stream in a scenario carries [`pattern`] bytes from a seed, so the
//! receiving side checks each octet at its offset: a lost, repeated or
//! reordered octet shows as the first offset that differs.

/// The guest's Ethernet address on the test link.
pub const GUEST_MAC: [u8; 6] = [0x52, 0x54, 0x00, 0x12, 0x34, 0x02];
/// The Ethernet address of the guest's second card, if it has one.
pub const GUEST_MAC1: [u8; 6] = [0x52, 0x54, 0x00, 0x12, 0x34, 0x03];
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

/// The eight octets from `index * 8` of the stream with `seed`, the first
/// in the lowest bits.
const fn word(seed: u64, index: u64) -> u64 {
    mix(seed.wrapping_mul(0x1000_0000_01b3) ^ index)
}

/// The octet at `offset` of the stream with `seed`.
#[must_use]
pub const fn pattern(seed: u64, offset: u64) -> u8 {
    (word(seed, offset / 8) >> ((offset % 8) * 8)) as u8
}

/// How many of the octets from `offset` on come before the next whole word.
fn unaligned(offset: u64, len: usize) -> usize {
    (((8 - offset % 8) % 8) as usize).min(len)
}

/// Fills `out` with the stream with `seed` from `offset`.
pub fn fill(seed: u64, offset: u64, out: &mut [u8]) {
    let (head, rest) = out.split_at_mut(unaligned(offset, out.len()));
    for (i, byte) in head.iter_mut().enumerate() {
        *byte = pattern(seed, offset + i as u64);
    }
    let first = (offset + head.len() as u64) / 8;
    for (k, part) in rest.chunks_mut(8).enumerate() {
        let octets = word(seed, first + k as u64).to_le_bytes();
        part.copy_from_slice(&octets[..part.len()]);
    }
}

/// The first index in `data` whose octet is not the stream's at
/// `offset + index`, if any.
#[must_use]
pub fn mismatch(seed: u64, offset: u64, data: &[u8]) -> Option<usize> {
    let differs = |i: &usize| data[*i] != pattern(seed, offset + *i as u64);
    let head = unaligned(offset, data.len());
    if let Some(at) = (0..head).find(differs) {
        return Some(at);
    }
    let first = (offset + head as u64) / 8;
    for (k, part) in data[head..].chunks(8).enumerate() {
        let octets = word(seed, first + k as u64).to_le_bytes();
        if *part != octets[..part.len()] {
            let from = head + k * 8;
            return (from..from + part.len()).find(differs);
        }
    }
    None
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

    #[test]
    fn fill_and_mismatch_agree_with_pattern_at_every_offset_and_length() {
        for offset in 0..17u64 {
            for len in 0..35usize {
                let mut a = [0u8; 35];
                fill(7, offset, &mut a[..len]);
                for (i, octet) in a[..len].iter().enumerate() {
                    assert_eq!(*octet, pattern(7, offset + i as u64));
                }
                assert_eq!(mismatch(7, offset, &a[..len]), None);
                for i in 0..len {
                    let mut b = a;
                    b[i] ^= 0x80;
                    b[len - 1] ^= 1;
                    assert_eq!(mismatch(7, offset, &b[..len]), Some(i));
                }
            }
        }
    }
}
