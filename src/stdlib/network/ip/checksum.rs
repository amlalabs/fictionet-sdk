/// Adds `data` to a one's-complement sum, as 16-bit big-endian words. Four
/// bytes at a time: since 2^16 is 1 modulo 2^16 - 1, a 32-bit word adds
/// the same as its two halves once the sum is folded.
/// Each slice starts on a word boundary and independently pads an odd last
/// byte with zero. Every slice length and every initial accumulator are
/// supported: the accumulator is folded to 33 bits before each [`BLOCK`] of
/// bytes, which then cannot overflow it.
#[inline]
pub fn sum(mut acc: u64, mut data: &[u8]) -> u64 {
    while data.len() > BLOCK {
        let (block, rest) = data.split_at(BLOCK);
        acc = words(acc, block);
        data = rest;
    }
    acc = words(acc, data);
    let rest = &data[data.len() / 4 * 4..];
    if rest.len() >= 2 {
        acc += u16::from_be_bytes([rest[0], rest[1]]) as u64;
    }
    if rest.len() % 2 == 1 {
        acc += (rest[rest.len() - 1] as u64) << 8;
    }
    acc
}

/// The bytes [`sum`] adds between folds: 2^28 words, each below 2^32,
/// added to an accumulator below 2^33, stay below 2^61.
const BLOCK: usize = 4 << 28;

/// Folds `acc` to at most 33 bits, keeping it modulo 2^16 - 1 since 2^32 is
/// 1 there, then adds the whole 32-bit big-endian words of `data`.
#[inline]
#[expect(
    clippy::chunks_exact_to_as_chunks,
    reason = "Aeneas models chunks_exact and not as_chunks, and the checksum proof translates this loop"
)]
fn words(acc: u64, data: &[u8]) -> u64 {
    let mut acc = (acc & 0xffff_ffff) + (acc >> 32);
    for w in data.chunks_exact(4) {
        acc += u32::from_be_bytes([w[0], w[1], w[2], w[3]]) as u64;
    }
    acc
}

/// Folds a one's-complement sum to 16 bits and complements it.
#[inline]
pub fn fold(mut acc: u64) -> u16 {
    while acc >> 16 != 0 {
        acc = (acc & 0xffff) + (acc >> 16);
    }
    !(acc as u16)
}

/// The Internet checksum of `data` (RFC 1071), as the IPv4 header, ICMP and
/// IGMP use it. Over data whose checksum field is filled in, a correct
/// checksum gives 0.
#[inline]
pub fn checksum(data: &[u8]) -> u16 {
    fold(sum(0, data))
}

/// Updates a checksum when one 16-bit word changes, using RFC 1624.
#[inline]
pub(super) fn update(hc: u16, old: u16, new: u16) -> u16 {
    fold(u64::from(!hc) + u64::from(!old) + u64::from(new))
}

#[cfg(test)]
mod tests {
    use super::{fold, sum};

    #[test]
    fn sums_near_overflow_match_wide_accumulation() {
        let data = [0xff, 0xfe, 0x80, 0x01, 0, 0, 0xff, 0xff, 0x37];
        for initial in [0, u64::MAX - u64::from(u32::MAX), u64::MAX - 1, u64::MAX] {
            for len in 0..=data.len() {
                let mut expected = u128::from(initial);
                for pair in data[..len].chunks(2) {
                    expected += u128::from(pair[0]) * 256;
                    expected += u128::from(pair.get(1).copied().unwrap_or(0));
                }
                while expected > u128::from(u16::MAX) {
                    expected = (expected & 0xffff) + (expected >> 16);
                }
                assert_eq!(fold(sum(initial, &data[..len])), !(expected as u16));
            }
        }
    }
}
