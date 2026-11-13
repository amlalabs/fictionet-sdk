/// Adds `data` to a one's-complement sum, as 16-bit big-endian words. Four
/// bytes at a time: since 2^16 is 1 modulo 2^16 - 1, a 32-bit word adds
/// the same as its two halves once the sum is folded.
/// Each slice starts on a word boundary and independently pads an odd last
/// byte with zero. The caller must leave room in `acc` for at most
/// `ceil(data.len() / 4) * u32::MAX`; accumulation must fit in `u64`.
#[inline]
pub fn sum(mut acc: u64, data: &[u8]) -> u64 {
    let (words, rest) = data.as_chunks::<4>();
    for w in words {
        acc += u32::from_be_bytes(*w) as u64;
    }
    let (pairs, odd) = rest.as_chunks::<2>();
    for p in pairs {
        acc += u16::from_be_bytes(*p) as u64;
    }
    if let [last] = odd {
        acc += (*last as u64) << 8;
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
