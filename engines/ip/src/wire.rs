//! Reading header fields by position (`FictionetSpec.Ip.byteAt`, `be16`,
//! `be32`): a position past the end reads as zero, as in the spec. A field
//! wholly inside the packet is read from its own subslice, at fixed
//! positions; one that runs past the end is read a byte at a time, the
//! missing bytes as zero.

#[inline]
pub(crate) fn byte_at(p: &[u8], i: usize) -> u8 {
    match p.get(i) {
        Some(b) => *b,
        None => 0,
    }
}

/// The `n` octets from `i`, when they are all inside `p`.
#[inline]
fn field(p: &[u8], i: usize, n: usize) -> Option<&[u8]> {
    if p.len() < n {
        return None;
    }
    if i > p.len() - n {
        return None;
    }
    Some(&p[i..i + n])
}

#[inline]
pub(crate) fn be16(p: &[u8], i: usize) -> u16 {
    if let Some(f) = field(p, i, 2) {
        return u16::from_be_bytes([f[0], f[1]]);
    }
    let high = byte_at(p, i) as u16;
    let low = byte_at(p, i + 1) as u16;
    (high << 8) | low
}

#[inline]
pub(crate) fn be32(p: &[u8], i: usize) -> u32 {
    if let Some(f) = field(p, i, 4) {
        return u32::from_be_bytes([f[0], f[1], f[2], f[3]]);
    }
    let a = byte_at(p, i) as u32;
    let b = byte_at(p, i + 1) as u32;
    let c = byte_at(p, i + 2) as u32;
    let d = byte_at(p, i + 3) as u32;
    (a << 24) | (b << 16) | (c << 8) | d
}

#[inline(always)]
pub(crate) fn be128(p: &[u8], i: usize) -> u128 {
    if let Some(f) = field(p, i, 16) {
        return u128::from_be_bytes([
            f[0], f[1], f[2], f[3], f[4], f[5], f[6], f[7], f[8], f[9], f[10], f[11], f[12], f[13],
            f[14], f[15],
        ]);
    }
    be128_past(p, i)
}

/// `be128` of a field that runs past the end of `p`.
#[inline(never)]
fn be128_past(p: &[u8], i: usize) -> u128 {
    let high = ((be32(p, i) as u64) << 32) | (be32(p, i + 4) as u64);
    let low = ((be32(p, i + 8) as u64) << 32) | (be32(p, i + 12) as u64);
    ((high as u128) << 64) | (low as u128)
}

/// Writes `value` big-endian at `at` and `at + 1`.
#[inline]
pub(crate) fn put16(out: &mut [u8; 72], at: usize, value: u16) {
    if at + 1 < 72 {
        out[at] = (value >> 8) as u8;
        out[at + 1] = value as u8;
    }
}

#[inline]
pub(crate) fn put32(out: &mut [u8; 72], at: usize, value: u32) {
    if at <= 68 {
        out[at..at + 4].copy_from_slice(&value.to_be_bytes());
        return;
    }
    put16(out, at, (value >> 16) as u16);
    put16(out, at + 2, value as u16);
}

#[inline]
pub(crate) fn put128(out: &mut [u8; 72], at: usize, value: u128) {
    if at <= 56 {
        out[at..at + 16].copy_from_slice(&value.to_be_bytes());
        return;
    }
    put32(out, at, (value >> 96) as u32);
    put32(out, at + 4, (value >> 64) as u32);
    put32(out, at + 8, (value >> 32) as u32);
    put32(out, at + 12, value as u32);
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The spec's reading: each octet by position, past the end as zero.
    fn spec(p: &[u8], i: usize, n: usize) -> u128 {
        let mut v = 0u128;
        for k in 0..n {
            v = (v << 8) | u128::from(byte_at(p, i + k));
        }
        v
    }

    #[test]
    fn every_field_reads_as_its_octets_inside_and_past_the_end() {
        let p: [u8; 40] = core::array::from_fn(|k| (k as u8).wrapping_mul(37) ^ 0xa5);
        for len in [0, 1, 2, 3, 15, 16, 17, 40] {
            let q = &p[..len];
            for i in 0..len + 20 {
                assert_eq!(u128::from(be16(q, i)), spec(q, i, 2));
                assert_eq!(u128::from(be32(q, i)), spec(q, i, 4));
                assert_eq!(be128(q, i), spec(q, i, 16));
            }
        }
    }
}
