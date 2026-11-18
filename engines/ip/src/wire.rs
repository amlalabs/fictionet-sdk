//! Reading header fields by position (`FictionetSpec.Ip.byteAt`, `be16`,
//! `be32`): a position past the end reads as zero, as in the spec.

#[inline]
pub(crate) fn byte_at(p: &[u8], i: usize) -> u8 {
    match p.get(i) {
        Some(b) => *b,
        None => 0,
    }
}

#[inline]
pub(crate) fn be16(p: &[u8], i: usize) -> u16 {
    let high = byte_at(p, i) as u16;
    let low = byte_at(p, i + 1) as u16;
    (high << 8) | low
}

#[inline]
pub(crate) fn be32(p: &[u8], i: usize) -> u32 {
    let a = byte_at(p, i) as u32;
    let b = byte_at(p, i + 1) as u32;
    let c = byte_at(p, i + 2) as u32;
    let d = byte_at(p, i + 3) as u32;
    (a << 24) | (b << 16) | (c << 8) | d
}

#[inline]
pub(crate) fn be128(p: &[u8], i: usize) -> u128 {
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
    put16(out, at, (value >> 16) as u16);
    put16(out, at + 2, value as u16);
}

#[inline]
pub(crate) fn put128(out: &mut [u8; 72], at: usize, value: u128) {
    put32(out, at, (value >> 96) as u32);
    put32(out, at + 4, (value >> 64) as u32);
    put32(out, at + 8, (value >> 32) as u32);
    put32(out, at + 12, value as u32);
}

/// Whether two byte strings are equal, compared octet by octet.
pub(crate) fn same_bytes(a: &[u8], b: &[u8]) -> bool {
    if a.len() != b.len() {
        return false;
    }
    let mut i = 0;
    while i < a.len() {
        if a[i] != b[i] {
            return false;
        }
        i += 1;
    }
    true
}
