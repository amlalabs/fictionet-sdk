//! The RFC 1071 checksum using the shared sixteen-byte SIMD shuffle.

use super::{Internet, add, fold_to_16};
use crate::parse::Bytewise;
use fictionet_simd::plain::{Bytes, load};
use fictionet_simd::shuffle;

/// A batch holds at most 32,768 words. Even the sum of all four
/// accumulators fits in a `u32` (32,768 × 65,535).
const BATCH_BYTES: usize = 65_536;

/// Reads a pair of big-endian words after the byte pairs have been reversed.
#[inline]
const fn quad_sum(bytes: [u8; 4]) -> u32 {
    let word = u32::from_le_bytes(bytes);
    (word & 0xffff) + (word >> 16)
}

/// Sum of the complete sixteen-byte vectors and the remaining input.
///
/// The caller supplies at most `BATCH_BYTES` bytes.
#[allow(clippy::chunks_exact_to_as_chunks, clippy::while_let_on_iterator)]
#[inline]
fn batch(input: &[u8]) -> (u32, &[u8]) {
    let mut vectors = input.chunks_exact(16);
    let [mut s0, mut s1, mut s2, mut s3] = [0u32; 4];
    while let Some(chunk) = vectors.next() {
        if let Some(lanes) = load::<16>(chunk, 0) {
            let Bytes(
                [
                    lane00,
                    lane01,
                    lane02,
                    lane03,
                    lane04,
                    lane05,
                    lane06,
                    lane07,
                    lane08,
                    lane09,
                    lane10,
                    lane11,
                    lane12,
                    lane13,
                    lane14,
                    lane15,
                ],
            ) = shuffle(
                lanes,
                Bytes([1, 0, 3, 2, 5, 4, 7, 6, 9, 8, 11, 10, 13, 12, 15, 14]),
            );
            s0 = s0.wrapping_add(quad_sum([lane00, lane01, lane02, lane03]));
            s1 = s1.wrapping_add(quad_sum([lane04, lane05, lane06, lane07]));
            s2 = s2.wrapping_add(quad_sum([lane08, lane09, lane10, lane11]));
            s3 = s3.wrapping_add(quad_sum([lane12, lane13, lane14, lane15]));
        }
    }
    (s0 + s1 + s2 + s3, vectors.remainder())
}

/// The checksum of a complete message using the shared SIMD layer.
///
/// Full vectors use the build's shuffle and the final partial vector uses
/// the bytewise checksum state. The default [`super::internet`] is the
/// plain-Rust implementation.
#[allow(clippy::chunks_exact_to_as_chunks, clippy::while_let_on_iterator)]
#[inline]
#[must_use]
pub fn internet_simd(bytes: &[u8]) -> u16 {
    let mut batches = bytes.chunks_exact(BATCH_BYTES);
    let mut sum = 0;
    while let Some(chunk) = batches.next() {
        let (part, _) = batch(chunk);
        sum = add(sum, fold_to_16(u64::from(part)));
    }
    let (part, tail) = batch(batches.remainder());
    let mut state = Internet {
        sum: add(sum, fold_to_16(u64::from(part))),
        odd: None,
    };
    state.run(tail);
    state.value()
}
