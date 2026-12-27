//! SipHash-2-4 keyed pseudorandom function for short endpoint tuples.
//!
//! Used by [`crate::endpoints`] for RFC 6528 TCP ISN offsets, RFC 7323
//! timestamp offsets, and RFC 6056 ephemeral port offsets. Distinct from
//! [`crate::ChaCha20`] and [`crate::Stream`], which continue to provide the
//! forkable per-connection keystream.

/// Internal 256-bit state of SipHash-2-4.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct State {
    v0: u64,
    v1: u64,
    v2: u64,
    v3: u64,
}

const IV0: u64 = 0x736f_6d65_7073_6575;
const IV1: u64 = 0x646f_7261_6e64_6f6d;
const IV2: u64 = 0x6c79_6765_6e65_7261;
const IV3: u64 = 0x7465_6462_7974_6573;

/// Initializes SipHash-2-4 state from a 128-bit key `(k0, k1)`.
#[inline]
const fn init(k0: u64, k1: u64) -> State {
    State {
        v0: IV0 ^ k0,
        v1: IV1 ^ k1,
        v2: IV2 ^ k0,
        v3: IV3 ^ k1,
    }
}

/// One `SipRound` (Aumasson & Bernstein 2012, Figure 2.2).
#[inline]
const fn sip_round(mut s: State) -> State {
    s.v0 = s.v0.wrapping_add(s.v1);
    s.v1 = s.v1.rotate_left(13);
    s.v1 ^= s.v0;
    s.v0 = s.v0.rotate_left(32);
    s.v2 = s.v2.wrapping_add(s.v3);
    s.v3 = s.v3.rotate_left(16);
    s.v3 ^= s.v2;
    s.v0 = s.v0.wrapping_add(s.v3);
    s.v3 = s.v3.rotate_left(21);
    s.v3 ^= s.v0;
    s.v2 = s.v2.wrapping_add(s.v1);
    s.v1 = s.v1.rotate_left(17);
    s.v1 ^= s.v2;
    s.v2 = s.v2.rotate_left(32);
    s
}

/// Absorbs one 64-bit little-endian message word with `c = 2` compression rounds.
#[inline]
const fn compress(mut s: State, m: u64) -> State {
    s.v3 ^= m;
    s = sip_round(s);
    s = sip_round(s);
    s.v0 ^= m;
    s
}

/// Finalizes SipHash-2-4 with `d = 4` finalization rounds and returns the 64-bit tag.
#[inline]
const fn finalize(mut s: State) -> u64 {
    s.v2 ^= 0xff;
    s = sip_round(s);
    s = sip_round(s);
    s = sip_round(s);
    s = sip_round(s);
    s.v0 ^ s.v1 ^ s.v2 ^ s.v3
}

/// Reads 8 bytes starting at `offset` in a 32-byte key as a little-endian `u64`.
#[inline]
const fn key_word(key: &[u8; 32], offset: usize) -> u64 {
    u64::from_le_bytes([
        key[offset],
        key[offset + 1],
        key[offset + 2],
        key[offset + 3],
        key[offset + 4],
        key[offset + 5],
        key[offset + 6],
        key[offset + 7],
    ])
}

/// Folds a 32-byte secret key into a 128-bit SipHash-2-4 key `(k0, k1)`.
///
/// The map is bijective in either 128-bit input half when the other half is
/// fixed (the full 256-bit to 128-bit fold necessarily has collisions, while
/// preserving exact uniformity whenever either 128-bit half of the secret
/// source is uniformly distributed and independent of the other). All 32 bytes
/// contribute, and non-zero repeated-byte test keys `[c; 32]` do not cancel.
#[inline]
#[must_use]
pub const fn fold_key(key: &[u8; 32]) -> (u64, u64) {
    let w0 = key_word(key, 0);
    let w1 = key_word(key, 8);
    let w2 = key_word(key, 16);
    let w3 = key_word(key, 24);
    (
        w0.wrapping_add(w2.rotate_left(13)),
        w1.wrapping_add(w3.rotate_left(29)),
    )
}

/// SipHash-2-4 (Aumasson & Bernstein 2012) over an arbitrary byte slice.
#[must_use]
pub fn siphash24(k0: u64, k1: u64, message: &[u8]) -> u64 {
    let mut state = init(k0, k1);
    let len = message.len();
    let full = len - (len % 8);
    let mut at = 0;
    while at < full {
        let m = u64::from_le_bytes([
            message[at],
            message[at + 1],
            message[at + 2],
            message[at + 3],
            message[at + 4],
            message[at + 5],
            message[at + 6],
            message[at + 7],
        ]);
        state = compress(state, m);
        at += 8;
    }
    let mut last = ((len & 0xff) as u64) << 56;
    let mut rem = 0;
    while at + rem < len {
        last |= u64::from(message[at + rem]) << (8 * rem);
        rem += 1;
    }
    state = compress(state, last);
    finalize(state)
}

/// SipHash-2-4 over two pre-packed 64-bit blocks (e.g. IPv4 endpoint tuples).
#[inline]
#[must_use]
pub(crate) const fn siphash24_2blocks(k0: u64, k1: u64, m0: u64, m1: u64) -> u64 {
    let state = init(k0, k1);
    let state = compress(state, m0);
    let state = compress(state, m1);
    finalize(state)
}

/// SipHash-2-4 over five pre-packed 64-bit blocks (e.g. IPv6 endpoint tuples).
#[inline]
#[must_use]
pub(crate) const fn siphash24_5blocks(
    k0: u64,
    k1: u64,
    m0: u64,
    m1: u64,
    m2: u64,
    m3: u64,
    m4: u64,
) -> u64 {
    let state = init(k0, k1);
    let state = compress(state, m0);
    let state = compress(state, m1);
    let state = compress(state, m2);
    let state = compress(state, m3);
    let state = compress(state, m4);
    finalize(state)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Official SipHash-2-4 test vectors (Aumasson & Bernstein 2012, Appendix A)
    /// for key `00 01 .. 0f` and messages `[]`, `[0]`, `[0, 1]`, ..., `[0..63]`.
    const VECTORS_2_4: [u64; 64] = [
        0x726f_db47_dd0e_0e31,
        0x74f8_39c5_93dc_67fd,
        0x0d6c_8009_d9a9_4f5a,
        0x8567_6696_d7fb_7e2d,
        0xcf27_94e0_2771_87b7,
        0x1876_5564_cd99_a68d,
        0xcbc9_466e_58fe_e3ce,
        0xab02_00f5_8b01_d137,
        0x93f5_f579_9a93_2462,
        0x9e00_82df_0ba9_e4b0,
        0x7a5d_bbc5_94dd_b9f3,
        0xf4b3_2f46_226b_ada7,
        0x751e_8fbc_860e_e5fb,
        0x14ea_5627_c084_3d90,
        0xf723_ca90_8e7a_f2ee,
        0xa129_ca61_49be_45e5,
        0x3f2a_cc7f_57c2_9bdb,
        0x699a_e9f5_2cbe_4794,
        0x4bc1_b3f0_968d_d39c,
        0xbb6d_c91d_a779_61bd,
        0xbed6_5cf2_1aa2_ee98,
        0xd0f2_cbb0_2e3b_67c7,
        0x9353_6795_e3a3_3e88,
        0xa80c_038c_cd5c_cec8,
        0xb8ad_50c6_f649_af94,
        0xbce1_92de_8a85_b8ea,
        0x17d8_35b8_5bbb_15f3,
        0x2f2e_6163_076b_cfad,
        0xde4d_aaac_a71d_c9a5,
        0xa6a2_5066_8795_6571,
        0xad87_a353_5c49_ef28,
        0x32d8_92fa_d841_c342,
        0x7127_512f_72f2_7cce,
        0xa7f3_2346_f959_78e3,
        0x12e0_b01a_bb05_1238,
        0x15e0_34d4_0fa1_97ae,
        0x314d_ffbe_0815_a3b4,
        0x0279_90f0_2962_3981,
        0xcadc_d4e5_9ef4_0c4d,
        0x9abf_d876_6a33_735c,
        0x0e3e_a96b_5304_a7d0,
        0xad0c_42d6_fc58_5992,
        0x1873_06c8_9bc2_15a9,
        0xd4a6_0abc_f379_2b95,
        0xf935_451d_e4f2_1df2,
        0xa953_8f04_1975_5787,
        0xdb9a_cddf_f56c_a510,
        0xd06c_98cd_5c09_75eb,
        0xe612_a3cb_9ecb_a951,
        0xc766_e62c_fcad_af96,
        0xee64_435a_9752_fe72,
        0xa192_d576_b245_165a,
        0x0a87_87bf_8ecb_74b2,
        0x81b3_e73d_20b4_9b6f,
        0x7fa8_220b_a3b2_ecea,
        0x2457_31c1_3ca4_2499,
        0xb78d_bfaf_3a8d_83bd,
        0xea1a_d565_322a_1a0b,
        0x60e6_1c23_a379_5013,
        0x6606_d7e4_4628_2b93,
        0x6ca4_ecb1_5c5f_91e1,
        0x9f62_6da1_5c96_25f3,
        0xe51b_3860_8ef2_5f57,
        0x958a_324c_eb06_4572,
    ];

    #[test]
    fn siphash24_matches_all_64_appendix_a_vectors() {
        let k0 = u64::from_le_bytes([0, 1, 2, 3, 4, 5, 6, 7]);
        let k1 = u64::from_le_bytes([8, 9, 10, 11, 12, 13, 14, 15]);
        let mut msg = [0u8; 64];
        for (i, b) in msg.iter_mut().enumerate() {
            *b = i as u8;
        }
        for (len, &expected) in VECTORS_2_4.iter().enumerate() {
            let got = siphash24(k0, k1, &msg[..len]);
            assert_eq!(got, expected, "SipHash-2-4 mismatch at length {len}");
        }
    }

    #[test]
    fn fold_key_depends_on_every_byte_and_avoids_repeated_byte_cancellation() {
        let base = fold_key(&[0u8; 32]);
        assert_eq!(base, (0, 0));
        // Flipping any single bit in any of the 32 bytes changes (k0, k1).
        for byte in 0..32 {
            for bit in 0..8 {
                let mut k = [0u8; 32];
                k[byte] = 1u8 << bit;
                assert_ne!(
                    fold_key(&k),
                    base,
                    "bit {bit} of byte {byte} must affect folded key"
                );
            }
        }
        // No non-zero repeated-byte key [c; 32] folds to (0, 0).
        for c in 1u8..=255 {
            assert_ne!(
                fold_key(&[c; 32]),
                (0, 0),
                "repeated byte {c:#04x} must not cancel"
            );
        }
    }
}
