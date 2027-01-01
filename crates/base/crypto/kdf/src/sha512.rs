//! SHA-384 and SHA-512 (FIPS 180-4 6.4 and 6.5, as RFC 6234 6.3 and 6.4
//! reproduce them), as [`IncrementalHash`] implementations.
//!
//! The specs are `CryptoSpec.sha384` and `CryptoSpec.sha512` in `rfc/crypto`.
//! Both use the same 128-octet block compression and 16-octet length padding,
//! differing only in their initial value H(0) and whether six or eight
//! 64-bit words are written at the end. The padded length field is the
//! message length in octets times eight, modulo 2^128, which is FIPS 180-4
//! 5.1.2's for every message shorter than 2^125 octets.

use super::IncrementalHash;

/// SHA-384: 48-octet digests of 128-octet blocks.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Sha384;

/// SHA-512: 64-octet digests of 128-octet blocks.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Sha512;

/// The state of a SHA-384 or SHA-512 computation.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Sha512State {
    /// H(i), the chaining value after the blocks compressed so far.
    h: [u64; 8],
    /// The octets of the next block; the first `used` are absorbed.
    block: [u8; 128],
    /// How many octets of `block` are absorbed, below 128.
    used: usize,
    /// The message length in octets, modulo 2^128.
    length: u128,
}

/// The state of a SHA-384 computation.
pub type Sha384State = Sha512State;

/// RFC 6234 6.3: H(0) for SHA-384.
const H0_384: [u64; 8] = [
    0xcbbb_9d5d_c105_9ed8,
    0x629a_292a_367c_d507,
    0x9159_015a_3070_dd17,
    0x152f_ecd8_f70e_5939,
    0x6733_2667_ffc0_0b31,
    0x8eb4_4a87_6858_1511,
    0xdb0c_2e0d_64f9_8fa7,
    0x47b5_481d_befa_4fa4,
];

/// RFC 6234 6.3: H(0) for SHA-512.
const H0_512: [u64; 8] = [
    0x6a09_e667_f3bc_c908,
    0xbb67_ae85_84ca_a73b,
    0x3c6e_f372_fe94_f82b,
    0xa54f_f53a_5f1d_36f1,
    0x510e_527f_ade6_82d1,
    0x9b05_688c_2b3e_6c1f,
    0x1f83_d9ab_fb41_bd6b,
    0x5be0_cd19_137e_2179,
];

/// RFC 6234 5.2: K0 to K79 for SHA-384 and SHA-512.
const K: [u64; 80] = [
    0x428a_2f98_d728_ae22,
    0x7137_4491_23ef_65cd,
    0xb5c0_fbcf_ec4d_3b2f,
    0xe9b5_dba5_8189_dbbc,
    0x3956_c25b_f348_b538,
    0x59f1_11f1_b605_d019,
    0x923f_82a4_af19_4f9b,
    0xab1c_5ed5_da6d_8118,
    0xd807_aa98_a303_0242,
    0x1283_5b01_4570_6fbe,
    0x2431_85be_4ee4_b28c,
    0x550c_7dc3_d5ff_b4e2,
    0x72be_5d74_f27b_896f,
    0x80de_b1fe_3b16_96b1,
    0x9bdc_06a7_25c7_1235,
    0xc19b_f174_cf69_2694,
    0xe49b_69c1_9ef1_4ad2,
    0xefbe_4786_384f_25e3,
    0x0fc1_9dc6_8b8c_d5b5,
    0x240c_a1cc_77ac_9c65,
    0x2de9_2c6f_592b_0275,
    0x4a74_84aa_6ea6_e483,
    0x5cb0_a9dc_bd41_fbd4,
    0x76f9_88da_8311_53b5,
    0x983e_5152_ee66_dfab,
    0xa831_c66d_2db4_3210,
    0xb003_27c8_98fb_213f,
    0xbf59_7fc7_beef_0ee4,
    0xc6e0_0bf3_3da8_8fc2,
    0xd5a7_9147_930a_a725,
    0x06ca_6351_e003_826f,
    0x1429_2967_0a0e_6e70,
    0x27b7_0a85_46d2_2ffc,
    0x2e1b_2138_5c26_c926,
    0x4d2c_6dfc_5ac4_2aed,
    0x5338_0d13_9d95_b3df,
    0x650a_7354_8baf_63de,
    0x766a_0abb_3c77_b2a8,
    0x81c2_c92e_47ed_aee6,
    0x9272_2c85_1482_353b,
    0xa2bf_e8a1_4cf1_0364,
    0xa81a_664b_bc42_3001,
    0xc24b_8b70_d0f8_9791,
    0xc76c_51a3_0654_be30,
    0xd192_e819_d6ef_5218,
    0xd699_0624_5565_a910,
    0xf40e_3585_5771_202a,
    0x106a_a070_32bb_d1b8,
    0x19a4_c116_b8d2_d0c8,
    0x1e37_6c08_5141_ab53,
    0x2748_774c_df8e_eb99,
    0x34b0_bcb5_e19b_48a8,
    0x391c_0cb3_c5c9_5a63,
    0x4ed8_aa4a_e341_8acb,
    0x5b9c_ca4f_7763_e373,
    0x682e_6ff3_d6b2_b8a3,
    0x748f_82ee_5def_b2fc,
    0x78a5_636f_4317_2f60,
    0x84c8_7814_a1f0_ab72,
    0x8cc7_0208_1a64_39ec,
    0x90be_fffa_2363_1e28,
    0xa450_6ceb_de82_bde9,
    0xbef9_a3f7_b2c6_7915,
    0xc671_78f2_e372_532b,
    0xca27_3ece_ea26_619c,
    0xd186_b8c7_21c0_c207,
    0xeada_7dd6_cde0_eb1e,
    0xf57d_4f7f_ee6e_d178,
    0x06f0_67aa_7217_6fba,
    0x0a63_7dc5_a2c8_98a6,
    0x113f_9804_bef9_0dae,
    0x1b71_0b35_131c_471b,
    0x28db_77f5_2304_7d84,
    0x32ca_ab7b_40c7_2493,
    0x3c9e_be0a_15c9_bebc,
    0x431d_67c4_9c10_0d4c,
    0x4cc5_d4be_cb3e_42b6,
    0x597f_299c_fc65_7e2a,
    0x5fcb_6fab_3ad6_faec,
    0x6c44_198c_4a47_5817,
];

/// Eight big-endian octets of `block` starting at `at` as a 64-bit word.
fn word64(block: &[u8; 128], at: usize) -> u64 {
    let hi = u64::from(block[at]) * 0x100_0000
        + u64::from(block[at + 1]) * 0x1_0000
        + u64::from(block[at + 2]) * 0x100
        + u64::from(block[at + 3]);
    let lo = u64::from(block[at + 4]) * 0x100_0000
        + u64::from(block[at + 5]) * 0x1_0000
        + u64::from(block[at + 6]) * 0x100
        + u64::from(block[at + 7]);
    hi * 0x1_0000_0000 + lo
}

/// RFC 6234 6.4 step 1: the message schedule W0 to W79.
fn schedule(block: &[u8; 128]) -> [u64; 80] {
    let mut w = [0u64; 80];
    let mut t = 0;
    while t < 16 {
        w[t] = word64(block, 8 * t);
        t += 1;
    }
    while t < 80 {
        let x = w[t - 15];
        let y = w[t - 2];
        let s0 = x.rotate_right(1) ^ x.rotate_right(8) ^ (x >> 7);
        let s1 = y.rotate_right(19) ^ y.rotate_right(61) ^ (y >> 6);
        w[t] = s1
            .wrapping_add(w[t - 7])
            .wrapping_add(s0)
            .wrapping_add(w[t - 16]);
        t += 1;
    }
    w
}

/// RFC 6234 6.4 steps 1 to 4: H(i) from H(i-1) and one block.
#[allow(
    clippy::many_single_char_names,
    reason = "the names RFC 6234 6.4 gives"
)]
fn compress(h: &mut [u64; 8], block: &[u8; 128]) {
    let w = schedule(block);
    let mut a = h[0];
    let mut b = h[1];
    let mut c = h[2];
    let mut d = h[3];
    let mut e = h[4];
    let mut f = h[5];
    let mut g = h[6];
    let mut hh = h[7];
    let mut t = 0;
    while t < 80 {
        let s1 = e.rotate_right(14) ^ e.rotate_right(18) ^ e.rotate_right(41);
        let ch = (e & f) ^ (!e & g);
        let t1 = hh
            .wrapping_add(s1)
            .wrapping_add(ch)
            .wrapping_add(K[t])
            .wrapping_add(w[t]);
        let s0 = a.rotate_right(28) ^ a.rotate_right(34) ^ a.rotate_right(39);
        let maj = (a & b) ^ (a & c) ^ (b & c);
        let t2 = s0.wrapping_add(maj);
        hh = g;
        g = f;
        f = e;
        e = d.wrapping_add(t1);
        d = c;
        c = b;
        b = a;
        a = t1.wrapping_add(t2);
        t += 1;
    }
    h[0] = h[0].wrapping_add(a);
    h[1] = h[1].wrapping_add(b);
    h[2] = h[2].wrapping_add(c);
    h[3] = h[3].wrapping_add(d);
    h[4] = h[4].wrapping_add(e);
    h[5] = h[5].wrapping_add(f);
    h[6] = h[6].wrapping_add(g);
    h[7] = h[7].wrapping_add(hh);
}

/// Absorbs `data` into `state`.
fn update_state(state: &mut Sha512State, data: &[u8]) {
    state.length = state.length.wrapping_add(data.len() as u128);
    let mut i = 0;
    while i < data.len() {
        state.block[state.used] = data[i];
        state.used += 1;
        if state.used == 128 {
            compress(&mut state.h, &state.block);
            state.used = 0;
        }
        i += 1;
    }
}

/// Pads and compresses the remaining bytes of `state`, then writes the first
/// `words` chaining words big-endian into `out`.
fn finish_words(state: &Sha512State, words: usize, out: &mut [u8]) {
    let mut h = state.h;
    let mut block = state.block;
    let used = state.used;
    // RFC 6234 4.2: the octet 0x80, zeros, then the 128-bit length in bits.
    block[used] = 0x80;
    let mut i = used + 1;
    while i < 128 {
        block[i] = 0;
        i += 1;
    }
    if used >= 112 {
        compress(&mut h, &block);
        block = [0; 128];
    }
    let bits = state.length.wrapping_mul(8);
    let mut i = 0;
    while i < 16 {
        block[112 + i] = (bits >> (120 - 8 * i)) as u8;
        i += 1;
    }
    compress(&mut h, &block);
    let mut i = 0;
    while i < words {
        let at = 8 * i;
        let word = h[i];
        out[at] = (word >> 56) as u8;
        out[at + 1] = (word >> 48) as u8;
        out[at + 2] = (word >> 40) as u8;
        out[at + 3] = (word >> 32) as u8;
        out[at + 4] = (word >> 24) as u8;
        out[at + 5] = (word >> 16) as u8;
        out[at + 6] = (word >> 8) as u8;
        out[at + 7] = word as u8;
        i += 1;
    }
}

impl IncrementalHash for Sha384 {
    const OUT: usize = 48;
    const BLOCK: usize = 128;
    type State = Sha384State;

    fn start() -> Sha384State {
        Sha512State {
            h: H0_384,
            block: [0; 128],
            used: 0,
            length: 0,
        }
    }

    fn update(state: &mut Sha384State, data: &[u8]) {
        update_state(state, data);
    }

    fn finish(state: Sha384State, out: &mut [u8]) {
        finish_words(&state, 6, out);
    }
}

impl IncrementalHash for Sha512 {
    const OUT: usize = 64;
    const BLOCK: usize = 128;
    type State = Sha512State;

    fn start() -> Sha512State {
        Sha512State {
            h: H0_512,
            block: [0; 128],
            used: 0,
            length: 0,
        }
    }

    fn update(state: &mut Sha512State, data: &[u8]) {
        update_state(state, data);
    }

    fn finish(state: Sha512State, out: &mut [u8]) {
        finish_words(&state, 8, out);
    }
}
