//! SHA-1 (FIPS 180-4 6.1, as RFC 6234 6.1 reproduces it), as an
//! [`IncrementalHash`].
//!
//! The spec is `CryptoSpec.sha1` in `core/verification/crypto-spec`. SSH's
//! RFC 4253 methods (`diffie-hellman-group14-sha1`, `hmac-sha1`, `ssh-rsa`)
//! use it. The state keeps the chaining value, the octets of the block not
//! yet compressed, and the message length in octets modulo 2^64; the padded
//! length field is that length times eight, modulo 2^64, which is FIPS
//! 180-4 5.1.1's for every message shorter than 2^61 octets.

use super::IncrementalHash;

/// SHA-1: 20-octet digests of 64-octet blocks.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Sha1;

/// The state of a SHA-1 computation.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Sha1State {
    /// H(i), the chaining value after the blocks compressed so far.
    h: [u32; 5],
    /// The octets of the next block; the first `used` are absorbed.
    block: [u8; 64],
    /// How many octets of `block` are absorbed, below 64.
    used: usize,
    /// The message length in octets, modulo 2^64.
    length: u64,
}

/// RFC 6234 6.1: H(0).
const H0: [u32; 5] = [
    0x6745_2301,
    0xefcd_ab89,
    0x98ba_dcfe,
    0x1032_5476,
    0xc3d2_e1f0,
];

/// RFC 6234 5.1: f(t; B, C, D) + K(t).
const fn round_mix(t: usize, b: u32, c: u32, d: u32) -> u32 {
    if t < 20 {
        ((b & c) ^ (!b & d)).wrapping_add(0x5a82_7999)
    } else if t < 40 {
        (b ^ c ^ d).wrapping_add(0x6ed9_eba1)
    } else if t < 60 {
        ((b & c) ^ (b & d) ^ (c & d)).wrapping_add(0x8f1b_bcdc)
    } else {
        (b ^ c ^ d).wrapping_add(0xca62_c1d6)
    }
}

/// RFC 6234 6.1 steps 1 to 4: H(i) from H(i-1) and one block.
#[allow(
    clippy::many_single_char_names,
    reason = "the names RFC 6234 6.1 gives"
)]
fn compress(h: &mut [u32; 5], block: &[u8; 64]) {
    let mut w = [0u32; 80];
    let mut t = 0;
    while t < 16 {
        let at = 4 * t;
        w[t] = u32::from(block[at]) * 0x100_0000
            + u32::from(block[at + 1]) * 0x1_0000
            + u32::from(block[at + 2]) * 0x100
            + u32::from(block[at + 3]);
        t += 1;
    }
    while t < 80 {
        w[t] = (w[t - 3] ^ w[t - 8] ^ w[t - 14] ^ w[t - 16]).rotate_left(1);
        t += 1;
    }
    let mut a = h[0];
    let mut b = h[1];
    let mut c = h[2];
    let mut d = h[3];
    let mut e = h[4];
    let mut t = 0;
    while t < 80 {
        let temp = a
            .rotate_left(5)
            .wrapping_add(round_mix(t, b, c, d))
            .wrapping_add(e)
            .wrapping_add(w[t]);
        e = d;
        d = c;
        c = b.rotate_left(30);
        b = a;
        a = temp;
        t += 1;
    }
    h[0] = h[0].wrapping_add(a);
    h[1] = h[1].wrapping_add(b);
    h[2] = h[2].wrapping_add(c);
    h[3] = h[3].wrapping_add(d);
    h[4] = h[4].wrapping_add(e);
}

impl IncrementalHash for Sha1 {
    const OUT: usize = 20;
    const BLOCK: usize = 64;
    type State = Sha1State;

    fn start() -> Sha1State {
        Sha1State {
            h: H0,
            block: [0; 64],
            used: 0,
            length: 0,
        }
    }

    fn update(state: &mut Sha1State, data: &[u8]) {
        state.length = state.length.wrapping_add(data.len() as u64);
        let mut i = 0;
        while i < data.len() {
            state.block[state.used] = data[i];
            state.used += 1;
            if state.used == 64 {
                compress(&mut state.h, &state.block);
                state.used = 0;
            }
            i += 1;
        }
    }

    fn finish(state: Sha1State, out: &mut [u8]) {
        let mut h = state.h;
        let mut block = state.block;
        let used = state.used;
        // RFC 6234 4.1: the octet 0x80, zeros, then the length in bits.
        block[used] = 0x80;
        let mut i = used + 1;
        while i < 64 {
            block[i] = 0;
            i += 1;
        }
        if used >= 56 {
            compress(&mut h, &block);
            block = [0; 64];
        }
        let bits = state.length.wrapping_mul(8);
        let mut i = 0;
        while i < 8 {
            block[56 + i] = (bits >> (56 - 8 * i)) as u8;
            i += 1;
        }
        compress(&mut h, &block);
        let mut i = 0;
        while i < 5 {
            let at = 4 * i;
            out[at] = (h[i] >> 24) as u8;
            out[at + 1] = (h[i] >> 16) as u8;
            out[at + 2] = (h[i] >> 8) as u8;
            out[at + 3] = h[i] as u8;
            i += 1;
        }
    }
}
