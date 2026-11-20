//! MP_CAPABLE key derivation (RFC 8684 §3.1).

/// A key's SHA-256 token and initial data sequence number.
pub struct KeyIdentity {
    /// Leftmost 32 bits of the digest, used to route MP_JOIN SYNs.
    pub token: u32,
    /// Rightmost 64 bits of the digest, used as the data sequence origin.
    pub idsn: u64,
}

// RFC 6234 §5.1.
const ROUND: [u32; 64] = [
    0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
    0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
    0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
    0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
    0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
    0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
    0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
    0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2,
];

struct State {
    a: u32,
    b: u32,
    c: u32,
    d: u32,
    e: u32,
    f: u32,
    g: u32,
    h: u32,
}

const INITIAL: State = State {
    a: 0x6a09e667,
    b: 0xbb67ae85,
    c: 0x3c6ef372,
    d: 0xa54ff53a,
    e: 0x510e527f,
    f: 0x9b05688c,
    g: 0x1f83d9ab,
    h: 0x5be0cd19,
};

#[inline]
fn extend_word(words: &[u32; 64], index: usize) -> u32 {
    let x = words[index - 15];
    let y = words[index - 2];
    let sigma_0 = x.rotate_right(7) ^ x.rotate_right(18) ^ (x >> 3u32);
    let sigma_1 = y.rotate_right(17) ^ y.rotate_right(19) ^ (y >> 10u32);
    words[index - 16]
        .wrapping_add(sigma_0)
        .wrapping_add(words[index - 7])
        .wrapping_add(sigma_1)
}

fn extend(words: &mut [u32; 64]) {
    let mut index = 16;
    while index < 64 {
        words[index] = extend_word(words, index);
        index += 1;
    }
}

impl State {
    #[inline]
    fn round(self, constant: u32, word: u32) -> Self {
        let sigma_1 = self.e.rotate_right(6) ^ self.e.rotate_right(11) ^ self.e.rotate_right(25);
        let choose = (self.e & self.f) ^ ((!self.e) & self.g);
        let t1 = self
            .h
            .wrapping_add(sigma_1)
            .wrapping_add(choose)
            .wrapping_add(constant)
            .wrapping_add(word);
        let sigma_0 = self.a.rotate_right(2) ^ self.a.rotate_right(13) ^ self.a.rotate_right(22);
        let majority = (self.a & self.b) ^ (self.a & self.c) ^ (self.b & self.c);
        Self {
            a: t1.wrapping_add(sigma_0).wrapping_add(majority),
            b: self.a,
            c: self.b,
            d: self.c,
            e: self.d.wrapping_add(t1),
            f: self.e,
            g: self.f,
            h: self.g,
        }
    }

    fn rounds(mut self, words: &[u32; 64]) -> Self {
        let mut index = 0;
        while index < 64 {
            self = self.round(ROUND[index], words[index]);
            index += 1;
        }
        self
    }
}

/// SHA-256 over a message of one block (RFC 6234 §6.2): the hash value
/// after processing `block` from the initial value H(0). A key is one block
/// once padded, so this is all MP_CAPABLE needs.
///
/// [`Scalar`] is the portable instance the proofs cover. A world may pass
/// another, such as one that uses the CPU's SHA instructions, which need
/// `unsafe` code this crate does not have.
pub trait Sha256 {
    /// The eight words H(1)0 to H(1)7 after the 64-octet block `block`.
    fn first_block(block: &[u8; 64]) -> [u32; 8];
}

/// SHA-256 in portable Rust.
pub struct Scalar;

/// RFC 6234 §6.2 step 1: the first 16 schedule words are the block's
/// octets read four at a time in network order.
fn message_words(block: &[u8; 64]) -> [u32; 64] {
    let mut words = [0; 64];
    let mut index = 0;
    while index < 16 {
        let at = 4 * index;
        words[index] = ((u32::from(block[at]) * 256 + u32::from(block[at + 1])) * 256
            + u32::from(block[at + 2]))
            * 256
            + u32::from(block[at + 3]);
        index += 1;
    }
    words
}

impl Sha256 for Scalar {
    fn first_block(block: &[u8; 64]) -> [u32; 8] {
        let mut words = message_words(block);
        extend(&mut words);
        let hashed = INITIAL.rounds(&words);
        [
            INITIAL.a.wrapping_add(hashed.a),
            INITIAL.b.wrapping_add(hashed.b),
            INITIAL.c.wrapping_add(hashed.c),
            INITIAL.d.wrapping_add(hashed.d),
            INITIAL.e.wrapping_add(hashed.e),
            INITIAL.f.wrapping_add(hashed.f),
            INITIAL.g.wrapping_add(hashed.g),
            INITIAL.h.wrapping_add(hashed.h),
        ]
    }
}

/// RFC 6234 §4.1: the 8-octet key in network byte order, the octet 0x80,
/// zeros, and the message length in bits (64) in the last eight octets.
fn padded_key(key: u64) -> [u8; 64] {
    let mut block = [0; 64];
    block[0] = (key >> 56u32) as u8;
    block[1] = (key >> 48u32) as u8;
    block[2] = (key >> 40u32) as u8;
    block[3] = (key >> 32u32) as u8;
    block[4] = (key >> 24u32) as u8;
    block[5] = (key >> 16u32) as u8;
    block[6] = (key >> 8u32) as u8;
    block[7] = key as u8;
    block[8] = 0x80;
    block[63] = 64;
    block
}

/// Hash a key in network byte order once to derive both MP_CAPABLE fields.
pub fn key_identity<H: Sha256>(key: u64) -> KeyIdentity {
    let hashed = H::first_block(&padded_key(key));
    KeyIdentity {
        token: hashed[0],
        idsn: (u64::from(hashed[6]) << 32u32) | u64::from(hashed[7]),
    }
}

#[cfg(test)]
mod tests {
    use super::{Scalar, key_identity};

    #[test]
    fn hashes_the_network_order_key() {
        let first = key_identity::<Scalar>(0);
        assert_eq!(first.token, 0xaf5570f5);
        assert_eq!(first.idsn, 0xe5b2_328d_e0e8_3dfc);
        let second = key_identity::<Scalar>(0x0123456789abcdef);
        assert_eq!(second.token, 0x55c53f5d);
        assert_eq!(second.idsn, 0x5707_62cd_38be_9818);
    }
}
