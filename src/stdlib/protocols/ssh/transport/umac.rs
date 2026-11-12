//! UMAC with AES-128 (RFC 4418), as OpenSSH's `umac-64` and `umac-128`
//! MACs use it: the nonce is the packet's sequence number, eight bytes
//! big-endian, and the message is the packet (OpenSSH's `mac_compute`).
//!
//! Messages are at most [`MAX_MESSAGE`] bytes, so the second level hash
//! is always the 64-bit polynomial (RFC 4418 section 5.3); an SSH packet
//! is far shorter.

use aes::Aes128;
use aes::cipher::{Array, BlockCipherEncrypt, KeyInit};
use p256::elliptic_curve::zeroize::Zeroizing;

/// The bytes an L1 key covers in one stream: a chunk of the message.
const CHUNK: usize = 1024;
/// The longest message, in bytes: the 64-bit polynomial alone covers its
/// first level hash, up to 2^14 bytes of it.
pub(super) const MAX_MESSAGE: usize = 64 * CHUNK;
/// 2^64 - 59, the 64-bit polynomial's prime.
const P64: u64 = u64::MAX - 58;
/// 2^36 - 5, the third level's prime.
const P36: u64 = (1 << 36) - 5;

/// One UMAC key, expanded for tags of `STREAMS * 4` bytes.
pub(super) struct Umac {
    /// The cipher keyed with K, for the key derivation.
    pdf: Aes128,
    /// The L1 key, in 32-bit words: 1024 bytes, and 16 more per stream
    /// after the first.
    l1: Zeroizing<Vec<u32>>,
    /// Each stream's 64-bit polynomial key.
    l2: Zeroizing<Vec<u64>>,
    /// Each stream's eight third-level keys, reduced modulo 2^36 - 5.
    l3: Zeroizing<Vec<[u64; 8]>>,
    /// Each stream's 32-bit pad for the third level.
    l3_pad: Zeroizing<Vec<u32>>,
    /// Streams: two for 8-byte tags, four for 16-byte tags.
    streams: usize,
}

impl Umac {
    /// A key for tags of `tag_len` bytes, 8 or 16.
    pub(super) fn new(key: &[u8; 16], tag_len: usize) -> Self {
        debug_assert!(tag_len == 8 || tag_len == 16);
        let streams = tag_len / 4;
        let cipher = Aes128::new(&Array::from(*key));
        // Each key is read from its stream as it is made: nothing else is
        // allocated.
        let mut stream = Kdf::new(&cipher, 1);
        let l1 = (0..(CHUNK + (streams - 1) * 16) / 4)
            .map(|_| u32::from_be_bytes(stream.take()))
            .collect();
        let mut stream = Kdf::new(&cipher, 2);
        let l2 = (0..streams)
            .map(|_| {
                let key: [u8; 24] = stream.take();
                u64::from_be_bytes(key[..8].try_into().expect("eight bytes"))
                    & 0x01ff_ffff_01ff_ffff
            })
            .collect();
        let mut stream = Kdf::new(&cipher, 3);
        let l3 = (0..streams)
            .map(|_| std::array::from_fn(|_| u64::from_be_bytes(stream.take()) % P36))
            .collect();
        let mut stream = Kdf::new(&cipher, 4);
        let l3_pad = (0..streams)
            .map(|_| u32::from_be_bytes(stream.take()))
            .collect();
        let pdf_key: Zeroizing<[u8; 16]> = Zeroizing::new(Kdf::new(&cipher, 0).take());
        let pdf = Aes128::new(&Array::from(*pdf_key));
        Self {
            pdf,
            l1: Zeroizing::new(l1),
            l2: Zeroizing::new(l2),
            l3: Zeroizing::new(l3),
            l3_pad: Zeroizing::new(l3_pad),
            streams,
        }
    }

    /// What a key holds besides itself.
    pub(super) fn heap(tag_len: usize) -> usize {
        let streams = tag_len / 4;
        (CHUNK + (streams - 1) * 16) + streams * (8 + 64 + 4)
    }

    /// The tag of `message` under `nonce`, into `tag`, whose length is the
    /// tag length this key was made for. Nothing is allocated.
    pub(super) fn tag(&self, nonce: [u8; 8], message: &[u8], tag: &mut [u8]) {
        self.tag_with(nh, nonce, message, tag);
    }

    /// [`tag`](Self::tag) with the NH hash given, so a test can put a
    /// wrong one in its place.
    fn tag_with(&self, nh: Nh, nonce: [u8; 8], message: &[u8], tag: &mut [u8]) {
        debug_assert_eq!(tag.len(), self.streams * 4);
        debug_assert!(message.len() <= MAX_MESSAGE);
        let pad = self.pad(nonce);
        for stream in 0..self.streams {
            let a = self.l1_hash(nh, stream, message);
            let b = self.l2_hash(stream, message.len(), a);
            let c = self.l3_hash(stream, b);
            let at = stream * 4;
            for (i, byte) in c.to_be_bytes().iter().enumerate() {
                tag[at + i] = byte ^ pad[at + i];
            }
        }
    }

    /// The pad (RFC 4418 section 3.1): for 8-byte tags, half of the
    /// cipher's output, chosen by the nonce's low bit.
    fn pad(&self, nonce: [u8; 8]) -> [u8; 16] {
        let mut block = [0; 16];
        block[..8].copy_from_slice(&nonce);
        let index = if self.streams == 2 {
            let index = usize::from(block[7] & 1);
            block[7] &= !1;
            index
        } else {
            0
        };
        let mut block = Array::from(block);
        self.pdf.encrypt_block(&mut block);
        let mut pad = [0; 16];
        if self.streams == 2 {
            pad[..8].copy_from_slice(&block[index * 8..index * 8 + 8]);
        } else {
            pad.copy_from_slice(&block);
        }
        pad
    }

    /// The first level hash of the message (RFC 4418 section 5.2.1) for
    /// one stream: the NH hash of each chunk plus its length in bits.
    fn l1_hash(&self, nh: Nh, stream: usize, message: &[u8]) -> L1Values {
        let key = &self.l1[stream * 4..stream * 4 + CHUNK / 4];
        let mut values = L1Values {
            values: [0; L1_VALUES],
            len: 0,
        };
        let chunks = message.len().div_ceil(CHUNK).max(1);
        for i in 0..chunks {
            let chunk =
                &message[(i * CHUNK).min(message.len())..((i + 1) * CHUNK).min(message.len())];
            values.push(nh(key, chunk).wrapping_add(8 * chunk.len() as u64));
        }
        values
    }

    /// The second level hash (RFC 4418 section 5.3): for a message of one
    /// chunk or less, the first level's single value as it stands;
    /// otherwise the 64-bit polynomial over the first level's values.
    fn l2_hash(&self, stream: usize, message_len: usize, a: L1Values) -> u128 {
        if message_len <= CHUNK {
            return u128::from(a.first());
        }
        let key = self.l2[stream];
        let mut y: u64 = 1;
        for m in a.iter() {
            if m >= u64::MAX - u64::from(u32::MAX) {
                y = poly_step(key, y, P64 - 1);
                y = poly_step(key, y, m - 59);
            } else {
                y = poly_step(key, y, m);
            }
        }
        u128::from(y)
    }

    /// The third level hash (RFC 4418 section 5.4).
    fn l3_hash(&self, stream: usize, b: u128) -> u32 {
        let bytes = b.to_be_bytes();
        let key = &self.l3[stream];
        let mut y: u64 = 0;
        for (i, k) in key.iter().enumerate() {
            let m = u64::from(u16::from_be_bytes([bytes[2 * i], bytes[2 * i + 1]]));
            y = (y + m * k) % P36;
        }
        (y as u32) ^ self.l3_pad[stream]
    }
}

/// How many first level values a message gives at most: one per chunk.
const L1_VALUES: usize = MAX_MESSAGE / CHUNK;

/// The first level's values for one stream, kept in place.
struct L1Values {
    values: [u64; L1_VALUES],
    len: usize,
}

impl L1Values {
    fn push(&mut self, value: u64) {
        self.values[self.len] = value;
        self.len += 1;
    }

    fn first(&self) -> u64 {
        self.values[0]
    }

    fn iter(&self) -> impl Iterator<Item = u64> + '_ {
        self.values[..self.len].iter().copied()
    }
}

/// An NH hash of one chunk under a key.
type Nh = fn(&[u32], &[u8]) -> u64;

/// `(k * y + m) mod 2^64 - 59`.
fn poly_step(k: u64, y: u64, m: u64) -> u64 {
    ((u128::from(k) * u128::from(y) + u128::from(m)) % u128::from(P64)) as u64
}

/// The NH hash (RFC 4418 section 5.2.2) of one chunk, zero-padded to a
/// multiple of 32 bytes, its 32-bit words read little-endian (the RFC's
/// ENDIAN-SWAP) against the key's big-endian words.
fn nh(key: &[u32], chunk: &[u8]) -> u64 {
    let mut y: u64 = 0;
    let blocks = chunk.len().div_ceil(32).max(1);
    for block in 0..blocks {
        let mut words = [0u32; 8];
        for (j, word) in words.iter_mut().enumerate() {
            let mut bytes = [0; 4];
            for (k, byte) in bytes.iter_mut().enumerate() {
                if let Some(&b) = chunk.get(block * 32 + j * 4 + k) {
                    *byte = b;
                }
            }
            *word = u32::from_le_bytes(bytes);
        }
        let k = &key[block * 8..block * 8 + 8];
        for j in 0..4 {
            let a = words[j].wrapping_add(k[j]);
            let b = words[j + 4].wrapping_add(k[j + 4]);
            y = y.wrapping_add(u64::from(a) * u64::from(b));
        }
    }
    y
}

/// The key derivation (RFC 4418 section 3.2.1): AES-128 output over the
/// index and a block counter, read a few bytes at a time.
struct Kdf<'a> {
    cipher: &'a Aes128,
    index: u8,
    counter: u64,
    block: Zeroizing<[u8; 16]>,
    used: usize,
}

impl<'a> Kdf<'a> {
    fn new(cipher: &'a Aes128, index: u8) -> Self {
        Self {
            cipher,
            index,
            counter: 0,
            block: Zeroizing::new([0; 16]),
            used: 16,
        }
    }

    /// The stream's next `N` bytes.
    fn take<const N: usize>(&mut self) -> [u8; N] {
        let mut out = [0; N];
        for byte in &mut out {
            if self.used == 16 {
                self.counter += 1;
                let mut block = [0u8; 16];
                block[7] = self.index;
                block[8..].copy_from_slice(&self.counter.to_be_bytes());
                let mut block = Array::from(block);
                self.cipher.encrypt_block(&mut block);
                self.block.copy_from_slice(&block);
                self.used = 0;
            }
            *byte = self.block[self.used];
            self.used += 1;
        }
        out
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// RFC 4418's test vectors, key "abcdefghijklmnop", nonce
    /// "bcdefghi": the 64-bit tags, and the 96-bit tags, which are the
    /// first twelve bytes of a 128-bit tag (the streams and the pad of a
    /// longer tag begin with those of a shorter one). Messages past
    /// [`MAX_MESSAGE`] are left out.
    #[test]
    fn rfc_4418_vectors() {
        let key = *b"abcdefghijklmnop";
        let nonce = *b"bcdefghi";
        let cases: [(Vec<u8>, &str, &str); 6] = [
            (Vec::new(), "6E155FAD26900BE1", "32FEDB100C79AD58F07FF764"),
            (
                vec![b'a'; 3],
                "44B5CB542F220104",
                "185E4FE905CBA7BD85E4C2DC",
            ),
            (
                vec![b'a'; 1 << 10],
                "26BF2F5D60118BD9",
                "7A54ABE04AF82D60FB298C3C",
            ),
            (
                vec![b'a'; 1 << 15],
                "27F8EF643B0D118D",
                "7B136BD911E4B734286EF2BE",
            ),
            (
                b"abc".to_vec(),
                "D4D7B9F6BD4FBFCF",
                "883C3D4B97A61976FFCF2323",
            ),
            (
                b"abc".repeat(500),
                "D4CF26DDEFD5C01A",
                "8824A260C53C66A36C9260A6",
            ),
        ];
        let hex = |bytes: &[u8]| bytes.iter().map(|b| format!("{b:02X}")).collect::<String>();
        for (message, umac64, umac96) in cases {
            let mut tag = [0; 8];
            Umac::new(&key, 8).tag(nonce, &message, &mut tag);
            assert_eq!(hex(&tag), umac64, "UMAC-64 of {} bytes", message.len());
            let mut tag = [0; 16];
            Umac::new(&key, 16).tag(nonce, &message, &mut tag);
            assert_eq!(
                hex(&tag[..12]),
                umac96,
                "UMAC-128 of {} bytes",
                message.len()
            );
        }
    }

    /// A deliberately wrong part is caught: NH with the message words
    /// read big-endian, which the RFC's ENDIAN-SWAP rules out, misses
    /// every vector.
    #[test]
    fn a_big_endian_nh_misses_the_vectors() {
        fn nh_big_endian(key: &[u32], chunk: &[u8]) -> u64 {
            let mut swapped = chunk.to_vec();
            for word in swapped.chunks_mut(4) {
                word.reverse();
            }
            nh(key, &swapped)
        }
        let umac = Umac::new(b"abcdefghijklmnop", 8);
        for (message, right) in [
            (
                b"abc".to_vec(),
                [0xD4, 0xD7, 0xB9, 0xF6, 0xBD, 0x4F, 0xBF, 0xCF],
            ),
            (
                b"abc".repeat(500),
                [0xD4, 0xCF, 0x26, 0xDD, 0xEF, 0xD5, 0xC0, 0x1A],
            ),
        ] {
            let mut tag = [0; 8];
            umac.tag_with(nh_big_endian, *b"bcdefghi", &message, &mut tag);
            assert_ne!(tag, right);
            umac.tag_with(nh, *b"bcdefghi", &message, &mut tag);
            assert_eq!(tag, right);
        }
    }
}
