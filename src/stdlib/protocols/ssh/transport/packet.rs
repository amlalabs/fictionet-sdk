//! One direction's packet protection: none before the first NEWKEYS, then
//! an AEAD cipher (ChaCha20-Poly1305, AES-GCM) or AES-CTR with a MAC over
//! the plaintext packet or, for the encrypt-then-MAC variants, over the
//! encrypted one (RFC 4253 section 6, RFC 4344, OpenSSH's PROTOCOL
//! sections 1.6 and 1.7).

use aes::cipher::{Array, BlockCipherEncrypt, KeyInit};
use rand_chacha::{ChaCha20Rng, rand_core::Rng};
use ring::aead;

use super::super::{Error, MAX_PAYLOAD};
use super::mac::{KeyedMac, MAX_TAG};
use super::zlib::{Deflater, Inflater, Zlib, growth};
use super::{Cipher, Compression, Limits, Mac, TransportError, TransportEvent};
use fictionet::stdlib::codec::Step;

/// Each key is limited to one GiB or one billion packets.
pub(super) const KEY_BYTES: u64 = 1 << 30;
/// See [`KEY_BYTES`].
pub(super) const KEY_PACKETS: u64 = 1 << 30;

pub(super) enum Protection {
    Plain,
    Chacha {
        open: aead::chacha20_poly1305_openssh::OpeningKey,
        seal: aead::chacha20_poly1305_openssh::SealingKey,
    },
    Gcm {
        key: Box<aead::LessSafeKey>,
        nonce: [u8; 12],
    },
    Ctr {
        cipher: Box<Ctr>,
        mac: KeyedMac,
    },
}

/// AES in counter mode, with a big-endian 128-bit counter starting at the
/// initial vector (RFC 4344 section 4). SSH encrypts whole blocks only.
#[derive(Clone)]
pub(super) struct Ctr {
    cipher: Aes,
    counter: u128,
}

#[derive(Clone)]
enum Aes {
    Aes128(aes::Aes128),
    Aes192(aes::Aes192),
    Aes256(aes::Aes256),
}

/// Blocks of key stream made at once.
const BATCH: usize = 8;

impl Ctr {
    fn new(cipher: Cipher, key: &[u8], iv: &[u8]) -> Result<Self, TransportError> {
        let key = &key[..cipher.key_len()];
        let fail = |_| TransportError::Crypto;
        let cipher = match cipher {
            Cipher::Aes128Ctr => Aes::Aes128(KeyInit::new_from_slice(key).map_err(fail)?),
            Cipher::Aes192Ctr => Aes::Aes192(KeyInit::new_from_slice(key).map_err(fail)?),
            Cipher::Aes256Ctr => Aes::Aes256(KeyInit::new_from_slice(key).map_err(fail)?),
            _ => return Err(TransportError::Algorithm),
        };
        let counter = u128::from_be_bytes(iv.try_into().map_err(|_| TransportError::Crypto)?);
        Ok(Self { cipher, counter })
    }

    /// XORs the key stream into `bytes`, a whole number of blocks.
    fn apply(&mut self, bytes: &mut [u8]) {
        debug_assert!(bytes.len().is_multiple_of(16));
        for chunk in bytes.chunks_mut(16 * BATCH) {
            let blocks = chunk.len().div_ceil(16);
            let mut stream = [Array::from([0u8; 16]); BATCH];
            for block in &mut stream[..blocks] {
                *block = Array::from(self.counter.to_be_bytes());
                self.counter = self.counter.wrapping_add(1);
            }
            match &self.cipher {
                Aes::Aes128(c) => c.encrypt_blocks(&mut stream[..blocks]),
                Aes::Aes192(c) => c.encrypt_blocks(&mut stream[..blocks]),
                Aes::Aes256(c) => c.encrypt_blocks(&mut stream[..blocks]),
            }
            for (byte, key) in chunk.iter_mut().zip(stream.iter().flatten()) {
                *byte ^= key;
            }
        }
    }
}

pub(super) struct Direction {
    pub(super) protection: Protection,
    pub(super) zlib: Zlib,
    pub(super) sequence: u32,
    pub(super) packets: u64,
    pub(super) bytes: u64,
}

impl Direction {
    pub(super) fn plain() -> Self {
        Self {
            protection: Protection::Plain,
            zlib: Zlib::Off,
            sequence: 0,
            packets: 0,
            bytes: 0,
        }
    }

    /// Keys `cipher`, and `mac` for a cipher that needs one, from key
    /// material at least as long as each needs. Without compression.
    #[cfg(test)]
    pub(super) fn encrypted(
        cipher: Cipher,
        mac: Option<Mac>,
        key: &[u8],
        iv: &[u8],
        mac_key: &[u8],
    ) -> Result<Self, TransportError> {
        Self::keyed(cipher, mac, Compression::None, false, key, iv, mac_key)
    }

    /// [`encrypted`](Self::encrypted), with `compression`, which a
    /// direction made after user authentication starts at once.
    pub(super) fn keyed(
        cipher: Cipher,
        mac: Option<Mac>,
        compression: Compression,
        authenticated: bool,
        key: &[u8],
        iv: &[u8],
        mac_key: &[u8],
    ) -> Result<Self, TransportError> {
        let zlib = match (compression, authenticated) {
            (Compression::None, _) => Zlib::Off,
            (Compression::ZlibOpenssh, false) => Zlib::Delayed,
            (Compression::ZlibOpenssh, true) => Zlib::Due,
        };
        let protection = match cipher {
            Cipher::Chacha20Poly1305 => {
                let key = key[..64].try_into().map_err(|_| TransportError::Crypto)?;
                Protection::Chacha {
                    open: aead::chacha20_poly1305_openssh::OpeningKey::new(key),
                    seal: aead::chacha20_poly1305_openssh::SealingKey::new(key),
                }
            }
            Cipher::Aes128Gcm | Cipher::Aes256Gcm => {
                let algorithm = if cipher == Cipher::Aes128Gcm {
                    &aead::AES_128_GCM
                } else {
                    &aead::AES_256_GCM
                };
                Protection::Gcm {
                    key: Box::new(aead::LessSafeKey::new(
                        aead::UnboundKey::new(algorithm, &key[..algorithm.key_len()])
                            .map_err(|_| TransportError::Crypto)?,
                    )),
                    nonce: iv[..12].try_into().map_err(|_| TransportError::Crypto)?,
                }
            }
            Cipher::Aes128Ctr | Cipher::Aes192Ctr | Cipher::Aes256Ctr => Protection::Ctr {
                cipher: Box::new(Ctr::new(cipher, key, &iv[..16])?),
                mac: KeyedMac::new(mac.ok_or(TransportError::Algorithm)?, mac_key),
            },
        };
        Ok(Self {
            protection,
            zlib,
            sequence: 0,
            packets: 0,
            bytes: 0,
        })
    }

    /// User authentication succeeded: delayed compression starts with the
    /// next packet (OpenSSH's `ssh_packet_enable_delayed_compress`).
    pub(super) fn authenticated(&mut self) {
        if matches!(self.zlib, Zlib::Delayed) {
            self.zlib = Zlib::Due;
        }
    }

    /// Whether payloads are or will be compressed.
    pub(super) fn compresses(&self) -> bool {
        self.zlib.is_on()
    }

    /// What the protection and the compression stream hold on the heap.
    pub(super) fn held(&self) -> usize {
        self.zlib.held()
            + match &self.protection {
                Protection::Gcm { .. } => std::mem::size_of::<aead::LessSafeKey>(),
                Protection::Ctr { mac, .. } => {
                    std::mem::size_of::<Ctr>() + KeyedMac::heap(mac.mac())
                }
                Protection::Plain | Protection::Chacha { .. } => 0,
            }
    }

    /// What keying `cipher`, with `mac` if it takes one, puts on the heap.
    pub(super) fn keyed_heap(cipher: Cipher, mac: Option<Mac>) -> usize {
        match cipher {
            Cipher::Chacha20Poly1305 => 0,
            Cipher::Aes128Gcm | Cipher::Aes256Gcm => std::mem::size_of::<aead::LessSafeKey>(),
            Cipher::Aes128Ctr | Cipher::Aes192Ctr | Cipher::Aes256Ctr => {
                std::mem::size_of::<Ctr>() + mac.map_or(0, KeyedMac::heap)
            }
        }
    }

    /// The most [`held`](Self::held) can be for any cipher and MAC,
    /// without compression.
    pub(super) fn most_held() -> usize {
        std::mem::size_of::<aead::LessSafeKey>()
            .max(std::mem::size_of::<Ctr>() + KeyedMac::heap(Mac::Umac128))
    }

    fn block(&self) -> usize {
        match self.protection {
            Protection::Gcm { .. } | Protection::Ctr { .. } => 16,
            Protection::Plain | Protection::Chacha { .. } => 8,
        }
    }

    /// Whether the length field is outside what is padded to the block
    /// size: the AEAD ciphers and encrypt-then-MAC keep it apart.
    fn length_apart(&self) -> bool {
        match &self.protection {
            Protection::Plain => false,
            Protection::Chacha { .. } | Protection::Gcm { .. } => true,
            Protection::Ctr { mac, .. } => mac.mac().is_etm(),
        }
    }

    /// The bytes after the packet: the AEAD tag or the MAC.
    fn trailer(&self) -> usize {
        match &self.protection {
            Protection::Plain => 0,
            Protection::Chacha { .. } | Protection::Gcm { .. } => 16,
            Protection::Ctr { mac, .. } => mac.mac().tag_len(),
        }
    }

    fn check_limit(&self, bytes: usize) -> Result<(), TransportError> {
        if self.packets >= KEY_PACKETS || self.bytes.saturating_add(bytes as u64) > KEY_BYTES {
            return Err(TransportError::KeyExhausted);
        }
        if let Protection::Gcm { nonce, .. } = &self.protection
            && nonce[4..] == [255; 8]
        {
            return Err(TransportError::KeyExhausted);
        }
        Ok(())
    }

    fn advance(&mut self, bytes: usize) {
        self.sequence = self.sequence.wrapping_add(1);
        self.packets += 1;
        self.bytes += bytes as u64;
        if let Protection::Gcm { nonce, .. } = &mut self.protection {
            let counter = u64::from_be_bytes(nonce[4..].try_into().expect("fixed nonce length"));
            nonce[4..].copy_from_slice(&(counter + 1).to_be_bytes());
        }
    }

    pub(super) fn write(
        &mut self,
        payload: &[u8],
        rng: &mut ChaCha20Rng,
        out: &mut Vec<u8>,
    ) -> Result<(), TransportError> {
        self.write_with(payload.len(), rng, out, |out| {
            out.extend_from_slice(payload);
        })
    }

    /// The most bytes a packet with a payload of `len` bytes takes in the
    /// output: its length and padding length, the payload, deflated if the
    /// direction compresses, the most padding, and the AEAD tag or MAC.
    pub(super) fn packet_room(&self, len: usize) -> usize {
        let most = len + if self.compresses() { growth(len) } else { 0 };
        4 + 1 + most + 4 + self.block() + self.trailer()
    }

    /// Writes one packet whose payload is the `len` bytes `fill` appends
    /// to `out`, compressed if the direction compresses. A `fill` that
    /// appends another length leaves `out` as it was and fails, as a write
    /// of a payload too long does.
    pub(super) fn write_with(
        &mut self,
        len: usize,
        rng: &mut ChaCha20Rng,
        out: &mut Vec<u8>,
        fill: impl FnOnce(&mut Vec<u8>),
    ) -> Result<(), TransportError> {
        if len > MAX_PAYLOAD {
            return Err(Error::PayloadTooLong(len.min(u32::MAX as usize) as u32).into());
        }
        self.seal(len, rng, out, fill)
    }

    /// Writes one packet carrying `payload`, which may pass
    /// [`MAX_PAYLOAD`], the most RFC 4253 section 6.1 has every peer read:
    /// a reply whose length the peer chose by what it asked for, up to
    /// what the packet's length field can say. Section 6.1 has
    /// implementations support longer packets where they might be needed.
    pub(super) fn write_long(
        &mut self,
        payload: &[u8],
        rng: &mut ChaCha20Rng,
        out: &mut Vec<u8>,
    ) -> Result<(), TransportError> {
        self.seal(payload.len(), rng, out, |out| {
            out.extend_from_slice(payload);
        })
    }

    /// [`write_with`](Self::write_with) without its limit.
    fn seal(
        &mut self,
        len: usize,
        rng: &mut ChaCha20Rng,
        out: &mut Vec<u8>,
        fill: impl FnOnce(&mut Vec<u8>),
    ) -> Result<(), TransportError> {
        if len == 0 {
            return Err(Error::Empty.into());
        }
        if matches!(self.zlib, Zlib::Due) {
            self.zlib = Zlib::Deflating(Box::new(Deflater::new()));
        }
        let block = self.block();
        let trailer = self.trailer();
        let room = self.packet_room(len);
        if u32::try_from(room).is_err() {
            return Err(Error::PayloadTooLong(len.min(u32::MAX as usize) as u32).into());
        }
        out.try_reserve(room).map_err(|_| Error::Unwritable)?;
        // The packet is built and sealed where it goes, in `out`: nothing
        // else is allocated for it. A compressed payload is written first
        // into the stream's own buffer, then deflated into `out`.
        let start = out.len();
        out.extend_from_slice(&[0; 5]);
        let len = match &mut self.zlib {
            Zlib::Deflating(deflater) => {
                deflater.payload.clear();
                deflater.payload.reserve_exact(len);
                fill(&mut deflater.payload);
                if deflater.payload.len() != len {
                    out.truncate(start);
                    return Err(Error::Unwritable.into());
                }
                let compressed = deflater.compress(out);
                // A payload past the buffer's room grew it; the room it
                // keeps is what its charge covers.
                deflater.payload.clear();
                deflater.payload.shrink_to(MAX_PAYLOAD);
                if let Err(error) = compressed {
                    out.truncate(start);
                    return Err(error);
                }
                out.len() - start - 5
            }
            _ => {
                fill(out);
                if out.len() != start + 5 + len {
                    out.truncate(start);
                    return Err(Error::Unwritable.into());
                }
                len
            }
        };
        let padding = padding(self.length_apart(), len, block);
        let length = 1 + len + padding;
        if let Err(error) = self.check_limit(length + 4) {
            out.truncate(start);
            return Err(error);
        }
        out[start..start + 4].copy_from_slice(&(length as u32).to_be_bytes());
        out[start + 4] = padding as u8;
        out.resize(start + 4 + length, 0);
        rng.fill_bytes(&mut out[start + 5 + len..]);
        let sequence = self.sequence;
        let packet = &mut out[start..];
        let mut tag = [0; MAX_TAG];
        let tag = &mut tag[..trailer];
        let sealed = match &mut self.protection {
            Protection::Plain => Ok(()),
            Protection::Chacha { seal, .. } => {
                let mut sealed = [0; 16];
                seal.seal_in_place(sequence, packet, &mut sealed);
                tag.copy_from_slice(&sealed);
                Ok(())
            }
            Protection::Gcm { key, nonce } => {
                let (head, body) = packet.split_at_mut(4);
                key.seal_in_place_separate_tag(
                    aead::Nonce::assume_unique_for_key(*nonce),
                    aead::Aad::from(head),
                    body,
                )
                .map(|sealed| tag.copy_from_slice(sealed.as_ref()))
            }
            Protection::Ctr { cipher, mac } => {
                if mac.mac().is_etm() {
                    cipher.apply(&mut packet[4..]);
                    mac.sign(sequence, packet, tag);
                } else {
                    mac.sign(sequence, packet, tag);
                    cipher.apply(packet);
                }
                Ok(())
            }
        };
        if sealed.is_err() {
            out.truncate(start);
            return Err(TransportError::Crypto);
        }
        out.extend_from_slice(tag);
        self.advance(length + 4);
        Ok(())
    }

    /// Reads the packet at the start of `input`, within `limits`.
    pub(super) fn read(
        &mut self,
        input: &[u8],
        limits: &Limits,
    ) -> Result<Step<TransportEvent>, TransportError> {
        let Some(head) = input.get(..4) else {
            return Ok(Step::Need);
        };
        let head: [u8; 4] = head.try_into().expect("four-byte packet length");
        let head = match &self.protection {
            Protection::Chacha { open, .. } => open.decrypt_packet_length(self.sequence, head),
            Protection::Ctr { cipher, mac } if !mac.mac().is_etm() => {
                // The length is in the first block, encrypted: a copy of
                // the counter opens it without moving the real one on.
                let Some(first) = input.get(..16) else {
                    return Ok(Step::Need);
                };
                let mut first: [u8; 16] = first.try_into().expect("one block");
                (**cipher).clone().apply(&mut first);
                first[..4].try_into().expect("four-byte packet length")
            }
            _ => head,
        };
        let length = u32::from_be_bytes(head) as usize;
        let encrypted = !matches!(self.protection, Protection::Plain);
        if length > limits.packet - 4 || length < if encrypted { 8 } else { 12 } {
            return Err(Error::PacketLength(length as u32).into());
        }
        let aligned = if self.length_apart() {
            length
        } else {
            length + 4
        };
        if !aligned.is_multiple_of(self.block()) {
            return Err(Error::PacketLength(length as u32).into());
        }
        self.check_limit(length + 4)?;
        let total = length + 4 + self.trailer();
        let Some(input) = input.get(..total) else {
            return Ok(Step::Need);
        };
        let sequence = self.sequence;
        // An encrypted packet is opened in the one vector that then holds
        // its payload: nothing else is allocated for it.
        let most = limits.payload;
        let payload = match &mut self.protection {
            Protection::Plain => unpad(input.to_vec(), 4, most)?,
            Protection::Chacha { open, .. } => {
                let mut packet = input[..length + 4].to_vec();
                let tag = input[length + 4..]
                    .try_into()
                    .map_err(|_| TransportError::Crypto)?;
                open.open_in_place(sequence, &mut packet, tag)
                    .map_err(|_| TransportError::Crypto)?;
                unpad(packet, 4, most)?
            }
            Protection::Gcm { key, nonce } => {
                let mut packet = input[4..].to_vec();
                let body = key
                    .open_in_place(
                        aead::Nonce::assume_unique_for_key(*nonce),
                        aead::Aad::from(head),
                        &mut packet,
                    )
                    .map_err(|_| TransportError::Crypto)?
                    .len();
                packet.truncate(body);
                unpad(packet, 0, most)?
            }
            Protection::Ctr { cipher, mac } => {
                let (packet, tag) = input.split_at(length + 4);
                if mac.mac().is_etm() {
                    if !mac.verify(sequence, packet, tag) {
                        return Err(TransportError::Crypto);
                    }
                    let mut packet = packet[4..].to_vec();
                    cipher.apply(&mut packet);
                    unpad(packet, 0, most)?
                } else {
                    let mut packet = packet.to_vec();
                    cipher.apply(&mut packet);
                    if !mac.verify(sequence, &packet, tag) {
                        return Err(TransportError::Crypto);
                    }
                    unpad(packet, 4, most)?
                }
            }
        };
        if payload.is_empty() {
            return Err(Error::Empty.into());
        }
        if matches!(self.zlib, Zlib::Due) {
            self.zlib = Zlib::Inflating(Box::new(Inflater::new()));
        }
        let payload = match &mut self.zlib {
            Zlib::Inflating(inflater) => {
                let inflated = inflater.decompress(&payload, most)?;
                drop(payload);
                if inflated.is_empty() {
                    return Err(Error::Empty.into());
                }
                inflated
            }
            _ => payload,
        };
        self.advance(length + 4);
        Ok(Step::Item(
            TransportEvent::Packet { sequence, payload },
            total,
        ))
    }
}

/// The padding for a payload of `len` bytes (RFC 4253 section 6): at
/// least four bytes, so that the padding length byte, the payload and the
/// padding, with the length field unless it is kept apart, fill whole
/// blocks, and the packet with its length field is at least 16 bytes. A
/// length kept apart under an 8-byte block would otherwise leave a
/// one-byte message in 12, so it takes one more block.
pub(super) fn padding(length_apart: bool, len: usize, block: usize) -> usize {
    let offset = if length_apart { 1 } else { 5 };
    let padding = 4 + (block - (offset + len + 4) % block) % block;
    if 5 + len + padding < 16 {
        padding + block
    } else {
        padding
    }
}

/// The payload of an opened packet whose body (padding length, payload,
/// padding) starts at `at`, in place in the packet's own vector: at least
/// four bytes of padding, at least one of payload, and at most `most`.
pub(super) fn unpad(
    mut packet: Vec<u8>,
    at: usize,
    most: usize,
) -> Result<Vec<u8>, TransportError> {
    let body = &packet[at..];
    let padding = *body.first().ok_or(Error::Empty)?;
    if padding < 4 || usize::from(padding) + 1 >= body.len() {
        return Err(Error::Padding(padding).into());
    }
    let payload = body.len() - 1 - usize::from(padding);
    if payload > most {
        return Err(Error::PayloadTooLong(payload as u32).into());
    }
    packet.truncate(at + 1 + payload);
    packet.drain(..at + 1);
    Ok(packet)
}

#[cfg(test)]
mod tests {
    use super::*;
    use rand_chacha::rand_core::SeedableRng;

    /// Every cipher, with every MAC a cipher without its own tag takes,
    /// carries random payloads to a receiver fed in random pieces.
    #[test]
    fn randomized_encrypted_packets_roundtrip_incrementally() {
        let mut rng = ChaCha20Rng::from_seed([19; 32]);
        let mut pairs: Vec<(Cipher, Option<Mac>)> = Vec::new();
        for &cipher in Cipher::ALL {
            if cipher.is_aead() {
                pairs.push((cipher, None));
            } else {
                pairs.extend(Mac::ALL.iter().map(|&mac| (cipher, Some(mac))));
            }
        }
        for (cipher, mac) in pairs {
            for _ in 0..8 {
                let mut material = [0; 64];
                let mut iv = [0; 16];
                let mut mac_key = [0; 64];
                rng.fill_bytes(&mut material);
                rng.fill_bytes(&mut iv);
                rng.fill_bytes(&mut mac_key);
                let mut sender =
                    Direction::encrypted(cipher, mac, &material, &iv, &mac_key).unwrap();
                let mut receiver =
                    Direction::encrypted(cipher, mac, &material, &iv, &mac_key).unwrap();
                sender.sequence = rng.next_u32();
                receiver.sequence = sender.sequence;
                for size in [
                    1,
                    2,
                    7,
                    16,
                    100,
                    (rng.next_u32() as usize % 4096) + 1,
                    MAX_PAYLOAD,
                ] {
                    let mut payload = vec![0; size];
                    rng.fill_bytes(&mut payload);
                    let mut bytes = Vec::new();
                    let sequence = sender.sequence;
                    sender.write(&payload, &mut rng, &mut bytes).unwrap();
                    let mut decoded = None;
                    let mut end = 0;
                    while end < bytes.len() {
                        end = (end + (rng.next_u32() as usize % 512) + 1).min(bytes.len());
                        match receiver.read(&bytes[..end], &Limits::default()).unwrap() {
                            Step::Need => {}
                            Step::Item(event, used) => {
                                assert_eq!(used, bytes.len());
                                decoded = Some(event);
                            }
                            _ => panic!("unexpected decoder step"),
                        }
                    }
                    assert_eq!(
                        decoded,
                        Some(TransportEvent::Packet { sequence, payload }),
                        "{cipher} with {mac:?}"
                    );
                }
            }
        }
    }

    /// A flipped bit anywhere in a packet under AES-CTR fails its MAC,
    /// whether the MAC covers the plaintext or the ciphertext; a packet
    /// read under the wrong sequence number fails too.
    #[test]
    fn a_changed_packet_or_sequence_fails_the_mac() {
        let mut rng = ChaCha20Rng::from_seed([23; 32]);
        for &mac in Mac::ALL {
            let key = [7; 64];
            let mut sender =
                Direction::encrypted(Cipher::Aes128Ctr, Some(mac), &key, &[9; 16], &key).unwrap();
            let mut bytes = Vec::new();
            sender.write(b"payload", &mut rng, &mut bytes).unwrap();
            for at in 0..bytes.len() {
                let mut changed = bytes.clone();
                changed[at] ^= 1 << (at % 8);
                let mut receiver =
                    Direction::encrypted(Cipher::Aes128Ctr, Some(mac), &key, &[9; 16], &key)
                        .unwrap();
                assert!(
                    !matches!(
                        receiver.read(&changed, &Limits::default()),
                        Ok(Step::Item(..))
                    ),
                    "{mac}: a flip at byte {at} was taken"
                );
            }
            let mut receiver =
                Direction::encrypted(Cipher::Aes128Ctr, Some(mac), &key, &[9; 16], &key).unwrap();
            receiver.sequence = 1;
            assert!(
                matches!(
                    receiver.read(&bytes, &Limits::default()),
                    Err(TransportError::Crypto)
                ),
                "{mac}"
            );
        }
    }
}
