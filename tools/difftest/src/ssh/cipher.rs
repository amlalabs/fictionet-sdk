//! Packets under the ciphers the harness offers.
//!
//! A packet without a cipher, and one whose MAC is taken before it is
//! encrypted (RFC 4253 section 6), goes through the framing of
//! `fictionet-proto-ssh`. The others leave the length out of the encrypted
//! part, as OpenSSH's PROTOCOL.chacha20poly1305 and PROTOCOL files and
//! RFC 5647 say.

use aes_gcm::aead::{Aead, Payload};
use aes_gcm::{Aes256Gcm, Nonce};
use chacha20::ChaCha20Legacy;
use chacha20::cipher::{KeyIvInit, StreamCipher, StreamCipherSeek};
use fictionet_proto_ssh::packet::{self, Framing, HEADER_LEN, PacketMac};
use hmac::{Hmac, KeyInit, Mac};
use poly1305::Poly1305;
use sha1::Sha1;
use sha2::Sha256;

use super::keys::Agreed;

type Ctr = ctr::Ctr128BE<aes::Aes128>;

pub const CHACHA: &str = "chacha20-poly1305@openssh.com";
pub const GCM: &str = "aes256-gcm@openssh.com";
pub const CTR: &str = "aes128-ctr";
pub const SHA256: &str = "hmac-sha2-256";
pub const SHA256_ETM: &str = "hmac-sha2-256-etm@openssh.com";
pub const SHA1: &str = "hmac-sha1";

/// The ciphers and the MACs, in the order that every server here likes them.
pub const CIPHERS: [&str; 3] = [CHACHA, GCM, CTR];
pub const MACS: [&str; 3] = [SHA256_ETM, SHA256, SHA1];

/// The letters of the IV, the cipher key and the MAC key of one direction
/// (RFC 4253 section 7.2).
pub const TO_SERVER: [u8; 3] = *b"ACE";
pub const TO_CLIENT: [u8; 3] = *b"BDF";

/// The tag of both ciphers that authenticate by themselves.
const TAG: usize = 16;

/// Why a packet cannot be taken.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Broken {
    Size,
    Mac,
}

/// A MAC and its key.
enum MacKey {
    None,
    Sha1(Vec<u8>),
    Sha256(Vec<u8>),
}

impl MacKey {
    const fn len(&self) -> usize {
        match self {
            Self::None => 0,
            Self::Sha1(_) => 20,
            Self::Sha256(_) => 32,
        }
    }

    fn tag(&self, sequence: u32, octets: &[u8]) -> Vec<u8> {
        fn of<M: Mac + KeyInit>(key: &[u8], sequence: u32, octets: &[u8]) -> Vec<u8> {
            let mac = <M as KeyInit>::new_from_slice(key).expect("HMAC takes any key");
            let mac = mac.chain_update(sequence.to_be_bytes());
            mac.chain_update(octets).finalize().into_bytes().to_vec()
        }
        match self {
            Self::None => Vec::new(),
            Self::Sha1(key) => of::<Hmac<Sha1>>(key, sequence, octets),
            Self::Sha256(key) => of::<Hmac<Sha256>>(key, sequence, octets),
        }
    }
}

impl PacketMac for MacKey {
    fn sign(&self, sequence: u32, bytes: &[u8], tag: &mut [u8]) {
        tag.copy_from_slice(&self.tag(sequence, bytes));
    }

    fn check(&self, sequence: u32, bytes: &[u8], tag: &[u8]) -> bool {
        self.tag(sequence, bytes) == tag
    }
}

/// How packets are protected in one direction, and where its key stream is.
enum Cipher {
    /// The MAC is of the clear packet, and the length is encrypted with it.
    /// Holds the start of a packet that was decrypted for its length.
    Whole {
        stream: Option<Box<Ctr>>,
        mac: MacKey,
        start: Vec<u8>,
    },
    /// The MAC is of the encrypted packet and its clear length.
    Etm {
        stream: Box<Ctr>,
        mac: MacKey,
    },
    Gcm {
        cipher: Box<Aes256Gcm>,
        iv: [u8; 12],
    },
    ChaCha {
        body: [u8; 32],
        length: [u8; 32],
    },
}

/// One direction of a connection under one set of keys.
pub struct Protection(Cipher);

impl Protection {
    /// "none", as every connection begins.
    pub const fn none() -> Self {
        Self(Cipher::Whole {
            stream: None,
            mac: MacKey::None,
            start: Vec::new(),
        })
    }

    /// The keys of `agreed` for the direction of `letters`.
    pub fn new(cipher: &[u8], mac: &[u8], agreed: &Agreed, letters: [u8; 3]) -> Self {
        let key = |at: usize, len| agreed.key(letters[at], len);
        if cipher == CHACHA.as_bytes() {
            let halves = key(1, 64);
            let (body, length) = halves.split_at(32);
            return Self(Cipher::ChaCha {
                body: body.try_into().expect("half of 64"),
                length: length.try_into().expect("half of 64"),
            });
        }
        if cipher == GCM.as_bytes() {
            return Self(Cipher::Gcm {
                cipher: Box::new(Aes256Gcm::new_from_slice(&key(1, 32)).expect("32 octets")),
                iv: key(0, 12).try_into().expect("12 octets"),
            });
        }
        let stream = Box::new(Ctr::new_from_slices(&key(1, 16), &key(0, 16)).expect("16 octets"));
        if mac == SHA256_ETM.as_bytes() {
            let mac = MacKey::Sha256(key(2, 32));
            return Self(Cipher::Etm { stream, mac });
        }
        let mac = if mac == SHA1.as_bytes() {
            MacKey::Sha1(key(2, 20))
        } else {
            MacKey::Sha256(key(2, 32))
        };
        Self(Cipher::Whole {
            stream: Some(stream),
            mac,
            start: Vec::new(),
        })
    }

    /// The packet that carries `payload`.
    pub fn seal(&mut self, sequence: u32, payload: &[u8]) -> Vec<u8> {
        match &mut self.0 {
            Cipher::Whole { stream, mac, .. } => {
                let framing = framing(stream.is_some(), mac);
                let mut packet = vec![0; HEADER_LEN];
                packet.extend_from_slice(payload);
                packet.resize(packet.len() + 255, 0);
                let mut tag = vec![0; mac.len()];
                let most = usize::MAX;
                let len = packet::seal(
                    &framing,
                    mac,
                    most,
                    sequence,
                    &mut packet,
                    payload.len(),
                    &mut tag,
                );
                packet.truncate(len.expect("any payload fits a packet of any size"));
                if let Some(stream) = stream {
                    stream.apply_keystream(&mut packet);
                }
                packet.extend(tag);
                packet
            }
            Cipher::Etm { stream, mac } => {
                let (length, mut body) = body(payload, 16);
                stream.apply_keystream(&mut body);
                let mut packet = [&length[..], &body].concat();
                packet.extend(mac.tag(sequence, &packet));
                packet
            }
            Cipher::Gcm { cipher, iv } => {
                let (length, body) = body(payload, 16);
                let sealed = Payload {
                    msg: &body,
                    aad: &length,
                };
                let sealed = cipher.encrypt(&Nonce::from(*iv), sealed);
                count(iv);
                [&length[..], &sealed.expect("a packet is short")].concat()
            }
            Cipher::ChaCha { body: key, length } => {
                let (mut packet, body) = {
                    let (length, body) = body(payload, 8);
                    (length.to_vec(), body)
                };
                chacha(length, sequence).apply_keystream(&mut packet);
                packet.extend(body);
                let (mut stream, tag_key) = chacha_body(key, sequence);
                stream.apply_keystream(&mut packet[4..]);
                let tag = Poly1305::new(&tag_key.into()).compute_unpadded(&packet);
                packet.extend_from_slice(&tag);
                packet
            }
        }
    }

    /// Takes the next packet off the front of `input` and gives its payload;
    /// `None` until all of it is there. A packet longer than `most` octets has
    /// a wrong size.
    pub fn open(
        &mut self,
        sequence: u32,
        most: usize,
        input: &mut Vec<u8>,
    ) -> Result<Option<Vec<u8>>, Broken> {
        match &mut self.0 {
            Cipher::Whole { stream, mac, start } => {
                open_whole(stream, mac, start, sequence, most, input)
            }
            Cipher::Etm { stream, mac } => {
                let Some(packet) = whole(input, most, None, 16, mac.len())? else {
                    return Ok(None);
                };
                let (sealed, tag) = packet.split_at(packet.len() - mac.len());
                if mac.tag(sequence, sealed) != tag {
                    return Err(Broken::Mac);
                }
                let mut body = sealed[4..].to_vec();
                stream.apply_keystream(&mut body);
                unpadded(&body).map(Some)
            }
            Cipher::Gcm { cipher, iv } => {
                let Some(packet) = whole(input, most, None, 16, TAG)? else {
                    return Ok(None);
                };
                let (aad, msg) = packet.split_at(4);
                let body = cipher.decrypt(&Nonce::from(*iv), Payload { msg, aad });
                count(iv);
                unpadded(&body.map_err(|_| Broken::Mac)?).map(Some)
            }
            Cipher::ChaCha { body, length } => {
                let Some(mut packet) = whole(input, most, Some(chacha(length, sequence)), 8, TAG)?
                else {
                    return Ok(None);
                };
                let tag = packet.split_off(packet.len() - TAG);
                let (mut stream, tag_key) = chacha_body(body, sequence);
                if Poly1305::new(&tag_key.into())
                    .compute_unpadded(&packet)
                    .as_slice()
                    != tag
                {
                    return Err(Broken::Mac);
                }
                stream.apply_keystream(&mut packet[4..]);
                unpadded(&packet[4..]).map(Some)
            }
        }
    }
}

const fn framing(encrypted: bool, mac: &MacKey) -> Framing {
    let block = if encrypted { 16 } else { 8 };
    let mac_len = mac.len();
    Framing { block, mac_len }
}

fn open_whole(
    stream: &mut Option<Box<Ctr>>,
    mac: &MacKey,
    start: &mut Vec<u8>,
    sequence: u32,
    most: usize,
    input: &mut Vec<u8>,
) -> Result<Option<Vec<u8>>, Broken> {
    let framing = framing(stream.is_some(), mac);
    let mut clear = |mut octets: Vec<u8>| {
        if let Some(stream) = stream {
            stream.apply_keystream(&mut octets);
        }
        octets
    };
    if start.is_empty() {
        if input.len() < framing.block {
            return Ok(None);
        }
        *start = clear(input.drain(..framing.block).collect());
    }
    let length = u32::from_be_bytes([start[0], start[1], start[2], start[3]]);
    let total = packet::received_len(&framing, most, length).ok_or(Broken::Size)?;
    let rest = total.checked_sub(start.len()).ok_or(Broken::Size)?;
    if input.len() < rest + mac.len() {
        return Ok(None);
    }
    let mut packet = std::mem::take(start);
    packet.extend(clear(input.drain(..rest).collect()));
    let tag: Vec<u8> = input.drain(..mac.len()).collect();
    if !mac.check(sequence, &packet, &tag) {
        return Err(Broken::Mac);
    }
    let payload = packet::open(&framing, mac, most, sequence, &packet, &tag);
    let payload = payload.ok_or(Broken::Size)?;
    Ok(Some(packet[payload.start..payload.end].to_vec()))
}

/// The length and the rest of a packet whose length is not counted in the
/// blocks.
fn body(payload: &[u8], block: usize) -> ([u8; 4], Vec<u8>) {
    let padding = 4 + (block - (payload.len() + 5) % block) % block;
    let mut body = vec![padding as u8];
    body.extend_from_slice(payload);
    body.resize(body.len() + padding, 0);
    ((body.len() as u32).to_be_bytes(), body)
}

/// Takes such a packet with its tag off `input`; `length` decrypts its length.
fn whole(
    input: &mut Vec<u8>,
    most: usize,
    length: Option<ChaCha20Legacy>,
    block: usize,
    tag: usize,
) -> Result<Option<Vec<u8>>, Broken> {
    let Some(&head) = input.first_chunk::<4>() else {
        return Ok(None);
    };
    let mut clear = head;
    if let Some(mut stream) = length {
        stream.apply_keystream(&mut clear);
    }
    let len = u32::from_be_bytes(clear) as usize;
    if len == 0 || !len.is_multiple_of(block) || len > most - 4 - tag {
        return Err(Broken::Size);
    }
    if input.len() < 4 + len + tag {
        return Ok(None);
    }
    Ok(Some(input.drain(..4 + len + tag).collect()))
}

/// The payload of a decrypted packet, from its padding length on.
fn unpadded(body: &[u8]) -> Result<Vec<u8>, Broken> {
    let padding = usize::from(body[0]);
    let end = body.len().checked_sub(padding).filter(|&end| end >= 1);
    Ok(body[1..end.ok_or(Broken::Size)?].to_vec())
}

/// RFC 5647 section 7.1: the last eight octets of the IV count the packets.
fn count(iv: &mut [u8; 12]) {
    let (_, counter) = iv.split_at_mut(4);
    let next = counter
        .iter()
        .fold(0u64, |sum, &octet| sum << 8 | u64::from(octet));
    counter.copy_from_slice(&next.wrapping_add(1).to_be_bytes());
}

fn chacha(key: &[u8; 32], sequence: u32) -> ChaCha20Legacy {
    let nonce = u64::from(sequence).to_be_bytes();
    ChaCha20Legacy::new(&(*key).into(), &nonce.into())
}

/// The stream for a packet's body, and the key of its tag: the first block.
fn chacha_body(key: &[u8; 32], sequence: u32) -> (ChaCha20Legacy, [u8; 32]) {
    let mut stream = chacha(key, sequence);
    let mut tag_key = [0; 32];
    stream.apply_keystream(&mut tag_key);
    stream.seek(64u32);
    (stream, tag_key)
}
