//! Keyed MACs: HMAC (RFC 4253 section 6.4, RFC 6668) over the sequence
//! number and the packet, and UMAC (RFC 4418) over the packet with the
//! sequence number as its nonce, as OpenSSH's `mac_compute` runs them.

use ring::hmac;

use super::Mac;
use super::umac::Umac;

/// A MAC with its key.
pub(super) struct KeyedMac {
    mac: Mac,
    key: MacKey,
}

enum MacKey {
    Hmac(hmac::Key),
    Umac(Box<Umac>),
}

/// The longest tag, HMAC-SHA-512's.
pub(super) const MAX_TAG: usize = 64;

impl KeyedMac {
    /// `mac` keyed with the first [`Mac::key_len`] bytes of `key`.
    pub(super) fn new(mac: Mac, key: &[u8]) -> Self {
        let key = &key[..mac.key_len()];
        let hmac = |algorithm| MacKey::Hmac(hmac::Key::new(algorithm, key));
        let key = match mac {
            Mac::HmacSha1 | Mac::HmacSha1Etm => hmac(hmac::HMAC_SHA1_FOR_LEGACY_USE_ONLY),
            Mac::HmacSha256 | Mac::HmacSha256Etm => hmac(hmac::HMAC_SHA256),
            Mac::HmacSha512 | Mac::HmacSha512Etm => hmac(hmac::HMAC_SHA512),
            Mac::Umac64 | Mac::Umac64Etm | Mac::Umac128 | Mac::Umac128Etm => {
                let key: [u8; 16] = key.try_into().expect("a sixteen-byte UMAC key");
                MacKey::Umac(Box::new(Umac::new(&key, mac.tag_len())))
            }
        };
        Self { mac, key }
    }

    /// The algorithm.
    pub(super) fn mac(&self) -> Mac {
        self.mac
    }

    /// What a keyed `mac` holds on the heap.
    pub(super) fn heap(mac: Mac) -> usize {
        match mac {
            Mac::Umac64 | Mac::Umac64Etm | Mac::Umac128 | Mac::Umac128Etm => {
                std::mem::size_of::<Umac>() + Umac::heap(mac.tag_len())
            }
            _ => 0,
        }
    }

    /// The tag of `data`, the packet with or without its encryption, for
    /// sequence number `sequence`, into `tag`, which holds
    /// [`Mac::tag_len`] bytes. Nothing is allocated.
    pub(super) fn sign(&self, sequence: u32, data: &[u8], tag: &mut [u8]) {
        match &self.key {
            MacKey::Hmac(key) => {
                let mut context = hmac::Context::with_key(key);
                context.update(&sequence.to_be_bytes());
                context.update(data);
                tag.copy_from_slice(&context.sign().as_ref()[..tag.len()]);
            }
            MacKey::Umac(umac) => umac.tag(u64::from(sequence).to_be_bytes(), data, tag),
        }
    }

    /// Whether `tag` is the tag of `data` for `sequence`, compared in
    /// constant time.
    pub(super) fn verify(&self, sequence: u32, data: &[u8], tag: &[u8]) -> bool {
        let mut expected = [0; MAX_TAG];
        let expected = &mut expected[..self.mac.tag_len()];
        self.sign(sequence, data, expected);
        expected.len() == tag.len()
            && expected
                .iter()
                .zip(tag)
                .fold(0, |difference, (a, b)| difference | (a ^ b))
                == 0
    }
}
