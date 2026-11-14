//! Private keys made from the run's seeded randomness.
//!
//! [`Key::generate`] draws every byte a key needs from an owned random
//! stream, so a seeded run makes the same key every time. The certificate authorities in
//! [`ca`](super::ca) sign with these keys.
//!
//! Keys go out and come back as PKCS#8 DER. RSA generation is slow, so a
//! world that needs the same RSA key on every run can store it once with
//! [`Key::to_pkcs8`] and read it back with [`Key::from_pkcs8`].

use fictionet::Error;
use p256::pkcs8::{DecodePrivateKey, EncodePrivateKey};
use ring::signature::KeyPair;

/// A key's algorithm and size.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum KeyKind {
    /// A P-256 key. Certificates it signs use ECDSA-SHA256.
    P256,
    /// A P-384 key. Certificates it signs use ECDSA-SHA384.
    P384,
    /// An RSA 2048-bit key. Certificates it signs use RSASSA-PKCS1-v1_5
    /// with SHA-256.
    Rsa2048,
    /// An Ed25519 key (RFC 8032).
    Ed25519,
}

/// A private key.
pub enum Key {
    /// A P-256 ECDSA key.
    P256(p256::ecdsa::SigningKey),
    /// A P-384 ECDSA key.
    P384(p384::ecdsa::SigningKey),
    /// An RSA key.
    Rsa(Box<rsa::RsaPrivateKey>),
    /// An Ed25519 key.
    Ed25519(Ed25519),
}

impl Key {
    /// Generates a key of `kind` from `entropy`.
    pub fn generate(entropy: &mut fictionet::Stream, kind: KeyKind) -> Key {
        match kind {
            KeyKind::P256 => loop {
                let mut bytes = [0; 32];
                entropy.fill(&mut bytes);
                if let Ok(key) = p256::ecdsa::SigningKey::from_bytes((&bytes).into()) {
                    break Key::P256(key);
                }
            },
            KeyKind::P384 => loop {
                let mut bytes = [0; 48];
                entropy.fill(&mut bytes);
                if let Ok(key) = p384::ecdsa::SigningKey::from_bytes((&bytes).into()) {
                    break Key::P384(key);
                }
            },
            KeyKind::Rsa2048 => Key::Rsa(Box::new(
                rsa::RsaPrivateKey::new(&mut SeededRng(entropy), 2048)
                    .expect("RSA 2048 key generation"),
            )),
            KeyKind::Ed25519 => {
                let mut seed = [0; 32];
                entropy.fill(&mut seed);
                Key::Ed25519(Ed25519::from_seed(seed))
            }
        }
    }

    /// The key as PKCS#8 DER. An Ed25519 key is written in the version 1
    /// form of RFC 8410, section 7, which holds only the seed.
    pub fn to_pkcs8(&self) -> Vec<u8> {
        match self {
            Key::P256(key) => key
                .to_pkcs8_der()
                .expect("a P-256 key encodes")
                .as_bytes()
                .to_vec(),
            Key::P384(key) => key
                .to_pkcs8_der()
                .expect("a P-384 key encodes")
                .as_bytes()
                .to_vec(),
            Key::Rsa(key) => rsa::pkcs8::EncodePrivateKey::to_pkcs8_der(key.as_ref())
                .expect("an RSA key encodes")
                .as_bytes()
                .to_vec(),
            Key::Ed25519(key) => key.to_pkcs8(),
        }
    }

    /// Reads a PKCS#8 DER P-256, P-384, Ed25519, or RSA key.
    pub fn from_pkcs8(der: &[u8]) -> Result<Key, Error> {
        if let Ok(key) = p256::ecdsa::SigningKey::from_pkcs8_der(der) {
            return Ok(Key::P256(key));
        }
        if let Ok(key) = p384::ecdsa::SigningKey::from_pkcs8_der(der) {
            return Ok(Key::P384(key));
        }
        if let Some(key) = Ed25519::from_pkcs8(der) {
            return Ok(Key::Ed25519(key));
        }
        Ok(Key::Rsa(Box::new(
            <rsa::RsaPrivateKey as rsa::pkcs8::DecodePrivateKey>::from_pkcs8_der(der)?,
        )))
    }
}

/// An Ed25519 key, kept as its 32-byte seed (RFC 8032, section 5.1.5)
/// with the key pair ring derives from it.
pub struct Ed25519 {
    seed: [u8; 32],
    pair: ring::signature::Ed25519KeyPair,
}

/// The fixed start of a version 1 Ed25519 PKCS#8 key (RFC 8410, section 7):
/// the sequence, version 0, the algorithm 1.3.101.112, and the octet string
/// that wraps the 32-byte seed.
const ED25519_PKCS8_V1: [u8; 16] = [
    0x30, 0x2e, 0x02, 0x01, 0x00, 0x30, 0x05, 0x06, 0x03, 0x2b, 0x65, 0x70, 0x04, 0x22, 0x04, 0x20,
];

impl Ed25519 {
    /// The key whose private seed is `seed`.
    pub fn from_seed(seed: [u8; 32]) -> Ed25519 {
        let pair = ring::signature::Ed25519KeyPair::from_seed_unchecked(&seed)
            .expect("every 32-byte seed is an Ed25519 key");
        Ed25519 { seed, pair }
    }

    /// The private seed.
    pub fn seed(&self) -> &[u8; 32] {
        &self.seed
    }

    /// The 32-byte public key.
    pub fn public_key(&self) -> &[u8] {
        self.pair.public_key().as_ref()
    }

    /// The 64-byte signature of `message`. Ed25519 signing is
    /// deterministic, so it draws no randomness.
    pub fn sign(&self, message: &[u8]) -> Vec<u8> {
        self.pair.sign(message).as_ref().to_vec()
    }

    fn to_pkcs8(&self) -> Vec<u8> {
        let mut der = ED25519_PKCS8_V1.to_vec();
        der.extend_from_slice(&self.seed);
        der
    }

    /// Reads a version 1 or version 2 Ed25519 PKCS#8 key (RFC 8410,
    /// section 7). ring checks the DER structure and, in version 2, that
    /// the public key belongs to the seed. Both versions are shorter than
    /// 128 octets, so DER fixes the seed at the same offset in each.
    fn from_pkcs8(der: &[u8]) -> Option<Ed25519> {
        let pair = ring::signature::Ed25519KeyPair::from_pkcs8_maybe_unchecked(der).ok()?;
        let key = Ed25519::from_seed(der.get(16..48)?.try_into().ok()?);
        (key.public_key() == pair.public_key().as_ref()).then_some(key)
    }
}

/// The RSA library uses an older version of the random source trait.
struct SeededRng<'a>(&'a mut fictionet::Stream);

impl rsa::rand_core::RngCore for SeededRng<'_> {
    fn next_u32(&mut self) -> u32 {
        let mut b = [0; 4];
        self.fill_bytes(&mut b);
        u32::from_le_bytes(b)
    }
    fn next_u64(&mut self) -> u64 {
        let mut b = [0; 8];
        self.fill_bytes(&mut b);
        u64::from_le_bytes(b)
    }
    fn fill_bytes(&mut self, dest: &mut [u8]) {
        self.0.fill(dest);
    }
    fn try_fill_bytes(&mut self, dest: &mut [u8]) -> Result<(), rsa::rand_core::Error> {
        self.fill_bytes(dest);
        Ok(())
    }
}

impl rsa::rand_core::CryptoRng for SeededRng<'_> {}

