//! Host signing keys: Ed25519, RSA and ECDSA on the three NIST curves.

use p256::elliptic_curve::zeroize::Zeroizing;
use rand_chacha::{
    ChaCha20Rng,
    rand_core::{Rng, SeedableRng},
};
use ring::{
    digest,
    signature::{self, KeyPair},
};
use rsa::traits::PublicKeyParts;

use super::super::{Mpint, Reader, put_string};
use super::{HostAlgorithm, TransportError};
use fictionet::stdlib::codec::Wire;

/// A signature a host key makes: one a key exchange can negotiate, or
/// RSA with SHA-1, which none here negotiates.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Signature {
    /// A host key algorithm's signature.
    Host(HostAlgorithm),
    /// `ssh-rsa`, RSA with SHA-1 (RFC 4253 section 6.6), which OpenSSH
    /// still makes to prove an RSA host key to a client that named no
    /// SHA-2 RSA signature (`server_input_hostkeys_prove` in serverloop.c).
    RsaSha1,
}

impl Signature {
    /// The name a signature blob starts with.
    pub(super) fn name(self) -> &'static str {
        match self {
            Signature::Host(algorithm) => algorithm.name(),
            Signature::RsaSha1 => "ssh-rsa",
        }
    }
}

impl From<HostAlgorithm> for Signature {
    fn from(algorithm: HostAlgorithm) -> Self {
        Signature::Host(algorithm)
    }
}

/// A NIST curve an ECDSA host key lies on.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Curve {
    /// P-256, signed with SHA-256.
    P256,
    /// P-384, signed with SHA-384.
    P384,
    /// P-521, signed with SHA-512.
    P521,
}

impl Curve {
    /// The curve's name in a key blob (RFC 5656 section 6.1).
    pub fn identifier(self) -> &'static [u8] {
        match self {
            Curve::P256 => b"nistp256",
            Curve::P384 => b"nistp384",
            Curve::P521 => b"nistp521",
        }
    }

    /// The bytes of a scalar.
    pub(super) fn scalar_len(self) -> usize {
        match self {
            Curve::P256 => 32,
            Curve::P384 => 48,
            Curve::P521 => 66,
        }
    }

    /// The bytes of an uncompressed point.
    pub(super) fn point_len(self) -> usize {
        1 + 2 * self.scalar_len()
    }

    /// Whether `point` is an uncompressed point on the curve, other than
    /// the point at infinity (SEC1 sections 2.3.4 and 3.2.2.1), as RFC 5656
    /// section 3.1 has an ECDSA public key be.
    pub fn holds(self, point: &[u8]) -> bool {
        point.len() == self.point_len()
            && point.first() == Some(&4)
            && match self {
                Curve::P256 => p256::ecdsa::VerifyingKey::from_sec1_bytes(point).is_ok(),
                Curve::P384 => p384::ecdsa::VerifyingKey::from_sec1_bytes(point).is_ok(),
                Curve::P521 => p521::ecdsa::VerifyingKey::from_sec1_bytes(point).is_ok(),
            }
    }

    /// The order of the curve's base point, big-endian, in
    /// [`scalar_len`](Self::scalar_len) bytes (SEC 2 section 2.4).
    pub fn order(self) -> &'static [u8] {
        match self {
            Curve::P256 => &P256_ORDER,
            Curve::P384 => &P384_ORDER,
            Curve::P521 => &P521_ORDER,
        }
    }

    fn algorithm(self) -> HostAlgorithm {
        match self {
            Curve::P256 => HostAlgorithm::EcdsaP256,
            Curve::P384 => HostAlgorithm::EcdsaP384,
            Curve::P521 => HostAlgorithm::EcdsaP521,
        }
    }
}

/// The orders of the NIST curves' base points (SEC 2 section 2.4).
const P256_ORDER: [u8; 32] =
    hex("ffffffff00000000ffffffffffffffffbce6faada7179e84f3b9cac2fc632551");
const P384_ORDER: [u8; 48] = hex(concat!(
    "ffffffffffffffffffffffffffffffffffffffffffffffffc7634d81f4372ddf",
    "581a0db248b0a77aecec196accc52973"
));
const P521_ORDER: [u8; 66] = hex(concat!(
    "01ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff",
    "fffa51868783bf2f966b7fcc0148f709a5d03bb5c9b8899c47aebb6fb71e9138",
    "6409"
));

/// The bytes the hex digits in `text` spell.
const fn hex<const N: usize>(text: &str) -> [u8; N] {
    const fn digit(c: u8) -> u8 {
        match c {
            b'0'..=b'9' => c - b'0',
            b'a'..=b'f' => c - b'a' + 10,
            _ => panic!("a hex digit"),
        }
    }
    let text = text.as_bytes();
    assert!(text.len() == 2 * N);
    let mut out = [0; N];
    let mut i = 0;
    while i < N {
        out[i] = digit(text[2 * i]) << 4 | digit(text[2 * i + 1]);
        i += 1;
    }
    out
}

/// How a server reads the key and signature blobs a client sends: the
/// user keys and signatures of `publickey` authentication (RFC 4252
/// section 7) and the host keys a proof is asked for. A world playing a
/// particular server reads them as that server does; [`Rfc4253Keys`]
/// reads them as the RFCs write them.
pub trait KeyBlobs: Send + Sync + 'static {
    /// The key in `blob`, or `None` for a blob the server refuses.
    fn key<'a>(&self, blob: &'a [u8]) -> Option<PublicKey<'a>>;
    /// The signature by `algorithm` in `blob`, or `None` for a blob the
    /// server refuses or one that names another algorithm.
    fn signature<'a>(&self, blob: &'a [u8], algorithm: &str) -> Option<UserSignature<'a>>;
}

/// A signature from a signature blob (RFC 4253 section 6.6), its fields
/// read.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum UserSignature<'a> {
    /// An Ed25519 signature's bytes (RFC 8709 section 6).
    Ed25519(&'a [u8]),
    /// An RSA signature's bytes (RFC 8332 section 3).
    Rsa(&'a [u8]),
    /// An ECDSA signature's two integers, big-endian, with no leading
    /// zero bytes (RFC 5656 section 3.1.2).
    Ecdsa {
        /// r.
        r: &'a [u8],
        /// s.
        s: &'a [u8],
    },
}

/// Key and signature blobs as RFC 4253 section 6.6, RFC 5656 section 3.1,
/// RFC 8332 and RFC 8709 write them: a key named exactly by its type, an
/// RSA key's integers as mpints in their shortest form, positive, an ECDSA
/// key's point on its curve ([`Curve::holds`]), and a signature named
/// exactly by its algorithm, with nothing after its fields.
#[derive(Clone, Copy, Debug, Default)]
pub struct Rfc4253Keys;

impl KeyBlobs for Rfc4253Keys {
    fn key<'a>(&self, blob: &'a [u8]) -> Option<PublicKey<'a>> {
        let mut r = Reader::new(blob);
        let key = match r.string().ok()? {
            b"ssh-ed25519" => {
                let key = r.string().ok()?;
                (key.len() == 32).then_some(PublicKey::Ed25519(key))?
            }
            b"ssh-rsa" => {
                let e = positive(&mut r)?;
                PublicKey::Rsa {
                    e,
                    n: positive(&mut r)?,
                }
            }
            name => {
                let curve = [Curve::P256, Curve::P384, Curve::P521]
                    .into_iter()
                    .find(|curve| name == curve.algorithm().name().as_bytes())?;
                if r.string().ok()? != curve.identifier() {
                    return None;
                }
                let point = r.string().ok()?;
                curve
                    .holds(point)
                    .then_some(PublicKey::Ecdsa { curve, point })?
            }
        };
        r.finish().ok()?;
        Some(key)
    }

    fn signature<'a>(&self, blob: &'a [u8], algorithm: &str) -> Option<UserSignature<'a>> {
        let mut r = Reader::new(blob);
        if r.string().ok()? != algorithm.as_bytes() {
            return None;
        }
        let bytes = r.string().ok()?;
        r.finish().ok()?;
        Some(match algorithm {
            "ssh-ed25519" => UserSignature::Ed25519(bytes),
            "rsa-sha2-256" | "rsa-sha2-512" => UserSignature::Rsa(bytes),
            _ => {
                let mut scalars = Reader::new(bytes);
                let r = positive(&mut scalars)?;
                let s = positive(&mut scalars)?;
                scalars.finish().ok()?;
                UserSignature::Ecdsa { r, s }
            }
        })
    }
}

/// An mpint in its shortest form that is above zero (RFC 4251 section 5),
/// as its magnitude.
fn positive<'a>(r: &mut Reader<'a>) -> Option<&'a [u8]> {
    let raw = r.string().ok()?;
    match raw {
        [0, rest @ ..] => rest.first().is_some_and(|&top| top >= 0x80).then_some(rest),
        [top, ..] if *top < 0x80 => Some(raw),
        _ => None,
    }
}

/// A public key as a value, whatever bytes named it: two blobs that
/// encode one key differently, where a reader allows that, give the same
/// value.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PublicKey<'a> {
    /// An Ed25519 key's 32 bytes (RFC 8709 section 4).
    Ed25519(&'a [u8]),
    /// An RSA key (RFC 4253 section 6.6): its exponent and modulus,
    /// big-endian, with no leading zero bytes.
    Rsa {
        /// The public exponent.
        e: &'a [u8],
        /// The modulus.
        n: &'a [u8],
    },
    /// An ECDSA key (RFC 5656 section 3.1): its curve and its point, as
    /// SEC1 section 2.3.3 encodes it.
    Ecdsa {
        /// The curve.
        curve: Curve,
        /// The point.
        point: &'a [u8],
    },
}

/// A private host signing key. Debug output never contains key material.
pub struct HostKey {
    key: HostSecret,
    public: Vec<u8>,
}

enum HostSecret {
    Ed25519(signature::Ed25519KeyPair),
    Rsa(Box<rsa::RsaPrivateKey>),
    P256(p256::ecdsa::SigningKey),
    P384(p384::ecdsa::SigningKey),
    P521(Box<p521::ecdsa::SigningKey>),
}

impl std::fmt::Debug for HostKey {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("HostKey")
            .field("algorithms", &self.algorithms())
            .finish()
    }
}

impl HostKey {
    /// Builds an Ed25519 host key from a private seed supplied by the world.
    pub fn ed25519_from_seed(seed: [u8; 32]) -> Result<Self, TransportError> {
        let seed = Zeroizing::new(seed);
        let key = signature::Ed25519KeyPair::from_seed_unchecked(seed.as_ref())
            .map_err(|_| TransportError::Crypto)?;
        let mut public = Vec::new();
        put_string(&mut public, b"ssh-ed25519");
        put_string(&mut public, key.public_key().as_ref());
        Ok(Self {
            key: HostSecret::Ed25519(key),
            public,
        })
    }

    /// Builds an ECDSA host key on `curve` whose private scalar is drawn
    /// from a seed supplied by the world: the same seed, the same key.
    pub fn ecdsa_from_seed(curve: Curve, seed: [u8; 32]) -> Result<Self, TransportError> {
        let mut rng = ChaCha20Rng::from_seed(*Zeroizing::new(seed));
        let mut scalar = Zeroizing::new(vec![0; curve.scalar_len()]);
        let key = loop {
            rng.fill_bytes(&mut scalar);
            if curve == Curve::P521 {
                // 521 bits in 66 bytes: the top byte holds one bit.
                scalar[0] &= 1;
            }
            let key = match curve {
                Curve::P256 => p256::ecdsa::SigningKey::from_slice(&scalar).map(HostSecret::P256),
                Curve::P384 => p384::ecdsa::SigningKey::from_slice(&scalar).map(HostSecret::P384),
                Curve::P521 => p521::ecdsa::SigningKey::from_slice(&scalar)
                    .map(|key| HostSecret::P521(Box::new(key))),
            };
            if let Ok(key) = key {
                break key;
            }
        };
        let point = match &key {
            HostSecret::P256(key) => key.verifying_key().to_sec1_point(false).as_bytes().to_vec(),
            HostSecret::P384(key) => key.verifying_key().to_sec1_point(false).as_bytes().to_vec(),
            HostSecret::P521(key) => key.verifying_key().to_sec1_point(false).as_bytes().to_vec(),
            _ => unreachable!("the key was built on a NIST curve"),
        };
        let mut public = Vec::new();
        put_string(&mut public, curve.algorithm().name().as_bytes());
        put_string(&mut public, curve.identifier());
        put_string(&mut public, &point);
        Ok(Self { key, public })
    }

    /// Generates an RSA host key of `bits` bits, with exponent 65537,
    /// from a seed supplied by the world. The same seed gives the same
    /// key for as long as the `rsa` crate generates primes the same way.
    pub fn rsa_from_seed(seed: [u8; 32], bits: usize) -> Result<Self, TransportError> {
        let mut rng = ChaCha20Rng::from_seed(*Zeroizing::new(seed));
        let key = rsa::RsaPrivateKey::new(&mut RsaRandom(&mut rng), bits)
            .map_err(|_| TransportError::Crypto)?;
        Self::rsa(key)
    }

    /// Imports a PKCS#1 DER RSA private key, with a 2048 to 8192 bit modulus.
    pub fn rsa_from_pkcs1(der: &[u8]) -> Result<Self, TransportError> {
        use rsa::pkcs1::DecodeRsaPrivateKey;
        signature::RsaKeyPair::from_der(der).map_err(|_| TransportError::Crypto)?;
        Self::rsa(rsa::RsaPrivateKey::from_pkcs1_der(der).map_err(|_| TransportError::Crypto)?)
    }

    /// Imports a PKCS#8 DER RSA private key, with a 2048 to 8192 bit modulus.
    pub fn rsa_from_pkcs8(der: &[u8]) -> Result<Self, TransportError> {
        use rsa::pkcs8::DecodePrivateKey;
        signature::RsaKeyPair::from_pkcs8(der).map_err(|_| TransportError::Crypto)?;
        Self::rsa(rsa::RsaPrivateKey::from_pkcs8_der(der).map_err(|_| TransportError::Crypto)?)
    }

    fn rsa(key: rsa::RsaPrivateKey) -> Result<Self, TransportError> {
        key.validate().map_err(|_| TransportError::Crypto)?;
        if !(2048..=8192).contains(&key.n().bits()) {
            return Err(TransportError::Crypto);
        }
        let mut public = Vec::new();
        put_string(&mut public, b"ssh-rsa");
        Mpint::from_unsigned_bytes(&key.e().to_bytes_be())?.write(&mut public)?;
        Mpint::from_unsigned_bytes(&key.n().to_bytes_be())?.write(&mut public)?;
        Ok(Self {
            key: HostSecret::Rsa(Box::new(key)),
            public,
        })
    }

    /// SSH public key blob, suitable for a known-host entry after base64 encoding.
    pub fn public_key(&self) -> &[u8] {
        &self.public
    }

    /// The public key as a value, read from [`public_key`](Self::public_key).
    pub fn public(&self) -> PublicKey<'_> {
        let mut fields = Reader::new(&self.public);
        // The blob was written by the constructors above, so each field
        // is there; its name comes first.
        let mut field = || fields.string().unwrap_or_default();
        field();
        let curve = match &self.key {
            HostSecret::Ed25519(_) => return PublicKey::Ed25519(field()),
            HostSecret::Rsa(_) => {
                // An mpint has a leading zero when its top bit is set.
                let e = field();
                let n = field();
                return PublicKey::Rsa {
                    e: e.strip_prefix(&[0]).unwrap_or(e),
                    n: n.strip_prefix(&[0]).unwrap_or(n),
                };
            }
            HostSecret::P256(_) => Curve::P256,
            HostSecret::P384(_) => Curve::P384,
            HostSecret::P521(_) => Curve::P521,
        };
        field();
        PublicKey::Ecdsa {
            curve,
            point: field(),
        }
    }

    /// Signature algorithms this key supports, in server preference order.
    pub fn algorithms(&self) -> &'static [HostAlgorithm] {
        match self.key {
            HostSecret::Ed25519(_) => &[HostAlgorithm::Ed25519],
            HostSecret::Rsa(_) => &[HostAlgorithm::RsaSha512, HostAlgorithm::RsaSha256],
            HostSecret::P256(_) => &[HostAlgorithm::EcdsaP256],
            HostSecret::P384(_) => &[HostAlgorithm::EcdsaP384],
            HostSecret::P521(_) => &[HostAlgorithm::EcdsaP521],
        }
    }

    /// The most bytes a raw signature takes: Ed25519's 64, as many as
    /// the RSA modulus has, or ECDSA's two mpints, each a string of at
    /// most a scalar and a sign byte.
    pub(super) fn raw_signature_len(&self) -> usize {
        let ecdsa = |curve: Curve| 2 * (4 + 1 + curve.scalar_len());
        match &self.key {
            HostSecret::Ed25519(_) => 64,
            HostSecret::Rsa(key) => key.size(),
            HostSecret::P256(_) => ecdsa(Curve::P256),
            HostSecret::P384(_) => ecdsa(Curve::P384),
            HostSecret::P521(_) => ecdsa(Curve::P521),
        }
    }

    /// The most bytes a signature blob for `signature` takes: its name
    /// and the raw signature, each as a string.
    pub(super) fn signature_len(&self, signature: impl Into<Signature>) -> usize {
        4 + signature.into().name().len() + 4 + self.raw_signature_len()
    }

    /// Signs `message` as a blob of at most
    /// [`signature_len`](Self::signature_len) bytes, allocated for
    /// exactly those it has. The raw signature is a second allocation,
    /// freed before this returns; an RSA signer's working memory is the
    /// `rsa` crate's, which [`signer_scratch`](Self::signer_scratch) bounds.
    pub(super) fn sign(
        &self,
        signature: impl Into<Signature>,
        message: &[u8],
        rng: &mut ChaCha20Rng,
    ) -> Result<Vec<u8>, TransportError> {
        let kind = signature.into();
        let pkcs1 = |key: &rsa::RsaPrivateKey, rng: &mut ChaCha20Rng, scheme, hash| {
            key.sign_with_rng(
                &mut RsaRandom(rng),
                scheme,
                digest::digest(hash, message).as_ref(),
            )
            .map_err(|_| TransportError::Crypto)
        };
        let signature = match (&self.key, kind) {
            (HostSecret::Ed25519(key), Signature::Host(HostAlgorithm::Ed25519)) => {
                key.sign(message).as_ref().to_vec()
            }
            (HostSecret::Rsa(key), Signature::Host(HostAlgorithm::RsaSha512)) => pkcs1(
                key,
                rng,
                rsa::Pkcs1v15Sign::new::<rsa::sha2::Sha512>(),
                &digest::SHA512,
            )?,
            (HostSecret::Rsa(key), Signature::Host(HostAlgorithm::RsaSha256)) => pkcs1(
                key,
                rng,
                rsa::Pkcs1v15Sign::new::<rsa::sha2::Sha256>(),
                &digest::SHA256,
            )?,
            (HostSecret::Rsa(key), Signature::RsaSha1) => pkcs1(
                key,
                rng,
                rsa::Pkcs1v15Sign::new::<sha1::Sha1>(),
                &digest::SHA1_FOR_LEGACY_USE_ONLY,
            )?,
            (HostSecret::P256(key), Signature::Host(HostAlgorithm::EcdsaP256)) => {
                let signature: p256::ecdsa::Signature = signature_of(key, message)?;
                ecdsa_blob(&signature.r().to_bytes(), &signature.s().to_bytes())?
            }
            (HostSecret::P384(key), Signature::Host(HostAlgorithm::EcdsaP384)) => {
                let signature: p384::ecdsa::Signature = signature_of(key, message)?;
                ecdsa_blob(&signature.r().to_bytes(), &signature.s().to_bytes())?
            }
            (HostSecret::P521(key), Signature::Host(HostAlgorithm::EcdsaP521)) => {
                let signature: p521::ecdsa::Signature = signature_of(&**key, message)?;
                ecdsa_blob(&signature.r().to_bytes(), &signature.s().to_bytes())?
            }
            _ => return Err(TransportError::Algorithm),
        };
        let mut out = Vec::with_capacity(4 + kind.name().len() + 4 + signature.len());
        put_string(&mut out, kind.name().as_bytes());
        put_string(&mut out, &signature);
        Ok(out)
    }

    /// What signing allocates beyond the raw signature and its blob: for
    /// an RSA key, the `rsa` crate's big integers ([`RSA_SIGNER_WORK`]);
    /// nothing for the others.
    pub(super) fn signer_scratch(&self) -> usize {
        match &self.key {
            HostSecret::Rsa(key) => RSA_SIGNER_WORK * key.size().next_power_of_two(),
            _ => 0,
        }
    }
}

/// How many allocations of the modulus's size, rounded up to a power of
/// two as `num-bigint-dig`'s vectors grow, an RSA signature has live at
/// once at most: the blinding factor and its inverse, the blinded
/// message, the two CRT halves with their products and remainders, and
/// the padded digest. Twenty signatures with each of 2048, 3072, 4096,
/// 6144 and 8192-bit keys peaked at 43 to 46 of them.
const RSA_SIGNER_WORK: usize = 56;

fn signature_of<S, K: p256::ecdsa::signature::Signer<S>>(
    key: &K,
    message: &[u8],
) -> Result<S, TransportError> {
    key.try_sign(message).map_err(|_| TransportError::Crypto)
}

/// An ECDSA signature as SSH carries it: `r` and `s` as mpints (RFC 5656
/// section 3.1.2).
fn ecdsa_blob(r: &[u8], s: &[u8]) -> Result<Vec<u8>, TransportError> {
    let r = Mpint::from_unsigned_bytes(r)?;
    let s = Mpint::from_unsigned_bytes(s)?;
    let mut out = Vec::with_capacity(8 + r.as_bytes().len() + s.as_bytes().len());
    r.write(&mut out)?;
    s.write(&mut out)?;
    Ok(out)
}

/// The host keys a server offers. No two keys sign with the same
/// algorithm; the order is the order their algorithms are offered.
#[derive(Debug)]
pub struct HostKeys {
    keys: Vec<HostKey>,
}

impl HostKeys {
    /// The keys, in the order they are offered. Refuses no keys, or two
    /// that sign with the same algorithm.
    pub fn new(keys: Vec<HostKey>) -> Result<Self, TransportError> {
        let mut seen = Vec::new();
        for algorithm in keys.iter().flat_map(HostKey::algorithms) {
            if seen.contains(algorithm) {
                return Err(TransportError::Algorithm);
            }
            seen.push(*algorithm);
        }
        if seen.is_empty() {
            return Err(TransportError::Algorithm);
        }
        Ok(Self { keys })
    }

    /// The key equal to `key` as a value.
    pub fn find(&self, key: PublicKey<'_>) -> Option<&HostKey> {
        self.keys.iter().find(|held| held.public() == key)
    }

    /// Every signature algorithm the keys offer, in order.
    pub fn algorithms(&self) -> impl Iterator<Item = HostAlgorithm> + '_ {
        self.keys
            .iter()
            .flat_map(|key| key.algorithms().iter().copied())
    }

    /// The key that signs with `algorithm`.
    pub fn get(&self, algorithm: HostAlgorithm) -> Option<&HostKey> {
        self.keys
            .iter()
            .find(|key| key.algorithms().contains(&algorithm))
    }

    /// The keys, in order.
    pub fn iter(&self) -> impl Iterator<Item = &HostKey> {
        self.keys.iter()
    }
}

impl From<HostKey> for HostKeys {
    fn from(key: HostKey) -> Self {
        Self { keys: vec![key] }
    }
}

pub(super) struct RsaRandom<'a>(pub(super) &'a mut ChaCha20Rng);
impl rsa::rand_core::CryptoRng for RsaRandom<'_> {}
impl rsa::rand_core::RngCore for RsaRandom<'_> {
    fn next_u32(&mut self) -> u32 {
        self.0.next_u32()
    }
    fn next_u64(&mut self) -> u64 {
        self.0.next_u64()
    }
    fn fill_bytes(&mut self, dest: &mut [u8]) {
        self.0.fill_bytes(dest);
    }
    fn try_fill_bytes(&mut self, dest: &mut [u8]) -> Result<(), rsa::rand_core::Error> {
        self.fill_bytes(dest);
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Each key's value is its public half as the signing libraries give
    /// it, and the keys are found by it; a value none of them has finds
    /// none.
    #[test]
    fn keys_are_found_by_their_value() {
        let keys = HostKeys::new(vec![
            HostKey::ed25519_from_seed([2; 32]).unwrap(),
            HostKey::rsa_from_seed([1; 32], 2048).unwrap(),
            HostKey::ecdsa_from_seed(Curve::P384, [3; 32]).unwrap(),
        ])
        .unwrap();
        for key in keys.iter() {
            let (e, n, point);
            let value = match &key.key {
                HostSecret::Ed25519(pair) => PublicKey::Ed25519(pair.public_key().as_ref()),
                HostSecret::Rsa(rsa) => {
                    e = rsa.e().to_bytes_be();
                    n = rsa.n().to_bytes_be();
                    PublicKey::Rsa { e: &e, n: &n }
                }
                HostSecret::P384(secret) => {
                    point = secret.verifying_key().to_sec1_point(false);
                    PublicKey::Ecdsa {
                        curve: Curve::P384,
                        point: point.as_bytes(),
                    }
                }
                _ => unreachable!("no other keys were made"),
            };
            assert!(std::ptr::eq(keys.find(value).unwrap(), key));
        }
        assert!(keys.find(PublicKey::Ed25519(&[0; 32])).is_none());
    }
    /// Each curve's order is the one its arithmetic has: the order less
    /// one is the scalar that is minus one.
    #[test]
    fn curve_orders_are_the_curves_own() {
        let less_one = |order: &[u8]| {
            let mut less = order.to_vec();
            *less.last_mut().unwrap() -= 1;
            less
        };
        assert_eq!(
            less_one(Curve::P256.order()),
            (-p256::Scalar::ONE).to_bytes().to_vec()
        );
        assert_eq!(
            less_one(Curve::P384.order()),
            (-p384::Scalar::ONE).to_bytes().to_vec()
        );
        assert_eq!(
            less_one(Curve::P521.order()),
            (-p521::Scalar::ONE).to_bytes().to_vec()
        );
    }

    /// RFC 4253's reading takes a key named exactly by its type, an RSA
    /// key's integers as positive mpints in their shortest form, and an
    /// ECDSA point on its curve; and a signature named exactly by its
    /// algorithm with nothing after it. Each key the host keys hold reads
    /// as its own value.
    #[test]
    fn rfc4253_reads_keys_and_signatures_as_written() {
        let string = |bytes: &[u8]| [&(bytes.len() as u32).to_be_bytes()[..], bytes].concat();
        let keys = HostKeys::new(vec![
            HostKey::ed25519_from_seed([1; 32]).unwrap(),
            HostKey::ecdsa_from_seed(Curve::P256, [2; 32]).unwrap(),
        ])
        .unwrap();
        for key in keys.iter() {
            assert_eq!(Rfc4253Keys.key(key.public_key()), Some(key.public()));
        }
        let ed25519 = keys.iter().next().unwrap().public_key().to_vec();
        let renamed = [string(b"ED25519"), ed25519[15..].to_vec()].concat();
        let trailing = [&ed25519[..], b"x"].concat();
        let off_curve = [
            string(b"ecdsa-sha2-nistp256"),
            string(b"nistp256"),
            string(&[&[4][..], &[0; 64]].concat()),
        ]
        .concat();
        let padded_rsa = [
            string(b"ssh-rsa"),
            string(&[0, 3]),
            string(&[&[0][..], &[0x80; 256]].concat()),
        ]
        .concat();
        for blob in [renamed, trailing, off_curve, padded_rsa] {
            assert_eq!(Rfc4253Keys.key(&blob), None);
        }
        let signature = [string(b"ssh-ed25519"), string(&[9; 64])].concat();
        assert_eq!(
            Rfc4253Keys.signature(&signature, "ssh-ed25519"),
            Some(UserSignature::Ed25519(&[9; 64]))
        );
        for (blob, algorithm) in [
            (signature.clone(), "rsa-sha2-256"),
            ([&signature[..], b"x"].concat(), "ssh-ed25519"),
            (
                [string(b"ssh-ed25519\0"), string(&[9; 64])].concat(),
                "ssh-ed25519",
            ),
        ] {
            assert_eq!(Rfc4253Keys.signature(&blob, algorithm), None);
        }
        let scalars = |r: &[u8], s: &[u8]| {
            [
                string(b"ecdsa-sha2-nistp256"),
                string(&[string(r), string(s)].concat()),
            ]
            .concat()
        };
        assert_eq!(
            Rfc4253Keys.signature(&scalars(&[1], &[0, 0x80]), "ecdsa-sha2-nistp256"),
            Some(UserSignature::Ecdsa {
                r: &[1],
                s: &[0x80]
            })
        );
        assert_eq!(
            Rfc4253Keys.signature(&scalars(&[0, 1], &[2]), "ecdsa-sha2-nistp256"),
            None
        );
    }
}
