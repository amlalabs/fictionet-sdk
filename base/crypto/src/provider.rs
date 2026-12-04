//! The `RustCrypto` crates as a [`CryptoProvider`].

use fictionet_crypto_traits::CryptoProvider;

/// The `RustCrypto` crates as a TLS 1.3 crypto provider: a list of types.
#[derive(Clone, Copy, Debug)]
pub struct RustCrypto;

impl CryptoProvider for RustCrypto {
    type Sha256 = crate::Sha256;
    type Sha384 = crate::Sha384;
    type Aes128Gcm = crate::Aes128Gcm;
    type Aes256Gcm = crate::Aes256Gcm;
    type ChaCha20Poly1305 = crate::ChaCha20Poly1305;
    type X25519 = crate::X25519;
    type Secp256r1 = crate::P256;
    type Secp384r1 = crate::P384;
    type X25519MlKem768 = crate::X25519MlKem768;
    type EcdsaSecp256r1Sha256 = crate::EcdsaP256Sha256;
    type EcdsaSecp384r1Sha384 = crate::EcdsaP384Sha384;
    type Ed25519 = crate::Ed25519;
    type RsaPssRsaeSha256 = crate::RsaPssSha256;
    type RsaPssRsaeSha384 = crate::RsaPssSha384;
    type RsaPssRsaeSha512 = crate::RsaPssSha512;
    type RsaPkcs1Sha256 = crate::RsaPkcs1Sha256;
    type RsaPkcs1Sha384 = crate::RsaPkcs1Sha384;
    type RsaPkcs1Sha512 = crate::RsaPkcs1Sha512;
}
