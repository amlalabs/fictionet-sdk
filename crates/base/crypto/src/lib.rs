//! Cryptography for Fictionet's protocols.
//!
//! Implementations of [`fictionet_crypto_traits`] over `fictionet-kdf`'s
//! proved hashes and published crates (`aes-gcm`, `p256`, `x25519-dalek`,
//! `libcrux-ml-kem` and others), and the TLS 1.2 and QUIC key schedules
//! built on `fictionet-kdf`.
#![no_std]

mod aead;
mod kx;
mod provider;
pub mod quic;
mod sign;
pub mod tls12;

pub use aead::{Aes128Gcm, Aes256Gcm, ChaCha20Poly1305, HeaderProtection};
pub use fictionet_crypto_traits::{
    Aead, CryptoProvider, Error, KeyExchange, Random, SignatureVerifier,
};
pub use fictionet_kdf::{Sha256, Sha384, Sha512};
pub use kx::{P256, P384, X25519, X25519MlKem768};
pub use provider::RustCrypto;
pub use sign::{
    EcdsaP256Sha256, EcdsaP384Sha384, Ed25519, RsaPkcs1Sha256, RsaPkcs1Sha384, RsaPkcs1Sha512,
    RsaPssSha256, RsaPssSha384, RsaPssSha512, Sign,
};
