//! Cryptography for Fictionet's protocols.
//!
//! Traits for hashes, AEAD ciphers, key exchanges and signatures, each
//! implemented with published crates (`sha2`, `aes-gcm`, `p256`,
//! `x25519-dalek`, `libcrux-ml-kem` and others), and the TLS 1.2, TLS 1.3
//! and QUIC key schedules built on them.
#![no_std]

mod aead;
mod error;
mod hash;
mod kx;
pub mod quic;
mod random;
mod sign;
pub mod tls12;
pub mod tls13;

pub use aead::{Aead, Aes128Gcm, Aes256Gcm, ChaCha20Poly1305};
pub use error::Error;
pub use hash::{Hash, Sha256, Sha384};
pub use kx::{KeyExchange, P256, P384, X25519, X25519MlKem768};
pub use random::Random;
pub use sign::{
    EcdsaP256Sha256, EcdsaP384Sha384, Ed25519, RsaPkcs1Sha256, RsaPkcs1Sha384, RsaPkcs1Sha512,
    RsaPssSha256, RsaPssSha384, RsaPssSha512, Sign, Signature,
};
