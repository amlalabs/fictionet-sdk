#![no_std]
//! The cryptography a TLS 1.3 endpoint needs, as traits it is generic over.
//! Each trait has the shape of the `RustCrypto` trait named beside it, with
//! slices and constant lengths where `RustCrypto` has typed arrays, so an
//! implementation over the `RustCrypto` crates is one forwarding call each.
//! [`CryptoProvider`] plays the part of rustls's `CryptoProvider`: one type
//! that names every algorithm, with no `dyn`.

/// The one hash trait (`digest::Digest`: `new`, `update`, `finalize_into`).
/// It stays where it is proved, in `fictionet-kdf`, and is re-exported here.
pub use fictionet_kdf::IncrementalHash;

/// Why an operation failed.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Error {
    /// A buffer has the wrong length.
    Length,
    /// A key could not be decoded or is not acceptable.
    Key,
    /// An AEAD tag did not authenticate the ciphertext.
    Tag,
    /// A key share could not be decoded, or gave a secret that must be refused.
    Share,
    /// A signature could not be decoded or did not verify.
    Signature,
}

/// A source of random octets (`rand_core::RngCore::fill_bytes`, rustls's
/// `SecureRandom::fill`). The endpoint owns one; nothing else draws from it.
pub trait Random {
    /// Fills `out`.
    fn fill(&mut self, out: &mut [u8]);
}

/// An AEAD with a 12-octet nonce and a 16-octet tag, keyed
/// (`aead::KeyInit::new_from_slice`, `aead::AeadInPlace`).
pub trait Aead: Sized {
    /// The key length in octets (`KeySizeUser`).
    const KEY: usize;
    /// The cipher keyed with `key`.
    ///
    /// # Errors
    ///
    /// [`Error::Length`] when `key` is not `KEY` octets.
    fn new_from_slice(key: &[u8]) -> Result<Self, Error>;
    /// Encrypts `buffer` in place and writes the tag over it and `aad`.
    ///
    /// # Errors
    ///
    /// [`Error::Length`] when `buffer` is longer than one nonce may encrypt.
    fn encrypt_in_place_detached(
        &self,
        nonce: &[u8; 12],
        aad: &[u8],
        buffer: &mut [u8],
        tag: &mut [u8; 16],
    ) -> Result<(), Error>;
    /// Checks `tag`, then decrypts `buffer` in place.
    ///
    /// # Errors
    ///
    /// [`Error::Tag`] when the tag does not authenticate `buffer` and `aad`.
    fn decrypt_in_place_detached(
        &self,
        nonce: &[u8; 12],
        aad: &[u8],
        buffer: &mut [u8],
        tag: &[u8; 16],
    ) -> Result<(), Error>;
}

/// One named group as a TLS key share runs it (rustls's `SupportedKxGroup`
/// and `ActiveKeyExchange`).
///
/// The client starts, the server starts and completes in one step, and the
/// client completes. A Diffie-Hellman group and a KEM both fit.
pub trait KeyExchange {
    /// The octets of the client's `key_exchange`.
    const SHARE: usize;
    /// The octets of the server's `key_exchange`.
    const REPLY: usize;
    /// The octets of the shared secret.
    const SECRET: usize;
    /// What the client keeps between `start` and `complete`.
    type Active;
    /// Client: writes its share (`SHARE` octets).
    ///
    /// # Errors
    ///
    /// [`Error::Length`] when `share` is not `SHARE` octets.
    fn start<R: Random>(random: &mut R, share: &mut [u8]) -> Result<Self::Active, Error>;
    /// Server: reads the client's `share`, writes its `reply` (`REPLY`
    /// octets) and the shared `secret` (`SECRET` octets).
    ///
    /// # Errors
    ///
    /// [`Error::Share`] when `share` must be refused; [`Error::Length`] for a wrong buffer.
    fn start_and_complete<R: Random>(
        random: &mut R,
        share: &[u8],
        reply: &mut [u8],
        secret: &mut [u8],
    ) -> Result<(), Error>;
    /// Client: reads the server's `reply`, writes the shared `secret`.
    ///
    /// # Errors
    ///
    /// [`Error::Share`] when `reply` must be refused; [`Error::Length`] for a wrong buffer.
    fn complete(active: &Self::Active, reply: &[u8], secret: &mut [u8]) -> Result<(), Error>;
}

/// One signature scheme, checking only (`signature::Verifier`;
/// rustls-webpki's `SignatureVerificationAlgorithm::verify_signature`).
pub trait SignatureVerifier {
    /// Checks `signature` over `message` under `public_key`, the contents of
    /// the certificate's `subjectPublicKey` bit string.
    ///
    /// # Errors
    ///
    /// [`Error::Key`] for a key that cannot be used; [`Error::Signature`] otherwise.
    fn verify_signature(public_key: &[u8], message: &[u8], signature: &[u8]) -> Result<(), Error>;
}

/// Every algorithm a TLS 1.3 endpoint can negotiate, named once. The names
/// are RFC 8446's (B.4 cipher suites, 4.2.7 groups, 4.2.3 schemes).
pub trait CryptoProvider {
    /// SHA-256: the hash of `TLS_AES_128_GCM_SHA256` and `TLS_CHACHA20_POLY1305_SHA256`.
    type Sha256: IncrementalHash<State: Clone>;
    /// SHA-384: the hash of `TLS_AES_256_GCM_SHA384`.
    type Sha384: IncrementalHash<State: Clone>;
    /// `AEAD_AES_128_GCM`.
    type Aes128Gcm: Aead;
    /// `AEAD_AES_256_GCM`.
    type Aes256Gcm: Aead;
    /// `AEAD_CHACHA20_POLY1305`.
    type ChaCha20Poly1305: Aead;
    /// `x25519`.
    type X25519: KeyExchange;
    /// `secp256r1`.
    type Secp256r1: KeyExchange;
    /// `secp384r1`.
    type Secp384r1: KeyExchange;
    /// `X25519MLKEM768`.
    type X25519MlKem768: KeyExchange;
    /// `ecdsa_secp256r1_sha256`.
    type EcdsaSecp256r1Sha256: SignatureVerifier;
    /// `ecdsa_secp384r1_sha384`.
    type EcdsaSecp384r1Sha384: SignatureVerifier;
    /// `ed25519`.
    type Ed25519: SignatureVerifier;
    /// `rsa_pss_rsae_sha256`.
    type RsaPssRsaeSha256: SignatureVerifier;
    /// `rsa_pss_rsae_sha384`.
    type RsaPssRsaeSha384: SignatureVerifier;
    /// `rsa_pss_rsae_sha512`.
    type RsaPssRsaeSha512: SignatureVerifier;
    /// `rsa_pkcs1_sha256`, in certificates only.
    type RsaPkcs1Sha256: SignatureVerifier;
    /// `rsa_pkcs1_sha384`, in certificates only.
    type RsaPkcs1Sha384: SignatureVerifier;
    /// `rsa_pkcs1_sha512`, in certificates only.
    type RsaPkcs1Sha512: SignatureVerifier;
}
