use fictionet_crypto_traits::{Error, Random, SignatureVerifier};
use p256::ecdsa::signature::{Signer, Verifier};
use rsa::{RsaPublicKey, pkcs1::DecodeRsaPublicKey, traits::PublicKeyParts};

/// A signature scheme that can also make signatures.
pub trait Sign: SignatureVerifier {
    /// The encoded public key length in bytes.
    const PUBLIC: usize;
    /// A decoded private key.
    type Private: Clone;
    /// Decodes a private key from its raw bytes.
    ///
    /// # Errors
    ///
    /// [`Error::Length`] when `bytes` has the wrong length, and
    /// [`Error::Key`] when it is not a valid key.
    fn private(bytes: &[u8]) -> Result<Self::Private, Error>;
    /// Generates a fresh private key from `random`.
    fn generate<R: Random>(random: &mut R) -> Self::Private;
    /// Writes the encoded public key matching `private` to the start of `out`
    /// and returns its length (`Self::PUBLIC`).
    ///
    /// # Errors
    ///
    /// [`Error::Length`] when `out` is shorter than `Self::PUBLIC`.
    fn public(private: &Self::Private, out: &mut [u8]) -> Result<usize, Error>;
    /// Signs `message` with `private`, writes the encoded signature to the
    /// start of `out` and returns its length. `random` is for schemes that
    /// sign with fresh randomness; the ones here are deterministic.
    ///
    /// # Errors
    ///
    /// [`Error::Length`] when `out` is too short for the signature, and
    /// [`Error::Signature`] when signing fails.
    fn sign<R: Random>(
        private: &Self::Private,
        random: &mut R,
        message: &[u8],
        out: &mut [u8],
    ) -> Result<usize, Error>;
}

macro_rules! ecdsa {
    ($name:ident, $curve:ident, $len:literal, $pub_len:literal, $doc:literal) => {
        #[doc = $doc]
        #[derive(Clone, Copy)]
        pub struct $name;

        impl SignatureVerifier for $name {
            fn verify_signature(
                public_key: &[u8],
                message: &[u8],
                signature: &[u8],
            ) -> Result<(), Error> {
                let key = $curve::ecdsa::VerifyingKey::from_sec1_bytes(public_key)
                    .map_err(|_| Error::Key)?;
                let signature =
                    $curve::ecdsa::Signature::from_der(signature).map_err(|_| Error::Signature)?;
                key.verify(message, &signature)
                    .map_err(|_| Error::Signature)
            }
        }

        impl Sign for $name {
            const PUBLIC: usize = $pub_len;
            type Private = $curve::ecdsa::SigningKey;

            fn private(bytes: &[u8]) -> Result<Self::Private, Error> {
                if bytes.len() != $len {
                    return Err(Error::Length);
                }
                Self::Private::from_slice(bytes).map_err(|_| Error::Key)
            }

            fn generate<R: Random>(random: &mut R) -> Self::Private {
                let mut bytes = [0; $len];
                loop {
                    random.fill(&mut bytes);
                    if let Ok(key) = Self::Private::from_slice(&bytes) {
                        return key;
                    }
                }
            }

            fn public(private: &Self::Private, out: &mut [u8]) -> Result<usize, Error> {
                let encoded = private.verifying_key().to_sec1_point(false);
                let bytes = encoded.as_bytes();
                out.get_mut(..bytes.len())
                    .ok_or(Error::Length)?
                    .copy_from_slice(bytes);
                Ok(bytes.len())
            }

            fn sign<R: Random>(
                private: &Self::Private,
                _random: &mut R,
                message: &[u8],
                out: &mut [u8],
            ) -> Result<usize, Error> {
                let signature: $curve::ecdsa::Signature =
                    private.try_sign(message).map_err(|_| Error::Signature)?;
                let signature = signature.to_der();
                let bytes = signature.as_bytes();
                out.get_mut(..bytes.len())
                    .ok_or(Error::Length)?
                    .copy_from_slice(bytes);
                Ok(bytes.len())
            }
        }
    };
}

ecdsa!(
    EcdsaP256Sha256,
    p256,
    32,
    65,
    "ECDSA over NIST P-256 with SHA-256. Public keys are SEC1 points, \
     private keys 32-byte scalars, and signatures DER, signed with \
     deterministic nonces (RFC 6979)."
);
ecdsa!(
    EcdsaP384Sha384,
    p384,
    48,
    97,
    "ECDSA over NIST P-384 with SHA-384. Public keys are SEC1 points, \
     private keys 48-byte scalars, and signatures DER, signed with \
     deterministic nonces (RFC 6979)."
);

/// Ed25519 (RFC 8032). Keys are 32 bytes and signatures 64; verification
/// is strict, refusing small-order keys and non-canonical signatures.
#[derive(Clone, Copy)]
pub struct Ed25519;

impl SignatureVerifier for Ed25519 {
    fn verify_signature(public_key: &[u8], message: &[u8], signature: &[u8]) -> Result<(), Error> {
        let public = public_key.try_into().map_err(|_| Error::Key)?;
        let key = ed25519_dalek::VerifyingKey::from_bytes(public).map_err(|_| Error::Key)?;
        let signature =
            ed25519_dalek::Signature::from_slice(signature).map_err(|_| Error::Signature)?;
        key.verify_strict(message, &signature)
            .map_err(|_| Error::Signature)
    }
}

impl Sign for Ed25519 {
    const PUBLIC: usize = 32;
    type Private = ed25519_dalek::SigningKey;

    fn private(bytes: &[u8]) -> Result<Self::Private, Error> {
        Ok(Self::Private::from_bytes(
            bytes.try_into().map_err(|_| Error::Length)?,
        ))
    }

    fn generate<R: Random>(random: &mut R) -> Self::Private {
        let mut bytes = [0; 32];
        random.fill(&mut bytes);
        Self::Private::from_bytes(&bytes)
    }

    fn public(private: &Self::Private, out: &mut [u8]) -> Result<usize, Error> {
        let out = out.get_mut(..32).ok_or(Error::Length)?;
        out.copy_from_slice(private.verifying_key().as_bytes());
        Ok(32)
    }

    fn sign<R: Random>(
        private: &Self::Private,
        _random: &mut R,
        message: &[u8],
        out: &mut [u8],
    ) -> Result<usize, Error> {
        let out = out.get_mut(..64).ok_or(Error::Length)?;
        let signature: ed25519_dalek::Signature =
            private.try_sign(message).map_err(|_| Error::Signature)?;
        out.copy_from_slice(&signature.to_bytes());
        Ok(64)
    }
}

macro_rules! rsa {
    ($doc:literal, $name:ident, $scheme:ident, $hash:ident, $constructor:ident $(, $salt:literal)?) => {
        #[doc = $doc]
        #[doc = ""]
        #[doc = "Verification only. Public keys are DER `RSAPublicKey` structures \
                 (RFC 8017 appendix A.1.1), and keys under 2048 bits are refused."]
        #[derive(Clone, Copy)]
        pub struct $name;

        impl SignatureVerifier for $name {
            fn verify_signature(
                public_key: &[u8],
                message: &[u8],
                signature: &[u8],
            ) -> Result<(), Error> {
                use rsa::signature::Verifier;
                let key = RsaPublicKey::from_pkcs1_der(public_key).map_err(|_| Error::Key)?;
                if key.n().bits() < 2048 {
                    return Err(Error::Key);
                }
                let signature = rsa::$scheme::Signature::try_from(signature).map_err(|_| Error::Signature)?;
                let key = rsa::$scheme::VerifyingKey::<rsa::sha2::$hash>::$constructor(key $(, $salt)?);
                key.verify(message, &signature).map_err(|_| Error::Signature)
            }
        }
    };
}

rsa!(
    "RSASSA-PKCS1-v1_5 with SHA-256 (RFC 8017 section 8.2).",
    RsaPkcs1Sha256,
    pkcs1v15,
    Sha256,
    new
);
rsa!(
    "RSASSA-PKCS1-v1_5 with SHA-384 (RFC 8017 section 8.2).",
    RsaPkcs1Sha384,
    pkcs1v15,
    Sha384,
    new
);
rsa!(
    "RSASSA-PKCS1-v1_5 with SHA-512 (RFC 8017 section 8.2).",
    RsaPkcs1Sha512,
    pkcs1v15,
    Sha512,
    new
);
rsa!(
    "RSASSA-PSS with SHA-256, MGF1 with SHA-256 and a 32-byte salt (RFC 8017 section 8.1).",
    RsaPssSha256,
    pss,
    Sha256,
    new_with_salt_len,
    32
);
rsa!(
    "RSASSA-PSS with SHA-384, MGF1 with SHA-384 and a 48-byte salt (RFC 8017 section 8.1).",
    RsaPssSha384,
    pss,
    Sha384,
    new_with_salt_len,
    48
);
rsa!(
    "RSASSA-PSS with SHA-512, MGF1 with SHA-512 and a 64-byte salt (RFC 8017 section 8.1).",
    RsaPssSha512,
    pss,
    Sha512,
    new_with_salt_len,
    64
);
