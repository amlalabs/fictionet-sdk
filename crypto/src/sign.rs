use crate::{Error, Random};
use p256::ecdsa::signature::{Signer, Verifier};
use rsa::{RsaPublicKey, pkcs1::DecodeRsaPublicKey, traits::PublicKeyParts};

pub trait Signature {
    fn verify(public: &[u8], message: &[u8], signature: &[u8]) -> Result<(), Error>;
}

pub trait Sign: Signature {
    type Private: Clone;
    fn private(bytes: &[u8]) -> Result<Self::Private, Error>;
    fn sign<R: Random>(
        private: &Self::Private,
        random: &mut R,
        message: &[u8],
        out: &mut [u8],
    ) -> Result<usize, Error>;
}

macro_rules! ecdsa {
    ($name:ident, $curve:ident, $len:literal) => {
        #[derive(Clone, Copy)]
        pub struct $name;

        impl Signature for $name {
            fn verify(public: &[u8], message: &[u8], signature: &[u8]) -> Result<(), Error> {
                let key =
                    $curve::ecdsa::VerifyingKey::from_sec1_bytes(public).map_err(|_| Error::Key)?;
                let signature =
                    $curve::ecdsa::Signature::from_der(signature).map_err(|_| Error::Signature)?;
                key.verify(message, &signature)
                    .map_err(|_| Error::Signature)
            }
        }

        impl Sign for $name {
            type Private = $curve::ecdsa::SigningKey;

            fn private(bytes: &[u8]) -> Result<Self::Private, Error> {
                if bytes.len() != $len {
                    return Err(Error::Length);
                }
                Self::Private::from_slice(bytes).map_err(|_| Error::Key)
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

ecdsa!(EcdsaP256Sha256, p256, 32);
ecdsa!(EcdsaP384Sha384, p384, 48);

#[derive(Clone, Copy)]
pub struct Ed25519;

impl Signature for Ed25519 {
    fn verify(public: &[u8], message: &[u8], signature: &[u8]) -> Result<(), Error> {
        let public = public.try_into().map_err(|_| Error::Length)?;
        let key = ed25519_dalek::VerifyingKey::from_bytes(public).map_err(|_| Error::Key)?;
        let signature =
            ed25519_dalek::Signature::from_slice(signature).map_err(|_| Error::Signature)?;
        key.verify_strict(message, &signature)
            .map_err(|_| Error::Signature)
    }
}

impl Sign for Ed25519 {
    type Private = ed25519_dalek::SigningKey;

    fn private(bytes: &[u8]) -> Result<Self::Private, Error> {
        Ok(Self::Private::from_bytes(
            bytes.try_into().map_err(|_| Error::Length)?,
        ))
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
    ($name:ident, $scheme:ident, $hash:ident, $constructor:ident $(, $salt:literal)?) => {
        #[derive(Clone, Copy)]
        pub struct $name;

        impl Signature for $name {
            fn verify(public: &[u8], message: &[u8], signature: &[u8]) -> Result<(), Error> {
                use rsa::signature::Verifier;
                let key = RsaPublicKey::from_pkcs1_der(public).map_err(|_| Error::Key)?;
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

rsa!(RsaPkcs1Sha256, pkcs1v15, Sha256, new);
rsa!(RsaPkcs1Sha384, pkcs1v15, Sha384, new);
rsa!(RsaPkcs1Sha512, pkcs1v15, Sha512, new);
rsa!(RsaPssSha256, pss, Sha256, new_with_salt_len, 32);
rsa!(RsaPssSha384, pss, Sha384, new_with_salt_len, 48);
rsa!(RsaPssSha512, pss, Sha512, new_with_salt_len, 64);
