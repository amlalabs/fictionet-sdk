use fictionet_crypto_traits::{Error, KeyExchange, Random};
use libcrux_ml_kem::mlkem768::{self, MlKem768Ciphertext, MlKem768PrivateKey, MlKem768PublicKey};
use p256::elliptic_curve::sec1::ToSec1Point;
use x25519_dalek::{PublicKey, StaticSecret};

/// X25519 (RFC 7748). It refuses a peer key that gives the all-zero shared
/// secret (RFC 8446 section 7.4.2).
#[derive(Clone, Copy)]
pub struct X25519;

impl KeyExchange for X25519 {
    const SHARE: usize = 32;
    const REPLY: usize = 32;
    const SECRET: usize = 32;
    type Active = StaticSecret;

    fn start<R: Random>(random: &mut R, share: &mut [u8]) -> Result<Self::Active, Error> {
        if share.len() != Self::SHARE {
            return Err(Error::Length);
        }
        let mut bytes = [0; 32];
        random.fill(&mut bytes);
        let secret = StaticSecret::from(bytes);
        share.copy_from_slice(PublicKey::from(&secret).as_bytes());
        Ok(secret)
    }

    fn start_and_complete<R: Random>(
        random: &mut R,
        share: &[u8],
        reply: &mut [u8],
        secret: &mut [u8],
    ) -> Result<(), Error> {
        if reply.len() != Self::REPLY || secret.len() != Self::SECRET {
            return Err(Error::Length);
        }
        let offer: &[u8; 32] = share.try_into().map_err(|_| Error::Share)?;
        let active = Self::start(random, reply)?;
        Self::complete(&active, offer, secret)
    }

    fn complete(active: &Self::Active, reply: &[u8], secret: &mut [u8]) -> Result<(), Error> {
        if secret.len() != Self::SECRET {
            return Err(Error::Length);
        }
        let bytes: [u8; 32] = reply.try_into().map_err(|_| Error::Share)?;
        let shared = active.diffie_hellman(&PublicKey::from(bytes));
        if !shared.was_contributory() {
            return Err(Error::Share);
        }
        secret.copy_from_slice(shared.as_bytes());
        Ok(())
    }
}

macro_rules! curve {
    ($name:ident, $curve:ident, $scalar:literal, $point:literal, $doc:literal) => {
        #[doc = $doc]
        #[derive(Clone, Copy)]
        pub struct $name;

        impl KeyExchange for $name {
            const SHARE: usize = $point;
            const REPLY: usize = $point;
            const SECRET: usize = $scalar;
            type Active = $curve::SecretKey;

            fn start<R: Random>(random: &mut R, share: &mut [u8]) -> Result<Self::Active, Error> {
                if share.len() != Self::SHARE {
                    return Err(Error::Length);
                }
                let mut bytes = [0; $scalar];
                loop {
                    random.fill(&mut bytes);
                    if let Ok(secret) = $curve::SecretKey::from_slice(&bytes) {
                        let encoded = secret.public_key().to_sec1_point(false);
                        share.copy_from_slice(encoded.as_bytes());
                        return Ok(secret);
                    }
                }
            }

            fn start_and_complete<R: Random>(
                random: &mut R,
                share: &[u8],
                reply: &mut [u8],
                secret: &mut [u8],
            ) -> Result<(), Error> {
                if reply.len() != Self::REPLY || secret.len() != Self::SECRET {
                    return Err(Error::Length);
                }
                let public = parse(share)?;
                let active = Self::start(random, reply)?;
                let shared = active.diffie_hellman(&public);
                secret.copy_from_slice(shared.raw_secret_bytes());
                Ok(())
            }

            fn complete(
                active: &Self::Active,
                reply: &[u8],
                secret: &mut [u8],
            ) -> Result<(), Error> {
                if secret.len() != Self::SECRET {
                    return Err(Error::Length);
                }
                let public = parse(reply)?;
                let shared = active.diffie_hellman(&public);
                secret.copy_from_slice(shared.raw_secret_bytes());
                Ok(())
            }
        }
    };
}

fn parse<C>(bytes: &[u8]) -> Result<p256::elliptic_curve::PublicKey<C>, Error>
where
    C: p256::elliptic_curve::CurveArithmetic,
    p256::elliptic_curve::AffinePoint<C>:
        p256::elliptic_curve::sec1::FromSec1Point<C> + ToSec1Point<C>,
    p256::elliptic_curve::FieldBytesSize<C>: p256::elliptic_curve::sec1::ModulusSize,
{
    let point =
        p256::elliptic_curve::PublicKey::<C>::from_sec1_bytes(bytes).map_err(|_| Error::Share)?;
    if bytes.first() != Some(&4) {
        return Err(Error::Share);
    }
    Ok(point)
}

curve!(
    P256,
    p256,
    32,
    65,
    "ECDH over NIST P-256. Offers and answers are uncompressed SEC1 points \
     (RFC 8446 section 4.2.8.2); the shared secret is the x-coordinate."
);
curve!(
    P384,
    p384,
    48,
    97,
    "ECDH over NIST P-384. Offers and answers are uncompressed SEC1 points \
     (RFC 8446 section 4.2.8.2); the shared secret is the x-coordinate."
);

/// The hybrid of ML-KEM-768 (FIPS 203) and X25519. Each message and the
/// shared secret are the ML-KEM part followed by the X25519 part.
#[derive(Clone, Copy)]
pub struct X25519MlKem768;

impl KeyExchange for X25519MlKem768 {
    const SHARE: usize = 1216;
    const REPLY: usize = 1120;
    const SECRET: usize = 64;
    type Active = (StaticSecret, MlKem768PrivateKey);

    fn start<R: Random>(random: &mut R, share: &mut [u8]) -> Result<Self::Active, Error> {
        if share.len() != Self::SHARE {
            return Err(Error::Length);
        }
        let (kem, x) = share.split_at_mut(1184);
        let mut seed = [0; 64];
        random.fill(&mut seed);
        let pair = mlkem768::portable::generate_key_pair(seed);
        let x_secret = X25519::start(random, x)?;
        kem.copy_from_slice(pair.pk());
        Ok((x_secret, pair.into_parts().0))
    }

    fn start_and_complete<R: Random>(
        random: &mut R,
        share: &[u8],
        reply: &mut [u8],
        secret: &mut [u8],
    ) -> Result<(), Error> {
        if reply.len() != Self::REPLY || secret.len() != Self::SECRET {
            return Err(Error::Length);
        }
        let offer: &[u8; 1216] = share.try_into().map_err(|_| Error::Share)?;
        let (kem_pk, x_pk) = offer.split_at(1184);
        let key = MlKem768PublicKey::try_from(kem_pk).map_err(|_| Error::Share)?;
        if !mlkem768::portable::validate_public_key(&key) {
            return Err(Error::Share);
        }
        let (kem_reply, x_reply) = reply.split_at_mut(1088);
        let (kem_secret, x_secret) = secret.split_at_mut(32);
        X25519::start_and_complete(random, x_pk, x_reply, x_secret)?;
        let mut seed = [0; 32];
        random.fill(&mut seed);
        let (ciphertext, kem_shared) = mlkem768::portable::encapsulate(&key, seed);
        kem_reply.copy_from_slice(ciphertext.as_ref());
        kem_secret.copy_from_slice(&kem_shared);
        Ok(())
    }

    fn complete(active: &Self::Active, reply: &[u8], secret: &mut [u8]) -> Result<(), Error> {
        if secret.len() != Self::SECRET {
            return Err(Error::Length);
        }
        let answer: &[u8; 1120] = reply.try_into().map_err(|_| Error::Share)?;
        let (kem_ct, x_pk) = answer.split_at(1088);
        let ciphertext = MlKem768Ciphertext::try_from(kem_ct).map_err(|_| Error::Share)?;
        if !mlkem768::portable::validate_private_key(&active.1, &ciphertext) {
            return Err(Error::Share);
        }
        let (kem_secret, x_secret) = secret.split_at_mut(32);
        X25519::complete(&active.0, x_pk, x_secret)?;
        let kem_shared = mlkem768::portable::decapsulate(&active.1, &ciphertext);
        kem_secret.copy_from_slice(&kem_shared);
        Ok(())
    }
}
