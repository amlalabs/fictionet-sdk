use crate::{Error, Random};
use libcrux_ml_kem::mlkem768::{self, MlKem768Ciphertext, MlKem768PrivateKey, MlKem768PublicKey};
use p256::elliptic_curve::sec1::ToSec1Point;
use x25519_dalek::{PublicKey, StaticSecret};

/// A key exchange in two messages, as a TLS 1.3 key share runs.
///
/// One side sends an offer, the other replies with an answer, and both
/// arrive at the same shared secret. For a Diffie-Hellman group the offer
/// and answer are public keys; for a KEM they are a public key and a
/// ciphertext.
pub trait KeyExchange {
    /// The private state the offering side keeps until the answer arrives.
    type Secret: Clone;
    /// The encoded offer.
    type Offer: Copy + AsRef<[u8]>;
    /// The encoded answer.
    type Answer: Copy + AsRef<[u8]>;
    /// The shared secret.
    type Shared: Copy + AsRef<[u8]>;
    /// Makes a fresh offer from `random`, and the secret that finishes it.
    fn offer<R: Random>(random: &mut R) -> (Self::Secret, Self::Offer);
    /// Answers the peer's encoded `offer`, returning the answer to send and
    /// the shared secret.
    ///
    /// # Errors
    ///
    /// [`Error::Share`] when `offer` cannot be decoded or gives a shared
    /// secret that must be refused.
    fn answer<R: Random>(
        random: &mut R,
        offer: &[u8],
    ) -> Result<(Self::Answer, Self::Shared), Error>;
    /// Finishes the exchange with the peer's encoded `answer`, returning the
    /// shared secret.
    ///
    /// # Errors
    ///
    /// [`Error::Share`] when `answer` cannot be decoded or gives a shared
    /// secret that must be refused.
    fn finish(secret: &Self::Secret, answer: &[u8]) -> Result<Self::Shared, Error>;
}

/// X25519 (RFC 7748). It refuses a peer key that gives the all-zero shared
/// secret (RFC 8446 section 7.4.2).
#[derive(Clone, Copy)]
pub struct X25519;

impl KeyExchange for X25519 {
    type Secret = StaticSecret;
    type Offer = [u8; 32];
    type Answer = [u8; 32];
    type Shared = [u8; 32];

    fn offer<R: Random>(random: &mut R) -> (Self::Secret, Self::Offer) {
        let mut bytes = [0; 32];
        random.fill(&mut bytes);
        let secret = StaticSecret::from(bytes);
        let public = PublicKey::from(&secret).to_bytes();
        (secret, public)
    }

    fn answer<R: Random>(
        random: &mut R,
        offer: &[u8],
    ) -> Result<(Self::Answer, Self::Shared), Error> {
        let offer: &[u8; 32] = offer.try_into().map_err(|_| Error::Share)?;
        let (secret, public) = Self::offer(random);
        Ok((public, Self::finish(&secret, offer)?))
    }

    fn finish(secret: &Self::Secret, answer: &[u8]) -> Result<Self::Shared, Error> {
        let bytes: [u8; 32] = answer.try_into().map_err(|_| Error::Share)?;
        let shared = secret.diffie_hellman(&PublicKey::from(bytes));
        if !shared.was_contributory() {
            return Err(Error::Share);
        }
        Ok(shared.to_bytes())
    }
}

macro_rules! curve {
    ($name:ident, $curve:ident, $scalar:literal, $point:literal, $doc:literal) => {
        #[doc = $doc]
        #[derive(Clone, Copy)]
        pub struct $name;

        impl KeyExchange for $name {
            type Secret = $curve::SecretKey;
            type Offer = [u8; $point];
            type Answer = [u8; $point];
            type Shared = [u8; $scalar];

            fn offer<R: Random>(random: &mut R) -> (Self::Secret, Self::Offer) {
                let mut bytes = [0; $scalar];
                loop {
                    random.fill(&mut bytes);
                    if let Ok(secret) = $curve::SecretKey::from_slice(&bytes) {
                        let encoded = secret.public_key().to_sec1_point(false);
                        let mut public = [0; $point];
                        for (out, byte) in public.iter_mut().zip(encoded.as_bytes()) {
                            *out = *byte;
                        }
                        return (secret, public);
                    }
                }
            }

            fn answer<R: Random>(
                random: &mut R,
                offer: &[u8],
            ) -> Result<(Self::Answer, Self::Shared), Error> {
                let public = parse(offer)?;
                let (secret, answer) = Self::offer(random);
                let shared = secret.diffie_hellman(&public);
                Ok((answer, (*shared.raw_secret_bytes()).into()))
            }

            fn finish(secret: &Self::Secret, answer: &[u8]) -> Result<Self::Shared, Error> {
                let public = parse(answer)?;
                Ok((*secret.diffie_hellman(&public).raw_secret_bytes()).into())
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
    type Secret = (StaticSecret, MlKem768PrivateKey);
    type Offer = [u8; 1216];
    type Answer = [u8; 1120];
    type Shared = [u8; 64];

    fn offer<R: Random>(random: &mut R) -> (Self::Secret, Self::Offer) {
        let mut seed = [0; 64];
        random.fill(&mut seed);
        let pair = mlkem768::portable::generate_key_pair(seed);
        let (x_secret, x_public) = X25519::offer(random);
        let mut offer = [0; 1216];
        let (kem, x) = offer.split_at_mut(1184);
        kem.copy_from_slice(pair.pk());
        x.copy_from_slice(&x_public);
        ((x_secret, pair.into_parts().0), offer)
    }

    fn answer<R: Random>(
        random: &mut R,
        offer: &[u8],
    ) -> Result<(Self::Answer, Self::Shared), Error> {
        let offer: &[u8; 1216] = offer.try_into().map_err(|_| Error::Share)?;
        let (kem, x) = offer.split_at(1184);
        let key = MlKem768PublicKey::try_from(kem).map_err(|_| Error::Share)?;
        if !mlkem768::portable::validate_public_key(&key) {
            return Err(Error::Share);
        }
        let (x_answer, x_shared) = X25519::answer(random, x)?;
        let mut seed = [0; 32];
        random.fill(&mut seed);
        let (ciphertext, kem_shared) = mlkem768::portable::encapsulate(&key, seed);
        let mut answer = [0; 1120];
        let (kem, x) = answer.split_at_mut(1088);
        kem.copy_from_slice(ciphertext.as_ref());
        x.copy_from_slice(&x_answer);
        let mut shared = [0; 64];
        let (kem, x) = shared.split_at_mut(32);
        kem.copy_from_slice(&kem_shared);
        x.copy_from_slice(&x_shared);
        Ok((answer, shared))
    }

    fn finish(secret: &Self::Secret, answer: &[u8]) -> Result<Self::Shared, Error> {
        let answer: &[u8; 1120] = answer.try_into().map_err(|_| Error::Share)?;
        let (kem, x) = answer.split_at(1088);
        let ciphertext = MlKem768Ciphertext::try_from(kem).map_err(|_| Error::Share)?;
        if !mlkem768::portable::validate_private_key(&secret.1, &ciphertext) {
            return Err(Error::Share);
        }
        let x_shared = X25519::finish(&secret.0, x)?;
        let kem_shared = mlkem768::portable::decapsulate(&secret.1, &ciphertext);
        let mut shared = [0; 64];
        let (kem, x) = shared.split_at_mut(32);
        kem.copy_from_slice(&kem_shared);
        x.copy_from_slice(&x_shared);
        Ok(shared)
    }
}
