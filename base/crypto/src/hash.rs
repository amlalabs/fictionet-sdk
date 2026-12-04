use fictionet_crypto_traits::{Error, IncrementalHash};
use hkdf::HmacImpl;
use sha2::Digest;

/// A hash function in progress, with the HMAC and HKDF built on it.
pub trait Hash: Clone {
    /// The length of a digest in bytes.
    const LEN: usize;
    /// A digest: `LEN` bytes.
    type Out: Copy + AsRef<[u8]> + AsMut<[u8]>;
    /// A digest of all zero bytes, the starting value for an output buffer.
    const ZERO: Self::Out;
    /// Starts hashing an empty message.
    fn new() -> Self;
    /// Adds `data` to the message.
    fn update(&mut self, data: &[u8]);
    /// Returns the digest of the message so far.
    fn finish(self) -> Self::Out;
    /// Returns the HMAC (RFC 2104) under `key` of `parts` joined in order.
    fn hmac(key: &[u8], parts: &[&[u8]]) -> Self::Out;
    /// Returns HKDF-Extract (RFC 5869 section 2.2) of `ikm` with `salt`.
    fn hkdf_extract(salt: &[u8], ikm: &[u8]) -> Self::Out;
    /// Fills `out` with HKDF-Expand (RFC 5869 section 2.3) of the
    /// pseudorandom key `prk`, with `info` the parts joined in order.
    ///
    /// # Errors
    ///
    /// [`Error::Length`] when `prk` is shorter than a digest, or `out` is
    /// longer than 255 digests.
    fn hkdf_expand(prk: &[u8], info: &[&[u8]], out: &mut [u8]) -> Result<(), Error>;
}

macro_rules! hash {
    ($name:ident, $len:literal, $block:literal, $doc:literal) => {
        #[doc = $doc]
        #[derive(Clone)]
        pub struct $name(sha2::$name);

        impl IncrementalHash for $name {
            const OUT: usize = $len;
            const BLOCK: usize = $block;
            type State = Self;

            fn start() -> Self::State {
                Self(sha2::$name::new())
            }

            fn update(state: &mut Self::State, data: &[u8]) {
                Digest::update(&mut state.0, data);
            }

            fn finish(state: Self::State, out: &mut [u8]) {
                let digest = state.0.finalize();
                for (place, byte) in out.iter_mut().zip(digest) {
                    *place = byte;
                }
            }
        }

        impl Hash for $name {
            const LEN: usize = $len;
            type Out = [u8; $len];
            const ZERO: Self::Out = [0; $len];

            fn new() -> Self {
                Self(sha2::$name::new())
            }

            fn update(&mut self, data: &[u8]) {
                Digest::update(&mut self.0, data);
            }

            fn finish(self) -> Self::Out {
                self.0.finalize().into()
            }

            fn hmac(key: &[u8], parts: &[&[u8]]) -> Self::Out {
                let mut state = <hmac::Hmac<sha2::$name> as HmacImpl>::new_from_slice(key);
                for part in parts {
                    HmacImpl::update(&mut state, part);
                }
                HmacImpl::finalize(state).into()
            }

            fn hkdf_extract(salt: &[u8], ikm: &[u8]) -> Self::Out {
                hkdf::Hkdf::<sha2::$name>::extract(Some(salt), ikm).0.into()
            }

            fn hkdf_expand(prk: &[u8], info: &[&[u8]], out: &mut [u8]) -> Result<(), Error> {
                hkdf::Hkdf::<sha2::$name>::from_prk(prk)
                    .map_err(|_| Error::Length)?
                    .expand_multi_info(info, out)
                    .map_err(|_| Error::Length)
            }
        }
    };
}

hash!(Sha256, 32, 64, "SHA-256 (FIPS 180-4).");
hash!(Sha384, 48, 128, "SHA-384 (FIPS 180-4).");
