use fictionet_crypto_traits::IncrementalHash;
use sha2::Digest;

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
    };
}

hash!(Sha256, 32, 64, "SHA-256 (FIPS 180-4).");
hash!(Sha384, 48, 128, "SHA-384 (FIPS 180-4).");
