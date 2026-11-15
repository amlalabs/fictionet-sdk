use crate::Error;
use hkdf::HmacImpl;
use sha2::Digest;

pub trait Hash: Clone {
    const LEN: usize;
    type Out: Copy + AsRef<[u8]> + AsMut<[u8]>;
    const ZERO: Self::Out;
    fn new() -> Self;
    fn update(&mut self, data: &[u8]);
    fn finish(self) -> Self::Out;
    fn hmac(key: &[u8], parts: &[&[u8]]) -> Self::Out;
    fn hkdf_extract(salt: &[u8], ikm: &[u8]) -> Self::Out;
    fn hkdf_expand(prk: &[u8], info: &[&[u8]], out: &mut [u8]) -> Result<(), Error>;
}

macro_rules! hash {
    ($name:ident, $len:literal) => {
        #[derive(Clone)]
        pub struct $name(sha2::$name);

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

hash!(Sha256, 32);
hash!(Sha384, 48);
