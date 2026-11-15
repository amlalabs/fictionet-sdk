use crate::Error;
use aes::cipher::{BlockCipherEncrypt, KeyInit};
use aes_gcm::aead::AeadInOut;
use chacha20::cipher::{KeyIvInit, StreamCipherCore};

pub trait Aead: Clone {
    const KEY: usize;
    fn new(key: &[u8]) -> Result<Self, Error>;
    fn seal(
        &self,
        nonce: &[u8; 12],
        aad: &[u8],
        data: &mut [u8],
        tag: &mut [u8; 16],
    ) -> Result<(), Error>;
    fn open(
        &self,
        nonce: &[u8; 12],
        aad: &[u8],
        data: &mut [u8],
        tag: &[u8; 16],
    ) -> Result<(), Error>;
    fn header_mask(key: &[u8], sample: &[u8; 16]) -> Result<[u8; 5], Error>;
}

macro_rules! aead {
    ($name:ident, $cipher:ty, $key:literal, $mask:path) => {
        #[derive(Clone)]
        pub struct $name($cipher);

        impl Aead for $name {
            const KEY: usize = $key;

            fn new(key: &[u8]) -> Result<Self, Error> {
                <$cipher>::new_from_slice(key)
                    .map(Self)
                    .map_err(|_| Error::Length)
            }

            fn seal(
                &self,
                nonce: &[u8; 12],
                aad: &[u8],
                data: &mut [u8],
                tag: &mut [u8; 16],
            ) -> Result<(), Error> {
                let value = self
                    .0
                    .encrypt_inout_detached(nonce.into(), aad, data.into())
                    .map_err(|_| Error::Length)?;
                *tag = value.into();
                Ok(())
            }

            fn open(
                &self,
                nonce: &[u8; 12],
                aad: &[u8],
                data: &mut [u8],
                tag: &[u8; 16],
            ) -> Result<(), Error> {
                self.0
                    .decrypt_inout_detached(nonce.into(), aad, data.into(), tag.into())
                    .map_err(|_| Error::Tag)
            }

            fn header_mask(key: &[u8], sample: &[u8; 16]) -> Result<[u8; 5], Error> {
                $mask(key, sample)
            }
        }
    };
}

fn aes_mask<C: BlockCipherEncrypt<BlockSize = aes::cipher::consts::U16> + KeyInit>(
    key: &[u8],
    sample: &[u8; 16],
) -> Result<[u8; 5], Error> {
    let cipher = C::new_from_slice(key).map_err(|_| Error::Length)?;
    let mut block = (*sample).into();
    cipher.encrypt_block(&mut block);
    let mut mask = [0; 5];
    for (out, byte) in mask.iter_mut().zip(block) {
        *out = byte;
    }
    Ok(mask)
}

fn chacha_mask(key: &[u8], sample: &[u8; 16]) -> Result<[u8; 5], Error> {
    let (counter, nonce) = sample.split_at(4);
    let counter = u32::from_le_bytes(counter.try_into().map_err(|_| Error::Length)?);
    let mut cipher =
        chacha20::ChaChaCore::<chacha20::R20, chacha20::variants::Ietf>::new_from_slices(
            key, nonce,
        )
        .map_err(|_| Error::Length)?;
    cipher.set_block_pos(counter);
    let mut block = [0; 64].into();
    cipher.write_keystream_block(&mut block);
    let mut mask = [0; 5];
    for (out, byte) in mask.iter_mut().zip(block) {
        *out = byte;
    }
    Ok(mask)
}

aead!(Aes128Gcm, aes_gcm::Aes128Gcm, 16, aes_mask::<aes::Aes128>);
aead!(Aes256Gcm, aes_gcm::Aes256Gcm, 32, aes_mask::<aes::Aes256>);
aead!(
    ChaCha20Poly1305,
    chacha20poly1305::ChaCha20Poly1305,
    32,
    chacha_mask
);
