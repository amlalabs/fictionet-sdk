use std::cell::RefCell;

use fictionet_crypto::{Aead as CryptoAead, Aes128Gcm};
use fictionet_engine_tls::record::{Aead, HEADER, INNER_LIMIT, NONCE};
use ring::aead::{AES_128_GCM, Aad, LessSafeKey, Nonce, UnboundKey};

pub const KEY: [u8; 16] = [
    0x17, 0x42, 0x2d, 0xda, 0x59, 0x6e, 0xd5, 0xd9, 0xac, 0xd8, 0x90, 0xe3, 0xc6, 0x3f, 0x50, 0x51,
];

pub fn peer_keys() -> (
    Box<dyn rustls::crypto::cipher::MessageEncrypter>,
    Box<dyn rustls::crypto::cipher::MessageDecrypter>,
) {
    let suite = rustls::crypto::ring::cipher_suite::TLS13_AES_128_GCM_SHA256
        .tls13()
        .unwrap();
    let secret = [
        0x9e, 0x40, 0x64, 0x6c, 0xe7, 0x9a, 0x7f, 0x9d, 0xc0, 0x5a, 0xf8, 0x88, 0x9b, 0xce, 0x65,
        0x52, 0x87, 0x5a, 0xfa, 0x0b, 0x06, 0xdf, 0x00, 0x87, 0xf7, 0x92, 0xeb, 0xb7, 0xc1, 0x75,
        0x04, 0xa5,
    ];
    let expander = suite
        .hkdf_provider
        .expander_for_okm(&rustls::crypto::tls13::OkmBlock::new(&secret));
    let key = || {
        let key = rustls::internal::derive_traffic_key(expander.as_ref(), suite.aead_alg);
        assert_eq!(key.as_ref(), KEY);
        key
    };
    (
        suite.aead_alg.encrypter(key(), [0x9a; NONCE].into()),
        suite.aead_alg.decrypter(key(), [0x9a; NONCE].into()),
    )
}

pub struct RustCrypto(pub Aes128Gcm);

impl RustCrypto {
    pub fn new(key: &[u8; 16]) -> Self {
        Self(Aes128Gcm::new(key).unwrap())
    }
}

impl Aead for RustCrypto {
    fn expansion(&self) -> usize {
        16
    }

    fn seal(&self, nonce: &[u8; NONCE], wire: &mut [u8], inner: usize) {
        let (aad, body) = wire.split_at_mut(HEADER);
        let (data, tag) = body.split_at_mut(inner);
        self.0
            .seal(nonce, aad, data, tag.try_into().unwrap())
            .unwrap();
    }

    fn open(&self, nonce: &[u8; NONCE], wire: &mut [u8], inner: usize) -> bool {
        let (aad, body) = wire.split_at_mut(HEADER);
        let (data, tag) = body.split_at_mut(inner);
        self.0
            .open(nonce, aad, data, tag.as_array().unwrap())
            .is_ok()
    }
}

pub struct Ring {
    key: LessSafeKey,
    backup: RefCell<Vec<u8>>,
}

impl Ring {
    pub fn new(key: &[u8; 16]) -> Self {
        Self {
            key: LessSafeKey::new(UnboundKey::new(&AES_128_GCM, key).unwrap()),
            backup: RefCell::new(Vec::with_capacity(INNER_LIMIT + 255)),
        }
    }
}

impl Aead for Ring {
    fn expansion(&self) -> usize {
        16
    }

    fn seal(&self, nonce: &[u8; NONCE], wire: &mut [u8], inner: usize) {
        let (aad, body) = wire.split_at_mut(HEADER);
        let (data, tag) = body.split_at_mut(inner);
        let computed = self
            .key
            .seal_in_place_separate_tag(Nonce::assume_unique_for_key(*nonce), Aad::from(aad), data)
            .unwrap();
        tag.copy_from_slice(computed.as_ref());
    }

    fn open(&self, nonce: &[u8; NONCE], wire: &mut [u8], inner: usize) -> bool {
        let (aad, body) = wire.split_at_mut(HEADER);
        let (data, tag) = body.split_at_mut(inner);
        // ring may overwrite unauthenticated input. Preserve it for key fallback.
        let mut backup = self.backup.borrow_mut();
        backup.clear();
        backup.extend_from_slice(data);
        let opened = self
            .key
            .open_in_place_separate_tag(
                Nonce::assume_unique_for_key(*nonce),
                Aad::from(aad),
                ring::aead::Tag::from(<[u8; 16]>::try_from(&*tag).unwrap()),
                data,
                0..,
            )
            .is_ok();
        if !opened {
            data.copy_from_slice(&backup);
        }
        opened
    }
}
