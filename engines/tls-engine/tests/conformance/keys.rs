//! Cipher suites, the key schedule, key exchange and signing for the
//! conformance server. Every derivation is main's `fictionet_crypto`; ring
//! seals records and signs, as in the other differential tests.

use super::aead::Ring;
use fictionet_crypto::{
    Hash, KeyExchange, P256, P384, Sha256, Sha384, X25519, X25519MlKem768, tls13,
};
use fictionet_engine_tls::record::{HEADER, Traffic, UsageLimit};
use ring::rand::{SecureRandom, SystemRandom};
use ring::signature::{
    ECDSA_P256_SHA256_ASN1_SIGNING, ECDSA_P384_SHA384_ASN1_SIGNING, EcdsaKeyPair, Ed25519KeyPair,
    RSA_PSS_SHA256, RSA_PSS_SHA384, RSA_PSS_SHA512, RsaKeyPair,
};

/// The two transcript hashes of the TLS 1.3 suites.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum HashKind {
    /// SHA-256.
    Sha256,
    /// SHA-384.
    Sha384,
}

macro_rules! with_hash {
    ($kind:expr, $hash:ident => $body:expr) => {
        match $kind {
            HashKind::Sha256 => {
                type $hash = Sha256;
                $body
            }
            HashKind::Sha384 => {
                type $hash = Sha384;
                $body
            }
        }
    };
}

/// A TLS 1.3 cipher suite (RFC 8446 appendix B.4).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Suite {
    /// The two-byte identifier.
    pub id: u16,
    /// The transcript and HKDF hash.
    pub hash: HashKind,
    key: usize,
    algorithm: &'static ring::aead::Algorithm,
}

/// The suites the server can select, in its default preference order.
pub const SUITES: [Suite; 3] = [
    Suite {
        id: 0x1301,
        hash: HashKind::Sha256,
        key: 16,
        algorithm: &ring::aead::AES_128_GCM,
    },
    Suite {
        id: 0x1302,
        hash: HashKind::Sha384,
        key: 32,
        algorithm: &ring::aead::AES_256_GCM,
    },
    Suite {
        id: 0x1303,
        hash: HashKind::Sha256,
        key: 32,
        algorithm: &ring::aead::CHACHA20_POLY1305,
    },
];

/// The suite with this identifier.
pub fn suite(id: u16) -> Option<Suite> {
    SUITES.into_iter().find(|suite| suite.id == id)
}

fn out<H: Hash>(bytes: &[u8]) -> H::Out {
    let mut value = H::ZERO;
    value.as_mut().copy_from_slice(bytes);
    value
}

impl HashKind {
    /// The digest length.
    pub const fn len(self) -> usize {
        match self {
            Self::Sha256 => 32,
            Self::Sha384 => 48,
        }
    }

    /// The hash of `bytes`.
    pub fn digest(self, bytes: &[u8]) -> Vec<u8> {
        with_hash!(self, H => {
            let mut hash = H::new();
            hash.update(bytes);
            hash.finish().to_vec()
        })
    }

    /// The client and server handshake traffic secrets (RFC 8446 section 7.1).
    pub fn handshake_traffic(
        self,
        psk: Option<&[u8]>,
        shared: &[u8],
        transcript: &[u8],
    ) -> (Vec<u8>, Vec<u8>) {
        with_hash!(self, H => {
            let schedule = tls13::Early::<H>::new(psk).handshake(shared).unwrap();
            let hash = out::<H>(transcript);
            (
                schedule.client_traffic(&hash).unwrap().to_vec(),
                schedule.server_traffic(&hash).unwrap().to_vec(),
            )
        })
    }

    /// The client and server application traffic secrets and the exporter
    /// master secret, from the transcript through the server Finished.
    pub fn application_traffic(
        self,
        psk: Option<&[u8]>,
        shared: &[u8],
        transcript: &[u8],
    ) -> [Vec<u8>; 3] {
        with_hash!(self, H => {
            let master = tls13::Early::<H>::new(psk)
                .handshake(shared)
                .unwrap()
                .master()
                .unwrap();
            let hash = out::<H>(transcript);
            [
                master.client_traffic(&hash).unwrap().to_vec(),
                master.server_traffic(&hash).unwrap().to_vec(),
                master.exporter(&hash).unwrap().to_vec(),
            ]
        })
    }

    /// The resumption master secret, from the transcript through the
    /// client Finished.
    pub fn resumption(self, psk: Option<&[u8]>, shared: &[u8], transcript: &[u8]) -> Vec<u8> {
        with_hash!(self, H => {
            let master = tls13::Early::<H>::new(psk)
                .handshake(shared)
                .unwrap()
                .master()
                .unwrap();
            master.resumption(&out::<H>(transcript)).unwrap().to_vec()
        })
    }

    /// The PSK a ticket with `nonce` stands for (RFC 8446 section 4.6.1).
    pub fn ticket_psk(self, resumption: &[u8], nonce: &[u8]) -> Vec<u8> {
        with_hash!(self, H => tls13::ticket_psk::<H>(&out::<H>(resumption), nonce).unwrap().to_vec())
    }

    /// The binder of a resumption or external PSK over a truncated-hello transcript hash
    /// (RFC 8446 section 4.2.11.2).
    pub fn binder(self, psk: &[u8], external: bool, transcript: &[u8]) -> Vec<u8> {
        with_hash!(self, H => {
            let key = tls13::Early::<H>::new(Some(psk)).binder_key(external).unwrap();
            tls13::verify_data::<H>(&key, &out::<H>(transcript)).unwrap().to_vec()
        })
    }

    /// The Finished `verify_data` for a handshake traffic secret.
    pub fn finished(self, secret: &[u8], transcript: &[u8]) -> Vec<u8> {
        with_hash!(self, H => {
            tls13::verify_data::<H>(&out::<H>(secret), &out::<H>(transcript))
                .unwrap()
                .to_vec()
        })
    }

    /// The next application traffic secret (RFC 8446 section 7.2).
    pub fn next_secret(self, secret: &[u8]) -> Vec<u8> {
        with_hash!(self, H => tls13::next_traffic_secret::<H>(&out::<H>(secret)).unwrap().to_vec())
    }
}

impl Suite {
    /// A fresh record protection for `secret` at sequence zero.
    pub fn traffic(self, secret: &[u8]) -> Traffic<Ring> {
        let (key, iv) = match (self.hash, self.key) {
            (HashKind::Sha256, 16) => {
                let (key, iv) = tls13::traffic_keys::<Sha256, 16>(&out::<Sha256>(secret)).unwrap();
                (key.to_vec(), iv)
            }
            (HashKind::Sha256, _) => {
                let (key, iv) = tls13::traffic_keys::<Sha256, 32>(&out::<Sha256>(secret)).unwrap();
                (key.to_vec(), iv)
            }
            (HashKind::Sha384, _) => {
                let (key, iv) = tls13::traffic_keys::<Sha384, 32>(&out::<Sha384>(secret)).unwrap();
                (key.to_vec(), iv)
            }
        };
        Traffic::new(
            Ring::with_algorithm(self.algorithm, &key),
            iv,
            UsageLimit::SequenceSpace,
        )
        .unwrap()
    }

    /// A record protection for `secret` whose next record is `sequence`.
    /// Transport exposes no key installation, so the harness rebuilds its
    /// state and advances the public record object by sealing records it
    /// discards.
    pub fn positioned(self, secret: &[u8], sequence: u64) -> Traffic<Ring> {
        let mut traffic = self.traffic(secret);
        let mut scratch = [0; HEADER + 1 + 16];
        for _ in 0..sequence {
            traffic.seal(23, &mut scratch, 0, 0).unwrap();
        }
        assert_eq!(traffic.next_sequence(), Some(sequence));
        traffic
    }
}

/// Fills a buffer from the system generator.
pub fn random(out: &mut [u8]) {
    SystemRandom::new().fill(out).unwrap();
}

/// The named groups the server can answer (RFC 8446 section 4.2.7).
pub const GROUPS: [u16; 4] = [0x001d, 0x0017, 0x0018, 0x11ec];

/// Answer a client key share: the server's share and the shared secret,
/// or `None` when the share must be refused (RFC 8446 section 4.2.8.2).
pub fn answer(group: u16, offer: &[u8]) -> Option<(Vec<u8>, Vec<u8>)> {
    fn run<K: KeyExchange>(offer: &[u8]) -> Option<(Vec<u8>, Vec<u8>)> {
        let mut generator = random;
        K::answer(&mut generator, offer)
            .ok()
            .map(|(answer, shared)| (answer.as_ref().to_vec(), shared.as_ref().to_vec()))
    }
    match group {
        0x001d => run::<X25519>(offer),
        0x0017 => run::<P256>(offer),
        0x0018 => run::<P384>(offer),
        0x11ec => run::<X25519MlKem768>(offer),
        _ => None,
    }
}

/// A key share offered in a `ClientHello` and the secret that finishes it.
pub enum Offered {
    /// X25519.
    X25519(<X25519 as KeyExchange>::Secret),
    /// secp256r1.
    P256(<P256 as KeyExchange>::Secret),
    /// secp384r1.
    P384(<P384 as KeyExchange>::Secret),
    /// X25519MLKEM768; its decapsulation key is large, so it is boxed.
    Hybrid(Box<<X25519MlKem768 as KeyExchange>::Secret>),
}

/// A fresh share for `group` and its encoded public value, or `None` for
/// a group the client cannot offer.
pub fn offer(group: u16) -> Option<(Offered, Vec<u8>)> {
    let mut generator = random;
    Some(match group {
        0x001d => {
            let (secret, public) = X25519::offer(&mut generator);
            (Offered::X25519(secret), public.as_ref().to_vec())
        }
        0x0017 => {
            let (secret, public) = P256::offer(&mut generator);
            (Offered::P256(secret), public.as_ref().to_vec())
        }
        0x0018 => {
            let (secret, public) = P384::offer(&mut generator);
            (Offered::P384(secret), public.as_ref().to_vec())
        }
        0x11ec => {
            let (secret, public) = X25519MlKem768::offer(&mut generator);
            (Offered::Hybrid(Box::new(secret)), public.as_ref().to_vec())
        }
        _ => return None,
    })
}

impl Offered {
    /// The shared secret from the server's share, or `None` when the share
    /// must be refused (RFC 8446 sections 4.2.8.2 and 7.4.2).
    pub fn finish(&self, answer: &[u8]) -> Option<Vec<u8>> {
        let shared = match self {
            Self::X25519(secret) => X25519::finish(secret, answer).ok()?.as_ref().to_vec(),
            Self::P256(secret) => P256::finish(secret, answer).ok()?.as_ref().to_vec(),
            Self::P384(secret) => P384::finish(secret, answer).ok()?.as_ref().to_vec(),
            Self::Hybrid(secret) => X25519MlKem768::finish(secret, answer)
                .ok()?
                .as_ref()
                .to_vec(),
        };
        Some(shared)
    }
}

/// The server's signing key.
pub enum Signer {
    /// An RSA key: RSA-PSS with the rsaEncryption key (`rsa_pss_rsae`_*).
    Rsa(RsaKeyPair),
    /// An ECDSA key on one curve, with its one TLS 1.3 scheme.
    Ecdsa(EcdsaKeyPair, u16),
    /// An Ed25519 key.
    Ed25519(Ed25519KeyPair),
}

impl Signer {
    /// A key [`Self::parse`] takes; any other panics.
    pub fn from_der(der: &[u8]) -> Self {
        Self::parse(der).expect("a supported private key")
    }

    /// A PKCS#8 key, or a PKCS#1 RSA key, of a type this harness signs
    /// with: RSA, ECDSA P-256 or P-384, Ed25519.
    pub fn parse(der: &[u8]) -> Option<Self> {
        if let Ok(key) = RsaKeyPair::from_pkcs8(der) {
            return Some(Self::Rsa(key));
        }
        if let Ok(key) = RsaKeyPair::from_der(der) {
            return Some(Self::Rsa(key));
        }
        let rng = SystemRandom::new();
        if let Ok(key) = EcdsaKeyPair::from_pkcs8(&ECDSA_P256_SHA256_ASN1_SIGNING, der, &rng) {
            return Some(Self::Ecdsa(key, 0x0403));
        }
        if let Ok(key) = EcdsaKeyPair::from_pkcs8(&ECDSA_P384_SHA384_ASN1_SIGNING, der, &rng) {
            return Some(Self::Ecdsa(key, 0x0503));
        }
        if let Ok(key) = Ed25519KeyPair::from_pkcs8_maybe_unchecked(der) {
            return Some(Self::Ed25519(key));
        }
        None
    }

    /// The TLS 1.3 signature schemes this key signs, preferred first.
    pub fn schemes(&self) -> Vec<u16> {
        match self {
            Self::Rsa(_) => vec![0x0804, 0x0805, 0x0806],
            Self::Ecdsa(_, scheme) => vec![*scheme],
            Self::Ed25519(_) => vec![0x0807],
        }
    }

    /// Sign `message` with `scheme`, one of [`Self::schemes`].
    pub fn sign(&self, scheme: u16, message: &[u8]) -> Vec<u8> {
        let rng = SystemRandom::new();
        match self {
            Self::Rsa(key) => {
                let padding = match scheme {
                    0x0804 => &RSA_PSS_SHA256,
                    0x0805 => &RSA_PSS_SHA384,
                    _ => &RSA_PSS_SHA512,
                };
                let mut signature = vec![0; key.public().modulus_len()];
                key.sign(padding, &rng, message, &mut signature).unwrap();
                signature
            }
            Self::Ecdsa(key, _) => key.sign(&rng, message).unwrap().as_ref().to_vec(),
            Self::Ed25519(key) => key.sign(message).as_ref().to_vec(),
        }
    }
}
