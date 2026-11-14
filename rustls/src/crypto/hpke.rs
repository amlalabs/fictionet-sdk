use alloc::boxed::Box;
use alloc::vec::Vec;
use core::fmt::Debug;

use zeroize::Zeroize;

use crate::budget::crypto::{CryptoBox, CryptoBytes, CryptoRoom};
use crate::msgs::enums::HpkeKem;
use crate::msgs::handshake::HpkeSymmetricCipherSuite;
use crate::Error;

/// An HPKE suite, specifying a key encapsulation mechanism and a symmetric cipher suite.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct HpkeSuite {
    /// The choice of HPKE key encapsulation mechanism.
    pub kem: HpkeKem,

    /// The choice of HPKE symmetric cipher suite.
    ///
    /// This combines a choice of authenticated encryption with additional data (AEAD) algorithm
    /// and a key derivation function (KDF).
    pub sym: HpkeSymmetricCipherSuite,
}

/// An HPKE instance that can be used for base-mode single-shot encryption and decryption.
pub trait Hpke: Debug + Send + Sync {
    /// Maximum encoded encapsulated-secret length. This allocation-free
    /// declaration remains stable for setup and the resulting context.
    fn encapsulated_secret_len(&self) -> usize;
    /// Concrete sealer, encapsulated-secret output and temporary provider
    /// storage needed by setup. This query must not allocate and its answer
    /// must remain stable for the operation. Errors must not retain unpaid
    /// storage.
    fn setup_size(&self, info_len: usize, public_key_len: usize) -> Result<usize, Error>;

    /// Output and temporary provider storage needed by sealing. The answer
    /// must cover every sealer returned by this instance, and every input
    /// whose lengths are at most the supplied maxima, including shorter
    /// inputs. It remains stable for the operation. This query and its
    /// errors must not allocate.
    fn seal_size(&self, aad_len: usize, plaintext_len: usize) -> Result<usize, Error>;

    /// Seal the provided `plaintext` to the recipient public key `pub_key` with application supplied
    /// `info`, and additional data `aad`.
    ///
    /// Returns ciphertext that can be used with [Self::open] by the recipient to recover plaintext
    /// using the same `info` and `aad` and the private key corresponding to `pub_key`. RFC 9180
    /// refers to `pub_key` as `pkR`.
    fn seal(
        &self,
        info: &[u8],
        aad: &[u8],
        plaintext: &[u8],
        pub_key: &[u8],
        room: &mut CryptoRoom,
        random: &mut dyn crate::crypto::SecureRandom,
    ) -> Result<(EncapsulatedSecret, CryptoBytes), Error> {
        let required = self
            .setup_size(info.len(), pub_key.len())?
            .checked_add(self.seal_size(aad.len(), plaintext.len())?)
            .ok_or(Error::InvalidCryptoBudget)?;
        room.require(required)?;
        let (enc, mut sealer) = self.setup_sealer(info, pub_key, room, random)?;
        let ciphertext = sealer.seal(aad, plaintext, room)?;
        sealer.recycle(room);
        Ok((enc, ciphertext))
    }

    /// Set up a sealer context for the receiver public key `pub_key` with application supplied `info`.
    ///
    /// Returns both an encapsulated ciphertext and a sealer context that can be used to seal
    /// messages to the recipient. RFC 9180 refers to `pub_key` as `pkR`.
    fn setup_sealer(
        &self,
        info: &[u8],
        pub_key: &[u8],
        room: &mut CryptoRoom,
        random: &mut dyn crate::crypto::SecureRandom,
    ) -> Result<(EncapsulatedSecret, CryptoBox<dyn HpkeSealer + 'static>), Error>;

    /// Open the provided `ciphertext` using the encapsulated secret `enc`, with application
    /// supplied `info`, and additional data `aad`.
    ///
    /// Returns plaintext if  the `info` and `aad` match those used with [Self::seal], and
    /// decryption with `secret_key` succeeds. RFC 9180 refers to `secret_key` as `skR`.
    fn open(
        &self,
        enc: &EncapsulatedSecret,
        info: &[u8],
        aad: &[u8],
        ciphertext: &[u8],
        secret_key: &HpkePrivateKey,
    ) -> Result<Vec<u8>, Error>;

    /// Set up an opener context for the secret key `secret_key` with application supplied `info`.
    ///
    /// Returns an opener context that can be used to open sealed messages encrypted to the
    /// public key corresponding to `secret_key`. RFC 9180 refers to `secret_key` as `skR`.
    fn setup_opener(
        &self,
        enc: &EncapsulatedSecret,
        info: &[u8],
        secret_key: &HpkePrivateKey,
    ) -> Result<Box<dyn HpkeOpener + 'static>, Error>;

    /// Generate a new public key and private key pair compatible with this HPKE instance.
    ///
    /// Key pairs should be encoded as raw big endian fixed length integers sized based
    /// on the suite's DH KEM algorithm.
    fn generate_key_pair(&self) -> Result<(HpkePublicKey, HpkePrivateKey), Error>;

    /// Return whether the HPKE instance is FIPS compatible.
    fn fips(&self) -> bool {
        false
    }

    /// Return the [HpkeSuite] that this HPKE instance supports.
    fn suite(&self) -> HpkeSuite;
}

/// An HPKE sealer context.
///
/// This is a stateful object that can be used to seal messages for receipt by
/// a receiver.
pub trait HpkeSealer: Debug + Send + Sync + 'static {
    /// Seal the provided `plaintext` with additional data `aad`, returning
    /// ciphertext.
    /// The provider must admit output and scratch from `room` before doing
    /// any work, including failure paths. Returned errors must not retain
    /// unpaid storage.
    fn seal(
        &mut self,
        aad: &[u8],
        plaintext: &[u8],
        room: &mut CryptoRoom,
    ) -> Result<CryptoBytes, Error>;

    /// A copy of this context for a fork of the connection that holds it: it
    /// seals the messages this one would seal next, as this one would.
    fn fork(&self) -> Box<dyn HpkeSealer>;
}

/// An HPKE opener context.
///
/// This is a stateful object that can be used to open sealed messages sealed
/// by a sender.
pub trait HpkeOpener: Debug + Send + Sync + 'static {
    /// Open the provided `ciphertext` with additional data `aad`, returning plaintext.
    fn open(&mut self, aad: &[u8], ciphertext: &[u8]) -> Result<Vec<u8>, Error>;
}

/// An HPKE public key.
#[derive(Clone, Debug)]
pub struct HpkePublicKey(pub Vec<u8>);

/// An HPKE private key.
pub struct HpkePrivateKey(Vec<u8>);

impl HpkePrivateKey {
    /// Return the private key bytes.
    pub fn secret_bytes(&self) -> &[u8] {
        self.0.as_slice()
    }
}

impl From<Vec<u8>> for HpkePrivateKey {
    fn from(bytes: Vec<u8>) -> Self {
        Self(bytes)
    }
}

impl Drop for HpkePrivateKey {
    fn drop(&mut self) {
        self.0.zeroize();
    }
}

/// An HPKE key pair, made of a matching public and private key.
pub struct HpkeKeyPair {
    /// A HPKE public key.
    pub public_key: HpkePublicKey,
    /// A HPKE private key.
    pub private_key: HpkePrivateKey,
}

/// An encapsulated secret returned from setting up a sender or receiver context.
#[derive(fictionet_buf::Fork)]
pub struct EncapsulatedSecret(pub CryptoBytes);

impl Debug for EncapsulatedSecret {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_tuple("EncapsulatedSecret")
            .field(&&*self.0)
            .finish()
    }
}

// No production HPKE arithmetic implementation is provided by this fork.
// This fixture exercises the real paid provider interface and default seal
// operation, without claiming a proof of cryptographic arithmetic.
#[cfg(any(test, kani))]
mod admission_fixture {
    use super::*;
    use core::sync::atomic::{AtomicUsize, Ordering};

    pub(super) static STARTS: AtomicUsize = AtomicUsize::new(0);
    pub(super) static SEALS: AtomicUsize = AtomicUsize::new(0);
    pub(super) const ENCAPSULATED: usize = 4;
    pub(super) const TAG: usize = 16;

    #[derive(Debug)]
    pub(super) struct Provider;

    #[derive(Debug)]
    pub(super) struct UnusedRandom;

    impl crate::crypto::SecureRandom for UnusedRandom {
        fn fill(&mut self, _: &mut [u8]) -> Result<(), crate::rand::GetRandomFailed> {
            panic!("The HPKE fixture does not use randomness")
        }

        fn fork(&self) -> Box<dyn crate::crypto::SecureRandom> {
            Box::new(Self)
        }
    }

    #[derive(Debug)]
    pub(super) struct Sealer([u8; 8]);

    impl Hpke for Provider {
        fn encapsulated_secret_len(&self) -> usize {
            ENCAPSULATED
        }
        fn setup_size(&self, _: usize, _: usize) -> Result<usize, Error> {
            Ok(size_of::<Sealer>() + ENCAPSULATED)
        }
        fn seal_size(&self, _: usize, plaintext: usize) -> Result<usize, Error> {
            plaintext.checked_add(TAG).ok_or(Error::InvalidCryptoBudget)
        }
        fn setup_sealer(
            &self,
            _: &[u8],
            _: &[u8],
            room: &mut CryptoRoom,
            _random: &mut dyn crate::crypto::SecureRandom,
        ) -> Result<(EncapsulatedSecret, CryptoBox<dyn HpkeSealer>), Error> {
            let context = room.boxed::<Sealer>()?;
            let enc = room.bytes(ENCAPSULATED)?;
            STARTS.fetch_add(1, Ordering::Relaxed);
            Ok((
                EncapsulatedSecret(enc.zeroed()),
                context.build(Sealer([0x5a; 8])).erase::<dyn HpkeSealer>(),
            ))
        }
        fn open(
            &self,
            _: &EncapsulatedSecret,
            _: &[u8],
            _: &[u8],
            _: &[u8],
            _: &HpkePrivateKey,
        ) -> Result<Vec<u8>, Error> {
            Err(Error::InvalidCryptoBudget)
        }
        fn setup_opener(
            &self,
            _: &EncapsulatedSecret,
            _: &[u8],
            _: &HpkePrivateKey,
        ) -> Result<Box<dyn HpkeOpener>, Error> {
            Err(Error::InvalidCryptoBudget)
        }
        fn generate_key_pair(&self) -> Result<(HpkePublicKey, HpkePrivateKey), Error> {
            Err(Error::InvalidCryptoBudget)
        }
        fn suite(&self) -> HpkeSuite {
            HpkeSuite {
                kem: HpkeKem::DHKEM_P256_HKDF_SHA256,
                sym: HpkeSymmetricCipherSuite {
                    kdf_id: crate::msgs::enums::HpkeKdf::HKDF_SHA256,
                    aead_id: crate::msgs::enums::HpkeAead::AES_128_GCM,
                },
            }
        }
    }

    impl HpkeSealer for Sealer {
        fn fork(&self) -> Box<dyn HpkeSealer> {
            Box::new(Self(self.0))
        }

        fn seal(
            &mut self,
            aad: &[u8],
            plaintext: &[u8],
            room: &mut CryptoRoom,
        ) -> Result<CryptoBytes, Error> {
            SEALS.fetch_add(1, Ordering::Relaxed);
            if aad.first() == Some(&255) {
                return Err(Error::InvalidCryptoBudget);
            }
            let mut output = room
                .bytes(Provider.seal_size(aad.len(), plaintext.len())?)?
                .zeroed();
            for (index, byte) in plaintext.iter().enumerate() {
                output[index] = *byte ^ self.0[index % self.0.len()];
            }
            output[plaintext.len()..].fill(self.0[0]);
            Ok(output)
        }
    }
}

#[cfg(kani)]
#[path = "../../../verification/tls/kani/hpke.rs"]
mod proofs;

#[cfg(all(test, feature = "std"))]
mod costs {
    use super::admission_fixture::*;
    use super::*;
    use crate::budget::costs::cost::{Charged, Costs, Linear};
    use crate::budget::{testing::Limit, BudgetHandle};
    use core::sync::atomic::Ordering;

    #[test]
    fn standalone_hpke_outputs_outlive_the_admitted_context() {
        // This is the standalone provider byte-vector boundary, not the
        // smaller payload which fits inside an enclosing TLS ClientHello.
        for plaintext_len in [0, 32, usize::from(u16::MAX) - TAG] {
            let plaintext = alloc::vec![0x31; plaintext_len];
            let required =
                Provider.setup_size(0, 0).unwrap() + Provider.seal_size(0, plaintext_len).unwrap();
            let limit = Limit::new(required);
            let mut costs = Costs::new("standalone HPKE provider ownership");
            STARTS.store(0, Ordering::Relaxed);
            SEALS.store(0, Ordering::Relaxed);
            costs.step(
                plaintext_len,
                0,
                Linear {
                    num: 0,
                    den: 1,
                    fixed: 0,
                },
                || {
                    let mut room = CryptoRoom::new(Some(BudgetHandle::from_shared(limit.clone())));
                    assert!(room.reserve(required - 1));
                    assert!(matches!(
                        Provider.seal(&[], &[], &plaintext, &[], &mut room, &mut UnusedRandom),
                        Err(Error::InvalidCryptoBudget)
                    ));
                    assert_eq!(STARTS.load(Ordering::Relaxed), 0);
                    assert_eq!(SEALS.load(Ordering::Relaxed), 0);
                    Charged::new((), 0)
                },
            );
            let outputs = costs.step(
                plaintext_len,
                0,
                Linear {
                    num: 1,
                    den: 1,
                    fixed: size_of::<Sealer>() + ENCAPSULATED + TAG,
                },
                || {
                    let mut room = CryptoRoom::new(Some(BudgetHandle::from_shared(limit.clone())));
                    assert!(room.reserve(required));
                    let outputs = Provider
                        .seal(&[], &[], &plaintext, &[], &mut room, &mut UnusedRandom)
                        .unwrap();
                    drop(room);
                    assert_eq!(limit.used(), ENCAPSULATED + plaintext_len + TAG);
                    assert_eq!(outputs.1.len(), plaintext_len + TAG);
                    Charged::new(outputs, required)
                },
            );
            assert_eq!(costs.live(), ENCAPSULATED + plaintext_len + TAG);
            costs.step(
                0,
                limit.used(),
                Linear {
                    num: 0,
                    den: 1,
                    fixed: 0,
                },
                || {
                    drop(outputs);
                    assert_eq!(limit.used(), 0);
                    Charged::new((), 0)
                },
            );
            assert_eq!(costs.live(), 0);
            costs.print();
        }
    }
}
