use alloc::vec::Vec;
use core::fmt::Debug;

use pki_types::{AlgorithmIdentifier, CertificateDer, PrivateKeyDer, SubjectPublicKeyInfoDer};

use super::CryptoProvider;
use crate::budget::crypto::{CryptoBox, CryptoBytes, CryptoRoom};
use crate::client::ResolvesClientCert;
use crate::enums::{SignatureAlgorithm, SignatureScheme};
use crate::error::{Error, InconsistentKeys};
use crate::server::{ClientHello, ParsedCertificate, ResolvesServerCert};
use crate::sync::Arc;
use crate::x509;

/// An abstract signing key.
///
/// This interface is used by rustls to use a private signing key
/// for authentication.  This includes server and client authentication.
///
/// Objects of this type are always used within Rustls as
/// `Arc<dyn SigningKey>`. There are no concrete public structs in Rustls
/// that implement this trait.
///
/// There are two main ways to get a signing key:
///
///  - [`KeyProvider::load_private_key()`], or
///  - some other method outside of the `KeyProvider` extension trait,
///    for instance:
///    - [`crypto::ring::sign::any_ecdsa_type()`]
///    - [`crypto::ring::sign::any_eddsa_type()`]
///    - [`crypto::ring::sign::any_supported_type()`]
///
/// The `KeyProvider` method `load_private_key()` is called under the hood by
/// [`ConfigBuilder::with_single_cert()`],
/// [`ConfigBuilder::with_client_auth_cert()`], and
/// [`ConfigBuilder::with_single_cert_with_ocsp()`].
///
/// A signing key created outside of the `KeyProvider` extension trait can be used
/// to create a [`CertifiedKey`], which in turn can be used to create a
/// [`ResolvesServerCertUsingSni`]. Alternately, a `CertifiedKey` can be returned from a
/// custom implementation of the [`ResolvesServerCert`] or [`ResolvesClientCert`] traits.
///
/// [`KeyProvider::load_private_key()`]: crate::crypto::KeyProvider::load_private_key
/// [`ConfigBuilder::with_single_cert()`]: crate::ConfigBuilder::with_single_cert
/// [`ConfigBuilder::with_single_cert_with_ocsp()`]: crate::ConfigBuilder::with_single_cert_with_ocsp
/// [`ConfigBuilder::with_client_auth_cert()`]: crate::ConfigBuilder::with_client_auth_cert
/// [`crypto::ring::sign::any_ecdsa_type()`]: crate::crypto::ring::sign::any_ecdsa_type
/// [`crypto::ring::sign::any_eddsa_type()`]: crate::crypto::ring::sign::any_eddsa_type
/// [`crypto::ring::sign::any_supported_type()`]: crate::crypto::ring::sign::any_supported_type
/// [`ResolvesServerCertUsingSni`]: crate::server::ResolvesServerCertUsingSni
/// [`ResolvesServerCert`]: crate::server::ResolvesServerCert
/// [`ResolvesClientCert`]: crate::client::ResolvesClientCert
pub trait SigningKey: Debug + Send + Sync {
    /// Choose a `SignatureScheme` from those offered.
    ///
    /// Expresses the choice by returning something that implements `Signer`,
    /// using the chosen scheme.
    ///
    /// Admit concrete storage from `room` before allocating or erasing its
    /// type. The returned signer must retain its storage payment until free.
    /// Errors must not retain unpaid heap.
    fn choose_scheme(
        &self,
        offered: &[SignatureScheme],
        room: &mut CryptoRoom,
    ) -> Result<Option<CryptoBox<dyn Signer>>, Error>;

    /// Storage needed for the concrete signer, its largest supported output,
    /// and simultaneously live signing scratch. Admit this before consuming
    /// a handshake message or invoking the provider.
    ///
    /// This query must not allocate, including on error. Its returned bound
    /// must remain valid through the ensuing `choose_scheme` and `sign` calls.
    fn signing_size(&self) -> Result<usize, Error>;

    /// Get the RFC 5280-compliant SubjectPublicKeyInfo (SPKI) of this [`SigningKey`] if available.
    fn public_key(&self) -> Option<SubjectPublicKeyInfoDer<'_>> {
        // Opt-out by default
        None
    }

    /// What kind of key we have.
    fn algorithm(&self) -> SignatureAlgorithm;
}

/// A thing that can sign a message.
pub trait Signer: Debug + Send + Sync {
    /// Signs `message` using the selected scheme.
    ///
    /// `message` is not hashed; the implementer must hash it using the hash function
    /// implicit in [`Self::scheme()`].
    ///
    /// The returned signature format is also defined by [`Self::scheme()`].
    ///
    /// Admit concrete scratch and output storage from `room` before allocating.
    /// Keep scratch paid until it is freed, and retain the output payment on
    /// the returned signature until that storage is freed. Errors must not
    /// retain unpaid heap.
    ///
    /// A scheme that needs randomness, such as an RSA-PSS salt, draws it
    /// from `random`, the run's stream.
    fn sign(
        &self,
        message: &[u8],
        room: &mut CryptoRoom,
        random: &mut dyn crate::crypto::SecureRandom,
    ) -> Result<CryptoBytes, Error>;

    /// Reveals which scheme will be used when you call [`Self::sign()`].
    fn scheme(&self) -> SignatureScheme;

    /// A copy of this signer for a fork of the connection that holds it.
    ///
    /// A signer is fixed once chosen: the copy signs as this one does, with
    /// the same key, which it may share. Neither holds a random source: the
    /// stream comes with each call to [`Self::sign()`].
    fn fork(&self) -> alloc::boxed::Box<dyn Signer>;
}

/// Server certificate resolver which always resolves to the same certificate and key.
///
/// For use with [`ConfigBuilder::with_cert_resolver()`].
///
/// [`ConfigBuilder::with_cert_resolver()`]: crate::ConfigBuilder::with_cert_resolver
#[derive(Debug)]
pub struct SingleCertAndKey(Arc<CertifiedKey>);

impl From<CertifiedKey> for SingleCertAndKey {
    fn from(certified_key: CertifiedKey) -> Self {
        Self(Arc::new(certified_key))
    }
}

impl From<Arc<CertifiedKey>> for SingleCertAndKey {
    fn from(certified_key: Arc<CertifiedKey>) -> Self {
        Self(certified_key)
    }
}

impl ResolvesClientCert for SingleCertAndKey {
    fn signing_size(&self) -> Result<usize, Error> {
        self.0.key.signing_size()
    }

    fn resolve(
        &self,
        _root_hint_subjects: &[crate::DistinguishedName],
        _sigschemes: &[SignatureScheme],
    ) -> Option<Arc<CertifiedKey>> {
        Some(self.0.clone())
    }

    fn has_certs(&self) -> bool {
        true
    }
}

impl ResolvesServerCert for SingleCertAndKey {
    fn signing_size(&self) -> Result<usize, Error> {
        self.0.key.signing_size()
    }

    fn resolve(&self, _client_hello: ClientHello<'_>) -> Option<Arc<CertifiedKey>> {
        Some(self.0.clone())
    }

    fn most_chain(&self) -> Option<usize> {
        Some(self.0.flight_bytes())
    }
}

/// A packaged-together certificate chain, matching `SigningKey` and
/// optional stapled OCSP response.
///
/// Note: this struct is also used to represent an [RFC 7250] raw public key,
/// when the client/server is configured to use raw public keys instead of
/// certificates.
///
/// [RFC 7250]: https://tools.ietf.org/html/rfc7250
#[derive(Clone, Debug)]
pub struct CertifiedKey {
    /// The certificate chain or raw public key.
    pub cert: Vec<CertificateDer<'static>>,

    /// The certified key.
    pub key: Arc<dyn SigningKey>,

    /// An optional OCSP response from the certificate issuer,
    /// attesting to its continued validity.
    pub ocsp: Option<Vec<u8>>,
}

impl CertifiedKey {
    /// Create a new `CertifiedKey` from a certificate chain and DER-encoded private key.
    ///
    /// Attempt to parse the private key with the given [`CryptoProvider`]'s [`KeyProvider`] and
    /// verify that it matches the public key in the first certificate of the `cert_chain`
    /// if possible.
    ///
    /// [`KeyProvider`]: crate::crypto::KeyProvider
    pub fn from_der(
        cert_chain: Vec<CertificateDer<'static>>,
        key: PrivateKeyDer<'static>,
        provider: &CryptoProvider,
    ) -> Result<Self, Error> {
        let private_key = provider.key_provider.load_private_key(key)?;

        let certified_key = Self::new(cert_chain, private_key);
        match certified_key.keys_match() {
            // Don't treat unknown consistency as an error
            Ok(()) | Err(Error::InconsistentKeys(InconsistentKeys::Unknown)) => Ok(certified_key),
            Err(err) => Err(err),
        }
    }

    /// Make a new CertifiedKey, with the given chain and key.
    ///
    /// The cert chain must not be empty. The first certificate in the chain
    /// must be the end-entity certificate.
    pub fn new(cert: Vec<CertificateDer<'static>>, key: Arc<dyn SigningKey>) -> Self {
        Self {
            cert,
            key,
            ocsp: None,
        }
    }

    /// Verify the consistency of this [`CertifiedKey`]'s public and private keys.
    /// This is done by performing a comparison of SubjectPublicKeyInfo bytes.
    pub fn keys_match(&self) -> Result<(), Error> {
        let Some(key_spki) = self.key.public_key() else {
            return Err(InconsistentKeys::Unknown.into());
        };

        let cert = ParsedCertificate::try_from(self.end_entity_cert()?)?;
        match key_spki == cert.subject_public_key_info() {
            true => Ok(()),
            false => Err(InconsistentKeys::KeyMismatch.into()),
        }
    }

    /// The end-entity certificate.
    pub fn end_entity_cert(&self) -> Result<&CertificateDer<'_>, Error> {
        self.cert.first().ok_or(Error::NoCertificatesPresented)
    }

    /// The bytes this chain and its OCSP response take in a server's
    /// flight: what [`ResolvesServerCert::most_chain`] bounds.
    pub fn flight_bytes(&self) -> usize {
        crate::budget::chain_bytes(&self.cert, self.ocsp.as_deref())
    }
}

/// Convert a public key and algorithm identifier into [`SubjectPublicKeyInfoDer`].
pub fn public_key_to_spki(
    alg_id: &AlgorithmIdentifier,
    public_key: impl AsRef<[u8]>,
) -> SubjectPublicKeyInfoDer<'static> {
    // SubjectPublicKeyInfo  ::=  SEQUENCE  {
    //    algorithm            AlgorithmIdentifier,
    //    subjectPublicKey     BIT STRING  }
    //
    // AlgorithmIdentifier  ::=  SEQUENCE  {
    //    algorithm               OBJECT IDENTIFIER,
    //    parameters              ANY DEFINED BY algorithm OPTIONAL  }
    //
    // note that the `pki_types::AlgorithmIdentifier` type is the
    // concatenation of `algorithm` and `parameters`, but misses the
    // outer `Sequence`.

    let mut spki_inner = x509::wrap_in_sequence(alg_id.as_ref());
    spki_inner.extend(&x509::wrap_in_bit_string(public_key.as_ref()));

    let spki = x509::wrap_in_sequence(&spki_inner);

    SubjectPublicKeyInfoDer::from(spki)
}

#[cfg(kani)]
mod proofs {
    use alloc::vec;
    use core::sync::atomic::{AtomicUsize, Ordering};

    use crate::budget::crypto::{CryptoRoom, SigningStorage};
    use crate::budget::{BudgetHandle, BufferBudget};
    use crate::counting::{counted_proof, measure, so_far};
    use crate::sync::Arc;
    use crate::Error;

    struct Limit {
        used: AtomicUsize,
        limit: usize,
    }

    impl BufferBudget for Limit {
        fn take(&self, bytes: usize) -> bool {
            let used = self.used.load(Ordering::Relaxed);
            if bytes > self.limit - used {
                return false;
            }
            self.used.store(used + bytes, Ordering::Relaxed);
            true
        }

        fn give_back(&self, bytes: usize) {
            let after = self.used.fetch_sub(bytes, Ordering::Relaxed) - bytes;
            assert!(so_far().live <= after);
        }
    }

    // This is the production admission and output-owner boundary. The tiny
    // callback exercises scratch lifetime; real provider scratch bounds are
    // established from dependency code and maximal-key runtime replays.
    counted_proof! {
        #[kani::unwind(6)]
        fn signing_storage_retains_scratch_until_output_is_owned() {
            let bytes: [u8; 3] = kani::any();
            let limit = Arc::new(Limit { used: AtomicUsize::new(0), limit: 8 });
            let handle = BudgetHandle::from_shared(limit.clone());
            let ((), cost) = measure(|| {
                let mut room = CryptoRoom::new(Some(handle.clone()));
                assert!(room.reserve(8));
                let output = SigningStorage::new(&mut room, 3, 5).unwrap()
                    .run(&mut room, |payment| {
                        let scratch = vec![bytes[0]; 5];
                        let mut signature = payment.zeroed();
                        signature.copy_from_slice(&bytes);
                        assert!(so_far().live <= limit.used.load(Ordering::Relaxed));
                        drop(scratch);
                        Ok(signature)
                    }).unwrap();
                room.release();
                assert_eq!(limit.used.load(Ordering::Relaxed), 3);
                assert_eq!(&*output, &bytes);
                drop(output);
                assert_eq!(limit.used.load(Ordering::Relaxed), 0);
            });
            assert_eq!(cost.peak, 8);
            assert_eq!(cost.requested, 8);
            assert_eq!(cost.live, 0);
            core::mem::forget((handle, limit));
        }
    }

    counted_proof! {
        #[kani::unwind(6)]
        fn signing_storage_failure_frees_output_before_refunding() {
            let bytes: [u8; 3] = kani::any();
            let limit = Arc::new(Limit { used: AtomicUsize::new(0), limit: 8 });
            let handle = BudgetHandle::from_shared(limit.clone());
            let ((), cost) = measure(|| {
                let mut room = CryptoRoom::new(Some(handle.clone()));
                assert!(room.reserve(8));
                let result = SigningStorage::new(&mut room, 3, 5).unwrap()
                    .run(&mut room, |payment| {
                        let scratch = vec![bytes[0]; 5];
                        let mut signature = payment.zeroed();
                        signature.copy_from_slice(&bytes);
                        assert!(so_far().live <= limit.used.load(Ordering::Relaxed));
                        drop(scratch);
                        drop(signature);
                        Err(Error::SigningFailed)
                    });
                assert!(matches!(result, Err(Error::SigningFailed)));
                room.release();
                assert_eq!(limit.used.load(Ordering::Relaxed), 0);
            });
            assert_eq!(cost.peak, 8);
            assert_eq!(cost.requested, 8);
            assert_eq!(cost.live, 0);
            core::mem::forget((handle, limit));
        }
    }

    counted_proof! {
        #[kani::unwind(6)]
        fn signing_storage_refuses_short_and_overflowing_admission() {
            let limit = Arc::new(Limit { used: AtomicUsize::new(0), limit: 7 });
            let handle = BudgetHandle::from_shared(limit.clone());
            let ((), cost) = measure(|| {
                let mut room = CryptoRoom::new(Some(handle.clone()));
                assert!(room.reserve(7));
                assert!(matches!(SigningStorage::new(&mut room, usize::MAX, 1), Err(crate::budget::crypto::InvalidCryptoBudget)));
                assert!(matches!(SigningStorage::new(&mut room, 3, 5), Err(crate::budget::crypto::InvalidCryptoBudget)));
                assert_eq!(limit.used.load(Ordering::Relaxed), 7);
                // Both refusals leave the admitted room available unchanged.
                let payment = room.bytes(7).unwrap();
                payment.recycle(&mut room);
                room.release();
                assert_eq!(limit.used.load(Ordering::Relaxed), 0);
                // Maximal admission distinguishes overflow from merely
                // asking a small room for too many bytes.
                let mut maximal = CryptoRoom::new(None);
                assert!(maximal.reserve(usize::MAX));
                assert!(matches!(SigningStorage::new(&mut maximal, usize::MAX, 1), Err(crate::budget::crypto::InvalidCryptoBudget)));
                let payment = maximal.bytes(usize::MAX).unwrap();
                payment.recycle(&mut maximal);
                maximal.release();
            });
            assert_eq!(cost.peak, 0);
            assert_eq!(cost.requested, 0);
            assert_eq!(cost.live, 0);
            core::mem::forget((handle, limit));
        }
    }

    // A provider whose own output outgrew its admission: the output is
    // refused and freed before either payment returns, and nothing it
    // allocated survives the failed operation.
    counted_proof! {
        #[kani::unwind(6)]
        fn signing_storage_frees_an_oversized_output_before_refunding() {
            let extra: usize = kani::any();
            kani::assume((1..=2).contains(&extra));
            let limit = Arc::new(Limit { used: AtomicUsize::new(0), limit: 8 });
            let handle = BudgetHandle::from_shared(limit.clone());
            let ((), cost) = measure(|| {
                let mut room = CryptoRoom::new(Some(handle.clone()));
                assert!(room.reserve(8));
                let result = SigningStorage::new(&mut room, 3, 5).unwrap()
                    .run(&mut room, |payment| {
                        let bytes = vec![0u8; 3 + extra];
                        Ok(payment.adopt(bytes)?)
                    });
                assert!(matches!(result, Err(Error::InvalidCryptoBudget)));
                assert_eq!(so_far().live, 0);
                room.release();
                assert_eq!(limit.used.load(Ordering::Relaxed), 0);
            });
            assert_eq!(cost.peak, 3 + extra);
            assert_eq!(cost.live, 0);
            core::mem::forget((handle, limit));
        }
    }

    counted_proof! {
        #[kani::unwind(6)]
        fn signing_storage_adopts_output_before_scratch_refund() {
            let len: usize = kani::any();
            kani::assume(len <= 3);
            let limit = Arc::new(Limit { used: AtomicUsize::new(0), limit: 8 });
            let handle = BudgetHandle::from_shared(limit.clone());
            let ((), cost) = measure(|| {
                let mut room = CryptoRoom::new(Some(handle.clone()));
                assert!(room.reserve(8));
                let output = SigningStorage::new(&mut room, 3, 5).unwrap()
                    .run(&mut room, |payment| {
                        let scratch = vec![0u8; 5];
                        let mut bytes = vec![0u8; 3];
                        bytes.truncate(len);
                        assert!(so_far().live <= limit.used.load(Ordering::Relaxed));
                        drop(scratch);
                        Ok(payment.adopt(bytes).unwrap())
                    }).unwrap();
                room.release();
                assert_eq!(limit.used.load(Ordering::Relaxed), 3);
                assert_eq!(output.len(), len);
                drop(output);
                assert_eq!(limit.used.load(Ordering::Relaxed), 0);
            });
            assert_eq!(cost.peak, 8);
            assert_eq!(cost.requested, 8);
            assert_eq!(cost.live, 0);
            core::mem::forget((handle, limit));
        }
    }
}
