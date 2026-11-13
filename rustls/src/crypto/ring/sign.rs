#![allow(clippy::duplicate_mod)]

use alloc::format;
use core::fmt::{self, Debug, Formatter};

use pki_types::{alg_id, PrivateKeyDer, PrivatePkcs8KeyDer, SubjectPublicKeyInfoDer};

use super::ring_like::rand::{SecureRandom, SystemRandom};
use super::ring_like::signature::{self, EcdsaKeyPair, Ed25519KeyPair, KeyPair, RsaKeyPair};
use crate::budget::crypto::{CryptoBox, CryptoBytes, CryptoRoom, SigningStorage};
use crate::crypto::signer::{public_key_to_spki, Signer, SigningKey};
use crate::enums::{SignatureAlgorithm, SignatureScheme};
use crate::error::Error;
use crate::sync::Arc;
use crate::x509::{wrap_concat_in_sequence, wrap_in_octet_string};

/// Parse `der` as any supported key encoding/type, returning
/// the first which works.
pub fn any_supported_type(der: &PrivateKeyDer<'_>) -> Result<Arc<dyn SigningKey>, Error> {
    if let Ok(rsa) = RsaSigningKey::new(der) {
        return Ok(Arc::new(rsa));
    }

    if let Ok(ecdsa) = any_ecdsa_type(der) {
        return Ok(ecdsa);
    }

    if let PrivateKeyDer::Pkcs8(pkcs8) = der {
        if let Ok(eddsa) = any_eddsa_type(pkcs8) {
            return Ok(eddsa);
        }
    }

    Err(Error::General(
        "failed to parse private key as RSA, ECDSA, or EdDSA".into(),
    ))
}

/// Parse `der` as any ECDSA key type, returning the first which works.
///
/// Both SEC1 (PEM section starting with 'BEGIN EC PRIVATE KEY') and PKCS8
/// (PEM section starting with 'BEGIN PRIVATE KEY') encodings are supported.
pub fn any_ecdsa_type(der: &PrivateKeyDer<'_>) -> Result<Arc<dyn SigningKey>, Error> {
    if let Ok(ecdsa_p256) = EcdsaSigningKey::new(
        der,
        SignatureScheme::ECDSA_NISTP256_SHA256,
        &signature::ECDSA_P256_SHA256_ASN1_SIGNING,
    ) {
        return Ok(Arc::new(ecdsa_p256));
    }

    if let Ok(ecdsa_p384) = EcdsaSigningKey::new(
        der,
        SignatureScheme::ECDSA_NISTP384_SHA384,
        &signature::ECDSA_P384_SHA384_ASN1_SIGNING,
    ) {
        return Ok(Arc::new(ecdsa_p384));
    }

    Err(Error::General(
        "failed to parse ECDSA private key as PKCS#8 or SEC1".into(),
    ))
}

/// Parse `der` as any EdDSA key type, returning the first which works.
///
/// Note that, at the time of writing, Ed25519 does not have wide support
/// in browsers.  It is also not supported by the WebPKI, because the
/// CA/Browser Forum Baseline Requirements do not support it for publicly
/// trusted certificates.
pub fn any_eddsa_type(der: &PrivatePkcs8KeyDer<'_>) -> Result<Arc<dyn SigningKey>, Error> {
    // TODO: Add support for Ed448
    Ok(Arc::new(Ed25519SigningKey::new(
        der,
        SignatureScheme::ED25519,
    )?))
}

/// A `SigningKey` for RSA-PKCS1 or RSA-PSS.
///
/// This is used by the test suite, so it must be `pub`, but it isn't part of
/// the public, stable, API.
#[doc(hidden)]
pub struct RsaSigningKey {
    key: Arc<RsaKeyPair>,
}

static ALL_RSA_SCHEMES: &[SignatureScheme] = &[
    SignatureScheme::RSA_PSS_SHA512,
    SignatureScheme::RSA_PSS_SHA384,
    SignatureScheme::RSA_PSS_SHA256,
    SignatureScheme::RSA_PKCS1_SHA512,
    SignatureScheme::RSA_PKCS1_SHA384,
    SignatureScheme::RSA_PKCS1_SHA256,
];

impl RsaSigningKey {
    /// Make a new `RsaSigningKey` from a DER encoding, in either
    /// PKCS#1 or PKCS#8 format.
    pub fn new(der: &PrivateKeyDer<'_>) -> Result<Self, Error> {
        let key_pair = match der {
            PrivateKeyDer::Pkcs1(pkcs1) => RsaKeyPair::from_der(pkcs1.secret_pkcs1_der()),
            PrivateKeyDer::Pkcs8(pkcs8) => RsaKeyPair::from_pkcs8(pkcs8.secret_pkcs8_der()),
            _ => {
                return Err(Error::General(
                    "failed to parse RSA private key as either PKCS#1 or PKCS#8".into(),
                ));
            }
        }
        .map_err(|key_rejected| {
            Error::General(format!("failed to parse RSA private key: {key_rejected}").into())
        })?;

        Ok(Self {
            key: Arc::new(key_pair),
        })
    }
}

impl SigningKey for RsaSigningKey {
    fn choose_scheme(
        &self,
        offered: &[SignatureScheme],
        room: &mut CryptoRoom,
    ) -> Result<Option<CryptoBox<dyn Signer>>, Error> {
        ALL_RSA_SCHEMES
            .iter()
            .find(|scheme| offered.contains(scheme))
            .map(|scheme| RsaSigner::new(self.key.clone(), *scheme, room))
            .transpose()
    }

    fn signing_size(&self) -> Result<usize, Error> {
        // ring keeps five full-modulus limb buffers simultaneously during
        // its fault check. Its exponentiation table is stack storage.
        self.key
            .public()
            .modulus_len()
            .checked_mul(6)
            .and_then(|bytes| bytes.checked_add(size_of::<RsaSigner>()))
            .ok_or(Error::InvalidCryptoBudget)
    }

    fn public_key(&self) -> Option<SubjectPublicKeyInfoDer<'_>> {
        Some(public_key_to_spki(
            &alg_id::RSA_ENCRYPTION,
            self.key.public_key(),
        ))
    }

    fn algorithm(&self) -> SignatureAlgorithm {
        SignatureAlgorithm::RSA
    }
}

impl Debug for RsaSigningKey {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        f.debug_struct("RsaSigningKey")
            .field("algorithm", &self.algorithm())
            .finish()
    }
}

struct RsaSigner {
    key: Arc<RsaKeyPair>,
    scheme: SignatureScheme,
    encoding: &'static dyn signature::RsaEncoding,
}

impl RsaSigner {
    fn new(
        key: Arc<RsaKeyPair>,
        scheme: SignatureScheme,
        room: &mut CryptoRoom,
    ) -> Result<CryptoBox<dyn Signer>, Error> {
        let payment = room.boxed::<Self>()?;
        let encoding: &dyn signature::RsaEncoding = match scheme {
            SignatureScheme::RSA_PKCS1_SHA256 => &signature::RSA_PKCS1_SHA256,
            SignatureScheme::RSA_PKCS1_SHA384 => &signature::RSA_PKCS1_SHA384,
            SignatureScheme::RSA_PKCS1_SHA512 => &signature::RSA_PKCS1_SHA512,
            SignatureScheme::RSA_PSS_SHA256 => &signature::RSA_PSS_SHA256,
            SignatureScheme::RSA_PSS_SHA384 => &signature::RSA_PSS_SHA384,
            SignatureScheme::RSA_PSS_SHA512 => &signature::RSA_PSS_SHA512,
            _ => unreachable!(),
        };

        Ok(payment
            .build(Self {
                key,
                scheme,
                encoding,
            })
            .erase::<dyn Signer>())
    }
}

// *ring* takes RSA-PSS salts from the operating system and leaves `random`
// unused: its random trait is closed to other sources. A provider whose
// signatures must repeat with the run, as the SDK's does, signs with its own
// RSA and draws the salt from `random`.
impl Signer for RsaSigner {
    fn sign(
        &self,
        message: &[u8],
        room: &mut CryptoRoom,
        _random: &mut dyn crate::crypto::SecureRandom,
    ) -> Result<CryptoBytes, Error> {
        let len = self.key.public().modulus_len();
        SigningStorage::new(
            room,
            len,
            len.checked_mul(5).ok_or(Error::InvalidCryptoBudget)?,
        )?
        .run(room, |payment| {
            let mut signature = payment.zeroed();
            self.key
                .sign(self.encoding, &SystemRandom::new(), message, &mut signature)
                .map_err(|_| Error::SigningFailed)?;
            Ok(signature)
        })
    }

    fn scheme(&self) -> SignatureScheme {
        self.scheme
    }

    fn fork(&self) -> alloc::boxed::Box<dyn Signer> {
        alloc::boxed::Box::new(Self {
            key: self.key.clone(),
            scheme: self.scheme,
            encoding: self.encoding,
        })
    }
}

impl Debug for RsaSigner {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        f.debug_struct("RsaSigner")
            .field("scheme", &self.scheme)
            .finish()
    }
}

/// A SigningKey that uses exactly one TLS-level SignatureScheme
/// and one ring-level signature::SigningAlgorithm.
///
/// Compare this to RsaSigningKey, which for a particular key is
/// willing to sign with several algorithms.  This is quite poor
/// cryptography practice, but is necessary because a given RSA key
/// is expected to work in TLS1.2 (PKCS#1 signatures) and TLS1.3
/// (PSS signatures) -- nobody is willing to obtain certificates for
/// different protocol versions.
///
/// Currently this is only implemented for ECDSA keys.
struct EcdsaSigningKey {
    key: Arc<EcdsaKeyPair>,
    scheme: SignatureScheme,
}

impl EcdsaSigningKey {
    /// Make a new `ECDSASigningKey` from a DER encoding in PKCS#8 or SEC1
    /// format, expecting a key usable with precisely the given signature
    /// scheme.
    fn new(
        der: &PrivateKeyDer<'_>,
        scheme: SignatureScheme,
        sigalg: &'static signature::EcdsaSigningAlgorithm,
    ) -> Result<Self, ()> {
        let rng = SystemRandom::new();
        let key_pair = match der {
            PrivateKeyDer::Sec1(sec1) => {
                Self::convert_sec1_to_pkcs8(scheme, sigalg, sec1.secret_sec1_der(), &rng)?
            }
            PrivateKeyDer::Pkcs8(pkcs8) => {
                EcdsaKeyPair::from_pkcs8(sigalg, pkcs8.secret_pkcs8_der(), &rng).map_err(|_| ())?
            }
            _ => return Err(()),
        };

        Ok(Self {
            key: Arc::new(key_pair),
            scheme,
        })
    }

    /// Convert a SEC1 encoding to PKCS8, and ask ring to parse it.  This
    /// can be removed once <https://github.com/briansmith/ring/pull/1456>
    /// (or equivalent) is landed.
    fn convert_sec1_to_pkcs8(
        scheme: SignatureScheme,
        sigalg: &'static signature::EcdsaSigningAlgorithm,
        maybe_sec1_der: &[u8],
        rng: &dyn SecureRandom,
    ) -> Result<EcdsaKeyPair, ()> {
        let pkcs8_prefix = match scheme {
            SignatureScheme::ECDSA_NISTP256_SHA256 => &PKCS8_PREFIX_ECDSA_NISTP256,
            SignatureScheme::ECDSA_NISTP384_SHA384 => &PKCS8_PREFIX_ECDSA_NISTP384,
            _ => unreachable!(), // all callers are in this file
        };

        let sec1_wrap = wrap_in_octet_string(maybe_sec1_der);
        let pkcs8 = wrap_concat_in_sequence(pkcs8_prefix, &sec1_wrap);

        EcdsaKeyPair::from_pkcs8(sigalg, &pkcs8, rng).map_err(|_| ())
    }
}

// This is (line-by-line):
// - INTEGER Version = 0
// - SEQUENCE (privateKeyAlgorithm)
//   - id-ecPublicKey OID
//   - prime256v1 OID
const PKCS8_PREFIX_ECDSA_NISTP256: &[u8] = b"\x02\x01\x00\
      \x30\x13\
      \x06\x07\x2a\x86\x48\xce\x3d\x02\x01\
      \x06\x08\x2a\x86\x48\xce\x3d\x03\x01\x07";

// This is (line-by-line):
// - INTEGER Version = 0
// - SEQUENCE (privateKeyAlgorithm)
//   - id-ecPublicKey OID
//   - secp384r1 OID
const PKCS8_PREFIX_ECDSA_NISTP384: &[u8] = b"\x02\x01\x00\
     \x30\x10\
     \x06\x07\x2a\x86\x48\xce\x3d\x02\x01\
     \x06\x05\x2b\x81\x04\x00\x22";

fn ecdsa_signature_size(scheme: SignatureScheme) -> usize {
    match scheme {
        SignatureScheme::ECDSA_NISTP256_SHA256 => 72,
        SignatureScheme::ECDSA_NISTP384_SHA384 => 104,
        _ => unreachable!(),
    }
}

impl SigningKey for EcdsaSigningKey {
    fn choose_scheme(
        &self,
        offered: &[SignatureScheme],
        room: &mut CryptoRoom,
    ) -> Result<Option<CryptoBox<dyn Signer>>, Error> {
        if !offered.contains(&self.scheme) {
            return Ok(None);
        }
        Ok(Some(
            room.boxed::<EcdsaSigner>()?
                .build(EcdsaSigner {
                    key: self.key.clone(),
                    scheme: self.scheme,
                })
                .erase::<dyn Signer>(),
        ))
    }

    fn signing_size(&self) -> Result<usize, Error> {
        Ok(size_of::<EcdsaSigner>() + ecdsa_signature_size(self.scheme))
    }

    fn public_key(&self) -> Option<SubjectPublicKeyInfoDer<'_>> {
        let id = match self.scheme {
            SignatureScheme::ECDSA_NISTP256_SHA256 => alg_id::ECDSA_P256,
            SignatureScheme::ECDSA_NISTP384_SHA384 => alg_id::ECDSA_P384,
            _ => unreachable!(),
        };

        Some(public_key_to_spki(&id, self.key.public_key()))
    }

    fn algorithm(&self) -> SignatureAlgorithm {
        self.scheme
            .algorithm()
            .unwrap_or(SignatureAlgorithm::Unknown(0))
    }
}

impl Debug for EcdsaSigningKey {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        f.debug_struct("EcdsaSigningKey")
            .field("algorithm", &self.algorithm())
            .finish()
    }
}

struct EcdsaSigner {
    key: Arc<EcdsaKeyPair>,
    scheme: SignatureScheme,
}

// *ring* mixes randomness from the operating system into its ECDSA nonces,
// for the reason given at `RsaSigner`.
impl Signer for EcdsaSigner {
    fn sign(
        &self,
        message: &[u8],
        room: &mut CryptoRoom,
        _random: &mut dyn crate::crypto::SecureRandom,
    ) -> Result<CryptoBytes, Error> {
        SigningStorage::new(room, ecdsa_signature_size(self.scheme), 0)?.run(room, |payment| {
            let signature = self
                .key
                .sign(&SystemRandom::new(), message)
                .map_err(|_| Error::SigningFailed)?;
            let bytes = signature.as_ref();
            let mut output = payment.zeroed();
            output[..bytes.len()].copy_from_slice(bytes);
            output.truncate(bytes.len());
            Ok(output)
        })
    }

    fn scheme(&self) -> SignatureScheme {
        self.scheme
    }

    fn fork(&self) -> alloc::boxed::Box<dyn Signer> {
        alloc::boxed::Box::new(Self {
            key: self.key.clone(),
            scheme: self.scheme,
        })
    }
}

impl Debug for EcdsaSigner {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        f.debug_struct("EcdsaSigner")
            .field("scheme", &self.scheme)
            .finish()
    }
}

/// A SigningKey that uses exactly one TLS-level SignatureScheme
/// and one ring-level signature::SigningAlgorithm.
///
/// Compare this to RsaSigningKey, which for a particular key is
/// willing to sign with several algorithms.  This is quite poor
/// cryptography practice, but is necessary because a given RSA key
/// is expected to work in TLS1.2 (PKCS#1 signatures) and TLS1.3
/// (PSS signatures) -- nobody is willing to obtain certificates for
/// different protocol versions.
///
/// Currently this is only implemented for Ed25519 keys.
struct Ed25519SigningKey {
    key: Arc<Ed25519KeyPair>,
    scheme: SignatureScheme,
}

impl Ed25519SigningKey {
    /// Make a new `Ed25519SigningKey` from a DER encoding in PKCS#8 format,
    /// expecting a key usable with precisely the given signature scheme.
    fn new(der: &PrivatePkcs8KeyDer<'_>, scheme: SignatureScheme) -> Result<Self, Error> {
        match Ed25519KeyPair::from_pkcs8_maybe_unchecked(der.secret_pkcs8_der()) {
            Ok(key_pair) => Ok(Self {
                key: Arc::new(key_pair),
                scheme,
            }),
            Err(e) => Err(Error::General(
                format!("failed to parse Ed25519 private key: {e}").into(),
            )),
        }
    }
}

impl SigningKey for Ed25519SigningKey {
    fn choose_scheme(
        &self,
        offered: &[SignatureScheme],
        room: &mut CryptoRoom,
    ) -> Result<Option<CryptoBox<dyn Signer>>, Error> {
        if !offered.contains(&self.scheme) {
            return Ok(None);
        }
        Ok(Some(
            room.boxed::<Ed25519Signer>()?
                .build(Ed25519Signer {
                    key: self.key.clone(),
                    scheme: self.scheme,
                })
                .erase::<dyn Signer>(),
        ))
    }

    fn signing_size(&self) -> Result<usize, Error> {
        Ok(size_of::<Ed25519Signer>() + 64)
    }

    fn public_key(&self) -> Option<SubjectPublicKeyInfoDer<'_>> {
        Some(public_key_to_spki(&alg_id::ED25519, self.key.public_key()))
    }

    fn algorithm(&self) -> SignatureAlgorithm {
        self.scheme
            .algorithm()
            .unwrap_or(SignatureAlgorithm::Unknown(0))
    }
}

impl Debug for Ed25519SigningKey {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        f.debug_struct("Ed25519SigningKey")
            .field("algorithm", &self.algorithm())
            .finish()
    }
}

struct Ed25519Signer {
    key: Arc<Ed25519KeyPair>,
    scheme: SignatureScheme,
}

impl Signer for Ed25519Signer {
    fn sign(
        &self,
        message: &[u8],
        room: &mut CryptoRoom,
        _random: &mut dyn crate::crypto::SecureRandom,
    ) -> Result<CryptoBytes, Error> {
        SigningStorage::new(room, 64, 0)?.run(room, |payment| {
            let signature = self.key.sign(message);
            let bytes = signature.as_ref();
            let mut output = payment.zeroed();
            output[..bytes.len()].copy_from_slice(bytes);
            output.truncate(bytes.len());
            Ok(output)
        })
    }

    fn scheme(&self) -> SignatureScheme {
        self.scheme
    }

    fn fork(&self) -> alloc::boxed::Box<dyn Signer> {
        alloc::boxed::Box::new(Self {
            key: self.key.clone(),
            scheme: self.scheme,
        })
    }
}

impl Debug for Ed25519Signer {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        f.debug_struct("Ed25519Signer")
            .field("scheme", &self.scheme)
            .finish()
    }
}

#[cfg(test)]
mod tests {
    use alloc::format;

    use pki_types::{PrivatePkcs1KeyDer, PrivateSec1KeyDer};

    use super::*;

    pub(super) fn room(key: &dyn SigningKey) -> CryptoRoom {
        let mut room = CryptoRoom::new(None);
        assert!(room.reserve(key.signing_size().unwrap()));
        room
    }

    #[test]
    fn signatures_costed_at_supported_key_limits() {
        use crate::budget::costs::cost::{Charged, Costs, Linear};
        use crate::budget::testing::Limit;
        use crate::budget::BudgetHandle;

        struct SigningFixture {
            der: &'static [u8],
            schemes: &'static [SignatureScheme],
            output: usize,
            layout: usize,
            request_numerator: usize,
        }
        let keys = [
            SigningFixture {
                der: include_bytes!("../../testdata/rsa2048key.pkcs8.der"),
                schemes: ALL_RSA_SCHEMES,
                output: 256,
                layout: size_of::<RsaSigner>(),
                request_numerator: 7,
            },
            SigningFixture {
                der: include_bytes!("../../testdata/rsa4096key.pkcs8.der"),
                schemes: ALL_RSA_SCHEMES,
                output: 512,
                layout: size_of::<RsaSigner>(),
                request_numerator: 7,
            },
            SigningFixture {
                der: include_bytes!("../../testdata/nistp256key.pkcs8.der"),
                schemes: &[SignatureScheme::ECDSA_NISTP256_SHA256],
                output: 72,
                layout: size_of::<EcdsaSigner>(),
                request_numerator: 0,
            },
            SigningFixture {
                der: include_bytes!("../../testdata/nistp384key.pkcs8.der"),
                schemes: &[SignatureScheme::ECDSA_NISTP384_SHA384],
                output: 104,
                layout: size_of::<EcdsaSigner>(),
                request_numerator: 0,
            },
            SigningFixture {
                der: include_bytes!("../../testdata/eddsakey.der"),
                schemes: &[SignatureScheme::ED25519],
                output: 64,
                layout: size_of::<Ed25519Signer>(),
                request_numerator: 0,
            },
        ];
        for SigningFixture {
            der,
            schemes,
            output,
            layout,
            request_numerator,
        } in keys
        {
            let key = any_supported_type(&PrivateKeyDer::Pkcs8(der.into())).unwrap();
            let spki = key.public_key().unwrap();
            let public = webpki::RawPublicKeyEntity::try_from(&spki).unwrap();
            let size = key.signing_size().unwrap();
            for &scheme in schemes {
                let limit = Limit::new(size - 1);
                let mut costs = Costs::new(format!("ring signing {scheme:?} output {output}"));
                costs.step(
                    0,
                    0,
                    Linear {
                        num: 0,
                        den: 1,
                        fixed: 0,
                    },
                    || {
                        let mut room =
                            CryptoRoom::new(Some(BudgetHandle::from_shared(limit.clone())));
                        assert!(!room.reserve(size));
                        assert_eq!(limit.used(), 0);
                        assert_eq!(
                            key.choose_scheme(&[scheme], &mut room).err(),
                            Some(Error::InvalidCryptoBudget)
                        );
                        Charged::new((), 0)
                    },
                );
                limit.set_limit(size);
                // ring's RSA path requests at most nineteen half-modulus
                // buffers including output. Twelve halves and the concrete
                // box are already included in the newly admitted charge.
                // ECDSA and Ed25519 only allocate
                // their concrete signer and the admitted output buffer.
                let (signature, signer) = costs.step(
                    output,
                    0,
                    Linear {
                        num: request_numerator,
                        den: 2,
                        fixed: 0,
                    },
                    || {
                        let mut room =
                            CryptoRoom::new(Some(BudgetHandle::from_shared(limit.clone())));
                        assert!(room.reserve(size));
                        let signer = key.choose_scheme(&[scheme], &mut room).unwrap().unwrap();
                        let one_short = room.bytes(1).unwrap();
                        assert_eq!(
                            signer
                                .sign(
                                    b"TLS certificate signature",
                                    &mut room,
                                    &mut super::super::Ring
                                )
                                .err(),
                            Some(Error::InvalidCryptoBudget)
                        );
                        one_short.recycle(&mut room);
                        let signature = signer
                            .sign(
                                b"TLS certificate signature",
                                &mut room,
                                &mut super::super::Ring,
                            )
                            .unwrap();
                        assert!(!signature.is_empty());
                        room.release();
                        assert_eq!(limit.used(), layout + output);
                        Charged::new((signature, signer), size)
                    },
                );
                // Verification is outside the signing measurement and uses
                // the real public key and algorithm for every replay.
                let algorithms = super::super::SUPPORTED_SIG_ALGS
                    .mapping
                    .iter()
                    .find(|(candidate, _)| *candidate == scheme)
                    .unwrap()
                    .1;
                assert!(algorithms.iter().any(|algorithm| public
                    .verify_signature(*algorithm, b"TLS certificate signature", &signature)
                    .is_ok()));
                costs.step(
                    0,
                    limit.used(),
                    Linear {
                        num: 0,
                        den: 1,
                        fixed: 0,
                    },
                    || {
                        drop(signer);
                        assert_eq!(limit.used(), output);
                        drop(signature);
                        assert_eq!(limit.used(), 0);
                        Charged::new((), 0)
                    },
                );
                costs.print();
            }
        }
    }

    #[test]
    fn can_load_ecdsa_nistp256_pkcs8() {
        let key =
            PrivatePkcs8KeyDer::from(&include_bytes!("../../testdata/nistp256key.pkcs8.der")[..]);
        assert!(any_eddsa_type(&key).is_err());
        let key = PrivateKeyDer::Pkcs8(key);
        assert!(any_supported_type(&key).is_ok());
        assert!(any_ecdsa_type(&key).is_ok());
    }

    #[test]
    fn can_load_ecdsa_nistp256_sec1() {
        let key = PrivateKeyDer::Sec1(PrivateSec1KeyDer::from(
            &include_bytes!("../../testdata/nistp256key.der")[..],
        ));
        assert!(any_supported_type(&key).is_ok());
        assert!(any_ecdsa_type(&key).is_ok());
    }

    #[test]
    fn can_sign_ecdsa_nistp256() {
        let key = PrivateKeyDer::Sec1(PrivateSec1KeyDer::from(
            &include_bytes!("../../testdata/nistp256key.der")[..],
        ));

        let k = any_supported_type(&key).unwrap();
        assert_eq!(format!("{k:?}"), "EcdsaSigningKey { algorithm: ECDSA }");
        assert_eq!(k.algorithm(), SignatureAlgorithm::ECDSA);

        assert!(k
            .choose_scheme(&[SignatureScheme::RSA_PKCS1_SHA256], &mut room(&*k))
            .unwrap()
            .is_none());
        assert!(k
            .choose_scheme(&[SignatureScheme::ECDSA_NISTP384_SHA384], &mut room(&*k))
            .unwrap()
            .is_none());
        let s = k
            .choose_scheme(&[SignatureScheme::ECDSA_NISTP256_SHA256], &mut room(&*k))
            .unwrap()
            .unwrap();
        assert_eq!(
            format!("{:?}", &*s),
            "EcdsaSigner { scheme: ECDSA_NISTP256_SHA256 }"
        );
        assert_eq!(s.scheme(), SignatureScheme::ECDSA_NISTP256_SHA256);
        // nb. signature is variable length and asn.1-encoded
        assert!(s
            .sign(b"hello", &mut room(&*k), &mut super::super::Ring)
            .unwrap()
            .starts_with(&[0x30]));
    }

    #[test]
    fn can_load_ecdsa_nistp384_pkcs8() {
        let key =
            PrivatePkcs8KeyDer::from(&include_bytes!("../../testdata/nistp384key.pkcs8.der")[..]);
        assert!(any_eddsa_type(&key).is_err());
        let key = PrivateKeyDer::Pkcs8(key);
        assert!(any_supported_type(&key).is_ok());
        assert!(any_ecdsa_type(&key).is_ok());
    }

    #[test]
    fn can_load_ecdsa_nistp384_sec1() {
        let key = PrivateKeyDer::Sec1(PrivateSec1KeyDer::from(
            &include_bytes!("../../testdata/nistp384key.der")[..],
        ));
        assert!(any_supported_type(&key).is_ok());
        assert!(any_ecdsa_type(&key).is_ok());
    }

    #[test]
    fn can_sign_ecdsa_nistp384() {
        let key = PrivateKeyDer::Sec1(PrivateSec1KeyDer::from(
            &include_bytes!("../../testdata/nistp384key.der")[..],
        ));

        let k = any_supported_type(&key).unwrap();
        assert_eq!(format!("{k:?}"), "EcdsaSigningKey { algorithm: ECDSA }");
        assert_eq!(k.algorithm(), SignatureAlgorithm::ECDSA);

        assert!(k
            .choose_scheme(&[SignatureScheme::RSA_PKCS1_SHA256], &mut room(&*k))
            .unwrap()
            .is_none());
        assert!(k
            .choose_scheme(&[SignatureScheme::ECDSA_NISTP256_SHA256], &mut room(&*k))
            .unwrap()
            .is_none());
        let s = k
            .choose_scheme(&[SignatureScheme::ECDSA_NISTP384_SHA384], &mut room(&*k))
            .unwrap()
            .unwrap();
        assert_eq!(
            format!("{:?}", &*s),
            "EcdsaSigner { scheme: ECDSA_NISTP384_SHA384 }"
        );
        assert_eq!(s.scheme(), SignatureScheme::ECDSA_NISTP384_SHA384);
        // nb. signature is variable length and asn.1-encoded
        assert!(s
            .sign(b"hello", &mut room(&*k), &mut super::super::Ring)
            .unwrap()
            .starts_with(&[0x30]));
    }

    #[test]
    fn can_load_eddsa_pkcs8() {
        let key = PrivatePkcs8KeyDer::from(&include_bytes!("../../testdata/eddsakey.der")[..]);
        assert!(any_eddsa_type(&key).is_ok());
        let key = PrivateKeyDer::Pkcs8(key);
        assert!(any_supported_type(&key).is_ok());
        assert!(any_ecdsa_type(&key).is_err());
    }

    #[test]
    fn can_sign_eddsa() {
        let key = PrivatePkcs8KeyDer::from(&include_bytes!("../../testdata/eddsakey.der")[..]);

        let k = any_eddsa_type(&key).unwrap();
        assert_eq!(format!("{k:?}"), "Ed25519SigningKey { algorithm: ED25519 }");
        assert_eq!(k.algorithm(), SignatureAlgorithm::ED25519);

        assert!(k
            .choose_scheme(&[SignatureScheme::RSA_PKCS1_SHA256], &mut room(&*k))
            .unwrap()
            .is_none());
        assert!(k
            .choose_scheme(&[SignatureScheme::ECDSA_NISTP256_SHA256], &mut room(&*k))
            .unwrap()
            .is_none());
        let s = k
            .choose_scheme(&[SignatureScheme::ED25519], &mut room(&*k))
            .unwrap()
            .unwrap();
        assert_eq!(format!("{:?}", &*s), "Ed25519Signer { scheme: ED25519 }");
        assert_eq!(s.scheme(), SignatureScheme::ED25519);
        assert_eq!(
            s.sign(b"hello", &mut room(&*k), &mut super::super::Ring)
                .unwrap()
                .len(),
            64
        );
    }

    #[test]
    fn can_load_rsa2048_pkcs8() {
        let key =
            PrivatePkcs8KeyDer::from(&include_bytes!("../../testdata/rsa2048key.pkcs8.der")[..]);
        assert!(any_eddsa_type(&key).is_err());
        let key = PrivateKeyDer::Pkcs8(key);
        assert!(any_supported_type(&key).is_ok());
        assert!(any_ecdsa_type(&key).is_err());
    }

    #[test]
    fn can_load_rsa2048_pkcs1() {
        let key = PrivateKeyDer::Pkcs1(PrivatePkcs1KeyDer::from(
            &include_bytes!("../../testdata/rsa2048key.pkcs1.der")[..],
        ));
        assert!(any_supported_type(&key).is_ok());
        assert!(any_ecdsa_type(&key).is_err());
    }

    #[test]
    fn can_sign_rsa2048() {
        let key = PrivateKeyDer::Pkcs8(PrivatePkcs8KeyDer::from(
            &include_bytes!("../../testdata/rsa2048key.pkcs8.der")[..],
        ));

        let k = any_supported_type(&key).unwrap();
        assert_eq!(format!("{k:?}"), "RsaSigningKey { algorithm: RSA }");
        assert_eq!(k.algorithm(), SignatureAlgorithm::RSA);

        assert!(k
            .choose_scheme(&[SignatureScheme::ECDSA_NISTP256_SHA256], &mut room(&*k))
            .unwrap()
            .is_none());
        assert!(k
            .choose_scheme(&[SignatureScheme::ED25519], &mut room(&*k))
            .unwrap()
            .is_none());

        let s = k
            .choose_scheme(&[SignatureScheme::RSA_PSS_SHA256], &mut room(&*k))
            .unwrap()
            .unwrap();
        assert_eq!(format!("{:?}", &*s), "RsaSigner { scheme: RSA_PSS_SHA256 }");
        assert_eq!(s.scheme(), SignatureScheme::RSA_PSS_SHA256);
        assert_eq!(
            s.sign(b"hello", &mut room(&*k), &mut super::super::Ring)
                .unwrap()
                .len(),
            256
        );

        for scheme in &[
            SignatureScheme::RSA_PKCS1_SHA256,
            SignatureScheme::RSA_PKCS1_SHA384,
            SignatureScheme::RSA_PKCS1_SHA512,
            SignatureScheme::RSA_PSS_SHA256,
            SignatureScheme::RSA_PSS_SHA384,
            SignatureScheme::RSA_PSS_SHA512,
        ] {
            k.choose_scheme(&[*scheme], &mut room(&*k))
                .unwrap()
                .unwrap();
        }
    }

    #[test]
    fn cannot_load_invalid_pkcs8_encoding() {
        let key = PrivateKeyDer::Pkcs8(PrivatePkcs8KeyDer::from(&b"invalid"[..]));
        assert_eq!(
            any_supported_type(&key).err(),
            Some(Error::General(
                "failed to parse private key as RSA, ECDSA, or EdDSA".into()
            ))
        );
        assert_eq!(
            any_ecdsa_type(&key).err(),
            Some(Error::General(
                "failed to parse ECDSA private key as PKCS#8 or SEC1".into()
            ))
        );
        assert_eq!(
            RsaSigningKey::new(&key).err(),
            Some(Error::General(
                "failed to parse RSA private key: InvalidEncoding".into()
            ))
        );
    }
}

#[cfg(bench)]
mod benchmarks {
    use super::tests::room;
    use super::{PrivateKeyDer, PrivatePkcs8KeyDer, SignatureScheme};

    #[bench]
    fn bench_rsa2048_pkcs1_sha256(b: &mut test::Bencher) {
        let key = PrivateKeyDer::Pkcs8(PrivatePkcs8KeyDer::from(
            &include_bytes!("../../testdata/rsa2048key.pkcs8.der")[..],
        ));
        let sk = super::any_supported_type(&key).unwrap();
        let signer = sk
            .choose_scheme(&[SignatureScheme::RSA_PKCS1_SHA256], &mut room(&*sk))
            .unwrap()
            .unwrap();

        b.iter(|| {
            test::black_box(
                signer
                    .sign(
                        SAMPLE_TLS13_MESSAGE,
                        &mut room(&*sk),
                        &mut super::super::Ring,
                    )
                    .unwrap(),
            );
        });
    }

    #[bench]
    fn bench_rsa2048_pss_sha256(b: &mut test::Bencher) {
        let key = PrivateKeyDer::Pkcs8(PrivatePkcs8KeyDer::from(
            &include_bytes!("../../testdata/rsa2048key.pkcs8.der")[..],
        ));
        let sk = super::any_supported_type(&key).unwrap();
        let signer = sk
            .choose_scheme(&[SignatureScheme::RSA_PSS_SHA256], &mut room(&*sk))
            .unwrap()
            .unwrap();

        b.iter(|| {
            test::black_box(
                signer
                    .sign(
                        SAMPLE_TLS13_MESSAGE,
                        &mut room(&*sk),
                        &mut super::super::Ring,
                    )
                    .unwrap(),
            );
        });
    }

    #[bench]
    fn bench_eddsa(b: &mut test::Bencher) {
        let key = PrivateKeyDer::Pkcs8(PrivatePkcs8KeyDer::from(
            &include_bytes!("../../testdata/eddsakey.der")[..],
        ));
        let sk = super::any_supported_type(&key).unwrap();
        let signer = sk
            .choose_scheme(&[SignatureScheme::ED25519], &mut room(&*sk))
            .unwrap()
            .unwrap();

        b.iter(|| {
            test::black_box(
                signer
                    .sign(
                        SAMPLE_TLS13_MESSAGE,
                        &mut room(&*sk),
                        &mut super::super::Ring,
                    )
                    .unwrap(),
            );
        });
    }

    #[bench]
    fn bench_ecdsa_p256_sha256(b: &mut test::Bencher) {
        let key = PrivateKeyDer::Pkcs8(PrivatePkcs8KeyDer::from(
            &include_bytes!("../../testdata/nistp256key.pkcs8.der")[..],
        ));
        let sk = super::any_supported_type(&key).unwrap();
        let signer = sk
            .choose_scheme(&[SignatureScheme::ECDSA_NISTP256_SHA256], &mut room(&*sk))
            .unwrap()
            .unwrap();

        b.iter(|| {
            test::black_box(
                signer
                    .sign(
                        SAMPLE_TLS13_MESSAGE,
                        &mut room(&*sk),
                        &mut super::super::Ring,
                    )
                    .unwrap(),
            );
        });
    }

    #[bench]
    fn bench_ecdsa_p384_sha384(b: &mut test::Bencher) {
        let key = PrivateKeyDer::Pkcs8(PrivatePkcs8KeyDer::from(
            &include_bytes!("../../testdata/nistp384key.pkcs8.der")[..],
        ));
        let sk = super::any_supported_type(&key).unwrap();
        let signer = sk
            .choose_scheme(&[SignatureScheme::ECDSA_NISTP384_SHA384], &mut room(&*sk))
            .unwrap()
            .unwrap();

        b.iter(|| {
            test::black_box(
                signer
                    .sign(
                        SAMPLE_TLS13_MESSAGE,
                        &mut room(&*sk),
                        &mut super::super::Ring,
                    )
                    .unwrap(),
            );
        });
    }

    #[bench]
    fn bench_load_and_validate_rsa2048(b: &mut test::Bencher) {
        let key = PrivateKeyDer::Pkcs8(PrivatePkcs8KeyDer::from(
            &include_bytes!("../../testdata/rsa2048key.pkcs8.der")[..],
        ));

        b.iter(|| {
            test::black_box(super::any_supported_type(&key).unwrap());
        });
    }

    #[bench]
    fn bench_load_and_validate_rsa4096(b: &mut test::Bencher) {
        let key = PrivateKeyDer::Pkcs8(PrivatePkcs8KeyDer::from(
            &include_bytes!("../../testdata/rsa4096key.pkcs8.der")[..],
        ));

        b.iter(|| {
            test::black_box(super::any_supported_type(&key).unwrap());
        });
    }

    #[bench]
    fn bench_load_and_validate_p256(b: &mut test::Bencher) {
        let key = PrivateKeyDer::Pkcs8(PrivatePkcs8KeyDer::from(
            &include_bytes!("../../testdata/nistp256key.pkcs8.der")[..],
        ));

        b.iter(|| {
            test::black_box(super::any_ecdsa_type(&key).unwrap());
        });
    }

    #[bench]
    fn bench_load_and_validate_p384(b: &mut test::Bencher) {
        let key = PrivateKeyDer::Pkcs8(PrivatePkcs8KeyDer::from(
            &include_bytes!("../../testdata/nistp384key.pkcs8.der")[..],
        ));

        b.iter(|| {
            test::black_box(super::any_ecdsa_type(&key).unwrap());
        });
    }

    #[bench]
    fn bench_load_and_validate_eddsa(b: &mut test::Bencher) {
        let key = PrivatePkcs8KeyDer::from(&include_bytes!("../../testdata/eddsakey.der")[..]);

        b.iter(|| {
            test::black_box(super::any_eddsa_type(&key).unwrap());
        });
    }

    const SAMPLE_TLS13_MESSAGE: &[u8] = &[
        0x20, 0x20, 0x20, 0x20, 0x20, 0x20, 0x20, 0x20, 0x20, 0x20, 0x20, 0x20, 0x20, 0x20, 0x20,
        0x20, 0x20, 0x20, 0x20, 0x20, 0x20, 0x20, 0x20, 0x20, 0x20, 0x20, 0x20, 0x20, 0x20, 0x20,
        0x20, 0x20, 0x20, 0x20, 0x20, 0x20, 0x20, 0x20, 0x20, 0x20, 0x20, 0x20, 0x20, 0x20, 0x20,
        0x20, 0x20, 0x20, 0x20, 0x20, 0x20, 0x20, 0x20, 0x20, 0x20, 0x20, 0x20, 0x20, 0x20, 0x20,
        0x20, 0x20, 0x20, 0x20, 0x54, 0x4c, 0x53, 0x20, 0x31, 0x2e, 0x33, 0x2c, 0x20, 0x73, 0x65,
        0x72, 0x76, 0x65, 0x72, 0x20, 0x43, 0x65, 0x72, 0x74, 0x69, 0x66, 0x69, 0x63, 0x61, 0x74,
        0x65, 0x56, 0x65, 0x72, 0x69, 0x66, 0x79, 0x00, 0x04, 0xca, 0xc4, 0x48, 0x0e, 0x70, 0xf2,
        0x1b, 0xa9, 0x1c, 0x16, 0xca, 0x90, 0x48, 0xbe, 0x28, 0x2f, 0xc7, 0xf8, 0x9b, 0x87, 0x72,
        0x93, 0xda, 0x4d, 0x2f, 0x80, 0x80, 0x60, 0x1a, 0xd3, 0x08, 0xe2, 0xb7, 0x86, 0x14, 0x1b,
        0x54, 0xda, 0x9a, 0xc9, 0x6d, 0xe9, 0x66, 0xb4, 0x9f, 0xe2, 0x2c,
    ];
}
