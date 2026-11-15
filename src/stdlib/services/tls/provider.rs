use std::sync::Arc;
use std::time::{Duration, SystemTime, UNIX_EPOCH};

use p256::pkcs8::{DecodePrivateKey as _, EncodePublicKey as _};
use rsa::pkcs8::{DecodePrivateKey, EncodePublicKey};
use rustls::ServerConfig;
use rustls::budget::crypto::{CryptoBox, CryptoBytes, CryptoRoom, SigningStorage};
use rustls::client::ClientSessionMemoryCache;
use rustls::crypto::{CryptoProvider, GetRandomFailed, KeyProvider, SecureRandom};
use rustls::pki_types::{PrivateKeyDer, SubjectPublicKeyInfoDer, UnixTime};
use rustls::server::{ServerSessionSlots, StoresServerSessions};
use rustls::sign::{Signer, SigningKey};
use rustls::{ConfigBuilder, SignatureAlgorithm, SignatureScheme, WantsVersions};

use fictionet::stdlib::layer::Budget;
use fictionet::sync::Mutex;
use fictionet::time::Instant;

use super::TlsBudget;

/// Starts a rustls server configuration. The connection's caller supplies
/// time, randomness and session storage separately through [`rustls::RunState`].
///
/// ```
/// # use fictionet::{Result, stdlib::services::tls};
/// # use rustls::pki_types::{CertificateDer, PrivateKeyDer};
/// # fn make(chain: Vec<CertificateDer<'static>>, key: PrivateKeyDer<'static>) -> Result {
/// let config = tls::config_builder()
///     .with_safe_default_protocol_versions()?
///     .with_no_client_auth()
///     .with_single_cert(chain, key)?;
/// # drop(config);
/// # Ok(())
/// # }
/// ```
pub fn config_builder() -> ConfigBuilder<ServerConfig, WantsVersions> {
    ServerConfig::builder_with_provider(Arc::new(crypto_provider()))
}

/// How many sessions a server's [`session_store`] or a client's
/// [`client_session_store`] keeps for resumption, as rustls's own
/// stores do. The oldest goes first.
pub const SESSIONS: usize = 256;

/// A connection's TLS state from its owned entropy, world instant and date.
/// Session storage can be supplied by the caller after construction.
pub fn run_state_from(entropy: &mut fictionet::Stream, now: Instant, start: SystemTime) -> rustls::RunState {
    let date = start
        .checked_add(now.since_start())
        .and_then(|now| now.duration_since(UNIX_EPOCH).ok())
        .unwrap_or_default();
    rustls::RunState::new(
        Box::new(entropy.child(fictionet::Label::Named("tls"))),
        UnixTime::since_unix_epoch(date),
    )
}

/// Moves a run state's time on with the world's clock. It remembers the
/// time the run state read and the world's instant at the first step, and
/// at each later step sets the time to that time plus the world time since.
/// [`TlsLayer`](super::TlsLayer) and the QUIC layer keep one; so does any
/// code that drives a rustls connection in a world by hand.
#[derive(Clone, Copy, Debug, Default)]
pub struct RunClock(Option<(UnixTime, Instant)>);

impl RunClock {
    /// Sets `shared.now` for a step at `now`. The first step keeps the
    /// time the run state was made with.
    pub fn tick(&mut self, shared: &mut rustls::RunState, now: Instant) {
        match self.0 {
            None => self.0 = Some((shared.now, now)),
            Some((time, at)) => {
                let elapsed = now.since_start().saturating_sub(at.since_start());
                shared.now = UnixTime::since_unix_epoch(
                    Duration::from_secs(time.as_secs()).saturating_add(elapsed),
                );
            }
        }
    }
}

/// The session store the connections of one server share in a run, made
/// and paid for from its owner once: [`SESSIONS`] slots, into which a
/// connection's sessions are copied. A connection that stores, finds or
/// takes a session leaves nothing allocated once it is gone.
///
/// Clones share the sessions. Put a clone in each connection's run state as
/// `server_sessions`. A fork of the run state copies the sessions into a
/// store of its own. The SDK's world holds the store here, behind a lock,
/// until the store becomes world state.
#[derive(Clone, Debug)]
pub struct SessionStore(pub(crate) Arc<Mutex<ServerSessionSlots>>);

impl StoresServerSessions for SessionStore {
    fn fork(&self) -> Box<dyn StoresServerSessions> {
        Box::new(Self(Arc::new(Mutex::new(fictionet_buf::Fork::fork(
            &*self.0.lock(),
        )))))
    }

    fn put(&mut self, key: &[u8], value: &[u8]) -> bool {
        self.0.lock().put(key, value)
    }

    fn get(&self, key: &[u8]) -> Option<Vec<u8>> {
        self.0.lock().get(key)
    }

    fn take(&mut self, key: &[u8]) -> Option<Vec<u8>> {
        self.0.lock().take(key)
    }

    fn most_value(&self) -> usize {
        self.0.lock().most_value()
    }

    fn can_cache(&self) -> bool {
        self.0.lock().can_cache()
    }
}

/// A [`SessionStore`] paid for from `owner` once, for its life. Fails with
/// [`rustls::Error::BudgetExhausted`] if `owner` has no room.
pub fn session_store(owner: &Budget) -> Result<SessionStore, rustls::Error> {
    ServerSessionSlots::with_budget(SESSIONS, TlsBudget::of(owner)?)
        .map(|slots| SessionStore(Arc::new(Mutex::new(slots))))
        .ok_or(rustls::Error::BudgetExhausted)
}

/// The session store for a client's resumption, paid from `owner`:
/// its array of servers now, for the store's life, and each server and
/// session as it is kept, until it is freed. It has room for [`SESSIONS`]
/// sessions, up to 8 for each server. A session `owner` has no room for is
/// not kept, and the connection that received it goes on. Fails with
/// [`rustls::Error::BudgetExhausted`] if `owner` has no room for the array.
pub fn client_session_store(owner: &Budget) -> Result<ClientSessionMemoryCache, rustls::Error> {
    ClientSessionMemoryCache::with_budget(SESSIONS, TlsBudget::of(owner)?)
        .ok_or(rustls::Error::BudgetExhausted)
}

/// Starts a rustls client configuration. Time, randomness and session
/// storage are supplied separately through [`rustls::RunState`].
pub fn client_config_builder() -> ConfigBuilder<rustls::ClientConfig, WantsVersions> {
    rustls::ClientConfig::builder_with_provider(Arc::new(crypto_provider()))
}

/// Builds the TLS crypto provider.
///
/// Cipher suites, verification algorithms and their preference order are
/// ring's, and the key-exchange groups rustls's. Key exchanges and signing
/// draw from the random stream supplied to each call. The provider and its
/// signing keys retain no mutable run state.
pub fn crypto_provider() -> CryptoProvider {
    CryptoProvider {
        key_provider: Arc::new(CxKeyProvider),
        ..rustls::crypto::ring::default_provider()
    }
}

#[derive(Debug)]
struct CxKeyProvider;

// Debug deliberately excludes private key material.
enum KeyMaterial {
    P256(p256::ecdsa::SigningKey),
    P384(p384::ecdsa::SigningKey),
    Rsa(Box<rsa::RsaPrivateKey>),
}

struct RunSigningKey {
    material: Arc<KeyMaterial>,
    public: Vec<u8>,
}

impl std::fmt::Debug for RunSigningKey {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("RunSigningKey")
            .field("algorithm", &self.algorithm())
            .finish()
    }
}

fn key_error(e: impl std::fmt::Display) -> rustls::Error {
    rustls::Error::General(format!("TLS private key: {e}").into())
}

impl KeyProvider for CxKeyProvider {
    fn load_private_key(
        &self,
        der: PrivateKeyDer<'static>,
    ) -> Result<Arc<dyn SigningKey>, rustls::Error> {
        use rsa::pkcs1::DecodeRsaPrivateKey;
        let rsa = match &der {
            PrivateKeyDer::Pkcs1(d) => {
                rsa::RsaPrivateKey::from_pkcs1_der(d.secret_pkcs1_der()).ok()
            }
            PrivateKeyDer::Pkcs8(d) => {
                rsa::RsaPrivateKey::from_pkcs8_der(d.secret_pkcs8_der()).ok()
            }
            _ => None,
        };
        if let Some(key) = rsa {
            // Retain ring's key size and encoding validation, without signing
            // or obtaining entropy from ring.
            match &der {
                PrivateKeyDer::Pkcs1(d) => {
                    ring::signature::RsaKeyPair::from_der(d.secret_pkcs1_der())
                }
                PrivateKeyDer::Pkcs8(d) => {
                    ring::signature::RsaKeyPair::from_pkcs8(d.secret_pkcs8_der())
                }
                _ => unreachable!(),
            }
            .map_err(key_error)?;
            key.validate().map_err(key_error)?;
            let public = key
                .to_public_key()
                .to_public_key_der()
                .map_err(key_error)?
                .as_bytes()
                .to_vec();
            return Ok(Arc::new(RunSigningKey {
                material: Arc::new(KeyMaterial::Rsa(Box::new(key))),
                public,
            }));
        }
        let p256 = match &der {
            PrivateKeyDer::Pkcs8(d) => p256::SecretKey::from_pkcs8_der(d.secret_pkcs8_der()).ok(),
            PrivateKeyDer::Sec1(d) => p256::SecretKey::from_sec1_der(d.secret_sec1_der()).ok(),
            _ => None,
        };
        if let Some(key) = p256 {
            let public = key
                .public_key()
                .to_public_key_der()
                .map_err(key_error)?
                .as_bytes()
                .to_vec();
            return Ok(Arc::new(RunSigningKey {
                material: Arc::new(KeyMaterial::P256(key.into())),
                public,
            }));
        }
        let p384 = match &der {
            PrivateKeyDer::Pkcs8(d) => p384::SecretKey::from_pkcs8_der(d.secret_pkcs8_der()).ok(),
            PrivateKeyDer::Sec1(d) => p384::SecretKey::from_sec1_der(d.secret_sec1_der()).ok(),
            _ => None,
        };
        if let Some(key) = p384 {
            let public = key
                .public_key()
                .to_public_key_der()
                .map_err(key_error)?
                .as_bytes()
                .to_vec();
            return Ok(Arc::new(RunSigningKey {
                material: Arc::new(KeyMaterial::P384(key.into())),
                public,
            }));
        }
        if let PrivateKeyDer::Pkcs8(d) = &der {
            // Ed25519 parsing and signing in ring take no RNG.
            return rustls::crypto::ring::sign::any_eddsa_type(d);
        }
        Err(key_error("unsupported encoding or algorithm"))
    }
}

const RSA_SCHEMES: &[SignatureScheme] = &[
    SignatureScheme::RSA_PSS_SHA512,
    SignatureScheme::RSA_PSS_SHA384,
    SignatureScheme::RSA_PSS_SHA256,
    SignatureScheme::RSA_PKCS1_SHA512,
    SignatureScheme::RSA_PKCS1_SHA384,
    SignatureScheme::RSA_PKCS1_SHA256,
];

impl SigningKey for RunSigningKey {
    fn choose_scheme(
        &self,
        offered: &[SignatureScheme],
        room: &mut CryptoRoom,
    ) -> Result<Option<CryptoBox<dyn Signer>>, rustls::Error> {
        let supported: &[SignatureScheme] = match &*self.material {
            KeyMaterial::P256(_) => &[SignatureScheme::ECDSA_NISTP256_SHA256],
            KeyMaterial::P384(_) => &[SignatureScheme::ECDSA_NISTP384_SHA384],
            KeyMaterial::Rsa(_) => RSA_SCHEMES,
        };
        let Some(&scheme) = supported.iter().find(|s| offered.contains(s)) else {
            return Ok(None);
        };
        Ok(Some(
            room.boxed::<RunSigner>()?
                .build(RunSigner {
                    material: self.material.clone(),
                    scheme,
                })
                .erase::<dyn Signer>(),
        ))
    }

    fn signing_size(&self) -> Result<usize, rustls::Error> {
        let bytes = match &*self.material {
            KeyMaterial::P256(_) => 72,
            KeyMaterial::P384(_) => 104,
            KeyMaterial::Rsa(key) => rsa_signing_bytes(key)?,
        };
        bytes
            .checked_add(size_of::<RunSigner>())
            .ok_or(rustls::Error::InvalidCryptoBudget)
    }

    fn public_key(&self) -> Option<SubjectPublicKeyInfoDer<'_>> {
        Some(self.public.as_slice().into())
    }
    fn algorithm(&self) -> SignatureAlgorithm {
        match &*self.material {
            KeyMaterial::P256(_) | KeyMaterial::P384(_) => SignatureAlgorithm::ECDSA,
            KeyMaterial::Rsa(_) => SignatureAlgorithm::RSA,
        }
    }
}

// The DER loader admits two-prime keys validated by ring, at most 4096 bits.
// rsa uses num-bigint-dig with u64_digit. A normalized operand, a Euclidean
// coefficient product, and division's raw product need at most 2L + 4 limbs.
// SmallVec doubles to a power of two on growth; exact constructors are smaller.
// The live bound conservatively combines seven outer RSA values, twenty-one
// Montgomery values, five division values, and one replacement allocation.
// Karatsuba keeps three vectors per level above its thirty-two-limb cutoff.
// Inverse's eleven values and two expression temporaries fit this envelope.
// These phases need not coexist; summing them avoids depending on drop timing.
// The table owns sixteen BigUint headers; CRT clones two primes into a Vec
// of BigInt headers.
// Three modulus byte buffers cover encoding and simultaneous output copies.
// PSS adds a digest box, four digest-sized byte buffers, and a four-byte counter.
// PKCS1's prefix construction peaks at forty-nine bytes instead.
// This bounds live storage, not total requests: blinding can reject indefinitely.
fn rsa_signing_bytes(key: &rsa::RsaPrivateKey) -> Result<usize, rustls::Error> {
    use rsa::traits::{PrivateKeyParts, PublicKeyParts};
    let n = key.size();
    if key.primes().len() != 2 || n > 512 {
        return Err(rustls::Error::SigningFailed);
    }
    rsa_signing_storage(n)
}

/// Maximum signer, signature, and operation scratch for this provider's
/// validated keys. Resolver key parsing and config-owned key storage are separate.
pub fn maximum_signing_size() -> Result<usize, rustls::Error> {
    rsa_signing_storage(512)?
        .checked_add(size_of::<RunSigner>())
        .ok_or(rustls::Error::InvalidCryptoBudget)
}

fn rsa_signing_storage(n: usize) -> Result<usize, rustls::Error> {
    let overflow = || rustls::Error::InvalidCryptoBudget;
    let limbs = n.checked_add(7).ok_or_else(overflow)? / 8;
    let raw = limbs
        .checked_mul(2)
        .and_then(|v| v.checked_add(4))
        .ok_or_else(overflow)?;
    let capacity = raw.checked_next_power_of_two().ok_or_else(overflow)?;
    let depth = raw.checked_add(31).ok_or_else(overflow)? / 32;
    let depth = depth
        .checked_next_power_of_two()
        .ok_or_else(overflow)?
        .trailing_zeros() as usize;
    let count = depth
        .checked_mul(3)
        .and_then(|v| v.checked_add(34))
        .ok_or_else(overflow)?;
    let limbs = count
        .checked_mul(capacity)
        .and_then(|v| v.checked_mul(8))
        .ok_or_else(overflow)?;
    let unsigned = size_of::<rsa::BigUint>();
    let signed = unsigned
        .checked_add(align_of::<rsa::BigUint>())
        .ok_or_else(overflow)?;
    let headers = unsigned
        .checked_mul(16)
        .and_then(|v| signed.checked_mul(2).and_then(|s| v.checked_add(s)))
        .ok_or_else(overflow)?;
    let padding = (size_of::<rsa::sha2::Sha512>() + 4 * 64 + 4).max(49);
    limbs
        .checked_add(headers)
        .and_then(|v| n.checked_mul(3).and_then(|b| v.checked_add(b)))
        .and_then(|v| v.checked_add(padding))
        .ok_or_else(overflow)
}

struct RunSigner {
    material: Arc<KeyMaterial>,
    scheme: SignatureScheme,
}

impl std::fmt::Debug for RunSigner {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("RunSigner")
            .field("scheme", &self.scheme)
            .finish()
    }
}

struct CxRng<'a>(&'a mut dyn SecureRandom);
impl rsa::rand_core::CryptoRng for CxRng<'_> {}
impl rsa::rand_core::RngCore for CxRng<'_> {
    fn next_u32(&mut self) -> u32 {
        let mut bytes = [0; 4];
        self.fill_bytes(&mut bytes);
        u32::from_le_bytes(bytes)
    }
    fn next_u64(&mut self) -> u64 {
        let mut bytes = [0; 8];
        self.fill_bytes(&mut bytes);
        u64::from_le_bytes(bytes)
    }
    fn fill_bytes(&mut self, dest: &mut [u8]) {
        self.try_fill_bytes(dest).expect("TLS random stream failed");
    }
    fn try_fill_bytes(&mut self, dest: &mut [u8]) -> Result<(), rsa::rand_core::Error> {
        self.0
            .fill(dest)
            .map_err(|GetRandomFailed| rsa::rand_core::Error::new(RandomFailed))
    }
}

/// The run state's random stream failed to fill a buffer.
#[derive(Debug)]
struct RandomFailed;

impl std::fmt::Display for RandomFailed {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str("the TLS random stream failed")
    }
}

impl std::error::Error for RandomFailed {}

impl Signer for RunSigner {
    fn scheme(&self) -> SignatureScheme {
        self.scheme
    }
    fn fork(&self) -> Box<dyn Signer> {
        Box::new(Self {
            material: self.material.clone(),
            scheme: self.scheme,
        })
    }
    fn sign(
        &self,
        message: &[u8],
        room: &mut CryptoRoom,
        random: &mut dyn SecureRandom,
    ) -> Result<CryptoBytes, rustls::Error> {
        use p256::ecdsa::signature::hazmat::PrehashSigner;
        match &*self.material {
            KeyMaterial::P256(key) => SigningStorage::new(room, 72, 0)?.run(room, |payment| {
                let signature: p256::ecdsa::Signature = key
                    .sign_prehash(ring::digest::digest(&ring::digest::SHA256, message).as_ref())
                    .map_err(|_| rustls::Error::SigningFailed)?;
                let der = signature.to_der();
                let bytes = der.as_bytes();
                let mut output = payment.zeroed();
                output[..bytes.len()].copy_from_slice(bytes);
                output.truncate(bytes.len());
                Ok(output)
            }),
            KeyMaterial::P384(key) => SigningStorage::new(room, 104, 0)?.run(room, |payment| {
                let signature: p384::ecdsa::Signature = key
                    .sign_prehash(ring::digest::digest(&ring::digest::SHA384, message).as_ref())
                    .map_err(|_| rustls::Error::SigningFailed)?;
                let der = signature.to_der();
                let bytes = der.as_bytes();
                let mut output = payment.zeroed();
                output[..bytes.len()].copy_from_slice(bytes);
                output.truncate(bytes.len());
                Ok(output)
            }),
            KeyMaterial::Rsa(key) => {
                use rsa::traits::PublicKeyParts;
                let total = rsa_signing_bytes(key)?;
                SigningStorage::new(room, key.size(), total - key.size())?.run(room, |output| {
                    let mut rng = CxRng(random);
                    let hash = match self.scheme {
                        SignatureScheme::RSA_PSS_SHA256 | SignatureScheme::RSA_PKCS1_SHA256 => {
                            &ring::digest::SHA256
                        }
                        SignatureScheme::RSA_PSS_SHA384 | SignatureScheme::RSA_PKCS1_SHA384 => {
                            &ring::digest::SHA384
                        }
                        SignatureScheme::RSA_PSS_SHA512 | SignatureScheme::RSA_PKCS1_SHA512 => {
                            &ring::digest::SHA512
                        }
                        _ => unreachable!(),
                    };
                    let digest = ring::digest::digest(hash, message);
                    // PSS uses digest-sized salts and RSA blinding draws from Cx too.
                    let result = match self.scheme {
                        SignatureScheme::RSA_PSS_SHA256 => key.sign_with_rng(
                            &mut rng,
                            rsa::Pss::new_blinded::<rsa::sha2::Sha256>(),
                            digest.as_ref(),
                        ),
                        SignatureScheme::RSA_PSS_SHA384 => key.sign_with_rng(
                            &mut rng,
                            rsa::Pss::new_blinded::<rsa::sha2::Sha384>(),
                            digest.as_ref(),
                        ),
                        SignatureScheme::RSA_PSS_SHA512 => key.sign_with_rng(
                            &mut rng,
                            rsa::Pss::new_blinded::<rsa::sha2::Sha512>(),
                            digest.as_ref(),
                        ),
                        SignatureScheme::RSA_PKCS1_SHA256 => key.sign_with_rng(
                            &mut rng,
                            rsa::Pkcs1v15Sign::new::<rsa::sha2::Sha256>(),
                            digest.as_ref(),
                        ),
                        SignatureScheme::RSA_PKCS1_SHA384 => key.sign_with_rng(
                            &mut rng,
                            rsa::Pkcs1v15Sign::new::<rsa::sha2::Sha384>(),
                            digest.as_ref(),
                        ),
                        SignatureScheme::RSA_PKCS1_SHA512 => key.sign_with_rng(
                            &mut rng,
                            rsa::Pkcs1v15Sign::new::<rsa::sha2::Sha512>(),
                            digest.as_ref(),
                        ),
                        _ => unreachable!(),
                    };
                    let signature = result.map_err(|_| rustls::Error::SigningFailed)?;
                    Ok(output.adopt(signature)?)
                })
            }
        }
    }
}


