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
use fictionet::{Cx, Entropy, Seed, Stream};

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

/// One connection's run state: the time, randomness and session storage
/// rustls reads and changes as the connection goes on.
///
/// - **Time** is `start` plus the time since the run started, from `fcx`.
///   `start` is the world's date and time when the run started, which the
///   world takes from its arguments (see [No dates](fictionet::time#no-dates)).
///   So a world set in 2019 checks certificates against 2019. A layer that
///   holds the run state moves this time on with the world's clock.
/// - **Random values**, such as the server random, session IDs, ephemeral
///   keys and RSA-PSS salts, come from a stream of the connection's own,
///   seeded with 32 bytes from [`Cx::fill_random`](fictionet::Cx::fill_random).
///   ECDSA uses deterministic RFC 6979 nonces, and Ed25519 signatures are
///   deterministic.
///
/// It keeps no sessions and issues no tickets. A server's connections share
/// sessions through a [`session_store`] put in `server_sessions`, and a
/// client keeps its own in a [`client_session_store`] put in
/// `client_sessions`.
///
/// With fixed certificates and world date, a closed lab repeats its TLS
/// records for the same seed and ordered inputs. A real run uses the same
/// random streams, but real peers determine handshake timing and the order
/// in which their inputs arrive.
pub fn run_state(fcx: &Cx, start: SystemTime) -> rustls::RunState {
    run_state_from(fcx, fcx.now(), start)
}

/// [`run_state`] from the run's `entropy` and its clock's reading `now`,
/// for code that holds those rather than the run's context, such as a
/// layer with its [`Env`](fictionet::stdlib::layer::Env).
pub fn run_state_from(entropy: &dyn Entropy, now: Instant, start: SystemTime) -> rustls::RunState {
    let mut seed = [0; 32];
    entropy.fill_random(&mut seed);
    let date = start
        .checked_add(now.since_start())
        .and_then(|now| now.duration_since(UNIX_EPOCH).ok())
        .unwrap_or_default();
    rustls::RunState::new(
        Box::new(Stream::new(Seed(seed))),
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
pub struct SessionStore(pub(super) Arc<Mutex<ServerSessionSlots>>);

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

impl SecureRandom for Stream {
    fn fill(&mut self, buf: &mut [u8]) -> Result<(), GetRandomFailed> {
        Stream::fill(self, buf);
        Ok(())
    }

    fn fork(&self) -> Box<dyn SecureRandom> {
        Box::new(fictionet_buf::Fork::fork(self))
    }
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

#[cfg(test)]
mod tests {
    use super::*;

    #[derive(Debug)]
    struct ZeroEntropy {
        budget: Budget,
        baseline: usize,
        previous_live: std::sync::atomic::AtomicUsize,
        calls: std::sync::atomic::AtomicUsize,
    }

    impl SecureRandom for ZeroEntropy {
        fn fill(&mut self, output: &mut [u8]) -> Result<(), GetRandomFailed> {
            use std::sync::atomic::Ordering;
            let live =
                self.previous_live.load(Ordering::Relaxed) as i128 + crate::alloc::live_now();
            assert!(live <= (self.budget.used() - self.baseline) as i128);
            self.calls.fetch_add(1, Ordering::Relaxed);
            output.fill(0);
            Ok(())
        }
        fn fork(&self) -> Box<dyn SecureRandom> {
            use std::sync::atomic::{AtomicUsize, Ordering};
            Box::new(Self {
                budget: self.budget.clone(),
                baseline: self.baseline,
                previous_live: AtomicUsize::new(self.previous_live.load(Ordering::Relaxed)),
                calls: AtomicUsize::new(self.calls.load(Ordering::Relaxed)),
            })
        }
    }

    /// A client's session store is paid from its owner for the store's
    /// life, and is not made when the owner is one byte short.
    #[test]
    fn a_client_session_store_is_paid_from_its_owner() {
        let measure = Budget::unlimited();
        let store = client_session_store(&measure).unwrap();
        let need = measure.used();
        assert!(need > 0, "the store charged nothing");
        drop(store);
        assert_eq!(measure.used(), 0);

        let exact = Budget::new(need);
        let store = client_session_store(&exact).unwrap();
        assert_eq!(exact.used(), need);
        drop(store);
        assert_eq!(exact.used(), 0);

        let short = Budget::new(need - 1);
        assert!(matches!(
            client_session_store(&short),
            Err(rustls::Error::BudgetExhausted)
        ));
        assert_eq!(short.used(), 0);
    }

    // This request bound applies only to the finite zero-entropy replay.
    // The random candidate zero becomes one, whose inverse takes one
    // single-digit Euclidean update. Other entropy can reject indefinitely.
    fn zero_entropy_rsa_requests(n: usize, scheme: SignatureScheme) -> usize {
        let raw = 2 * n.div_ceil(8) + 4;
        let slab = 8 * raw.next_power_of_two();
        let depth = raw.div_ceil(32).next_power_of_two().trailing_zeros();
        // One product output and three vectors per Karatsuba internal node.
        let multiplication = (3usize.pow(depth + 1) - 1) / 2;
        // After quotient position j, remainder < divisor * base^j.
        // The initial suffix has one limb. The next suffix is less than
        // base squared, and the normalized divisor's top limb is at least
        // base/2, so q0 is less than 2*base. This holds even for a zero
        // quotient digit. Both scratch values fit SmallVec's inline limbs.
        // Their product uses long multiplication, allocating once per digit.
        // Owned q0-one and prod-divisor subtraction reuse their backing.
        // Six more buffers cover normalization, quotient and shifts.
        let division = (6 + raw) * slab;
        // Each of four modular powers allocates at most twenty-six limb
        // buffers and one sixteen-entry table, with three possible divisions.
        // Thirteen outer buffers cover input, random candidate, five inverse
        // intermediates, subtraction, two prime clones, two sign adjustments,
        // and the final sum. Four products and three reductions remain.
        let limbs = (4 * 26 + 13 + 4 * multiplication) * slab + 15 * division;
        let headers = 64 * size_of::<rsa::BigUint>()
            + 2 * (size_of::<rsa::BigUint>() + align_of::<rsa::BigUint>());
        let (hash, digest, pss) = match scheme {
            SignatureScheme::RSA_PSS_SHA256 => (32, size_of::<rsa::sha2::Sha256>(), true),
            SignatureScheme::RSA_PSS_SHA384 => (48, size_of::<rsa::sha2::Sha384>(), true),
            SignatureScheme::RSA_PSS_SHA512 => (64, size_of::<rsa::sha2::Sha512>(), true),
            _ => (0, 0, false),
        };
        let padding = if pss {
            // Digest box, salt, initial hash; every MGF iteration allocates
            // its hash-plus-counter input and boxed hash output.
            digest + 2 * hash + (n - hash - 1).div_ceil(hash) * (2 * hash + 4)
        } else {
            // Prefix Vec capacities six, fifteen, thirty, then Box length nineteen.
            6 + 15 + 30 + 19
        };
        // Encoded input, reverse copy, serialized integer and padded output
        // each allocate once; serialization preallocates its exact capacity.
        limbs + headers + 4 * n + padding
    }

    #[test]
    fn signatures_costed_with_zero_entropy_at_key_limits() {
        use crate::cost::{Charged, Costs, Linear};

        use std::sync::atomic::{AtomicUsize, Ordering};

        let fixtures: &[(&[u8], &[SignatureScheme], usize)] = &[
            (
                include_bytes!("../../../../rustls/src/testdata/rsa2048key.pkcs8.der"),
                RSA_SCHEMES,
                256,
            ),
            (
                include_bytes!("../../../../rustls/src/testdata/rsa4096key.pkcs8.der"),
                RSA_SCHEMES,
                512,
            ),
            (
                include_bytes!("../../../../rustls/src/testdata/nistp256key.pkcs8.der"),
                &[SignatureScheme::ECDSA_NISTP256_SHA256],
                72,
            ),
            (
                include_bytes!("../../../../rustls/src/testdata/nistp384key.pkcs8.der"),
                &[SignatureScheme::ECDSA_NISTP384_SHA384],
                104,
            ),
        ];
        for &(der, schemes, output) in fixtures {
            let budget = Budget::new(maximum_signing_size().unwrap() + 1024);
            let handle = TlsBudget::of(&budget).unwrap();
            let baseline = budget.used();
            let mut entropy = ZeroEntropy {
                budget: budget.clone(),
                baseline,
                previous_live: AtomicUsize::new(0),
                calls: AtomicUsize::new(0),
            };
            let provider = crypto_provider();
            let key = provider
                .key_provider
                .load_private_key(PrivateKeyDer::Pkcs8(der.to_vec().into()))
                .unwrap();
            let size = key.signing_size().unwrap();
            if output == 512 {
                assert_eq!(size, maximum_signing_size().unwrap());
            }
            for &scheme in schemes {
                let mut costs = Costs::new(format!(
                    "SDK zero-entropy signing {scheme:?} output {output}"
                ));
                costs.step(
                    0,
                    0,
                    Linear {
                        num: 0,
                        den: 1,
                        fixed: 0,
                    },
                    || {
                        let mut room = CryptoRoom::new(Some(handle.clone()));
                        assert!(room.reserve(size_of::<RunSigner>() - 1));
                        assert_eq!(
                            key.choose_scheme(&[scheme], &mut room).err(),
                            Some(rustls::Error::InvalidCryptoBudget)
                        );
                        room.release();
                        assert_eq!(budget.used(), baseline);
                        Charged::new((), 0)
                    },
                );
                let requests = if key.algorithm() == SignatureAlgorithm::RSA {
                    zero_entropy_rsa_requests(output, scheme)
                } else {
                    output
                };
                let (signature, signer) = costs.step(
                    output,
                    0,
                    Linear {
                        num: 0,
                        den: 1,
                        // Costs also includes the new reservation in its
                        // request allowance; only add the remaining requests.
                        fixed: (size_of::<RunSigner>() + requests)
                            .checked_sub(size)
                            .unwrap(),
                    },
                    || {
                        let mut room = CryptoRoom::new(Some(handle.clone()));
                        assert!(room.reserve(size));
                        let signer = key.choose_scheme(&[scheme], &mut room).unwrap().unwrap();
                        let one_short = room.bytes(1).unwrap();
                        let calls = entropy.calls.load(Ordering::Relaxed);
                        assert_eq!(
                            signer
                                .sign(b"TLS certificate signature", &mut room, &mut entropy)
                                .err(),
                            Some(rustls::Error::InvalidCryptoBudget)
                        );
                        assert_eq!(entropy.calls.load(Ordering::Relaxed), calls);
                        one_short.recycle(&mut room);
                        let signature = signer
                            .sign(b"TLS certificate signature", &mut room, &mut entropy)
                            .unwrap();
                        room.release();
                        assert_eq!(budget.used() - baseline, size_of::<RunSigner>() + output);
                        Charged::new((signature, signer), size)
                    },
                );
                // Check every measured signature against its actual public
                // key outside the signing allocator measurement.
                let spki = key.public_key().unwrap();
                let public = p256::pkcs8::SubjectPublicKeyInfoRef::try_from(spki.as_ref()).unwrap();
                let algorithms = provider
                    .signature_verification_algorithms
                    .mapping
                    .iter()
                    .find(|(candidate, _)| *candidate == scheme)
                    .unwrap()
                    .1;
                assert!(algorithms.iter().any(|algorithm| {
                    algorithm
                        .verify_signature(
                            public.subject_public_key.raw_bytes(),
                            b"TLS certificate signature",
                            &signature,
                        )
                        .is_ok()
                }));
                entropy
                    .previous_live
                    .store(costs.live() as usize, Ordering::Relaxed);
                costs.step(
                    0,
                    budget.used() - baseline,
                    Linear {
                        num: 0,
                        den: 1,
                        fixed: 0,
                    },
                    || {
                        drop(signer);
                        assert_eq!(budget.used() - baseline, output);
                        drop(signature);
                        assert_eq!(budget.used(), baseline);
                        Charged::new((), 0)
                    },
                );
                costs.print();
                entropy.previous_live.store(0, Ordering::Relaxed);
            }
        }
    }

    #[test]
    fn seeded_rsa_signatures_stay_within_the_live_bound() {
        let provider = crypto_provider();
        let mut random = Stream::new(fictionet::Seed::from_u64(91));
        let key = provider
            .key_provider
            .load_private_key(PrivateKeyDer::Pkcs8(
                include_bytes!("../../../../rustls/src/testdata/rsa4096key.pkcs8.der")
                    .to_vec()
                    .into(),
            ))
            .unwrap();
        for &scheme in RSA_SCHEMES {
            let size = key.signing_size().unwrap();
            let budget = Budget::new(size + 1024);
            let handle = TlsBudget::of(&budget).unwrap();
            let baseline = budget.used();
            let ((), observed) = crate::alloc::measuring(|| {
                let mut room = CryptoRoom::new(Some(handle.clone()));
                assert!(room.reserve(size));
                let signer = key.choose_scheme(&[scheme], &mut room).unwrap().unwrap();
                let signature = signer
                    .sign(b"TLS certificate signature", &mut room, &mut random)
                    .unwrap();
                room.release();
                assert_eq!(budget.used() - baseline, size_of::<RunSigner>() + 512);
                drop((signer, signature));
                assert_eq!(budget.used(), baseline);
            });
            assert!(observed.peak_live_bytes <= size);
        }
    }

    #[test]
    fn randomness_preserves_partial_fills() {
        use fictionet::{Entropy, SeededEntropy};
        let mut byte = [0; 1];
        let oracle = SeededEntropy::new(fictionet::Seed::from_u64(42));
        let mut random = Stream::new(fictionet::Seed::from_u64(42));
        let mut expected = [0; 1];
        oracle.fill_random(&mut expected);
        SecureRandom::fill(&mut random, &mut byte).unwrap();
        assert_eq!(byte, expected);
        let mut next = [0; 8];
        SecureRandom::fill(&mut random, &mut next).unwrap();
        assert_eq!(u64::from_le_bytes(next), oracle.random_u64());
    }

    #[test]
    fn crypto_provider_draws_follow_the_run_seed() {
        use fictionet::Seed;
        use rustls::pki_types::PrivateKeyDer;
        fn draw(
            provider: rustls::crypto::CryptoProvider,
            random: &mut dyn SecureRandom,
        ) -> Vec<Vec<u8>> {
            let mut bytes = vec![0; 17];
            random.fill(&mut bytes).unwrap();
            let mut result = vec![bytes];
            for group in provider.kx_groups {
                let mut room = CryptoRoom::new(None);
                assert!(room.reserve(group.start_room()));
                let first = group.start(&mut room, random).unwrap();
                assert!(room.reserve(group.start_room()));
                let second = group.start(&mut room, random).unwrap();
                let a = first.pub_key().to_vec();
                let b = second.pub_key().to_vec();
                let shared = first.complete(&b).unwrap();
                assert_eq!(
                    shared.secret_bytes(),
                    second.complete(&a).unwrap().secret_bytes()
                );
                result.extend([a, b, shared.secret_bytes().to_vec()]);
            }
            let key = provider
                .key_provider
                .load_private_key(
                    PrivateKeyDer::try_from(
                        include_bytes!("../../../../tests/it/fixtures/tls/rsa.key.der").to_vec(),
                    )
                    .unwrap(),
                )
                .unwrap();
            let mut signing_room = CryptoRoom::new(None);
            assert!(signing_room.reserve(key.signing_size().unwrap()));
            result.push(
                key.choose_scheme(
                    &[rustls::SignatureScheme::RSA_PSS_SHA256],
                    &mut signing_room,
                )
                .unwrap()
                .unwrap()
                .sign(b"seeded TLS", &mut signing_room, random)
                .unwrap()
                .to_vec(),
            );
            result
        }

        let exercise = |seed| {
            draw(
                super::crypto_provider(),
                &mut Stream::new(Seed::from_u64(seed)),
            )
        };
        assert_eq!(exercise(91), exercise(91));
        assert_ne!(exercise(91), exercise(92));
    }
}

#[cfg(test)]
mod key_exchange_costs {
    use super::*;
    use crate::cost::{Charged, Costs, Linear};
    use rustls::budget::{BudgetHandle, BufferBudget};
    use std::sync::atomic::{AtomicUsize, Ordering};

    struct Checked {
        used: AtomicUsize,
        limit: AtomicUsize,
        previous_live: AtomicUsize,
    }

    impl BufferBudget for Checked {
        fn take(&self, bytes: usize) -> bool {
            let used = self.used.load(Ordering::Relaxed);
            if bytes > self.limit.load(Ordering::Relaxed) - used {
                return false;
            }
            self.used.store(used + bytes, Ordering::Relaxed);
            true
        }
        fn give_back(&self, bytes: usize) {
            let after = self.used.fetch_sub(bytes, Ordering::Relaxed) - bytes;
            let live =
                self.previous_live.load(Ordering::Relaxed) as i128 + crate::alloc::live_now();
            assert!(live <= after as i128, "key exchange refunded live storage");
        }
    }

    #[derive(Debug)]
    struct CountEntropy {
        source: Stream,
        calls: AtomicUsize,
    }
    impl SecureRandom for CountEntropy {
        fn fill(&mut self, output: &mut [u8]) -> Result<(), GetRandomFailed> {
            self.calls.fetch_add(1, Ordering::Relaxed);
            self.source.fill(output);
            Ok(())
        }
        fn fork(&self) -> Box<dyn SecureRandom> {
            Box::new(Self {
                source: fictionet_buf::Fork::fork(&self.source),
                calls: AtomicUsize::new(self.calls.load(Ordering::Relaxed)),
            })
        }
    }

    #[test]
    fn all_groups_refuse_before_entropy_and_keep_shared_output_paid() {
        let mut entropy = CountEntropy {
            source: Stream::new(fictionet::Seed::from_u64(81)),
            calls: AtomicUsize::new(0),
        };
        let provider = crypto_provider();
        let peers = crypto_provider();
        let mut peer_random = Stream::new(fictionet::Seed::from_u64(39));
        let no_requests = Linear {
            num: 0,
            den: 1,
            fixed: 0,
        };
        for (group, peer_group) in provider.kx_groups.iter().zip(&peers.kx_groups) {
            let bytes = group.start_room();
            let output = if group.public_key_len() == 97 { 48 } else { 32 };
            let mut peer_room = CryptoRoom::new(None);
            assert!(peer_room.reserve(peer_group.start_room()));
            let peer = peer_group.start(&mut peer_room, &mut peer_random).unwrap();
            for valid in [false, true] {
                let checked = Arc::new(Checked {
                    used: AtomicUsize::new(0),
                    limit: AtomicUsize::new(bytes - 1),
                    previous_live: AtomicUsize::new(0),
                });
                let mut room = CryptoRoom::new(Some(BudgetHandle::from_shared(checked.clone())));
                let mut costs = Costs::new("SDK concrete key exchange");
                costs.step(0, 0, no_requests, || {
                    let before = entropy.calls.load(Ordering::Relaxed);
                    assert!(!room.reserve(bytes));
                    assert!(matches!(
                        group.start(&mut room, &mut entropy),
                        Err(rustls::Error::InvalidCryptoBudget)
                    ));
                    assert_eq!(entropy.calls.load(Ordering::Relaxed), before);
                    assert_eq!(checked.used.load(Ordering::Relaxed), 0);
                    Charged::new((), 0)
                });
                checked.limit.store(bytes, Ordering::Relaxed);
                let exchange = costs.step(0, 0, no_requests, || {
                    assert!(room.reserve(bytes));
                    let exchange = group.start(&mut room, &mut entropy).unwrap();
                    assert_eq!(exchange.pub_key().len(), group.public_key_len());
                    assert_eq!(checked.used.load(Ordering::Relaxed), bytes);
                    Charged::new(exchange, bytes)
                });
                assert_eq!(costs.live(), size_of::<rustls::crypto::KeyExchange>());
                checked.previous_live.store(costs.live(), Ordering::Relaxed);
                let secret = costs.step(
                    peer.pub_key().len(),
                    bytes,
                    Linear {
                        num: 0,
                        den: 1,
                        fixed: output,
                    },
                    || {
                        drop(room);
                        let result = exchange.complete(if valid { peer.pub_key() } else { &[] });
                        assert_eq!(result.is_ok(), valid);
                        if let Ok(secret) = &result {
                            assert_eq!(secret.secret_bytes().len(), output);
                            assert_eq!(checked.used.load(Ordering::Relaxed), output);
                        } else {
                            assert_eq!(checked.used.load(Ordering::Relaxed), 0);
                        }
                        Charged::new(result.ok(), 0)
                    },
                );
                assert_eq!(costs.live(), if valid { output } else { 0 });
                checked.previous_live.store(costs.live(), Ordering::Relaxed);
                costs.step(0, checked.used.load(Ordering::Relaxed), no_requests, || {
                    drop(secret);
                    assert_eq!(checked.used.load(Ordering::Relaxed), 0);
                    Charged::new((), 0)
                });
                assert_eq!(costs.live(), 0);
                costs.print();
            }
        }
    }
}
