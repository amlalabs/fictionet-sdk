use std::sync::Arc;
use std::time::{SystemTime, UNIX_EPOCH};

use p256::elliptic_curve::{sec1::ToSec1Point, zeroize::Zeroizing};
use p256::pkcs8::{DecodePrivateKey as _, EncodePublicKey as _};
use rsa::pkcs8::{DecodePrivateKey, EncodePublicKey};
use rustls::ServerConfig;
use rustls::budget::crypto::{BytePayment, CryptoBox, CryptoBytes, CryptoRoom, SigningStorage};
use rustls::client::ClientSessionMemoryCache;
use rustls::crypto::{
    ActiveExchange, ActiveKeyExchange, CryptoProvider, GetRandomFailed, KeyProvider, SecureRandom,
    SharedSecret, SupportedKxGroup,
};
use rustls::pki_types::{PrivateKeyDer, SubjectPublicKeyInfoDer, UnixTime};
use rustls::server::ServerSessionSlots;
use rustls::sign::{Signer, SigningKey};
use rustls::time_provider::TimeProvider;
use rustls::{ConfigBuilder, NamedGroup, SignatureAlgorithm, SignatureScheme, WantsVersions};

use fictionet::stdlib::layer::Budget;
use fictionet::{Cx, Entropy};

use super::TlsBudget;

/// Starts a rustls server config whose time and randomness come from `fcx`.
///
/// rustls reads the current time, to check certificate validity and ticket
/// lifetimes, and draws random values for the handshake. A config built
/// with rustls's own builder takes both from the operating system. This
/// builder takes them from the world instead:
///
/// - **Time** is `start` plus the time since the run started, from `fcx`.
///   `start` is the world's date and time when the run started, which the
///   world takes from its arguments (see [No dates](fictionet::time#no-dates)).
///   So a world set in 2019 checks certificates against 2019.
/// - **Random values**, such as the server random, session IDs and ticket
///   identifiers, come from [`Cx::fill_random`](fictionet::Cx::fill_random).
///
/// Ephemeral keys and RSA-PSS salts also come from the run. ECDSA uses
/// deterministic RFC 6979 nonces, and Ed25519 signatures are deterministic.
/// With fixed certificates and world date, a closed lab using this provider
/// repeats its TLS records for the same seed and ordered inputs. A real run
/// uses the same random stream, but real peers determine handshake timing
/// and the order in which their inputs arrive.
///
/// The provider retains the run's entropy, including when a connection is
/// driven directly or moved between threads. Keep configs within their run:
/// both the clock and entropy retain the run's capabilities.
///
/// ```
/// # use fictionet::{Cx, Result, stdlib::services::tls};
/// # use rustls::pki_types::{CertificateDer, PrivateKeyDer};
/// # fn make(fcx: Cx, start: std::time::SystemTime, chain: Vec<CertificateDer<'static>>, key: PrivateKeyDer<'static>) -> Result {
/// let config = tls::config_builder(&fcx, start)
///     .with_safe_default_protocol_versions()?
///     .with_no_client_auth()
///     .with_single_cert(chain, key)?;
/// # drop(config);
/// # Ok(())
/// # }
/// ```
pub fn config_builder(fcx: &Cx, start: SystemTime) -> ConfigBuilder<ServerConfig, WantsVersions> {
    let provider = crypto_provider(Arc::new(fcx.clone()));
    let clock = CxClock {
        fcx: fcx.clone(),
        start,
    };
    ServerConfig::builder_with_details(Arc::new(provider), Arc::new(clock))
}

/// How many sessions a server config's [`session_store`] or a client
/// config's [`client_session_store`] keeps for resumption, as rustls's own
/// stores do. The oldest goes first.
pub const SESSIONS: usize = 256;

/// The session store for a server config, made and paid for from `owner`
/// once, for the config's life: [`SESSIONS`] slots, into which a
/// connection's sessions are copied. A connection that stores, finds or
/// takes a session leaves nothing allocated once it is gone. Fails with
/// [`rustls::Error::BudgetExhausted`] if `owner` has no room.
pub fn session_store(owner: &Budget) -> Result<Arc<ServerSessionSlots>, rustls::Error> {
    ServerSessionSlots::with_budget(SESSIONS, TlsBudget::of(owner)?)
        .ok_or(rustls::Error::BudgetExhausted)
}

/// The session store for a client config's resumption, paid from `owner`:
/// its array of servers now, for the store's life, and each server and
/// session as it is kept, until it is freed. It has room for [`SESSIONS`]
/// sessions, up to 8 for each server. A session `owner` has no room for is
/// not kept, and the connection that received it goes on. Fails with
/// [`rustls::Error::BudgetExhausted`] if `owner` has no room for the array.
///
/// ```ignore
/// config.resumption = rustls::client::Resumption::store(tls::client_session_store(&budget)?);
/// ```
pub fn client_session_store(
    owner: &Budget,
) -> Result<Arc<ClientSessionMemoryCache>, rustls::Error> {
    ClientSessionMemoryCache::with_budget(SESSIONS, TlsBudget::of(owner)?)
        .map(Arc::new)
        .ok_or(rustls::Error::BudgetExhausted)
}

/// Starts a rustls client config using the same clock and randomness as [`config_builder`].
/// Keep the config within its run. A config it builds keeps rustls's own
/// session store, which no budget pays for; give it a
/// [`client_session_store`] for one that is paid.
pub fn client_config_builder(
    fcx: &Cx,
    start: SystemTime,
) -> ConfigBuilder<rustls::ClientConfig, WantsVersions> {
    rustls::ClientConfig::builder_with_details(
        Arc::new(crypto_provider(Arc::new(fcx.clone()))),
        Arc::new(CxClock {
            fcx: fcx.clone(),
            start,
        }),
    )
}

/// The world's date: `start` plus the run's clock.
struct CxClock {
    fcx: Cx,
    start: SystemTime,
}

impl std::fmt::Debug for CxClock {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("CxClock")
            .field("start", &self.start)
            .finish_non_exhaustive()
    }
}

impl TimeProvider for CxClock {
    fn current_time(&self) -> Option<UnixTime> {
        let now = self.start.checked_add(self.fcx.now().since_start())?;
        Some(UnixTime::since_unix_epoch(
            now.duration_since(UNIX_EPOCH).ok()?,
        ))
    }
}

/// rustls randomness backed by an owned run capability.
struct CxRandom(Arc<dyn Entropy>);

impl std::fmt::Debug for CxRandom {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str("CxRandom")
    }
}

impl SecureRandom for CxRandom {
    fn fill(&self, buf: &mut [u8]) -> Result<(), GetRandomFailed> {
        self.0.fill_random(buf);
        Ok(())
    }
}

/// Builds the run-aware TLS crypto provider.
///
/// Cipher suites, verification algorithms and their preference order are
/// ring's. Key exchange and signing retain the supplied entropy capability.
/// X25519, P-256 and P-384 secrets are zeroized when dropped. The provider
/// does not install a stateless ticketer; rustls's stateful cache remains
/// available. Custom resolvers and signers must honor the same contract.
///
/// The provider supplies cryptography, not the certificate clock. For a
/// client config, use `rustls::ClientConfig::builder_with_details` with a
/// `TimeProvider` derived from [`Cx::now`] and the world's date.
pub fn crypto_provider(entropy: Arc<dyn Entropy>) -> CryptoProvider {
    CryptoProvider {
        secure_random: Arc::new(CxRandom(entropy.clone())),
        kx_groups: vec![
            Arc::new(CxGroup(NamedGroup::X25519, CxRandom(entropy.clone()))),
            Arc::new(CxGroup(NamedGroup::secp256r1, CxRandom(entropy.clone()))),
            Arc::new(CxGroup(NamedGroup::secp384r1, CxRandom(entropy.clone()))),
        ],
        key_provider: Arc::new(CxKeyProvider {
            random: CxRandom(entropy),
        }),
        ..rustls::crypto::ring::default_provider()
    }
}

#[derive(Debug)]
struct CxGroup(NamedGroup, CxRandom);

impl SupportedKxGroup for CxGroup {
    fn start_room(&self) -> usize {
        size_of::<Exchange>()
            + if self.0 == NamedGroup::secp384r1 {
                48
            } else {
                32
            }
    }

    fn public_key_len(&self) -> usize {
        match self.0 {
            NamedGroup::X25519 => 32,
            NamedGroup::secp256r1 => 65,
            NamedGroup::secp384r1 => 97,
            _ => unreachable!(),
        }
    }

    fn start(&self, room: &mut CryptoRoom) -> Result<ActiveExchange, rustls::Error> {
        let payment = room.boxed::<Exchange>()?;
        let output = room.bytes(if self.0 == NamedGroup::secp384r1 {
            48
        } else {
            32
        })?;
        let secret = match self.0 {
            NamedGroup::X25519 => {
                let mut bytes = Zeroizing::new([0; 32]);
                self.1.fill(bytes.as_mut())?;
                ExchangeSecret::X25519(x25519_dalek::StaticSecret::from(*bytes))
            }
            NamedGroup::secp256r1 => loop {
                let mut bytes = Zeroizing::new([0; 32]);
                self.1.fill(bytes.as_mut())?;
                if let Ok(secret) = p256::SecretKey::from_slice(bytes.as_ref()) {
                    break ExchangeSecret::P256(secret);
                }
            },
            NamedGroup::secp384r1 => loop {
                let mut bytes = Zeroizing::new([0; 48]);
                self.1.fill(bytes.as_mut())?;
                if let Ok(secret) = p384::SecretKey::from_slice(bytes.as_ref()) {
                    break ExchangeSecret::P384(secret);
                }
            },
            _ => unreachable!(),
        };
        let mut public = [0; 97];
        let public_len = self.public_key_len();
        match &secret {
            ExchangeSecret::X25519(s) => {
                public[..public_len].copy_from_slice(x25519_dalek::PublicKey::from(s).as_bytes())
            }
            ExchangeSecret::P256(s) => {
                public[..public_len].copy_from_slice(s.public_key().to_sec1_point(false).as_bytes())
            }
            ExchangeSecret::P384(s) => {
                public[..public_len].copy_from_slice(s.public_key().to_sec1_point(false).as_bytes())
            }
        }
        let exchange = payment.build(Exchange {
            secret,
            public,
            public_len,
            group: self.0,
        });
        Ok(ActiveExchange::new(
            exchange.erase::<dyn ActiveKeyExchange>(),
            output,
        ))
    }

    fn name(&self) -> NamedGroup {
        self.0
    }

    fn ffdhe_group(&self) -> Option<rustls::ffdhe_groups::FfdheGroup<'static>> {
        None
    }
}

// Each primitive owns and zeroizes its secret on drop, including on failure.
enum ExchangeSecret {
    X25519(x25519_dalek::StaticSecret),
    P256(p256::SecretKey),
    P384(p384::SecretKey),
}

struct Exchange {
    secret: ExchangeSecret,
    public: [u8; 97],
    public_len: usize,
    group: NamedGroup,
}

fn invalid_share() -> rustls::Error {
    rustls::PeerMisbehaved::InvalidKeyShare.into()
}

impl ActiveKeyExchange for Exchange {
    fn complete(
        self: Box<Self>,
        peer: &[u8],
        output: BytePayment,
    ) -> Result<SharedSecret, rustls::Error> {
        match &self.secret {
            ExchangeSecret::X25519(secret) => {
                let bytes: [u8; 32] = peer.try_into().map_err(|_| invalid_share())?;
                let shared = secret.diffie_hellman(&x25519_dalek::PublicKey::from(bytes));
                if !shared.was_contributory() {
                    return Err(invalid_share());
                }
                SharedSecret::new(shared.as_bytes().as_slice(), output)
            }
            ExchangeSecret::P256(secret) => {
                if peer.len() != 65 || peer[0] != 4 {
                    return Err(invalid_share());
                }
                // PublicKey parsing rejects off-curve points and the identity.
                let public = p256::PublicKey::from_sec1_bytes(peer).map_err(|_| invalid_share())?;
                let shared =
                    p256::ecdh::diffie_hellman(secret.to_nonzero_scalar(), public.as_affine());
                SharedSecret::new(&shared.raw_secret_bytes()[..], output)
            }
            ExchangeSecret::P384(secret) => {
                if peer.len() != 97 || peer[0] != 4 {
                    return Err(invalid_share());
                }
                let public = p384::PublicKey::from_sec1_bytes(peer).map_err(|_| invalid_share())?;
                let shared =
                    p384::ecdh::diffie_hellman(secret.to_nonzero_scalar(), public.as_affine());
                SharedSecret::new(&shared.raw_secret_bytes()[..], output)
            }
        }
    }
    fn pub_key(&self) -> &[u8] {
        &self.public[..self.public_len]
    }
    fn group(&self) -> NamedGroup {
        self.group
    }
}

#[derive(Debug)]
struct CxKeyProvider {
    random: CxRandom,
}

// Debug deliberately excludes private key material.
enum KeyMaterial {
    P256(p256::ecdsa::SigningKey),
    P384(p384::ecdsa::SigningKey),
    Rsa(Box<rsa::RsaPrivateKey>),
}

struct RunSigningKey {
    entropy: Arc<dyn Entropy>,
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
                entropy: self.random.0.clone(),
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
                entropy: self.random.0.clone(),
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
                entropy: self.random.0.clone(),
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
                    entropy: self.entropy.clone(),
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
    entropy: Arc<dyn Entropy>,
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

struct CxRng(Arc<dyn Entropy>);
impl rsa::rand_core::CryptoRng for CxRng {}
impl rsa::rand_core::RngCore for CxRng {
    fn next_u32(&mut self) -> u32 {
        let mut bytes = [0; 4];
        self.0.fill_random(&mut bytes);
        u32::from_le_bytes(bytes)
    }
    fn next_u64(&mut self) -> u64 {
        self.0.random_u64()
    }
    fn fill_bytes(&mut self, dest: &mut [u8]) {
        self.0.fill_random(dest);
    }
    fn try_fill_bytes(&mut self, dest: &mut [u8]) -> Result<(), rsa::rand_core::Error> {
        self.fill_bytes(dest);
        Ok(())
    }
}

impl Signer for RunSigner {
    fn scheme(&self) -> SignatureScheme {
        self.scheme
    }
    fn sign(&self, message: &[u8], room: &mut CryptoRoom) -> Result<CryptoBytes, rustls::Error> {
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
                    let mut rng = CxRng(self.entropy.clone());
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

    struct ZeroEntropy {
        budget: Budget,
        baseline: usize,
        previous_live: std::sync::atomic::AtomicUsize,
        calls: std::sync::atomic::AtomicUsize,
    }

    impl Entropy for ZeroEntropy {
        fn fill_random(&self, output: &mut [u8]) {
            use std::sync::atomic::Ordering;
            let live =
                self.previous_live.load(Ordering::Relaxed) as i128 + crate::alloc::live_now();
            assert!(live <= (self.budget.used() - self.baseline) as i128);
            self.calls.fetch_add(1, Ordering::Relaxed);
            output.fill(0);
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
            let entropy = Arc::new(ZeroEntropy {
                budget: budget.clone(),
                baseline,
                previous_live: AtomicUsize::new(0),
                calls: AtomicUsize::new(0),
            });
            let provider = crypto_provider(entropy.clone());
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
                            signer.sign(b"TLS certificate signature", &mut room).err(),
                            Some(rustls::Error::InvalidCryptoBudget)
                        );
                        assert_eq!(entropy.calls.load(Ordering::Relaxed), calls);
                        one_short.recycle(&mut room);
                        let signature = signer
                            .sign(b"TLS certificate signature", &mut room)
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
        let provider = crypto_provider(Arc::new(fictionet::SeededEntropy::new(
            fictionet::Seed::from_u64(91),
        )));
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
                    .sign(b"TLS certificate signature", &mut room)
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
        use rustls::crypto::SecureRandom;
        let mut byte = [0; 1];
        fictionet::block_on(fictionet::lab(
            fictionet::Seed::from_u64(42),
            |fcx| async move {
                let oracle = SeededEntropy::new(fictionet::Seed::from_u64(42));
                let mut expected = [0; 1];
                oracle.fill_random(&mut expected);
                super::CxRandom(std::sync::Arc::new(fcx.clone()))
                    .fill(&mut byte)
                    .unwrap();
                assert_eq!(byte, expected);
                assert_eq!(fcx.random_u64(), oracle.random_u64());
                Ok(())
            },
        ))
        .unwrap();
    }

    #[test]
    fn crypto_provider_draws_follow_the_run_seed() {
        use fictionet::{Seed, block_on, lab};
        use rustls::pki_types::PrivateKeyDer;
        use std::sync::{Arc, Mutex};

        fn draw(provider: rustls::crypto::CryptoProvider) -> Vec<Vec<u8>> {
            let mut bytes = vec![0; 17];
            provider.secure_random.fill(&mut bytes).unwrap();
            let mut result = vec![bytes];
            for group in provider.kx_groups {
                let mut room = CryptoRoom::new(None);
                assert!(room.reserve(group.start_room()));
                let first = group.start(&mut room).unwrap();
                assert!(room.reserve(group.start_room()));
                let second = group.start(&mut room).unwrap();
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
                .sign(b"seeded TLS", &mut signing_room)
                .unwrap()
                .to_vec(),
            );
            result
        }

        let exercise = |seed| {
            let result = Arc::new(Mutex::new(Vec::new()));
            let output = result.clone();
            block_on(lab(Seed::from_u64(seed), move |cx| async move {
                *output.lock().unwrap() = draw(super::crypto_provider(Arc::new(cx.clone())));
                Ok(())
            }))
            .unwrap();
            Arc::try_unwrap(result).unwrap().into_inner().unwrap()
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

    struct CountEntropy {
        source: fictionet::SeededEntropy,
        calls: AtomicUsize,
    }
    impl Entropy for CountEntropy {
        fn fill_random(&self, output: &mut [u8]) {
            self.calls.fetch_add(1, Ordering::Relaxed);
            self.source.fill_random(output);
        }
    }

    #[test]
    fn all_groups_refuse_before_entropy_and_keep_shared_output_paid() {
        let entropy = Arc::new(CountEntropy {
            source: fictionet::SeededEntropy::new(fictionet::Seed::from_u64(81)),
            calls: AtomicUsize::new(0),
        });
        let provider = crypto_provider(entropy.clone());
        let peers = crypto_provider(Arc::new(fictionet::SeededEntropy::new(
            fictionet::Seed::from_u64(39),
        )));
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
            let peer = peer_group.start(&mut peer_room).unwrap();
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
                        group.start(&mut room),
                        Err(rustls::Error::InvalidCryptoBudget)
                    ));
                    assert_eq!(entropy.calls.load(Ordering::Relaxed), before);
                    assert_eq!(checked.used.load(Ordering::Relaxed), 0);
                    Charged::new((), 0)
                });
                checked.limit.store(bytes, Ordering::Relaxed);
                let exchange = costs.step(0, 0, no_requests, || {
                    assert!(room.reserve(bytes));
                    let exchange = group.start(&mut room).unwrap();
                    assert_eq!(exchange.pub_key().len(), group.public_key_len());
                    assert_eq!(checked.used.load(Ordering::Relaxed), bytes);
                    Charged::new(exchange, bytes)
                });
                assert_eq!(costs.live(), size_of::<Exchange>());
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
