use alloc::boxed::Box;
use alloc::vec::Vec;
use core::fmt;
use core::fmt::{Debug, Formatter};
use core::marker::PhantomData;
use core::ops::{Deref, DerefMut};
#[cfg(feature = "std")]
use std::io;

use pki_types::{DnsName, UnixTime};

use super::hs;
use crate::budget::{Account, Paid};
use crate::builder::ConfigBuilder;
#[cfg(feature = "std")]
use crate::common_state::State;
use crate::common_state::{CommonState, Protocol, Side};
use crate::conn::state::StateBox;
use crate::conn::{ConnectionCommon, ConnectionCore, UnbufferedConnectionCommon};
#[cfg(doc)]
use crate::crypto;
use crate::crypto::CryptoProvider;
use crate::enums::AlertDescription;
use crate::enums::{CertificateType, CipherSuite, ProtocolVersion, SignatureScheme};
use crate::error::{Error, PeerMisbehaved};
use crate::kernel::KernelConnection;
use crate::log::trace;
use crate::msgs::base::Payload;
use crate::msgs::fragmenter::{MAX_FRAGMENT_LEN, PACKET_OVERHEAD};
use crate::msgs::handshake::{ClientHelloPayload, ProtocolName, ServerExtensionsInput};
use crate::msgs::message::Message;
use crate::suites::ExtractedSecrets;
use crate::sync::Arc;
#[cfg(feature = "std")]
use crate::time_provider::DefaultTimeProvider;
use crate::time_provider::TimeProvider;
use crate::vecbuf::ChunkVecBuffer;
#[cfg(feature = "std")]
use crate::WantsVerifier;
use crate::{
    compress, sign, verify, versions, DistinguishedName, KeyLog, NamedGroup, WantsVersions,
};

/// A trait for the ability to store server session data.
///
/// The keys and values are opaque.
///
/// Inserted keys are randomly chosen by the library and have
/// no internal structure (in other words, you may rely on all
/// bits being uniformly random).  Queried keys are untrusted data.
///
/// Both the keys and values should be treated as
/// **highly sensitive data**, containing enough key material
/// to break all security of the corresponding sessions.
///
/// Implementations can be lossy (in other words, forgetting
/// key/value pairs) without any negative security consequences.
///
/// However, note that `take` **must** reliably delete a returned
/// value.  If it does not, there may be security consequences.
///
/// `put` and `take` are mutating operations; this isn't expressed
/// in the type system to allow implementations freedom in
/// how to achieve interior mutability.  `Mutex` is a common
/// choice.
pub trait StoresServerSessions: Debug + Send + Sync {
    /// Store session secrets encoded in `value` against `key`,
    /// overwrites any existing value against `key`.  Returns `true`
    /// if the value was stored.
    fn put(&self, key: Vec<u8>, value: Vec<u8>) -> bool;

    /// Find a value with the given `key`.  Return it, or None
    /// if it doesn't exist.
    fn get(&self, key: &[u8]) -> Option<Vec<u8>>;

    /// Find a value with the given `key`.  Return it and delete it;
    /// or None if it doesn't exist.
    fn take(&self, key: &[u8]) -> Option<Vec<u8>>;

    /// Whether the store can cache another session. This is used to indicate to clients
    /// whether their session can be resumed; the implementation is not required to remember
    /// a session even if it returns `true` here.
    fn can_cache(&self) -> bool;
}

/// A trait for the ability to encrypt and decrypt tickets.
pub trait ProducesTickets: Debug + Send + Sync {
    /// Returns true if this implementation will encrypt/decrypt
    /// tickets.  Should return false if this is a dummy
    /// implementation: the server will not send the SessionTicket
    /// extension and will not call the other functions.
    fn enabled(&self) -> bool;

    /// Returns the lifetime in seconds of tickets produced now.
    /// The lifetime is provided as a hint to clients that the
    /// ticket will not be useful after the given time.
    ///
    /// This lifetime must be implemented by key rolling and
    /// erasure, *not* by storing a lifetime in the ticket.
    ///
    /// The objective is to limit damage to forward secrecy caused
    /// by tickets, not just limiting their lifetime.
    fn lifetime(&self) -> u32;

    /// Encrypt and authenticate `plain`, returning the resulting
    /// ticket.  Return None if `plain` cannot be encrypted for
    /// some reason: an empty ticket will be sent and the connection
    /// will continue.
    fn encrypt(&self, plain: &[u8]) -> Option<Vec<u8>>;

    /// Decrypt `cipher`, validating its authenticity protection
    /// and recovering the plaintext.  `cipher` is fully attacker
    /// controlled, so this decryption must be side-channel free,
    /// panic-proof, and otherwise bullet-proof.  If the decryption
    /// fails, return None.
    fn decrypt(&self, cipher: &[u8]) -> Option<Vec<u8>>;

    /// The most bytes a ticket [`Self::encrypt`] returns takes, or `None`
    /// if there is no such bound (see [`ServerConfig::most_connection`]).
    fn most_ticket(&self) -> Option<usize> {
        None
    }
}

/// How to choose a certificate chain and signing key for use
/// in server authentication.
///
/// This is suitable when selecting a certificate does not require
/// I/O or when the application is using blocking I/O anyhow.
///
/// For applications that use async I/O and need to do I/O to choose
/// a certificate (for instance, fetching a certificate from a data store),
/// the [`Acceptor`] interface is more suitable.
pub trait ResolvesServerCert: Debug + Send + Sync {
    /// Maximum concrete signer, signature and scratch storage across keys this
    /// resolver can select. This maximum must stay constant for the lifetime
    /// of the resolver, including across interior changes to its selectable keys.
    /// Called before consuming the client hello. The query and construction
    /// of its error must not allocate.
    fn signing_size(&self) -> Result<usize, Error>;

    /// Choose a certificate chain and matching key given simplified
    /// ClientHello information.
    ///
    /// Return `None` to abort the handshake.
    fn resolve(&self, client_hello: ClientHello<'_>) -> Option<Arc<sign::CertifiedKey>>;

    /// The most bytes any chain [`Self::resolve`] returns takes in the
    /// server's flight, with its OCSP response, as
    /// [`sign::CertifiedKey::flight_bytes`] counts them; `None` if there
    /// is no such bound. With a bound, a connection charges room for its
    /// whole flight before it answers any hello, and output never outgrows
    /// it ([`ServerConfig::most_connection`]).
    fn most_chain(&self) -> Option<usize> {
        None
    }

    /// Return true when the server only supports raw public keys.
    fn only_raw_public_keys(&self) -> bool {
        false
    }
}

/// A struct representing the received Client Hello
#[derive(Debug)]
pub struct ClientHello<'a> {
    pub(super) server_name: Option<&'a str>,
    pub(super) signature_schemes: &'a [SignatureScheme],
    pub(super) alpn: Option<&'a Vec<ProtocolName>>,
    pub(super) server_cert_types: Option<&'a [CertificateType]>,
    pub(super) client_cert_types: Option<&'a [CertificateType]>,
    pub(super) cipher_suites: &'a [CipherSuite],
    /// The [certificate_authorities] extension, if it was sent by the client.
    ///
    /// [certificate_authorities]: https://datatracker.ietf.org/doc/html/rfc8446#section-4.2.4
    pub(super) certificate_authorities: Option<&'a [DistinguishedName]>,
    pub(super) named_groups: Option<&'a [NamedGroup]>,
}

impl<'a> ClientHello<'a> {
    /// Get the server name indicator.
    ///
    /// Returns `None` if the client did not supply a SNI.
    pub fn server_name(&self) -> Option<&str> {
        self.server_name
    }

    /// Get the compatible signature schemes.
    ///
    /// Returns standard-specified default if the client omitted this extension.
    pub fn signature_schemes(&self) -> &[SignatureScheme] {
        self.signature_schemes
    }

    /// Get the ALPN protocol identifiers submitted by the client.
    ///
    /// Returns `None` if the client did not include an ALPN extension.
    ///
    /// Application Layer Protocol Negotiation (ALPN) is a TLS extension that lets a client
    /// submit a set of identifiers that each a represent an application-layer protocol.
    /// The server will then pick its preferred protocol from the set submitted by the client.
    /// Each identifier is represented as a byte array, although common values are often ASCII-encoded.
    /// See the official RFC-7301 specifications at <https://datatracker.ietf.org/doc/html/rfc7301>
    /// for more information on ALPN.
    ///
    /// For example, a HTTP client might specify "http/1.1" and/or "h2". Other well-known values
    /// are listed in the at IANA registry at
    /// <https://www.iana.org/assignments/tls-extensiontype-values/tls-extensiontype-values.xhtml#alpn-protocol-ids>.
    ///
    /// The server can specify supported ALPN protocols by setting [`ServerConfig::alpn_protocols`].
    /// During the handshake, the server will select the first protocol configured that the client supports.
    pub fn alpn(&self) -> Option<impl Iterator<Item = &'a [u8]>> {
        self.alpn
            .map(|protocols| protocols.iter().map(|proto| proto.as_ref()))
    }

    /// Get cipher suites.
    pub fn cipher_suites(&self) -> &[CipherSuite] {
        self.cipher_suites
    }

    /// Get the server certificate types offered in the ClientHello.
    ///
    /// Returns `None` if the client did not include a certificate type extension.
    pub fn server_cert_types(&self) -> Option<&'a [CertificateType]> {
        self.server_cert_types
    }

    /// Get the client certificate types offered in the ClientHello.
    ///
    /// Returns `None` if the client did not include a certificate type extension.
    pub fn client_cert_types(&self) -> Option<&'a [CertificateType]> {
        self.client_cert_types
    }

    /// Get the [certificate_authorities] extension sent by the client.
    ///
    /// Returns `None` if the client did not send this extension.
    ///
    /// [certificate_authorities]: https://datatracker.ietf.org/doc/html/rfc8446#section-4.2.4
    pub fn certificate_authorities(&self) -> Option<&'a [DistinguishedName]> {
        self.certificate_authorities
    }

    /// Get the [`named_groups`] extension sent by the client.
    ///
    /// This means different things in different versions of TLS:
    ///
    /// Originally it was introduced as the "[`elliptic_curves`]" extension for TLS1.2.
    /// It described the elliptic curves supported by a client for all purposes: key
    /// exchange, signature verification (for server authentication), and signing (for
    /// client auth).  Later [RFC7919] extended this to include FFDHE "named groups",
    /// but FFDHE groups in this context only relate to key exchange.
    ///
    /// In TLS1.3 it was renamed to "[`named_groups`]" and now describes all types
    /// of key exchange mechanisms, and does not relate at all to elliptic curves
    /// used for signatures.
    ///
    /// [`elliptic_curves`]: https://datatracker.ietf.org/doc/html/rfc4492#section-5.1.1
    /// [RFC7919]: https://datatracker.ietf.org/doc/html/rfc7919#section-2
    /// [`named_groups`]:https://datatracker.ietf.org/doc/html/rfc8446#section-4.2.7
    pub fn named_groups(&self) -> Option<&'a [NamedGroup]> {
        self.named_groups
    }
}

/// Common configuration for a set of server sessions.
///
/// Making one of these is cheap, though one of the inputs may be expensive: gathering trust roots
/// from the operating system to add to the [`RootCertStore`] passed to a `ClientCertVerifier`
/// builder may take on the order of a few hundred milliseconds.
///
/// These must be created via the [`ServerConfig::builder()`] or [`ServerConfig::builder_with_provider()`]
/// function.
///
/// # Defaults
///
/// * [`ServerConfig::max_fragment_size`]: the default is `None` (meaning 16kB).
/// * [`ServerConfig::session_storage`]: if the `std` feature is enabled, the default stores 256
///   sessions in memory. If the `std` feature is not enabled, the default is to not store any
///   sessions. In a no-std context, by enabling the `hashbrown` feature you may provide your
///   own `session_storage` using [`ServerSessionMemoryCache`] and a `crate::lock::MakeMutex`
///   implementation.
/// * [`ServerConfig::alpn_protocols`]: the default is empty -- no ALPN protocol is negotiated.
/// * [`ServerConfig::key_log`]: key material is not logged.
/// * [`ServerConfig::send_tls13_tickets`]: 2 tickets are sent.
/// * [`ServerConfig::cert_compressors`]: depends on the crate features, see [`compress::default_cert_compressors()`].
/// * [`ServerConfig::cert_compression_cache`]: caches the most recently used 4 compressions
/// * [`ServerConfig::cert_decompressors`]: depends on the crate features, see [`compress::default_cert_decompressors()`].
///
/// # Sharing resumption storage between `ServerConfig`s
///
/// In a program using many `ServerConfig`s it may improve resumption rates
/// (which has a significant impact on connection performance) if those
/// configs share [`ServerConfig::session_storage`] or [`ServerConfig::ticketer`].
///
/// However, caution is needed: other fields influence the security of a session
/// and resumption between them can be surprising.  If sharing
/// [`ServerConfig::session_storage`] or [`ServerConfig::ticketer`] between two
/// `ServerConfig`s, you should also evaluate the following fields and ensure
/// they are equivalent:
///
/// * `ServerConfig::verifier` -- client authentication requirements,
/// * [`ServerConfig::cert_resolver`] -- server identities.
///
/// To illustrate, imagine two `ServerConfig`s `A` and `B`.  `A` requires
/// client authentication, `B` does not.  If `A` and `B` shared a resumption store,
/// it would be possible for a session originated by `B` (that is, an unauthenticated client)
/// to be inserted into the store, and then resumed by `A`.  This would give a false
/// impression to the user of `A` that the client was authenticated.  This is possible
/// whether the resumption is performed statefully (via [`ServerConfig::session_storage`])
/// or statelessly (via [`ServerConfig::ticketer`]).
///
/// _Unlike_ `ClientConfig`, rustls does not enforce any policy here.
///
/// [`RootCertStore`]: crate::RootCertStore
/// [`ServerSessionMemoryCache`]: crate::server::handy::ServerSessionMemoryCache
#[derive(Clone, Debug)]
pub struct ServerConfig {
    /// Source of randomness and other crypto.
    pub(super) provider: Arc<CryptoProvider>,

    /// Ignore the client's ciphersuite order. Instead,
    /// choose the top ciphersuite in the server list
    /// which is supported by the client.
    pub ignore_client_order: bool,

    /// The maximum size of plaintext input to be emitted in a single TLS record.
    /// A value of None is equivalent to the [TLS maximum] of 16 kB.
    ///
    /// rustls enforces an arbitrary minimum of 32 bytes for this field.
    /// Out of range values are reported as errors from [ServerConnection::new].
    ///
    /// Setting this value to a little less than the TCP MSS may improve latency
    /// for stream-y workloads.
    ///
    /// [TLS maximum]: https://datatracker.ietf.org/doc/html/rfc8446#section-5.1
    /// [ServerConnection::new]: crate::server::ServerConnection::new
    pub max_fragment_size: Option<usize>,

    /// How to store client sessions.
    ///
    /// See [ServerConfig#sharing-resumption-storage-between-serverconfigs]
    /// for a warning related to this field.
    pub session_storage: Arc<dyn StoresServerSessions>,

    /// How to produce tickets.
    ///
    /// See [ServerConfig#sharing-resumption-storage-between-serverconfigs]
    /// for a warning related to this field.
    pub ticketer: Arc<dyn ProducesTickets>,

    /// How to choose a server cert and key. This is usually set by
    /// [ConfigBuilder::with_single_cert] or [ConfigBuilder::with_cert_resolver].
    /// For async applications, see also [Acceptor].
    pub cert_resolver: Arc<dyn ResolvesServerCert>,

    /// Protocol names we support, most preferred first.
    /// If empty we don't do ALPN at all.
    pub alpn_protocols: Vec<Vec<u8>>,

    /// Supported protocol versions, in no particular order.
    /// The default is all supported versions.
    pub(super) versions: versions::EnabledVersions,

    /// How to verify client certificates.
    pub(super) verifier: Arc<dyn verify::ClientCertVerifier>,

    /// How to output key material for debugging.  The default
    /// does nothing.
    pub key_log: Arc<dyn KeyLog>,

    /// Allows traffic secrets to be extracted after the handshake,
    /// e.g. for kTLS setup.
    pub enable_secret_extraction: bool,

    /// Amount of early data to accept for sessions created by
    /// this config.  Specify 0 to disable early data.  The
    /// default is 0.
    ///
    /// Read the early data via [`ServerConnection::early_data`].
    ///
    /// The units for this are _both_ plaintext bytes, _and_ ciphertext
    /// bytes, depending on whether the server accepts a client's early_data
    /// or not.  It is therefore recommended to include some slop in
    /// this value to account for the unknown amount of ciphertext
    /// expansion in the latter case.
    pub max_early_data_size: u32,

    /// Whether the server should send "0.5RTT" data.  This means the server
    /// sends data after its first flight of handshake messages, without
    /// waiting for the client to complete the handshake.
    ///
    /// This can improve TTFB latency for either server-speaks-first protocols,
    /// or client-speaks-first protocols when paired with "0RTT" data.  This
    /// comes at the cost of a subtle weakening of the normal handshake
    /// integrity guarantees that TLS provides.  Note that the initial
    /// `ClientHello` is indirectly authenticated because it is included
    /// in the transcript used to derive the keys used to encrypt the data.
    ///
    /// This only applies to TLS1.3 connections.  TLS1.2 connections cannot
    /// do this optimisation and this setting is ignored for them.  It is
    /// also ignored for TLS1.3 connections that even attempt client
    /// authentication.
    ///
    /// This defaults to false.  This means the first application data
    /// sent by the server comes after receiving and validating the client's
    /// handshake up to the `Finished` message.  This is the safest option.
    pub send_half_rtt_data: bool,

    /// How many TLS1.3 tickets to send immediately after a successful
    /// handshake.
    ///
    /// Because TLS1.3 tickets are single-use, this allows
    /// a client to perform multiple resumptions.
    ///
    /// The default is 2.
    ///
    /// If this is 0, no tickets are sent and clients will not be able to
    /// do any resumption.
    pub send_tls13_tickets: usize,

    /// Upper bound on the number of TLS 1.3 tickets sent in response to a
    /// client [RFC 9149] `ticket_request` extension.
    ///
    /// A client requesting `n` tickets receives `min(n, max_tls13_tickets)`.
    /// Set to 0 to ignore client requests entirely (clients get
    /// `send_tls13_tickets` regardless).
    ///
    /// The default is 0 (extension is ignored, preserving current behavior).
    ///
    /// [RFC 9149]: https://datatracker.ietf.org/doc/html/rfc9149
    pub max_tls13_tickets: usize,

    /// If set to `true`, requires the client to support the extended
    /// master secret extraction method defined in [RFC 7627].
    ///
    /// The default is `true` if the configured [`CryptoProvider`] is
    /// FIPS-compliant (i.e., [`CryptoProvider::fips()`] returns `true`),
    /// `false` otherwise.
    ///
    /// It must be set to `true` to meet FIPS requirement mentioned in section
    /// **D.Q Transition of the TLS 1.2 KDF to Support the Extended Master
    /// Secret** from [FIPS 140-3 IG.pdf].
    ///
    /// [RFC 7627]: https://datatracker.ietf.org/doc/html/rfc7627
    /// [FIPS 140-3 IG.pdf]: https://csrc.nist.gov/csrc/media/Projects/cryptographic-module-validation-program/documents/fips%20140-3/FIPS%20140-3%20IG.pdf
    #[cfg(feature = "tls12")]
    pub require_ems: bool,

    /// Provides the current system time
    pub time_provider: Arc<dyn TimeProvider>,

    /// How to compress the server's certificate chain.
    ///
    /// If a client supports this extension, and advertises support
    /// for one of the compression algorithms included here, the
    /// server certificate will be compressed according to [RFC8779].
    ///
    /// This only applies to TLS1.3 connections.  It is ignored for
    /// TLS1.2 connections.
    ///
    /// [RFC8779]: https://datatracker.ietf.org/doc/rfc8879/
    pub cert_compressors: Vec<&'static dyn compress::CertCompressor>,

    /// Caching for compressed certificates.
    ///
    /// This is optional: [`compress::CompressionCache::Disabled`] gives
    /// a cache that does no caching.
    pub cert_compression_cache: Arc<compress::CompressionCache>,

    /// How to decompress the clients's certificate chain.
    ///
    /// If this is non-empty, the [RFC8779] certificate compression
    /// extension is offered when requesting client authentication,
    /// and any compressed certificates are transparently decompressed
    /// during the handshake.
    ///
    /// This only applies to TLS1.3 connections.  It is ignored for
    /// TLS1.2 connections.
    ///
    /// [RFC8779]: https://datatracker.ietf.org/doc/rfc8879/
    pub cert_decompressors: Vec<&'static dyn compress::CertDecompressor>,
}

impl ServerConfig {
    /// Create a builder for a server configuration with
    /// [the process-default `CryptoProvider`][CryptoProvider#using-the-per-process-default-cryptoprovider]
    /// and safe protocol version defaults.
    ///
    /// For more information, see the [`ConfigBuilder`] documentation.
    #[cfg(feature = "std")]
    pub fn builder() -> ConfigBuilder<Self, WantsVerifier> {
        Self::builder_with_protocol_versions(versions::DEFAULT_VERSIONS)
    }

    /// Create a builder for a server configuration with
    /// [the process-default `CryptoProvider`][CryptoProvider#using-the-per-process-default-cryptoprovider]
    /// and the provided protocol versions.
    ///
    /// Panics if
    /// - the supported versions are not compatible with the provider (eg.
    ///   the combination of ciphersuites supported by the provider and supported
    ///   versions lead to zero cipher suites being usable),
    /// - if a `CryptoProvider` cannot be resolved using a combination of
    ///   the crate features and process default.
    ///
    /// For more information, see the [`ConfigBuilder`] documentation.
    #[cfg(feature = "std")]
    pub fn builder_with_protocol_versions(
        versions: &[&'static versions::SupportedProtocolVersion],
    ) -> ConfigBuilder<Self, WantsVerifier> {
        // Safety assumptions:
        // 1. that the provider has been installed (explicitly or implicitly)
        // 2. that the process-level default provider is usable with the supplied protocol versions.
        Self::builder_with_provider(
            CryptoProvider::get_default_or_install_from_crate_features().clone(),
        )
        .with_protocol_versions(versions)
        .unwrap()
    }

    /// Create a builder for a server configuration with a specific [`CryptoProvider`].
    ///
    /// This will use the provider's configured ciphersuites. You must additionally choose
    /// which protocol versions to enable, using `with_protocol_versions` or
    /// `with_safe_default_protocol_versions` and handling the `Result` in case a protocol
    /// version is not supported by the provider's ciphersuites.
    ///
    /// For more information, see the [`ConfigBuilder`] documentation.
    #[cfg(feature = "std")]
    pub fn builder_with_provider(
        provider: Arc<CryptoProvider>,
    ) -> ConfigBuilder<Self, WantsVersions> {
        ConfigBuilder {
            state: WantsVersions {},
            provider,
            time_provider: Arc::new(DefaultTimeProvider),
            side: PhantomData,
        }
    }

    /// Create a builder for a server configuration with no default implementation details.
    ///
    /// This API must be used by `no_std` users.
    ///
    /// You must provide a specific [`TimeProvider`].
    ///
    /// You must provide a specific [`CryptoProvider`].
    ///
    /// This will use the provider's configured ciphersuites. You must additionally choose
    /// which protocol versions to enable, using `with_protocol_versions` or
    /// `with_safe_default_protocol_versions` and handling the `Result` in case a protocol
    /// version is not supported by the provider's ciphersuites.
    ///
    /// For more information, see the [`ConfigBuilder`] documentation.
    pub fn builder_with_details(
        provider: Arc<CryptoProvider>,
        time_provider: Arc<dyn TimeProvider>,
    ) -> ConfigBuilder<Self, WantsVersions> {
        ConfigBuilder {
            state: WantsVersions {},
            provider,
            time_provider,
            side: PhantomData,
        }
    }

    /// Return `true` if connections made with this `ServerConfig` will
    /// operate in FIPS mode.
    ///
    /// This is different from [`CryptoProvider::fips()`]: [`CryptoProvider::fips()`]
    /// is concerned only with cryptography, whereas this _also_ covers TLS-level
    /// configuration that NIST recommends.
    pub fn fips(&self) -> bool {
        #[cfg(feature = "tls12")]
        {
            self.provider.fips() && self.require_ems
        }

        #[cfg(not(feature = "tls12"))]
        {
            self.provider.fips()
        }
    }

    /// Return the crypto provider used to construct this client configuration.
    pub fn crypto_provider(&self) -> &Arc<CryptoProvider> {
        &self.provider
    }

    /// We support a given TLS version if it's quoted in the configured
    /// versions *and* at least one ciphersuite for this version is
    /// also configured.
    pub(crate) fn supports_version(&self, v: ProtocolVersion, protocol: Protocol) -> bool {
        self.versions.contains(v)
            && self
                .provider
                .cipher_suites
                .iter()
                .any(|cs| cs.version().version == v)
            && protocol.supports_version(v)
    }

    #[cfg(feature = "std")]
    pub(crate) fn supports_protocol(&self, proto: Protocol) -> bool {
        self.provider
            .cipher_suites
            .iter()
            .any(|cs| cs.usable_for_protocol(proto))
    }

    pub(super) fn current_time(&self) -> Result<UnixTime, Error> {
        self.time_provider
            .current_time()
            .ok_or(Error::FailedToGetCurrentTime)
    }

    /// The most bytes of output one handshake message a connection with
    /// this config receives can make: its share of the server's flight with
    /// the largest chain [`ResolvesServerCert::most_chain`] allows, the CA
    /// names of a certificate request, and its tickets, cut into records.
    /// A connection charges this room to its budget before each handshake
    /// message it processes, waiting until the budget has it, so its
    /// handshake output never needs more and never fails for memory.
    ///
    /// `None` if the certificate resolver, or an enabled ticketer
    /// ([`ProducesTickets::most_ticket`]), does not bound what it returns.
    /// A connection then charges room for the chain it is given once it is
    /// chosen, and fails with [`Error::BudgetExhausted`] if its output
    /// outgrows that room and the budget refuses the rest.
    pub fn most_connection(&self) -> Option<usize> {
        self.handshake_room().map(|(bytes, _)| bytes)
    }

    /// [`Self::most_connection`], with the records it is cut into.
    pub(crate) fn handshake_room(&self) -> Option<(usize, usize)> {
        /// A TLS 1.3 NewSessionTicket around its ticket: the message header,
        /// lifetime, age_add, a 32-byte nonce and its length, the ticket's
        /// length, and the extensions with early_data. TLS 1.2's is smaller.
        const NEW_SESSION_TICKET: usize = 4 + 4 + 4 + 1 + 32 + 2 + 2 + 8;
        /// A ticket that names a session in `session_storage`.
        const SESSION_ID: usize = 32;
        /// The certificate_authorities extension's header and its list's
        /// length; TLS 1.2's list has only the length.
        const CA_LIST: usize = 4 + 2;

        let chain = self.cert_resolver.most_chain()?;
        let names = match self.verifier.offer_client_auth() {
            true => {
                CA_LIST
                    + self
                        .verifier
                        .root_hint_subjects()
                        .iter()
                        .map(|name| 2 + name.as_ref().len())
                        .sum::<usize>()
            }
            false => 0,
        };
        let ticket = match self.ticketer.enabled() {
            true => self.ticketer.most_ticket()?,
            false => SESSION_ID,
        };
        // TLS 1.2 sends one ticket; TLS 1.3 as many as the config or the
        // client asks for, up to the config's most.
        let tickets = self.send_tls13_tickets.max(self.max_tls13_tickets).max(1)
            * (NEW_SESSION_TICKET + ticket);
        let fragment = self.max_fragment_size.map_or(MAX_FRAGMENT_LEN, |size| {
            size.saturating_sub(PACKET_OVERHEAD).max(1)
        });
        Some(crate::budget::handshake_room(
            chain + names + tickets,
            fragment,
        ))
    }
}

#[cfg(feature = "std")]
mod connection {
    use core::fmt;
    use core::fmt::{Debug, Formatter};
    use core::ops::{Deref, DerefMut};
    use std::io;

    use super::{
        Accepted, Accepting, EarlyDataState, ServerConfig, ServerConnectionData,
        ServerExtensionsInput,
    };
    use crate::common_state::{CommonState, Context, Side};
    use crate::conn::{ConnectionCommon, ConnectionCore};
    use crate::error::Error;
    use crate::server::hs;
    use crate::suites::ExtractedSecrets;
    use crate::sync::Arc;
    use crate::vecbuf::ChunkVecBuffer;

    /// Allows reading of early data in resumed TLS1.3 connections.
    ///
    /// "Early data" is also known as "0-RTT data".
    ///
    /// This structure implements [`std::io::Read`].
    pub struct ReadEarlyData<'a> {
        early_data: &'a mut EarlyDataState,
    }

    impl<'a> ReadEarlyData<'a> {
        fn new(early_data: &'a mut EarlyDataState) -> Self {
            ReadEarlyData { early_data }
        }
    }

    impl io::Read for ReadEarlyData<'_> {
        fn read(&mut self, buf: &mut [u8]) -> io::Result<usize> {
            self.early_data.read(buf)
        }

        #[cfg(read_buf)]
        fn read_buf(&mut self, cursor: core::io::BorrowedCursor<'_, u8>) -> io::Result<()> {
            self.early_data.read_buf(cursor)
        }
    }

    /// This represents a single TLS server connection.
    ///
    /// Send TLS-protected data to the peer using the `io::Write` trait implementation.
    /// Read data from the peer using the `io::Read` trait implementation.
    pub struct ServerConnection {
        pub(crate) inner: ConnectionCommon<ServerConnectionData>,
    }

    impl ServerConnection {
        /// Make a new ServerConnection.  `config` controls how
        /// we behave in the TLS protocol.
        pub fn new(config: Arc<ServerConfig>) -> Result<Self, Error> {
            Ok(Self {
                inner: ConnectionCommon::from(ConnectionCore::for_server(
                    config,
                    ServerExtensionsInput::default(),
                    None,
                )?),
            })
        }

        /// Make a new ServerConnection whose buffers are paid from `budget`:
        /// see the [`budget`](crate::budget) module.
        pub fn with_budget(
            config: Arc<ServerConfig>,
            budget: crate::budget::BudgetHandle,
        ) -> Result<Self, Error> {
            Ok(Self {
                inner: ConnectionCommon::from(ConnectionCore::for_server(
                    config,
                    ServerExtensionsInput::default(),
                    Some(budget),
                )?),
            })
        }

        /// Retrieves the server name, if any, used to select the certificate and
        /// private key.
        ///
        /// This returns `None` until some time after the client's server name indication
        /// (SNI) extension value is processed during the handshake. It will never be
        /// `None` when the connection is ready to send or process application data,
        /// unless the client does not support SNI.
        ///
        /// This is useful for application protocols that need to enforce that the
        /// server name matches an application layer protocol hostname. For
        /// example, HTTP/1.1 servers commonly expect the `Host:` header field of
        /// every request on a connection to match the hostname in the SNI extension
        /// when the client provides the SNI extension.
        ///
        /// The server name is also used to match sessions during session resumption.
        pub fn server_name(&self) -> Option<&str> {
            self.inner.core.get_sni_str()
        }

        /// Application-controlled portion of the resumption ticket supplied by the client, if any.
        ///
        /// Recovered from the prior session's `set_resumption_data`. Integrity is guaranteed by rustls.
        ///
        /// Returns `Some` if and only if a valid resumption ticket has been received from the client.
        pub fn received_resumption_data(&self) -> Option<&[u8]> {
            self.inner
                .core
                .data
                .received_resumption_data
                .as_ref()
                .map(|x| &x[..])
        }

        /// Set the resumption data to embed in future resumption tickets supplied to the client.
        ///
        /// Defaults to the empty byte string. Must be less than 2^15 bytes to allow room for other
        /// data. Should be called while `is_handshaking` returns true to ensure all transmitted
        /// resumption tickets are affected.
        ///
        /// Integrity will be assured by rustls, but the data will be visible to the client. If secrecy
        /// from the client is desired, encrypt the data separately.
        pub fn set_resumption_data(&mut self, data: &[u8]) {
            assert!(data.len() < 2usize.pow(15));
            self.inner.core.data.resumption_data = data.into();
        }

        /// Explicitly discard early data, notifying the client
        ///
        /// Useful if invariants encoded in `received_resumption_data()` cannot be respected.
        ///
        /// Must be called while `is_handshaking` is true.
        pub fn reject_early_data(&mut self) {
            self.inner.core.reject_early_data()
        }

        /// Returns an `io::Read` implementer you can read bytes from that are
        /// received from a client as TLS1.3 0RTT/"early" data, during the handshake.
        ///
        /// This returns `None` in many circumstances, such as :
        ///
        /// - Early data is disabled if [`ServerConfig::max_early_data_size`] is zero (the default).
        /// - The session negotiated with the client is not TLS1.3.
        /// - The client just doesn't support early data.
        /// - The connection doesn't resume an existing session.
        /// - The client hasn't sent a full ClientHello yet.
        pub fn early_data(&mut self) -> Option<ReadEarlyData<'_>> {
            let data = &mut self.inner.core.data;
            if data.early_data.was_accepted() {
                Some(ReadEarlyData::new(&mut data.early_data))
            } else {
                None
            }
        }

        /// Return true if the connection was made with a `ServerConfig` that is FIPS compatible.
        ///
        /// This is different from [`crate::crypto::CryptoProvider::fips()`]:
        /// it is concerned only with cryptography, whereas this _also_ covers TLS-level
        /// configuration that NIST recommends, as well as ECH HPKE suites if applicable.
        pub fn fips(&self) -> bool {
            self.inner.core.common_state.fips
        }

        /// Extract secrets, so they can be used when configuring kTLS, for example.
        /// Should be used with care as it exposes secret key material.
        pub fn dangerous_extract_secrets(self) -> Result<ExtractedSecrets, Error> {
            self.inner.dangerous_extract_secrets()
        }
    }

    impl Debug for ServerConnection {
        fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
            f.debug_struct("ServerConnection").finish()
        }
    }

    impl Deref for ServerConnection {
        type Target = ConnectionCommon<ServerConnectionData>;

        fn deref(&self) -> &Self::Target {
            &self.inner
        }
    }

    impl DerefMut for ServerConnection {
        fn deref_mut(&mut self) -> &mut Self::Target {
            &mut self.inner
        }
    }

    impl From<ServerConnection> for crate::Connection {
        fn from(conn: ServerConnection) -> Self {
            Self::Server(conn)
        }
    }

    /// Handle a server-side connection before configuration is available.
    ///
    /// `Acceptor` allows the caller to choose a [`ServerConfig`] after reading
    /// the [`super::ClientHello`] of an incoming connection. This is useful for servers
    /// that choose different certificates or cipher suites based on the
    /// characteristics of the `ClientHello`. In particular it is useful for
    /// servers that need to do some I/O to load a certificate and its private key
    /// and don't want to use the blocking interface provided by
    /// [`super::ResolvesServerCert`].
    ///
    /// Create an Acceptor with [`Acceptor::default()`].
    ///
    /// # Example
    ///
    /// ```no_run
    /// # #[cfg(feature = "ring")] {
    /// # fn choose_server_config(
    /// #     _: rustls::server::ClientHello,
    /// # ) -> std::sync::Arc<rustls::ServerConfig> {
    /// #     unimplemented!();
    /// # }
    /// # #[allow(unused_variables)]
    /// # fn main() {
    /// use rustls::server::{Acceptor, ServerConfig};
    /// let listener = std::net::TcpListener::bind("127.0.0.1:0").unwrap();
    /// for stream in listener.incoming() {
    ///     let mut stream = stream.unwrap();
    ///     let mut acceptor = Acceptor::default();
    ///     let mut accepted = loop {
    ///         acceptor.read_tls(&mut stream).unwrap();
    ///         if let Some(accepted) = acceptor.accept().unwrap() {
    ///             break accepted;
    ///         }
    ///     };
    ///
    ///     // For some user-defined choose_server_config:
    ///     let config = choose_server_config(accepted.client_hello());
    ///     let conn = accepted
    ///         .into_connection(config)
    ///         .unwrap();
    ///
    ///     // Proceed with handling the ServerConnection.
    /// }
    /// # }
    /// # }
    /// ```
    pub struct Acceptor {
        inner: Option<ConnectionCommon<ServerConnectionData>>,
        failed: bool,
    }

    impl Default for Acceptor {
        /// Return an empty Acceptor, ready to receive bytes from a new client connection.
        fn default() -> Self {
            Self {
                failed: false,
                inner: Some(
                    ConnectionCore::new(
                        crate::conn::state::StateBox::new(
                            Accepting,
                            crate::budget::Paid::default(),
                        ),
                        ServerConnectionData::default(),
                        CommonState::new(Side::Server),
                    )
                    .into(),
                ),
            }
        }
    }

    impl Acceptor {
        /// An empty Acceptor whose connection's buffers are paid from
        /// `budget`, from the first byte it reads: see the
        /// [`budget`](crate::budget) module.
        pub fn with_budget(budget: crate::budget::BudgetHandle) -> Self {
            let mut common = CommonState::new(Side::Server);
            common.pay_from(Some(budget));
            Self {
                failed: false,
                inner: Some(
                    ConnectionCore::new(
                        crate::conn::state::StateBox::new(
                            Accepting,
                            crate::budget::Paid::default(),
                        ),
                        ServerConnectionData::default(),
                        common,
                    )
                    .into(),
                ),
            }
        }

        /// Read TLS content from `rd`.
        ///
        /// Returns an error if this `Acceptor` has already yielded an [`Accepted`]. For more details,
        /// refer to [`Connection::read_tls()`].
        ///
        /// [`Connection::read_tls()`]: crate::Connection::read_tls
        pub fn read_tls(&mut self, rd: &mut dyn io::Read) -> Result<usize, io::Error> {
            if self.failed {
                return Err(io::Error::from(io::ErrorKind::Other));
            }
            match &mut self.inner {
                Some(conn) => conn.read_tls(rd),
                None => Err(io::Error::from(io::ErrorKind::Other)),
            }
        }

        /// Takes the queued output after an error, consuming the failed
        /// connection without allocating.
        pub fn take_alert(&mut self) -> Option<AcceptedAlert> {
            self.inner.take().map(AcceptedAlert::from)
        }

        /// Whether the last [`Self::accept`] found the `ClientHello` whole but
        /// the budget had no room for what parsing it allocates: call
        /// [`Self::accept`] again once memory frees, before reading more.
        pub fn wants_budget(&self) -> bool {
            self.inner.as_ref().is_some_and(|conn| conn.wants_budget())
        }

        /// Check if a `ClientHello` message has been received.
        ///
        /// Returns `Ok(None)` if the complete `ClientHello` has not yet been received.
        /// Do more I/O and then call this function again. With a budget, the
        /// room for what parsing the hello allocates is charged before it is
        /// parsed, and kept by the [`Accepted`] while it holds the hello; without
        /// that room this returns `Ok(None)` and [`Self::wants_budget`] says so.
        ///
        /// Returns `Ok(Some(accepted))` if the connection has been accepted. Call
        /// `accepted.into_connection()` to continue. Do not call this function again.
        ///
        /// Returns an error if processing failed. Call [`Self::take_alert`] to
        /// obtain any queued alert and send it to the client. Do not call
        /// `accept()` again after an error.
        pub fn accept(&mut self) -> Result<Option<Accepted>, Error> {
            if self.failed {
                return Err(Error::HandshakeNotComplete);
            }
            let Some(mut connection) = self.inner.take() else {
                return Err(Error::General("Acceptor polled after completion".into()));
            };

            let message = match connection.first_handshake_message() {
                Ok(Some(msg)) => msg,
                Ok(None) => {
                    self.inner = Some(connection);
                    return Ok(None);
                }
                Err(err) => {
                    self.failed = true;
                    self.inner = Some(connection);
                    return Err(err);
                }
            };

            let mut cx = Context::from(&mut connection);
            if let Err(err) = hs::process_client_hello(&message, false, &mut cx) {
                self.failed = true;
                self.inner = Some(connection);
                return Err(err);
            }

            Ok(Some(Accepted {
                failed: false,
                inner: Some(super::AcceptedInner {
                    connection,
                    message,
                    state_paid: None,
                }),
            }))
        }
    }

    /// Represents a TLS alert resulting from handling the client's `ClientHello` message.
    ///
    /// After [`Acceptor::accept()`] returns an error, [`Acceptor::take_alert`]
    /// moves the queued output into this value for [`AcceptedAlert::write()`].
    ///
    /// Taking the queue from its owner allocates nothing.
    pub struct AcceptedAlert(ChunkVecBuffer);

    impl AcceptedAlert {
        /// How many bytes are left to send.
        pub fn len(&self) -> usize {
            self.0.len()
        }

        /// Whether nothing is left to send.
        pub fn is_empty(&self) -> bool {
            self.0.is_empty()
        }

        /// Send the alert to the client.
        ///
        /// To account for short writes this function should be called repeatedly until it
        /// returns `Ok(0)` or an error.
        pub fn write(&mut self, wr: &mut dyn io::Write) -> Result<usize, io::Error> {
            self.0.write_to(wr)
        }

        /// Send the alert to the client.
        ///
        /// This function will invoke the writer until the buffer is empty.
        pub fn write_all(&mut self, wr: &mut dyn io::Write) -> Result<(), io::Error> {
            while self.write(wr)? != 0 {}
            Ok(())
        }
    }

    impl From<ConnectionCommon<ServerConnectionData>> for AcceptedAlert {
        fn from(conn: ConnectionCommon<ServerConnectionData>) -> Self {
            Self(conn.core.common_state.sendable_tls)
        }
    }

    impl Debug for AcceptedAlert {
        fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
            f.debug_struct("AcceptedAlert").finish()
        }
    }
}

#[cfg(feature = "std")]
pub use connection::{AcceptedAlert, Acceptor, ReadEarlyData, ServerConnection};

/// Unbuffered version of `ServerConnection`
///
/// See the [`crate::unbuffered`] module docs for more details
pub struct UnbufferedServerConnection {
    inner: UnbufferedConnectionCommon<ServerConnectionData>,
}

impl UnbufferedServerConnection {
    /// Make a new ServerConnection. `config` controls how we behave in the TLS protocol.
    pub fn new(config: Arc<ServerConfig>) -> Result<Self, Error> {
        Ok(Self {
            inner: UnbufferedConnectionCommon::from(ConnectionCore::for_server(
                config,
                ServerExtensionsInput::default(),
                None,
            )?),
        })
    }

    /// Creates an unbuffered server whose protocol-state allocation and
    /// record buffers are paid from `budget`. The initial state is admitted
    /// before it is constructed.
    pub fn with_budget(
        config: Arc<ServerConfig>,
        budget: crate::budget::BudgetHandle,
    ) -> Result<Self, Error> {
        Ok(Self {
            inner: UnbufferedConnectionCommon::from(ConnectionCore::for_server(
                config,
                ServerExtensionsInput::default(),
                Some(budget),
            )?),
        })
    }

    /// Extract secrets, so they can be used when configuring kTLS, for example.
    /// Should be used with care as it exposes secret key material.
    #[deprecated = "dangerous_extract_secrets() does not support session tickets or \
                    key updates, use dangerous_into_kernel_connection() instead"]
    pub fn dangerous_extract_secrets(self) -> Result<ExtractedSecrets, Error> {
        self.inner.dangerous_extract_secrets()
    }

    /// Extract secrets and an [`KernelConnection`] object.
    ///
    /// This allows you use rustls to manage keys and then manage encryption and
    /// decryption yourself (e.g. for kTLS).
    ///
    /// Should be used with care as it exposes secret key material.
    ///
    /// See the [`crate::kernel`] documentations for details on prerequisites
    /// for calling this method.
    pub fn dangerous_into_kernel_connection(
        self,
    ) -> Result<(ExtractedSecrets, KernelConnection<ServerConnectionData>), Error> {
        self.inner.core.dangerous_into_kernel_connection()
    }
}

impl Deref for UnbufferedServerConnection {
    type Target = UnbufferedConnectionCommon<ServerConnectionData>;

    fn deref(&self) -> &Self::Target {
        &self.inner
    }
}

impl DerefMut for UnbufferedServerConnection {
    fn deref_mut(&mut self) -> &mut Self::Target {
        &mut self.inner
    }
}

impl UnbufferedConnectionCommon<ServerConnectionData> {
    pub(crate) fn pop_early_data(&mut self) -> Option<Vec<u8>> {
        self.core.data.early_data.pop()
    }

    pub(crate) fn peek_early_data(&self) -> Option<&[u8]> {
        self.core.data.early_data.peek()
    }
}

/// Represents a `ClientHello` message received through the [`Acceptor`].
///
/// Contains the state required to resume the connection through [`Accepted::into_connection()`].
pub struct Accepted {
    inner: Option<AcceptedInner>,
    failed: bool,
}

struct AcceptedInner {
    // The hello first: fields drop in order, and the connection holds the
    // room charged for what the hello took to parse.
    message: Message<'static>,
    connection: ConnectionCommon<ServerConnectionData>,
    state_paid: Option<Paid>,
}

impl Accepted {
    /// Get the [`ClientHello`] for this connection.
    pub fn client_hello(&self) -> ClientHello<'_> {
        self.inner
            .as_ref()
            .expect("hello already answered")
            .client_hello()
    }

    /// Takes the queued output after a failed conversion. The accepted
    /// hello and connection are consumed without allocating.
    #[cfg(feature = "std")]
    pub fn take_alert(&mut self) -> Option<AcceptedAlert> {
        self.inner.take().map(|inner| {
            let AcceptedInner {
                message,
                connection,
                state_paid,
            } = inner;
            drop(message);
            let alert = AcceptedAlert::from(connection);
            drop(state_paid);
            alert
        })
    }

    /// Convert the accepted hello using caller-owned storage. Budget
    /// refusal leaves it available for another attempt; success consumes it.
    /// Other failures are terminal: take the alert and drop this value.
    #[cfg(feature = "std")]
    pub fn into_connection(
        &mut self,
        config: Arc<ServerConfig>,
    ) -> Result<ServerConnection, IntoConnectionError> {
        Ok(ServerConnection {
            inner: self.answer(config)?,
        })
    }

    /// Convert the accepted hello to the unbuffered API. Budget refusal
    /// leaves the hello available for another attempt.
    #[cfg(feature = "std")]
    pub fn into_unbuffered(
        &mut self,
        config: Arc<ServerConfig>,
    ) -> Result<UnbufferedServerConnection, IntoConnectionError> {
        if self.failed {
            return Err(IntoConnectionError::Failed(Error::HandshakeNotComplete));
        }
        let inner = self.inner.as_mut().expect("hello already answered");
        if inner.connection.holds_input() {
            let err = inner.connection.send_fatal_alert(
                AlertDescription::UnexpectedMessage,
                PeerMisbehaved::DataAfterClientHello,
            );
            self.failed = true;
            return Err(IntoConnectionError::Failed(err));
        }
        Ok(UnbufferedServerConnection {
            inner: self.answer(config)?.into_unbuffered(),
        })
    }

    #[cfg(feature = "std")]
    fn answer(
        &mut self,
        config: Arc<ServerConfig>,
    ) -> Result<ConnectionCommon<ServerConnectionData>, IntoConnectionError> {
        if self.failed {
            return Err(IntoConnectionError::Failed(Error::HandshakeNotComplete));
        }
        let inner = self.inner.as_mut().expect("hello already answered");
        let new = match inner.answer(config) {
            Ok(new) => new,
            Err(error) => {
                self.failed = matches!(error, IntoConnectionError::Failed(_));
                return Err(error);
            }
        };
        let AcceptedInner {
            message,
            mut connection,
            state_paid,
        } = self.inner.take().unwrap();
        drop(message);
        connection.core.common_state.release_step();
        connection.replace_state(StateBox::new(
            new,
            state_paid.expect("state admitted before dispatch"),
        ));
        Ok(connection)
    }
}

impl AcceptedInner {
    fn client_hello(&self) -> ClientHello<'_> {
        let payload = Self::client_hello_payload(&self.message);
        let ch = ClientHello {
            server_name: self.connection.core.data.get_sni_str(),
            signature_schemes: payload
                .signature_schemes
                .as_deref()
                .expect("validated ClientHello"),
            alpn: payload.protocols.as_ref(),
            server_cert_types: payload.server_certificate_types.as_deref(),
            client_cert_types: payload.client_certificate_types.as_deref(),
            cipher_suites: &payload.cipher_suites,
            certificate_authorities: payload.certificate_authority_names.as_deref(),
            named_groups: payload.named_groups.as_deref(),
        };

        trace!("Accepted::client_hello(): {ch:#?}");
        ch
    }

    /// Answers the hello with `config`: the connection, with the server's
    /// flight queued.
    #[cfg(feature = "std")]
    fn answer(
        &mut self,
        config: Arc<ServerConfig>,
    ) -> Result<hs::NextState<'static>, IntoConnectionError> {
        if let Err(err) = self
            .connection
            .set_max_fragment_size(config.max_fragment_size)
        {
            // We have a connection here, but it won't contain an alert since the error
            // is with the fragment size configured in the `ServerConfig`.
            return Err(IntoConnectionError::Failed(err));
        }

        self.connection.enable_secret_extraction = config.enable_secret_extraction;
        self.connection.bound_handshake(config.handshake_room());

        if self.state_paid.is_none() {
            self.state_paid = match StateBox::<ServerConnectionData>::reserve::<
                hs::NextState<'static>,
            >(&self.connection.core.common_state.account)
            {
                Ok(paid) => Some(paid),
                Err(_) => return Err(IntoConnectionError::Unpaid),
            };
        }
        let state = hs::ExpectClientHello::new(config, ServerExtensionsInput::default());
        let mut cx = hs::ServerContext::from(&mut self.connection);

        let ch = Self::client_hello_payload(&self.message);
        let handled = state.with_certified_key(
            ch.signature_schemes
                .as_deref()
                .expect("validated ClientHello"),
            ch,
            &self.message,
            &mut cx,
        );
        let new = match handled {
            Err(hs::FlightUnpaid) => return Err(IntoConnectionError::Unpaid),
            Ok(handled) => handled.and_then(|new| {
                self.connection
                    .core
                    .common_state
                    .output_paid()
                    .map(|()| new)
            }),
        };
        new.map(|new| new.into_owned())
            .map_err(IntoConnectionError::Failed)
    }

    fn client_hello_payload<'a>(message: &'a Message<'_>) -> &'a ClientHelloPayload {
        match &message.payload {
            crate::msgs::message::MessagePayload::Handshake { parsed, .. } => match &parsed.0 {
                crate::msgs::handshake::HandshakePayload::ClientHello(ch) => ch,
                _ => unreachable!(),
            },
            _ => unreachable!(),
        }
    }
}

impl Debug for Accepted {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        f.debug_struct("Accepted").finish()
    }
}

/// Why [`Accepted::into_connection`] made no connection.
#[cfg(feature = "std")]
#[derive(Debug)]
pub enum IntoConnectionError {
    /// Configuration-dependent validation of the `ClientHello` failed, or the
    /// handshake did. This is terminal. Obtain the queued output with
    /// [`Accepted::take_alert`] and drop the accepted hello.
    Failed(Error),
    /// The connection's [`BufferBudget`](crate::budget::BufferBudget) had no room for the
    /// state or handshake flight. The hello and protocol state are preserved,
    /// along with any admitted state reservation. Convert the `Accepted`
    /// again once the budget has room. Refusal allocates nothing.
    Unpaid,
}

#[cfg(feature = "std")]
struct Accepting;

#[cfg(feature = "std")]
impl State<ServerConnectionData> for Accepting {
    fn handle(
        self: Box<Self>,
        _cx: &mut hs::ServerContext<'_>,
        _m: Message<'_>,
    ) -> Result<Box<dyn State<ServerConnectionData>>, Error> {
        Err(Error::General("unreachable state".into()))
    }
}

#[derive(Default)]
pub(super) enum EarlyDataState {
    #[default]
    New,
    Accepted {
        received: ChunkVecBuffer,
        left: usize,
    },
    Rejected,
}

impl EarlyDataState {
    pub(super) fn reject(&mut self) {
        *self = Self::Rejected;
    }

    /// Accepts up to `max_size` bytes of early data, kept in a buffer paid
    /// from `account`.
    pub(super) fn accept(&mut self, max_size: usize, account: &Account) {
        *self = Self::Accepted {
            received: ChunkVecBuffer::paid_with(Some(max_size), Paid::open(account)),
            left: max_size,
        };
    }

    #[cfg(feature = "std")]
    fn was_accepted(&self) -> bool {
        matches!(self, Self::Accepted { .. })
    }

    pub(super) fn was_rejected(&self) -> bool {
        matches!(self, Self::Rejected)
    }

    fn peek(&self) -> Option<&[u8]> {
        match self {
            Self::Accepted { received, .. } => received.peek(),
            _ => None,
        }
    }

    fn pop(&mut self) -> Option<Vec<u8>> {
        match self {
            Self::Accepted { received, .. } => received.pop(),
            _ => None,
        }
    }

    #[cfg(feature = "std")]
    fn read(&mut self, buf: &mut [u8]) -> io::Result<usize> {
        match self {
            Self::Accepted { received, .. } => received.read(buf),
            _ => Err(io::Error::from(io::ErrorKind::BrokenPipe)),
        }
    }

    #[cfg(read_buf)]
    fn read_buf(&mut self, cursor: core::io::BorrowedCursor<'_, u8>) -> io::Result<()> {
        match self {
            Self::Accepted { received, .. } => received.read_buf(cursor),
            _ => Err(io::Error::from(io::ErrorKind::BrokenPipe)),
        }
    }

    /// Keeps received early data: `Ok(false)` if it is more than was
    /// accepted, and [`Error::BudgetExhausted`] if the budget has no room
    /// for it, which fails the connection.
    pub(super) fn take_received_plaintext(&mut self, bytes: Payload<'_>) -> Result<bool, Error> {
        let bytes = bytes.bytes();
        let available = bytes.len();
        let Self::Accepted { received, left } = self else {
            return Ok(false);
        };

        if received.apply_limit(available) != available || available > *left {
            return Ok(false);
        }

        if !received.append_with(available, || bytes.to_vec()) {
            return Err(Error::BudgetExhausted);
        }
        *left -= available;
        Ok(true)
    }
}

impl Debug for EarlyDataState {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        match self {
            Self::New => write!(f, "EarlyDataState::New"),
            Self::Accepted { received, left } => write!(
                f,
                "EarlyDataState::Accepted {{ received: {}, left: {} }}",
                received.len(),
                left
            ),
            Self::Rejected => write!(f, "EarlyDataState::Rejected"),
        }
    }
}

impl ConnectionCore<ServerConnectionData> {
    pub(crate) fn for_server(
        config: Arc<ServerConfig>,
        extra_exts: ServerExtensionsInput<'static>,
        account: Account,
    ) -> Result<Self, Error> {
        let paid = StateBox::<ServerConnectionData>::reserve::<hs::NextState<'static>>(&account)?;
        let mut common = CommonState::new(Side::Server);
        common.pay_from(account);
        common.set_max_fragment_size(config.max_fragment_size)?;
        common.enable_secret_extraction = config.enable_secret_extraction;
        common.fips = config.fips();
        common.bound_handshake(config.handshake_room());
        Ok(Self::new(
            StateBox::new(
                hs::NextState::from(hs::ExpectClientHello::new(config, extra_exts)),
                paid,
            ),
            ServerConnectionData::default(),
            common,
        ))
    }

    #[cfg(feature = "std")]
    pub(crate) fn reject_early_data(&mut self) {
        assert!(
            self.common_state.is_handshaking(),
            "cannot retroactively reject early data"
        );
        self.data.early_data.reject();
    }

    #[cfg(feature = "std")]
    pub(crate) fn get_sni_str(&self) -> Option<&str> {
        self.data.get_sni_str()
    }
}

/// A validated DNS name retained without a second heap allocation.
#[derive(Debug)]
pub(super) struct NormalizedServerName {
    bytes: [u8; 253],
    len: u8,
}

impl NormalizedServerName {
    pub(super) fn new(name: &DnsName<'_>) -> Self {
        let name: &str = name.as_ref();
        let mut bytes = [0; 253];
        bytes[..name.len()].copy_from_slice(name.as_bytes());
        bytes[..name.len()].make_ascii_lowercase();
        Self {
            bytes,
            len: name.len() as u8,
        }
    }

    fn as_str(&self) -> &str {
        core::str::from_utf8(&self.bytes[..usize::from(self.len)])
            .expect("a validated DNS name is ASCII")
    }

    pub(super) fn as_dns_name(&self) -> DnsName<'_> {
        DnsName::try_from(self.as_str()).expect("the retained DNS name is valid")
    }
}

/// State associated with a server connection.
#[derive(Default, Debug)]
pub struct ServerConnectionData {
    pub(super) sni: Option<NormalizedServerName>,
    pub(super) received_resumption_data: Option<Vec<u8>>,
    pub(super) resumption_data: Vec<u8>,
    pub(super) early_data: EarlyDataState,
}

impl ServerConnectionData {
    pub(super) fn get_sni_str(&self) -> Option<&str> {
        self.sni.as_ref().map(NormalizedServerName::as_str)
    }
}

impl crate::conn::SideData for ServerConnectionData {}

#[cfg(feature = "std")]
#[cfg(test)]
mod tests {
    use std::format;

    use super::*;

    // these branches not reachable externally, unless something else goes wrong.
    #[test]
    fn test_read_in_new_state() {
        assert_eq!(
            format!("{:?}", EarlyDataState::default().read(&mut [0u8; 5])),
            "Err(Kind(BrokenPipe))"
        );
    }

    #[cfg(read_buf)]
    #[test]
    fn test_read_buf_in_new_state() {
        use core::io::BorrowedBuf;

        let mut buf = [0u8; 5];
        let mut buf: BorrowedBuf<'_, u8> = buf.as_mut_slice().into();
        assert_eq!(
            format!("{:?}", EarlyDataState::default().read_buf(buf.unfilled())),
            "Err(Kind(BrokenPipe))"
        );
    }
}

#[cfg(all(test, feature = "std", feature = "ring"))]
mod retention_costs {
    use super::*;
    use crate::budget::costs::{
        alloc,
        cost::{Charged, Costs, Linear},
    };
    use crate::budget::{BudgetHandle, BufferBudget};
    use crate::common_state::Context;
    use crate::common_state::SelectedProtocol;
    use crate::msgs::handshake::{
        ClientHelloPayload, HandshakeMessagePayload, HandshakePayload, ServerExtensions,
        ServerExtensionsInput,
    };
    use crate::msgs::message::{InboundPlainMessage, MessagePayload};
    use ::alloc::borrow::ToOwned;
    use ::alloc::vec;
    use core::sync::atomic::{AtomicIsize, AtomicUsize, Ordering};

    const NO_REQUESTS: Linear = Linear {
        num: 0,
        den: 1,
        fixed: 0,
    };

    struct RefundBudget {
        used: AtomicUsize,
        previous: AtomicIsize,
        limit: usize,
    }

    impl BufferBudget for RefundBudget {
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
            let live = self.previous.load(Ordering::Relaxed) as i128 + alloc::live_now();
            assert!(
                live <= after as i128,
                "hello storage refunded before it was freed"
            );
        }
    }

    fn name_bytes() -> [u8; 253] {
        let mut bytes = [b'A'; 253];
        for dot in [63, 127, 191] {
            bytes[dot] = b'.';
        }
        bytes
    }

    #[test]
    fn maximum_names_and_selected_protocols_stay_inline() {
        let bytes = name_bytes();
        let dns = DnsName::try_from(core::str::from_utf8(&bytes).unwrap()).unwrap();
        let mut costs = Costs::new("maximum inline SNI and ALPN");
        costs.step(253 + 255, 0, NO_REQUESTS, || {
            let name = NormalizedServerName::new(&dns);
            assert_eq!(name.as_str().len(), 253);
            assert!(name
                .as_str()
                .bytes()
                .all(|byte| byte == b'a' || byte == b'.'));
            assert!(name.as_str().eq_ignore_ascii_case(dns.as_ref()));
            assert_eq!(name.as_dns_name().as_ref(), name.as_str());
            for len in [1, 255] {
                let bytes = [19; 255];
                let protocol = SelectedProtocol::new(&bytes[..len]).unwrap();
                assert_eq!(protocol.as_ref(), &bytes[..len]);
            }
            assert!(matches!(
                SelectedProtocol::new(&[19; 256]),
                Err(Error::InvalidMessage(
                    crate::InvalidMessage::MessageTooLarge
                ))
            ));
            assert!(matches!(
                SelectedProtocol::new(&[]),
                Err(Error::InvalidMessage(
                    crate::InvalidMessage::InvalidEmptyPayload
                ))
            ));
            Charged::new((), 0)
        });
        costs.print();
    }

    fn hello_wire(name: &str) -> Vec<u8> {
        let mut config = crate::ClientConfig::builder_with_provider(Arc::new(
            crate::crypto::ring::default_provider(),
        ))
        .with_protocol_versions(&[&crate::version::TLS13])
        .unwrap()
        .dangerous()
        .with_custom_certificate_verifier(Arc::new(crate::budget::tests::TrustAnything::default()))
        .with_no_client_auth();
        config.alpn_protocols = vec![vec![19; 255]];
        let mut client = crate::ClientConnection::new(
            Arc::new(config),
            pki_types::ServerName::try_from(name.to_owned()).unwrap(),
        )
        .unwrap();
        let wire = crate::budget::tests::from_client(&mut client);
        assert_eq!(
            wire.len(),
            5 + usize::from(u16::from_be_bytes([wire[3], wire[4]]))
        );
        wire
    }

    #[test]
    fn completed_acceptor_errors_and_clones_do_not_allocate() {
        let wire = hello_wire("testserver.com");
        let mut input = &wire[..];
        let mut acceptor = Acceptor::default();
        while !input.is_empty() {
            assert!(acceptor.read_tls(&mut input).unwrap() > 0);
        }
        drop(acceptor.accept().unwrap().unwrap());
        let mut costs = Costs::new("completed acceptor errors");
        costs.step(0, 0, NO_REQUESTS, || {
            let Err(error @ Error::General(_)) = acceptor.accept() else {
                panic!("completed acceptor accepted more input");
            };
            let copy = error.clone();
            assert!(acceptor.read_tls(&mut &wire[..]).is_err());
            drop((error, copy));
            Charged::new((), 0)
        });
        costs.print();
    }

    fn message(wire: &[u8]) -> Message<'_> {
        Message::try_from(InboundPlainMessage {
            typ: crate::ContentType::Handshake,
            version: ProtocolVersion::TLSv1_2,
            payload: &wire[5..],
        })
        .unwrap()
    }

    fn hello<'a>(message: &'a Message<'_>) -> &'a ClientHelloPayload {
        match &message.payload {
            MessagePayload::Handshake {
                parsed: HandshakeMessagePayload(HandshakePayload::ClientHello(hello)),
                ..
            } => hello,
            _ => panic!("client did not send a hello"),
        }
    }

    #[test]
    fn maximum_selected_protocol_and_extension_box_are_paid() {
        let wire = hello_wire("testserver.com");
        let message = message(&wire);
        let hello = hello(&message);
        let mut config = crate::budget::tests::server_config();
        Arc::make_mut(&mut config).alpn_protocols = vec![vec![19; 255], vec![19; 256]];
        let layout = size_of::<ServerExtensions<'static>>();
        for capacity in [layout - 1, layout + 254, layout + 255] {
            let budget = Arc::new(RefundBudget {
                used: AtomicUsize::new(0),
                previous: AtomicIsize::new(0),
                limit: capacity,
            });
            let mut common = CommonState::new(Side::Server);
            common.crypto_room = crate::budget::crypto::CryptoRoom::new(Some(
                BudgetHandle::from_shared(budget.clone()),
            ));
            let mut data = ServerConnectionData::default();
            let mut costs = Costs::new("server ALPN and extension ownership");
            let extension = costs.step(255, 0, NO_REQUESTS, || {
                assert!(common.crypto_room.reserve(capacity));
                let extension = hs::ExtensionProcessing::new(
                    ServerExtensionsInput::default(),
                    &mut common.crypto_room,
                );
                if capacity < layout {
                    assert!(matches!(extension, Err(Error::InvalidCryptoBudget)));
                    common.crypto_room.release();
                    return Charged::new(None, capacity);
                }
                let mut extension = extension.unwrap();
                let mut context = Context {
                    common: &mut common,
                    data: &mut data,
                    sendable_plaintext: None,
                };
                let result =
                    extension.process_common(&config, &mut context, &mut None, hello, None);
                if capacity < layout + 255 {
                    assert!(matches!(result, Err(Error::InvalidCryptoBudget)));
                    drop(extension);
                    common.crypto_room.release();
                    Charged::new(None, capacity)
                } else {
                    result.unwrap();
                    assert_eq!(common.get_alpn_protocol(), Some(&[19; 255][..]));
                    assert_eq!(budget.used.load(Ordering::Relaxed), layout + 255);
                    Charged::new(Some(extension), capacity)
                }
            });
            budget
                .previous
                .store(costs.live() as isize, Ordering::Relaxed);
            costs.step(0, budget.used.load(Ordering::Relaxed), NO_REQUESTS, || {
                drop(extension);
                common.crypto_room.release();
                assert_eq!(budget.used.load(Ordering::Relaxed), 0);
                Charged::new((), 0)
            });
            assert_eq!(costs.live(), 0);
            costs.print();
        }
    }

    #[test]
    fn retry_preserves_the_normalized_maximum_server_name() {
        let name = name_bytes();
        let wire = hello_wire(core::str::from_utf8(&name).unwrap());
        let first = message(&wire);
        let lower = name.map(|byte| byte.to_ascii_lowercase());
        let wire = hello_wire(core::str::from_utf8(&lower).unwrap());
        let retry = message(&wire);
        let mut other = name;
        other[252] = b'B';
        let wire = hello_wire(core::str::from_utf8(&other).unwrap());
        let changed = message(&wire);
        let mut common = CommonState::new(Side::Server);
        common.aligned_handshake = true;
        let mut data = ServerConnectionData::default();
        let mut context = Context {
            common: &mut common,
            data: &mut data,
            sendable_plaintext: None,
        };
        hs::process_client_hello(&first, false, &mut context).unwrap();
        hs::process_client_hello(&retry, true, &mut context).unwrap();
        assert_eq!(
            context.data.get_sni_str(),
            Some(core::str::from_utf8(&lower).unwrap())
        );
        assert!(matches!(
            hs::process_client_hello(&changed, true, &mut context),
            Err(Error::PeerMisbehaved(
                PeerMisbehaved::ServerNameDifferedOnRetry
            ))
        ));
    }
}

#[cfg(kani)]
#[path = "../../../verification/tls/kani/hello.rs"]
mod retention_proofs;
