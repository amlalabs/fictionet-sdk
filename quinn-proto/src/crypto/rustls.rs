use std::{io, str, sync::Arc};

use ring::aead;
pub use rustls::Error;
#[cfg(feature = "__rustls-post-quantum-test")]
use rustls::NamedGroup;
use rustls::{
    self,
    client::danger::ServerCertVerifier,
    pki_types::{CertificateDer, PrivateKeyDer, ServerName},
    quic::{Connection, KeyChange, Secrets, ServerAnswer, Suite, Version},
    CipherSuite,
};

use crate::{
    crypto::{
        self, ExportKeyingMaterialError, HeaderKey, KeyPair, Keys, ServerParameters,
        UnsupportedVersion,
    },
    transport_parameters::TransportParameters,
    version::{QUIC_V1, QUIC_V2},
    ConnectError, ConnectionId, Side, TransportError, TransportErrorCode,
};

impl From<Side> for rustls::Side {
    fn from(s: Side) -> Self {
        match s {
            Side::Client => Self::Client,
            Side::Server => Self::Server,
        }
    }
}

/// A rustls TLS session
///
/// Its state is a plain value: the rustls connection, which holds the
/// server's answer as a setting fixed for the run, and what the session
/// keeps beside it. A fork of it goes on as the original would.
#[derive(fictionet_buf::Fork)]
pub struct TlsSession {
    /// The version of the session's first flight
    original_version: u32,
    /// A client's switch to a compatible version, used for handshake and
    /// 1-RTT keys. A server's is the version its rustls connection answered
    /// the ClientHello in, which the connection keeps.
    negotiated: Option<u32>,
    got_handshake_data: bool,
    next_secrets: Option<Secrets>,
    inner: Connection,
    suite: Suite,
}

impl TlsSession {
    fn side(&self) -> Side {
        match self.inner {
            Connection::Client(_) => Side::Client,
            Connection::Server(_) => Side::Server,
        }
    }

    /// Create the Initial keys of `version` given the client's initial destination ConnectionId
    pub fn initial_keys(
        &self,
        version: u32,
        dst_cid: &ConnectionId,
        side: Side,
    ) -> Result<Keys, UnsupportedVersion> {
        Ok(initial_keys(
            interpret_version(version)?,
            *dst_cid,
            side,
            &self.suite,
        ))
    }

    /// A client's switch to a compatible version (RFC 9368 section 2.3)
    /// before handshake keys exist
    ///
    /// Handshake and 1-RTT keys then use `version`, and so does the check of
    /// the server's Chosen Version. 0-RTT keys keep the version the session
    /// started with.
    pub fn set_negotiated_version(&mut self, version: u32) -> Result<(), UnsupportedVersion> {
        let negotiated = interpret_version(version)?;
        let Connection::Client(conn) = &mut self.inner else {
            return Err(UnsupportedVersion);
        };
        conn.set_negotiated_version(negotiated)
            .map_err(|_| UnsupportedVersion)?;
        match self.negotiated {
            Some(_) => Err(UnsupportedVersion),
            None => {
                self.negotiated = Some(version);
                Ok(())
            }
        }
    }

    /// The version of handshake and 1-RTT keys: the version the session
    /// started with until a compatible version is negotiated, by a client's
    /// [`set_negotiated_version`](Self::set_negotiated_version) or by a
    /// server's [`ServerParameters::answer`] as its session reads the
    /// ClientHello
    pub fn version(&self) -> u32 {
        match &self.inner {
            Connection::Client(_) => self.negotiated.unwrap_or(self.original_version),
            // Compatible negotiation moves only between V1 and V2 (RFC 9368
            // section 2.3, `version::compatible`), whose numbers are fixed.
            Connection::Server(conn) => match conn.negotiated_version() {
                answered if interpret_version(self.original_version).ok() == Some(answered) => {
                    self.original_version
                }
                Version::V1 => QUIC_V1,
                Version::V2 => QUIC_V2,
                other => unreachable!("a server answers only in V1 or V2, not {other:?}"),
            },
        }
    }

    /// Get data negotiated during the handshake, if available
    ///
    /// Returns `None` until the connection emits `HandshakeDataReady`.
    pub fn handshake_data(&self) -> Option<HandshakeData> {
        if !self.got_handshake_data {
            return None;
        }
        Some(HandshakeData {
            protocol: self.inner.alpn_protocol().map(|x| x.into()),
            server_name: match self.inner {
                Connection::Client(_) => None,
                Connection::Server(ref session) => session.server_name().map(|x| x.into()),
            },
            #[cfg(feature = "__rustls-post-quantum-test")]
            negotiated_key_exchange_group: self
                .inner
                .negotiated_key_exchange_group()
                .expect("key exchange group is negotiated")
                .name(),
        })
    }

    /// The peer's certificate chain, if it sent one
    pub fn peer_identity(&self) -> Option<Vec<CertificateDer<'static>>> {
        self.inner
            .peer_certificates()
            .map(|v| v.iter().map(|v| v.clone().into_owned()).collect())
    }

    /// Get the 0-RTT keys if available (clients only)
    ///
    /// On the client side, this method can be used to see if 0-RTT key material is available
    /// to start sending data before the protocol handshake has completed.
    ///
    /// Returns `None` if the key material is not available. This might happen if you have
    /// not connected to this server before.
    pub fn early_crypto(&self) -> Option<(HeaderKey, crypto::PacketKey)> {
        let keys = self.inner.zero_rtt_keys()?;
        Some((
            HeaderKey::new(keys.header),
            crypto::PacketKey::new(keys.packet),
        ))
    }

    /// If the 0-RTT-encrypted data has been accepted by the peer
    pub fn early_data_accepted(&self) -> Option<bool> {
        match self.inner {
            Connection::Client(ref session) => Some(session.is_early_data_accepted()),
            _ => None,
        }
    }

    /// Returns `true` until the connection is fully established.
    pub fn is_handshaking(&self) -> bool {
        self.inner.is_handshaking()
    }

    /// Read bytes of handshake data
    ///
    /// This should be called with the contents of `CRYPTO` frames. If it returns `Ok`, the
    /// caller should call `write_handshake()` to check if the crypto protocol has anything
    /// to send to the peer. This method will only return `true` the first time that
    /// handshake data is available. Future calls will always return false.
    ///
    /// On success, returns `true` iff `self.handshake_data()` has been populated.
    ///
    /// `shared` is the run's TLS state: its random stream, its clock and its
    /// session stores.
    pub fn read_handshake(
        &mut self,
        buf: &[u8],
        shared: &mut rustls::RunState,
    ) -> Result<bool, TransportError> {
        self.inner.read_hs(buf, shared).map_err(|e| {
            if let Some(alert) = self.inner.alert() {
                TransportError {
                    code: TransportErrorCode::crypto(alert.into()),
                    frame: None,
                    reason: e.to_string(),
                }
            } else {
                TransportError::PROTOCOL_VIOLATION(format!("TLS error: {e}"))
            }
        })?;
        if !self.got_handshake_data {
            // Hack around the lack of an explicit signal from rustls to reflect ClientHello being
            // ready on incoming connections, or ALPN negotiation completing on outgoing
            // connections.
            let have_server_name = match self.inner {
                Connection::Client(_) => false,
                Connection::Server(ref session) => session.server_name().is_some(),
            };
            if self.inner.alpn_protocol().is_some() || have_server_name || !self.is_handshaking() {
                self.got_handshake_data = true;
                return Ok(true);
            }
        }
        Ok(false)
    }

    /// The peer's QUIC transport parameters
    ///
    /// These are only available after the first flight from the peer has been received.
    pub fn transport_parameters(&self) -> Result<Option<TransportParameters>, TransportError> {
        match self.inner.quic_transport_parameters() {
            None => Ok(None),
            // A client's Chosen Version is the version of its first flight
            // (RFC 9368 section 4); a server's is the negotiated version.
            Some(buf) => match TransportParameters::read_for_version(
                self.side(),
                match self.side() {
                    Side::Server => self.original_version,
                    Side::Client => self.version(),
                },
                &mut io::Cursor::new(buf),
            ) {
                Ok(params) => Ok(Some(params)),
                Err(e) => Err(e.into()),
            },
        }
    }

    /// Writes handshake bytes into the given buffer and optionally returns the negotiated keys
    ///
    /// When the handshake proceeds to the next phase, this method will return a new set of
    /// keys to encrypt data with.
    pub fn write_handshake(&mut self, buf: &mut Vec<u8>) -> Option<Keys> {
        let keys = match self.inner.write_hs(buf)? {
            KeyChange::Handshake { keys } => keys,
            KeyChange::OneRtt { keys, next } => {
                self.next_secrets = Some(next);
                keys
            }
        };
        Some(boxed_keys(keys))
    }

    /// Compute keys for the next key update
    pub fn next_1rtt_keys(&mut self) -> Option<KeyPair<crypto::PacketKey>> {
        let secrets = self.next_secrets.as_mut()?;
        let keys = secrets.next_packet_keys();
        Some(KeyPair {
            local: crypto::PacketKey::new(keys.local),
            remote: crypto::PacketKey::new(keys.remote),
        })
    }

    /// Whether `pseudo_packet`, the Retry Pseudo-Packet of a Retry of wire
    /// `version` followed by the Retry's integrity tag (RFC 9001 section
    /// 5.8), carries a valid tag
    pub fn is_valid_retry(&self, version: u32, pseudo_packet: &mut [u8]) -> bool {
        is_valid_retry(version, pseudo_packet)
    }

    /// Fill `output` with `output.len()` bytes of keying material derived
    /// from the session's secrets, using `label` and `context` for domain
    /// separation.
    ///
    /// This function will fail, returning [ExportKeyingMaterialError],
    /// if the requested output length is too large.
    pub fn export_keying_material(
        &self,
        output: &mut [u8],
        label: &[u8],
        context: &[u8],
    ) -> Result<(), ExportKeyingMaterialError> {
        self.inner
            .export_keying_material(output, label, Some(context))
            .map_err(|_| ExportKeyingMaterialError)?;
        Ok(())
    }
}

const RETRY_INTEGRITY_KEY_DRAFT: [u8; 16] = [
    0xcc, 0xce, 0x18, 0x7e, 0xd0, 0x9a, 0x09, 0xd0, 0x57, 0x28, 0x15, 0x5a, 0x6c, 0xb9, 0x6b, 0xe1,
];
const RETRY_INTEGRITY_NONCE_DRAFT: [u8; 12] = [
    0xe5, 0x49, 0x30, 0xf9, 0x7f, 0x21, 0x36, 0xf0, 0x53, 0x0a, 0x8c, 0x1c,
];

const RETRY_INTEGRITY_KEY_V1: [u8; 16] = [
    0xbe, 0x0c, 0x69, 0x0b, 0x9f, 0x66, 0x57, 0x5a, 0x1d, 0x76, 0x6b, 0x54, 0xe3, 0x68, 0xc8, 0x4e,
];
const RETRY_INTEGRITY_NONCE_V1: [u8; 12] = [
    0x46, 0x15, 0x99, 0xd3, 0x5d, 0x63, 0x2b, 0xf2, 0x23, 0x98, 0x25, 0xbb,
];

// RFC 9369 section 3.3.3
const RETRY_INTEGRITY_KEY_V2: [u8; 16] = [
    0x8f, 0xb4, 0xb0, 0x1b, 0x56, 0xac, 0x48, 0xe2, 0x60, 0xfb, 0xcb, 0xce, 0xad, 0x7c, 0xcc, 0x92,
];
const RETRY_INTEGRITY_NONCE_V2: [u8; 12] = [
    0xd8, 0x69, 0x69, 0xbc, 0x2d, 0x7c, 0x6d, 0x99, 0x90, 0xef, 0xb0, 0x4a,
];

/// The Retry Integrity Tag nonce and key of a version (RFC 9001 section 5.8,
/// RFC 9369 section 3.3.3)
fn retry_integrity(version: Version) -> Option<([u8; 12], [u8; 16])> {
    match version {
        Version::V1Draft => Some((RETRY_INTEGRITY_NONCE_DRAFT, RETRY_INTEGRITY_KEY_DRAFT)),
        Version::V1 => Some((RETRY_INTEGRITY_NONCE_V1, RETRY_INTEGRITY_KEY_V1)),
        Version::V2 => Some((RETRY_INTEGRITY_NONCE_V2, RETRY_INTEGRITY_KEY_V2)),
        _ => None,
    }
}

/// Authentication data for (rustls) TLS session
pub struct HandshakeData {
    /// The negotiated application protocol, if ALPN is in use
    ///
    /// Guaranteed to be set if a nonempty list of protocols was specified for this connection.
    pub protocol: Option<Vec<u8>>,
    /// The server name specified by the client, if any
    ///
    /// Always `None` for outgoing connections
    pub server_name: Option<String>,
    /// The key exchange group negotiated with the peer
    #[cfg(feature = "__rustls-post-quantum-test")]
    pub negotiated_key_exchange_group: NamedGroup,
}

/// A QUIC-compatible TLS client configuration
///
/// Quinn implicitly constructs a `QuicClientConfig` with reasonable defaults within
/// [`ClientConfig::with_root_certificates()`][root_certs].
/// Alternatively, `QuicClientConfig`'s [`TryFrom`] implementation can be used to wrap around a
/// custom [`rustls::ClientConfig`], in which case care should be taken around certain points:
///
/// - If `enable_early_data` is not set to true, then sending 0-RTT data will not be possible on
///   outgoing connections.
/// - The [`rustls::ClientConfig`] must have TLS 1.3 support enabled for conversion to succeed.
///
/// The object in the `resumption` field of the inner [`rustls::ClientConfig`] determines whether
/// calling `into_0rtt` on outgoing connections returns `Ok` or `Err`. It typically allows
/// `into_0rtt` to proceed if it recognizes the server name, and defaults to an in-memory cache of
/// 256 server names.
///
/// [root_certs]: crate::config::ClientConfig::with_root_certificates()
pub struct QuicClientConfig {
    pub(crate) inner: Arc<rustls::ClientConfig>,
    initial: Suite,
}

impl QuicClientConfig {
    /// Initialize a sane QUIC-compatible TLS client configuration
    ///
    /// QUIC requires that TLS 1.3 be enabled. Advanced users can use any [`rustls::ClientConfig`] that
    /// satisfies this requirement.
    pub(crate) fn new(verifier: Arc<dyn ServerCertVerifier>) -> Self {
        let inner = Self::inner(verifier);
        Self {
            // We're confident that the *ring* default provider contains TLS13_AES_128_GCM_SHA256
            initial: initial_suite_from_provider(inner.crypto_provider())
                .expect("no initial cipher suite found"),
            inner: Arc::new(inner),
        }
    }

    /// Initialize a QUIC-compatible TLS client configuration with a separate initial cipher suite
    ///
    /// This is useful if you want to avoid the initial cipher suite for traffic encryption.
    pub fn with_initial(
        inner: Arc<rustls::ClientConfig>,
        initial: Suite,
    ) -> Result<Self, NoInitialCipherSuite> {
        match initial.suite.common.suite {
            CipherSuite::TLS13_AES_128_GCM_SHA256 => Ok(Self { inner, initial }),
            _ => Err(NoInitialCipherSuite { specific: true }),
        }
    }

    pub(crate) fn inner(verifier: Arc<dyn ServerCertVerifier>) -> rustls::ClientConfig {
        let mut config = rustls::ClientConfig::builder_with_provider(configured_provider())
            .with_protocol_versions(&[&rustls::version::TLS13])
            .unwrap() // The default providers support TLS 1.3
            .dangerous()
            .with_custom_certificate_verifier(verifier)
            .with_no_client_auth();

        config.enable_early_data = true;
        config
    }
}

impl QuicClientConfig {
    /// Start a client session with this configuration.
    pub fn start_session(
        self: Arc<Self>,
        version: u32,
        server_name: &str,
        params: &TransportParameters,
        shared: &mut rustls::RunState,
    ) -> Result<TlsSession, ConnectError> {
        let wire_version = version;
        let version = interpret_version(version)?;
        Ok(TlsSession {
            original_version: wire_version,
            negotiated: None,
            got_handshake_data: false,
            next_secrets: None,
            inner: rustls::quic::Connection::Client(
                rustls::quic::ClientConnection::new(
                    self.inner.clone(),
                    version,
                    ServerName::try_from(server_name)
                        .map_err(|_| ConnectError::InvalidServerName(server_name.into()))?
                        .to_owned(),
                    to_vec(params),
                    shared,
                )
                .unwrap(),
            ),
            suite: self.initial,
        })
    }
}

impl TryFrom<rustls::ClientConfig> for QuicClientConfig {
    type Error = NoInitialCipherSuite;

    fn try_from(inner: rustls::ClientConfig) -> Result<Self, Self::Error> {
        Arc::new(inner).try_into()
    }
}

impl TryFrom<Arc<rustls::ClientConfig>> for QuicClientConfig {
    type Error = NoInitialCipherSuite;

    fn try_from(inner: Arc<rustls::ClientConfig>) -> Result<Self, Self::Error> {
        Ok(Self {
            initial: initial_suite_from_provider(inner.crypto_provider())
                .ok_or(NoInitialCipherSuite { specific: false })?,
            inner,
        })
    }
}

/// The initial cipher suite (AES-128-GCM-SHA256) is not available
///
/// When the cipher suite is supplied `with_initial()`, it must be
/// [`CipherSuite::TLS13_AES_128_GCM_SHA256`]. When the cipher suite is derived from a config's
/// [`CryptoProvider`][provider], that provider must reference a cipher suite with the same ID.
///
/// [provider]: rustls::crypto::CryptoProvider
#[derive(Clone, Debug)]
pub struct NoInitialCipherSuite {
    /// Whether the initial cipher suite was supplied by the caller
    specific: bool,
}

impl std::fmt::Display for NoInitialCipherSuite {
    fn fmt(&self, f: &mut std::fmt::Formatter) -> std::fmt::Result {
        f.write_str(match self.specific {
            true => "invalid cipher suite specified",
            false => "no initial cipher suite found",
        })
    }
}

impl std::error::Error for NoInitialCipherSuite {}

/// A QUIC-compatible TLS server configuration
///
/// Quinn implicitly constructs a `QuicServerConfig` with reasonable defaults within
/// [`ServerConfig::with_single_cert()`][single]. Alternatively, `QuicServerConfig`'s [`TryFrom`]
/// implementation or `with_initial` method can be used to wrap around a custom
/// [`rustls::ServerConfig`], in which case care should be taken around certain points:
///
/// - If `max_early_data_size` is not set to `u32::MAX`, the server will not be able to accept
///   incoming 0-RTT data. QUIC prohibits `max_early_data_size` values other than 0 or `u32::MAX`.
/// - The `rustls::ServerConfig` must have TLS 1.3 support enabled for conversion to succeed.
///
/// [single]: crate::config::ServerConfig::with_single_cert()
pub struct QuicServerConfig {
    inner: Arc<rustls::ServerConfig>,
    initial: Suite,
}

impl QuicServerConfig {
    pub(crate) fn new(
        cert_chain: Vec<CertificateDer<'static>>,
        key: PrivateKeyDer<'static>,
    ) -> Result<Self, rustls::Error> {
        let inner = Self::inner(cert_chain, key)?;
        Ok(Self {
            // We're confident that the *ring* default provider contains TLS13_AES_128_GCM_SHA256
            initial: initial_suite_from_provider(inner.crypto_provider())
                .expect("no initial cipher suite found"),
            inner: Arc::new(inner),
        })
    }

    /// Initialize a QUIC-compatible TLS client configuration with a separate initial cipher suite
    ///
    /// This is useful if you want to avoid the initial cipher suite for traffic encryption.
    pub fn with_initial(
        inner: Arc<rustls::ServerConfig>,
        initial: Suite,
    ) -> Result<Self, NoInitialCipherSuite> {
        match initial.suite.common.suite {
            CipherSuite::TLS13_AES_128_GCM_SHA256 => Ok(Self { inner, initial }),
            _ => Err(NoInitialCipherSuite { specific: true }),
        }
    }

    /// Initialize a sane QUIC-compatible TLS server configuration
    ///
    /// QUIC requires that TLS 1.3 be enabled, and that the maximum early data size is either 0 or
    /// `u32::MAX`. Advanced users can use any [`rustls::ServerConfig`] that satisfies these
    /// requirements.
    pub(crate) fn inner(
        cert_chain: Vec<CertificateDer<'static>>,
        key: PrivateKeyDer<'static>,
    ) -> Result<rustls::ServerConfig, rustls::Error> {
        let mut inner = rustls::ServerConfig::builder_with_provider(configured_provider())
            .with_protocol_versions(&[&rustls::version::TLS13])
            .unwrap() // The *ring* default provider supports TLS 1.3
            .with_no_client_auth()
            .with_single_cert(cert_chain, key)?;

        inner.max_early_data_size = u32::MAX;
        Ok(inner)
    }
}

impl TryFrom<rustls::ServerConfig> for QuicServerConfig {
    type Error = NoInitialCipherSuite;

    fn try_from(inner: rustls::ServerConfig) -> Result<Self, Self::Error> {
        Arc::new(inner).try_into()
    }
}

impl TryFrom<Arc<rustls::ServerConfig>> for QuicServerConfig {
    type Error = NoInitialCipherSuite;

    fn try_from(inner: Arc<rustls::ServerConfig>) -> Result<Self, Self::Error> {
        Ok(Self {
            initial: initial_suite_from_provider(inner.crypto_provider())
                .ok_or(NoInitialCipherSuite { specific: false })?,
            inner,
        })
    }
}

impl QuicServerConfig {
    /// Start a server session for a first flight in `version`, answering the client's
    /// transport parameters with `params` when it reads the ClientHello.
    ///
    /// Never called if `initial_keys` rejected `version`.
    pub fn start_session(
        self: Arc<Self>,
        version: u32,
        params: ServerParameters,
        shared: &mut rustls::RunState,
    ) -> TlsSession {
        // Safe: `start_session()` is never called if `initial_keys()` rejected `version`
        let tls_version = interpret_version(version).unwrap();
        // rustls hands over the client's transport parameters as it reads
        // the ClientHello; the version is chosen from them. Parameters that
        // do not decode choose nothing, and fail the handshake afterwards.
        let answer = Arc::new(move |client: &[u8]| {
            let client = TransportParameters::read_for_version(
                Side::Server,
                version,
                &mut io::Cursor::new(client),
            )
            .ok();
            let (wire_version, params) = params.answer(version, client.as_ref());
            ServerAnswer {
                version: interpret_version(wire_version)
                    .expect("a compatible version the engine runs"),
                params: to_vec(&params),
            }
        });
        TlsSession {
            original_version: version,
            negotiated: None,
            got_handshake_data: false,
            next_secrets: None,
            inner: rustls::quic::Connection::Server(
                rustls::quic::ServerConnection::new(
                    self.inner.clone(),
                    tls_version,
                    answer,
                    shared,
                )
                .unwrap(),
            ),
            suite: self.initial,
        }
    }

    /// Create the initial keys given the client's initial destination connection ID.
    pub fn initial_keys(
        &self,
        version: u32,
        dst_cid: &ConnectionId,
    ) -> Result<Keys, UnsupportedVersion> {
        let version = interpret_version(version)?;
        Ok(initial_keys(version, *dst_cid, Side::Server, &self.initial))
    }

    /// Return the integrity tag for the Retry Pseudo-Packet in RFC 9001 section 5.8.
    ///
    /// Never called if `initial_keys` rejected `version`.
    pub fn retry_tag(&self, version: u32, pseudo_packet: &[u8]) -> [u8; 16] {
        // Safe: `start_session()` is never called if `initial_keys()` rejected `version`
        retry_tag(version, pseudo_packet).unwrap()
    }
}

/// The Retry Integrity Tag of a Retry of `version` whose Retry Pseudo-Packet
/// is `pseudo_packet`
pub(crate) fn retry_tag(version: u32, pseudo_packet: &[u8]) -> Option<[u8; 16]> {
    let (nonce, key) = interpret_version(version).ok().and_then(retry_integrity)?;
    let nonce = aead::Nonce::assume_unique_for_key(nonce);
    let key = aead::LessSafeKey::new(aead::UnboundKey::new(&aead::AES_128_GCM, &key).unwrap());

    let tag = key
        .seal_in_place_separate_tag(nonce, aead::Aad::from(pseudo_packet), &mut [])
        .unwrap();
    let mut result = [0; 16];
    result.copy_from_slice(tag.as_ref());
    Some(result)
}

/// Whether `pseudo_packet`, a Retry Pseudo-Packet followed by the Retry's
/// tag, carries a valid tag for `version`
pub(crate) fn is_valid_retry(version: u32, pseudo_packet: &mut [u8]) -> bool {
    let Some((nonce, key)) = interpret_version(version).ok().and_then(retry_integrity) else {
        return false;
    };
    let Some(tag_start) = pseudo_packet.len().checked_sub(16) else {
        return false;
    };
    let nonce = aead::Nonce::assume_unique_for_key(nonce);
    let key = aead::LessSafeKey::new(aead::UnboundKey::new(&aead::AES_128_GCM, &key).unwrap());

    let (aad, tag) = pseudo_packet.split_at_mut(tag_start);
    key.open_in_place(nonce, aead::Aad::from(aad), tag).is_ok()
}

pub(crate) fn initial_suite_from_provider(
    provider: &Arc<rustls::crypto::CryptoProvider>,
) -> Option<Suite> {
    provider
        .cipher_suites
        .iter()
        .find_map(|cs| match (cs.suite(), cs.tls13()) {
            (rustls::CipherSuite::TLS13_AES_128_GCM_SHA256, Some(suite)) => {
                Some(suite.quic_suite())
            }
            _ => None,
        })
        .flatten()
}

pub(crate) fn configured_provider() -> Arc<rustls::crypto::CryptoProvider> {
    let provider = rustls::crypto::ring::default_provider();
    Arc::new(provider)
}

/// A run for tests: the system's randomness and clock, and a session store
/// on each side, so that a second connection can resume the first.
#[cfg(test)]
pub(crate) fn test_run_state() -> rustls::RunState {
    rustls::RunState {
        server_sessions: Box::new(rustls::server::ServerSessionMemoryCache::new(256)),
        client_sessions: Box::new(rustls::client::ClientSessionMemoryCache::new(256)),
        ..rustls::RunState::new(
            Box::new(rustls::crypto::ring::Ring),
            rustls::pki_types::UnixTime::now(),
        )
    }
}

fn to_vec(params: &TransportParameters) -> Vec<u8> {
    let mut bytes = Vec::new();
    params.write(&mut bytes);
    bytes
}

pub(crate) fn initial_keys(
    version: Version,
    dst_cid: ConnectionId,
    side: Side,
    suite: &Suite,
) -> Keys {
    boxed_keys(suite.keys(&dst_cid, side.into(), version))
}

/// rustls' keys, each in the box this crate keeps it in
fn boxed_keys(keys: rustls::quic::Keys) -> Keys {
    Keys {
        header: KeyPair {
            local: HeaderKey::new(keys.local.header),
            remote: HeaderKey::new(keys.remote.header),
        },
        packet: KeyPair {
            local: crypto::PacketKey::new(keys.local.packet),
            remote: crypto::PacketKey::new(keys.remote.packet),
        },
    }
}

fn interpret_version(version: u32) -> Result<Version, UnsupportedVersion> {
    match version {
        0xff00_001d..=0xff00_0020 => Ok(Version::V1Draft),
        QUIC_V1 | 0xff00_0021..=0xff00_0022 => Ok(Version::V1),
        QUIC_V2 => Ok(Version::V2),
        _ => Err(UnsupportedVersion),
    }
}

#[cfg(kani)]
#[path = "../../../verification/quic/kani/retry_integrity.rs"]
mod retry_integrity;

#[cfg(test)]
mod tests {
    use super::*;
    use crate::cost::{Charged, Costs, Linear};

    /// Each derivation of Initial keys, in every version, for either side
    /// and any connection ID length, holds at most half of what a connection
    /// is charged for its Initial keys: the other half pays for the set it
    /// may keep beside the one being derived
    #[test]
    fn initial_key_derivations_stay_within_their_room() {
        let suite = initial_suite_from_provider(&configured_provider()).unwrap();
        let derivation = Keys::INITIAL_ROOM / 2;
        let mut all = Costs::new("QUIC Initial keys");
        for version in [Version::V1Draft, Version::V1, Version::V2] {
            for side in [Side::Client, Side::Server] {
                for cid in [&[][..], &[7; 8][..], &[9; 20][..]] {
                    // A derivation copies nothing of its input and asks only
                    // for the keys: its HKDF expanders are inline values.
                    let linear = Linear {
                        num: 0,
                        den: 1,
                        fixed: derivation,
                    };
                    let mut costs = Costs::new("QUIC Initial keys");
                    costs.step(cid.len(), derivation, linear, || {
                        Charged::new(
                            initial_keys(version, ConnectionId::new(cid), side, &suite),
                            0,
                        )
                    });
                    all.absorb(&costs);
                }
            }
        }
        all.print();
    }
}
