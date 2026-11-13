//! The QUIC cryptography protocol: TLS 1.3 through rustls and *ring*
//!
//! The session is rustls' ([`rustls::TlsSession`]), and its keys are the
//! ones rustls makes with *ring*. The configurations stay traits: a
//! connection is handed one when it opens and never changes it.
//!
//! Note that usage of any protocol (version) other than TLS 1.3 does not conform to any
//! published versions of the specification, and will not be supported in QUIC v1.

use std::{str, sync::Arc};

use bytes::BytesMut;
use fictionet_buf::Fork;

use crate::{
    shared::ConnectionId,
    transport_parameters::TransportParameters,
    version::{select_compatible, VersionList},
    ConnectError,
};

/// Cryptography interface based on *ring*
pub(crate) mod ring_like;
/// TLS interface based on rustls
pub mod rustls;

/// A pair of keys for bidirectional communication
#[derive(Fork)]
pub struct KeyPair<T> {
    /// Key for encrypting data
    pub local: T,
    /// Key for decrypting data
    pub remote: T,
}

/// A complete set of keys for a certain packet space
#[derive(Fork)]
pub struct Keys {
    /// Header protection keys
    pub header: KeyPair<HeaderKey>,
    /// Packet protection keys
    pub packet: KeyPair<PacketKey>,
}

impl Keys {
    /// The heap bytes a key set takes: its four keys, each in its box
    pub(crate) const HEAP: usize = 2
        * (size_of::<::rustls::quic::HeaderProtectionKey>()
            + size_of::<::rustls::quic::PacketKey>());

    /// The most heap bytes a connection's Initial keys take at once: a set
    /// of the current version and one of another, one of them while it is
    /// derived. Deriving a set allocates nothing but its keys, so that is
    /// two sets. A connection is charged this when it opens.
    pub(crate) const INITIAL_ROOM: usize = 2 * Self::HEAP;
}

/// Client-side configuration for the crypto protocol
pub trait ClientConfig: Send + Sync {
    /// Start a client session with this configuration
    fn start_session(
        self: Arc<Self>,
        version: u32,
        server_name: &str,
        params: &TransportParameters,
    ) -> Result<rustls::TlsSession, ConnectError>;
}

/// Server-side configuration for the crypto protocol
pub trait ServerConfig: Send + Sync {
    /// Create the initial set of keys given the client's initial destination ConnectionId
    fn initial_keys(
        &self,
        version: u32,
        dst_cid: &ConnectionId,
    ) -> Result<Keys, UnsupportedVersion>;

    /// The integrity tag of a Retry whose Retry Pseudo-Packet (RFC 9001
    /// section 5.8) is `pseudo_packet`
    ///
    /// Never called if `initial_keys` rejected `version`.
    fn retry_tag(&self, version: u32, pseudo_packet: &[u8]) -> [u8; 16];

    /// Start a server session for a first flight in `version`, which
    /// answers the client's transport parameters with `params` once it
    /// reads the ClientHello, before it sends anything
    ///
    /// Never called if `initial_keys` rejected `version`.
    fn start_session(self: Arc<Self>, version: u32, params: ServerParameters)
        -> rustls::TlsSession;
}

/// A server's transport parameters, to complete once the client's arrive
#[derive(Clone, Copy)]
pub struct ServerParameters {
    /// The server's transport parameters; their Version Information names
    /// the version the answer chooses
    pub params: TransportParameters,
    /// The versions the server accepts, most preferred first
    pub preference: VersionList,
}

impl ServerParameters {
    /// The version a first flight in `original` continues in, and the
    /// server's transport parameters naming it (RFC 9368 section 2.3),
    /// given the client's transport parameters as the server's TLS session
    /// read them from the ClientHello. Without them, or without a Version
    /// Information offering a compatible version the server prefers, the
    /// connection stays in `original`.
    pub fn answer(
        &self,
        original: u32,
        client: Option<&TransportParameters>,
    ) -> (u32, TransportParameters) {
        let Self {
            mut params,
            preference,
        } = *self;
        let negotiated = match client.and_then(|client| client.version_information) {
            Some(offer) => select_compatible(original, preference.as_slice(), &offer.available),
            None => original,
        };
        if let Some(info) = params.version_information.as_mut() {
            info.chosen = negotiated;
        }
        (negotiated, params)
    }
}

/// Keys used to protect packet payloads
///
/// The key is boxed, so a connection's key sets stay small to move. Its
/// fork seals and opens as the original does.
#[derive(Fork)]
pub struct PacketKey(Box<::rustls::quic::PacketKey>);

impl PacketKey {
    pub(crate) fn new(key: ::rustls::quic::PacketKey) -> Self {
        Self(Box::new(key))
    }

    /// Encrypt the packet payload with the given packet number
    pub fn encrypt(&self, packet: u64, buf: &mut [u8], header_len: usize) {
        let (header, payload_tag) = buf.split_at_mut(header_len);
        let (payload, tag_storage) = payload_tag.split_at_mut(payload_tag.len() - self.tag_len());
        let tag = self.0.encrypt_in_place(packet, &*header, payload).unwrap();
        tag_storage.copy_from_slice(tag.as_ref());
    }

    /// Decrypt the packet payload with the given packet number
    pub fn decrypt(
        &self,
        packet: u64,
        header: &[u8],
        payload: &mut BytesMut,
    ) -> Result<(), CryptoError> {
        let plain = self
            .0
            .decrypt_in_place(packet, header, payload.as_mut())
            .map_err(|_| CryptoError)?;
        let plain_len = plain.len();
        payload.truncate(plain_len);
        Ok(())
    }

    /// The length of the AEAD tag appended to packets on encryption
    pub fn tag_len(&self) -> usize {
        self.0.tag_len()
    }

    /// Maximum number of packets that may be sent using a single key
    pub fn confidentiality_limit(&self) -> u64 {
        self.0.confidentiality_limit()
    }

    /// Maximum number of incoming packets that may fail decryption before the connection must be
    /// abandoned
    pub fn integrity_limit(&self) -> u64 {
        self.0.integrity_limit()
    }
}

/// Keys used to protect packet headers
///
/// The key is boxed, so a connection's key sets stay small to move. Its
/// fork masks headers as the original does.
#[derive(Fork)]
pub struct HeaderKey(Box<::rustls::quic::HeaderProtectionKey>);

impl HeaderKey {
    pub(crate) fn new(key: ::rustls::quic::HeaderProtectionKey) -> Self {
        Self(Box::new(key))
    }

    /// Decrypt the given packet's header
    pub fn decrypt(&self, pn_offset: usize, packet: &mut [u8]) {
        let (header, sample) = packet.split_at_mut(pn_offset + 4);
        let (first, rest) = header.split_at_mut(1);
        let pn_end = Ord::min(pn_offset + 3, rest.len());
        self.0
            .decrypt_in_place(
                &sample[..self.sample_size()],
                &mut first[0],
                &mut rest[pn_offset - 1..pn_end],
            )
            .unwrap();
    }

    /// Encrypt the given packet's header
    pub fn encrypt(&self, pn_offset: usize, packet: &mut [u8]) {
        let (header, sample) = packet.split_at_mut(pn_offset + 4);
        let (first, rest) = header.split_at_mut(1);
        let pn_end = Ord::min(pn_offset + 3, rest.len());
        self.0
            .encrypt_in_place(
                &sample[..self.sample_size()],
                &mut first[0],
                &mut rest[pn_offset - 1..pn_end],
            )
            .unwrap();
    }

    /// The sample size used for this key's algorithm
    pub fn sample_size(&self) -> usize {
        self.0.sample_len()
    }
}

/// A key for signing with HMAC-based algorithms
pub trait HmacKey: Send + Sync {
    /// Method for signing a message
    fn sign(&self, data: &[u8], signature_out: &mut [u8]);
    /// Length of `sign`'s output
    fn signature_len(&self) -> usize;
    /// Method for verifying a message
    fn verify(&self, data: &[u8], signature: &[u8]) -> Result<(), CryptoError>;
}

/// Error returned by [`rustls::TlsSession::export_keying_material`].
///
/// This error occurs if the requested output length is too large.
#[derive(Debug, PartialEq, Eq)]
pub struct ExportKeyingMaterialError;

/// The length of a token's AEAD tag
pub const TOKEN_TAG_LEN: usize = 16;

/// A pseudo random key for HKDF, from which each token's AEAD key is derived
///
/// Both operations work in place, so a token is sealed in the buffer it is
/// sent from and opened in the caller's storage.
pub trait HandshakeTokenKey: Send + Sync {
    /// Seal `data` in place under the key derived from `random_bytes`,
    /// returning the tag
    fn seal(
        &self,
        random_bytes: &[u8],
        data: &mut [u8],
        additional_data: &[u8],
    ) -> Result<[u8; TOKEN_TAG_LEN], CryptoError>;
    /// Open `data`, a sealed message followed by its tag, in place under
    /// the key derived from `random_bytes`, returning the message
    fn open<'a>(
        &self,
        random_bytes: &[u8],
        data: &'a mut [u8],
        additional_data: &[u8],
    ) -> Result<&'a mut [u8], CryptoError>;
}

/// Generic crypto errors
#[derive(Debug)]
pub struct CryptoError;

/// Error indicating that the specified QUIC version is not supported
#[derive(Debug)]
pub struct UnsupportedVersion;

impl From<UnsupportedVersion> for ConnectError {
    fn from(_: UnsupportedVersion) -> Self {
        Self::UnsupportedVersion
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::version::{VersionInformation, QUIC_V1, QUIC_V2};

    fn offering(chosen: u32, available: &[u32]) -> TransportParameters {
        TransportParameters {
            version_information: Some(VersionInformation {
                chosen,
                available: VersionList::new(available).unwrap(),
                unknown_available: false,
            }),
            ..TransportParameters::default()
        }
    }

    /// The server's answer names the version it chose from the client's
    /// offer, and keeps the client's version without one
    #[test]
    fn a_server_answers_in_the_version_it_chose_from_the_offer() {
        let server = || ServerParameters {
            params: offering(QUIC_V1, &[QUIC_V2, QUIC_V1]),
            preference: VersionList::new(&[QUIC_V2, QUIC_V1]).unwrap(),
        };
        let both = offering(QUIC_V1, &[QUIC_V2, QUIC_V1]);
        let one = offering(QUIC_V1, &[QUIC_V1]);
        for (client, expected) in [
            (Some(&both), QUIC_V2),
            (Some(&one), QUIC_V1),
            (Some(&TransportParameters::default()), QUIC_V1),
            (None, QUIC_V1),
        ] {
            let (negotiated, params) = server().answer(QUIC_V1, client);
            assert_eq!(negotiated, expected);
            assert_eq!(params.version_information.unwrap().chosen, expected);
        }
    }
}
