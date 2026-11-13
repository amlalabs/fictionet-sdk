#[cfg(test)]
use crate::sync::Arc;
use alloc::boxed::Box;
use alloc::vec;
use alloc::vec::Vec;
use core::iter;

use pki_types::{DnsName, EchConfigListBytes, ServerName};
use subtle::ConstantTimeEq;

use crate::budget::crypto::{CryptoBox, CryptoBytes, CryptoRoom};
use crate::client::common::{ClientDnsName, ClientName, ExtensionSet};
use crate::client::tls13;
use crate::crypto::hash::Hash;
use crate::crypto::hpke::{EncapsulatedSecret, Hpke, HpkePublicKey, HpkeSealer, HpkeSuite};
use crate::crypto::SecureRandom;
use crate::hash_hs::{HandshakeHash, HandshakeHashBuffer};
use crate::log::{debug, trace, warn};
use crate::msgs::base::{Payload, PayloadU16};
use crate::msgs::codec::{Codec, Reader};
use crate::msgs::enums::{ExtensionType, HpkeKem};
use crate::msgs::handshake::{
    ClientExtensions, ClientHelloPayload, EchConfigContents, EchConfigPayload,
    EncryptedClientHello, EncryptedClientHelloOuter, HandshakeMessagePayload, HandshakePayload,
    HelloRetryRequest, HpkeKeyConfig, HpkeSymmetricCipherSuite, PresharedKeyOffer, Random,
    ServerHelloPayload, ServerNamePayload,
};
use crate::msgs::message::{Message, MessagePayload};
use crate::msgs::persist;
use crate::msgs::persist::Retrieved;
use crate::tls13::key_schedule::{
    server_ech_hrr_confirmation_secret, KeyScheduleEarly, KeyScheduleHandshakeStart,
};
use crate::CipherSuite::TLS_EMPTY_RENEGOTIATION_INFO_SCSV;
use crate::{
    AlertDescription, ClientConfig, CommonState, EncryptedClientHelloError, Error,
    PeerIncompatible, PeerMisbehaved, ProtocolVersion, Tls13CipherSuite,
};

/// Controls how Encrypted Client Hello (ECH) is used in a client handshake.
#[derive(Clone, Debug)]
pub enum EchMode {
    /// ECH is enabled and the ClientHello will be encrypted based on the provided
    /// configuration.
    Enable(EchConfig),

    /// No ECH configuration is available but the client should act as though it were.
    ///
    /// This is an anti-ossification measure, sometimes referred to as "GREASE"[^0].
    /// [^0]: <https://www.rfc-editor.org/rfc/rfc8701>
    Grease(EchGreaseConfig),
}

impl EchMode {
    pub(super) fn initial_size(&self, tree: usize, wire: usize) -> Result<usize, Error> {
        match self {
            Self::Enable(config) => checked_sum(&[
                config.setup_size()?,
                sealing_size(config.suite, tree, wire, false)?,
            ]),
            Self::Grease(config) => {
                let info = checked_sum(&[33, config.placeholder_key.0.len()])?;
                let inner = inner_wire_room(wire)?;
                let ciphertext = checked_sum(&[
                    inner,
                    config
                        .suite
                        .suite()
                        .sym
                        .aead_id
                        .tag_len()
                        .ok_or(Error::InvalidCryptoBudget)?,
                ])?;
                checked_sum(&[
                    config.placeholder_key.0.len(),
                    size_of::<HpkeSymmetricCipherSuite>(),
                    info,
                    config
                        .suite
                        .setup_size(info, config.placeholder_key.0.len())?,
                    tree,
                    253,
                    inner,
                    ciphertext,
                    // The saved extension is a separate retained copy.
                    ciphertext,
                    config.suite.encapsulated_secret_len(),
                ])
            }
        }
    }

    /// Returns true if the ECH mode will use a FIPS approved HPKE suite.
    pub fn fips(&self) -> bool {
        match self {
            Self::Enable(ech_config) => ech_config.suite.fips(),
            Self::Grease(grease_config) => grease_config.suite.fips(),
        }
    }
}

fn checked_sum(parts: &[usize]) -> Result<usize, Error> {
    parts.iter().try_fold(0usize, |sum, value| {
        sum.checked_add(*value).ok_or(Error::InvalidCryptoBudget)
    })
}

fn inner_wire_room(wire: usize) -> Result<usize, Error> {
    // The private name is covered by the base hello's maximum SNI. ECH
    // adds a compressed-extension marker, at most 264 name-padding bytes,
    // and at most 31 bytes to round to a multiple of 32.
    checked_sum(&[
        wire,
        5 + 2 * ClientExtensions::ALL_EXTENSIONS.len(),
        264,
        31,
    ])
}

fn sealing_size(hpke: &dyn Hpke, tree: usize, wire: usize, retry: bool) -> Result<usize, Error> {
    let inner = inner_wire_room(wire)?;
    let tag = hpke
        .suite()
        .sym
        .aead_id
        .tag_len()
        .ok_or(Error::InvalidCryptoBudget)?;
    let plaintext = inner.min(
        usize::from(u16::MAX)
            .checked_sub(tag)
            .ok_or(Error::InvalidCryptoBudget)?,
    );
    let ciphertext = checked_sum(&[plaintext, tag])?;
    let enc = if retry {
        0
    } else {
        hpke.encapsulated_secret_len()
    };
    // Outer ECH contents add type, symmetric suite, config id and two
    // sixteen-bit byte-vector prefixes. The base bound has its extension header.
    let aad = checked_sum(&[wire, 10, enc, ciphertext])?;
    checked_sum(&[
        tree,
        253,
        inner,
        aad,
        ciphertext,
        enc,
        hpke.seal_size(aad, plaintext)?,
        // Save a distinct copy of the emitted ECH extension for a retry.
        enc,
        ciphertext,
    ])
}

impl From<EchConfig> for EchMode {
    fn from(config: EchConfig) -> Self {
        Self::Enable(config)
    }
}

impl From<EchGreaseConfig> for EchMode {
    fn from(config: EchGreaseConfig) -> Self {
        Self::Grease(config)
    }
}

/// Configuration for performing encrypted client hello.
///
/// Note: differs from the protocol-encoded EchConfig (`EchConfigMsg`).
#[derive(Clone, Debug)]
pub struct EchConfig {
    /// The selected EchConfig.
    pub(crate) config: EchConfigPayload,

    /// An HPKE instance corresponding to a suite from the `config` we have selected as
    /// a compatible choice.
    pub(crate) suite: &'static dyn Hpke,
}

impl EchConfig {
    /// Construct an EchConfig by selecting a ECH config from the provided bytes that is compatible
    /// with one of the given HPKE suites.
    ///
    /// The config list bytes should be sourced from a DNS-over-HTTPS lookup resolving the `HTTPS`
    /// resource record for the host name of the server you wish to connect via ECH,
    /// and extracting the ECH configuration from the `ech` parameter. The extracted bytes should
    /// be base64 decoded to yield the `EchConfigListBytes` you provide to rustls.
    ///
    /// One of the provided ECH configurations must be compatible with the HPKE provider's supported
    /// suites or an error will be returned.
    ///
    /// See the [`ech-client.rs`] example for a complete example of fetching ECH configs from DNS.
    ///
    /// [`ech-client.rs`]: https://github.com/rustls/rustls/blob/main/examples/src/bin/ech-client.rs
    pub fn new(
        ech_config_list: EchConfigListBytes<'_>,
        hpke_suites: &[&'static dyn Hpke],
    ) -> Result<Self, Error> {
        let ech_configs = Vec::<EchConfigPayload>::read(&mut Reader::init(&ech_config_list))
            .map_err(|_| {
                Error::InvalidEncryptedClientHello(EncryptedClientHelloError::InvalidConfigList)
            })?;

        // Note: we name the index var _i because if the log feature is disabled
        //       it is unused.
        #[cfg_attr(not(feature = "logging"), allow(clippy::unused_enumerate_index))]
        for (_i, config) in ech_configs.iter().enumerate() {
            let contents = match config {
                EchConfigPayload::V18(contents) => contents,
                EchConfigPayload::Unknown {
                    version: _version, ..
                } => {
                    warn!(
                        "ECH config {} has unsupported version {:?}",
                        _i + 1,
                        _version
                    );
                    continue; // Unsupported version.
                }
            };

            if contents.has_unknown_mandatory_extension() || contents.has_duplicate_extension() {
                warn!("ECH config has duplicate, or unknown mandatory extensions: {contents:?}",);
                continue; // Unsupported, or malformed extensions.
            }

            let key_config = &contents.key_config;
            for cipher_suite in &key_config.symmetric_cipher_suites {
                if cipher_suite.aead_id.tag_len().is_none() {
                    continue; // Unsupported EXPORT_ONLY AEAD cipher suite.
                }

                let suite = HpkeSuite {
                    kem: key_config.kem_id,
                    sym: *cipher_suite,
                };
                if let Some(hpke) = hpke_suites.iter().find(|hpke| hpke.suite() == suite) {
                    debug!(
                        "selected ECH config ID {:?} suite {:?} public_name {:?}",
                        key_config.config_id, suite, contents.public_name
                    );
                    return Ok(Self {
                        config: config.clone(),
                        suite: *hpke,
                    });
                }
            }
        }

        Err(EncryptedClientHelloError::NoCompatibleConfig.into())
    }

    pub(super) fn state(
        &self,
        server_name: ClientName,
        config: &ClientConfig,
        room: &mut CryptoRoom,
        random: &mut dyn SecureRandom,
    ) -> Result<EchState, Error> {
        EchState::new(
            self,
            server_name,
            config.client_auth_cert_resolver.has_certs(),
            random,
            config.enable_sni,
            room,
        )
    }

    /// Compute the HPKE `SetupBaseS` `info` parameter for this ECH configuration.
    ///
    /// See <https://datatracker.ietf.org/doc/html/draft-ietf-tls-esni-17#section-6.1>.
    pub(super) fn setup_size(&self) -> Result<usize, Error> {
        let EchConfigPayload::V18(contents) = &self.config else {
            return Err(Error::InvalidCryptoBudget);
        };
        let info = self.hpke_info_len()?;
        info.checked_add(
            self.suite
                .setup_size(info, contents.key_config.public_key.0.len())?,
        )
        .ok_or(Error::InvalidCryptoBudget)
    }

    fn hpke_info_len(&self) -> Result<usize, Error> {
        let EchConfigPayload::V18(contents) = &self.config else {
            return Err(Error::InvalidCryptoBudget);
        };
        // Label and zero, config header, key header, name and extension-list
        // prefixes. Each symmetric suite has two sixteen-bit identifiers.
        let mut len = 23usize
            .checked_add(contents.key_config.public_key.0.len())
            .and_then(|n| {
                n.checked_add(
                    contents
                        .key_config
                        .symmetric_cipher_suites
                        .len()
                        .checked_mul(4)?,
                )
            })
            .and_then(|n| n.checked_add(contents.public_name.as_ref().len()))
            .ok_or(Error::InvalidCryptoBudget)?;
        for extension in &contents.extensions {
            let crate::msgs::handshake::EchConfigExtension::Unknown(extension) = extension;
            len = len
                .checked_add(4)
                .and_then(|n| n.checked_add(extension.payload.bytes().len()))
                .ok_or(Error::InvalidCryptoBudget)?;
        }
        Ok(len)
    }

    fn hpke_info(&self, room: &mut CryptoRoom) -> Result<CryptoBytes, Error> {
        let len = self.hpke_info_len()?;
        let payment = room.bytes(len)?;
        let mut info = Vec::with_capacity(len);
        // "tls ech" || 0x00 || ECHConfig
        info.extend_from_slice(b"tls ech\0");
        self.config.encode(&mut info);
        assert_eq!(info.len(), len);
        Ok(payment.adopt(info)?)
    }
}

/// Configuration for GREASE Encrypted Client Hello.
#[derive(Clone, Debug)]
pub struct EchGreaseConfig {
    pub(crate) suite: &'static dyn Hpke,
    pub(crate) placeholder_key: HpkePublicKey,
}

impl EchGreaseConfig {
    /// Construct a GREASE ECH configuration.
    ///
    /// This configuration is used when the client wishes to offer ECH to prevent ossification,
    /// but doesn't have a real ECH configuration to use for the remote server. In this case
    /// a placeholder or "GREASE"[^0] extension is used.
    ///
    /// Returns an error if the HPKE provider does not support the given suite.
    ///
    /// [^0]: <https://www.rfc-editor.org/rfc/rfc8701>
    pub fn new(suite: &'static dyn Hpke, placeholder_key: HpkePublicKey) -> Self {
        Self {
            suite,
            placeholder_key,
        }
    }

    /// Build a GREASE ECH extension based on the placeholder configuration.
    ///
    /// See <https://datatracker.ietf.org/doc/html/draft-ietf-tls-esni-18#name-grease-ech> for
    /// more information.
    pub(super) fn grease_ext(
        &self,
        secure_random: &mut dyn SecureRandom,
        inner_name: ClientName,
        outer_hello: &ClientHelloPayload,
        room: &mut CryptoRoom,
        sizes: (usize, usize),
    ) -> Result<(EncryptedClientHello, [crate::budget::Paid; 2]), Error> {
        trace!("Preparing GREASE ECH extension");

        // Pick a random config id.
        let mut config_id: [u8; 1] = [0; 1];
        secure_random.fill(&mut config_id[..])?;

        let suite = self.suite.suite();

        // Construct a dummy ECH state - we don't have a real ECH config from a server since
        // this is for GREASE.
        let config_payment = room.bytes(checked_sum(&[
            self.placeholder_key.0.len(),
            size_of::<HpkeSymmetricCipherSuite>(),
        ])?)?;
        let mut grease_state = EchState::new(
            &EchConfig {
                config: EchConfigPayload::V18(EchConfigContents {
                    key_config: HpkeKeyConfig {
                        config_id: config_id[0],
                        kem_id: HpkeKem::DHKEM_P256_HKDF_SHA256,
                        public_key: PayloadU16::new(self.placeholder_key.0.clone()),
                        symmetric_cipher_suites: vec![suite.sym],
                    },
                    maximum_name_length: 0,
                    public_name: DnsName::try_from("filler").unwrap(),
                    extensions: Vec::default(),
                }),
                suite: self.suite,
            },
            inner_name,
            false,
            secure_random,
            false, // Does not matter if we enable/disable SNI here. Inner hello is not used.
            room,
        )?;
        drop(config_payment);

        // Construct an inner hello using the outer hello - this allows us to know the size of
        // dummy payload we should use for the GREASE extension.
        let encoded_inner_hello =
            grease_state.encode_inner_hello(outer_hello, None, &None, room, sizes)?;

        // Generate a payload of random data equivalent in length to a real inner hello.
        let payload_len = encoded_inner_hello.len()
            + suite
                .sym
                .aead_id
                .tag_len()
                // Safety: we have confirmed the AEAD is supported when building the config. All
                //  supported AEADs have a tag length.
                .unwrap();
        if payload_len > usize::from(u16::MAX) {
            return Err(Error::InvalidMessage(
                crate::InvalidMessage::MessageTooLarge,
            ));
        }
        let mut payload = room.bytes(payload_len)?.zeroed();
        secure_random.fill(&mut payload)?;
        let (payload, payload_payment) = payload.into_parts();
        let (enc, enc_payment) = grease_state.enc.0.into_parts();

        // Return the GREASE extension.
        Ok((
            EncryptedClientHello::Outer(EncryptedClientHelloOuter {
                cipher_suite: suite.sym,
                config_id: config_id[0],
                enc: PayloadU16::new(enc),
                payload: PayloadU16::new(payload),
            }),
            [enc_payment, payload_payment],
        ))
    }
}

/// An enum representing ECH offer status.
#[derive(Debug, Clone, Copy, Eq, PartialEq)]
pub enum EchStatus {
    /// ECH was not offered - it is a normal TLS handshake.
    NotOffered,
    /// GREASE ECH was sent. This is not considered offering ECH.
    Grease,
    /// ECH was offered but we do not yet know whether the offer was accepted or rejected.
    Offered,
    /// ECH was offered and the server accepted.
    Accepted,
    /// ECH was offered and the server rejected.
    Rejected,
}

/// Contextual data for a TLS client handshake that has offered encrypted client hello (ECH).
#[derive(fictionet_buf::Fork)]
pub(crate) struct EchState {
    // The public DNS name from the ECH configuration we've chosen - this is included as the SNI
    // value for the "outer" client hello. It can only be a DnsName, not an IP address.
    pub(super) outer_name: ClientDnsName,
    // If we're resuming in the inner hello, this is the early key schedule to use for encrypting
    // early data if the ECH offer is accepted.
    pub(crate) early_data_key_schedule: Option<KeyScheduleEarly>,
    // A random value we use for the inner hello.
    pub(crate) inner_hello_random: Random,
    // A transcript buffer maintained for the inner hello. Once ECH is confirmed we switch to
    // using this transcript for the handshake.
    pub(crate) inner_hello_transcript: HandshakeHashBuffer,
    // An HPKE sealer context that can be used for encrypting ECH data.
    sender: CryptoBox<dyn HpkeSealer>,
    hpke: &'static dyn Hpke,
    // The ID of the ECH configuration we've chosen - this is included in the outer ECH extension.
    config_id: u8,
    // The private server name we'll use for the inner protected hello.
    inner_name: ClientName,
    // The advertised maximum name length from the ECH configuration we've chosen - this is used
    // for padding calculations.
    maximum_name_length: u8,
    // A supported symmetric cipher suite from the ECH configuration we've chosen - this is
    // included in the outer ECH extension.
    cipher_suite: HpkeSymmetricCipherSuite,
    // A secret encapsulated to the public key of the remote server. This is included in the
    // outer ECH extension for non-retry outer hello messages.
    enc: EncapsulatedSecret,
    // Whether the inner client hello should contain a server name indication (SNI) extension.
    enable_sni: bool,
    // The extensions sent in the inner hello.
    sent_extensions: ExtensionSet,
    // Whether a hello retry request accepted our ECH offer, if we received one. RFC 9849
    // section 6.1.4 makes that decision final.
    accepted_by_hello_retry_request: Option<bool>,
}

impl EchState {
    pub(super) fn retry_size(&self, tree: usize, wire: usize) -> Result<usize, Error> {
        sealing_size(self.hpke, tree, wire, true)
    }

    pub(crate) fn new(
        config: &EchConfig,
        inner_name: ClientName,
        client_auth_enabled: bool,
        secure_random: &mut dyn SecureRandom,
        enable_sni: bool,
        room: &mut CryptoRoom,
    ) -> Result<Self, Error> {
        let EchConfigPayload::V18(config_contents) = &config.config else {
            // the public EchConfig::new() constructor ensures we only have supported
            // configurations.
            unreachable!("ECH config version mismatch");
        };
        let key_config = &config_contents.key_config;

        // Encapsulate a secret for the server's public key, and set up a sender context
        // we can use to seal messages.
        let info = config.hpke_info(room)?;
        let (enc, sender) =
            config
                .suite
                .setup_sealer(&info, &key_config.public_key.0, room, secure_random)?;
        if enc.0.len() > config.suite.encapsulated_secret_len() {
            return Err(Error::InvalidCryptoBudget);
        }

        // Start a new transcript buffer for the inner hello.
        let mut inner_hello_transcript = HandshakeHashBuffer::new(&room.account());
        if client_auth_enabled {
            inner_hello_transcript.set_client_auth_enabled();
        }

        Ok(Self {
            sender,
            hpke: config.suite,
            config_id: key_config.config_id,
            inner_name,
            outer_name: ClientDnsName::new(&config_contents.public_name),
            maximum_name_length: config_contents.maximum_name_length,
            cipher_suite: config.suite.suite().sym,
            enc,
            inner_hello_random: Random::new(secure_random)?,
            inner_hello_transcript,
            early_data_key_schedule: None,
            enable_sni,
            sent_extensions: ExtensionSet::empty(),
            accepted_by_hello_retry_request: None,
        })
    }

    /// Construct a ClientHelloPayload offering ECH.
    ///
    /// An outer hello, with a protected inner hello for the `inner_name` will be returned, and the
    /// ECH context will be updated to reflect the inner hello that was offered.
    ///
    /// If `retry_req` is `Some`, then the outer hello will be constructed for a hello retry request.
    ///
    /// If `resuming` is `Some`, then the inner hello will be constructed for a resumption handshake.
    pub(crate) fn ech_hello(
        &mut self,
        mut outer_hello: ClientHelloPayload,
        retry_req: Option<&HelloRetryRequest>,
        resuming: &Option<Retrieved<&persist::Tls13ClientSessionValue>>,
        room: &mut CryptoRoom,
        sizes: (usize, usize),
        random: &mut dyn SecureRandom,
    ) -> Result<(ClientHelloPayload, [crate::budget::Paid; 2]), Error> {
        trace!(
            "Preparing ECH offer {}",
            if retry_req.is_some() { "for retry" } else { "" }
        );

        // Construct the encoded inner hello and update the transcript.
        let encoded_inner_hello =
            self.encode_inner_hello(&outer_hello, retry_req, resuming, room, sizes)?;

        // Complete the ClientHelloOuterAAD with an ech extension, the payload should be a placeholder
        // of size L, all zeroes. L == length of encrypting encoded client hello inner w/ the selected
        // HPKE AEAD. (sum of plaintext + tag length, typically).
        let payload_len = encoded_inner_hello.len()
            + self
                .cipher_suite
                .aead_id
                .tag_len()
                // Safety: we've already verified this AEAD is supported when loading the config
                // that was used to create the ECH context. All supported AEADs have a tag length.
                .unwrap();
        if payload_len > usize::from(u16::MAX) {
            return Err(Error::InvalidMessage(
                crate::InvalidMessage::MessageTooLarge,
            ));
        }

        // Outer hello's created in response to a hello retry request omit the enc value.
        let enc_len = if retry_req.is_some() {
            0
        } else {
            self.enc.0.len()
        };
        let mut enc = room.bytes(enc_len)?.zeroed();
        if enc_len != 0 {
            enc.copy_from_slice(&self.enc.0);
        }

        fn outer_hello_ext(ctx: &EchState, enc: Vec<u8>, payload: Vec<u8>) -> EncryptedClientHello {
            EncryptedClientHello::Outer(EncryptedClientHelloOuter {
                cipher_suite: ctx.cipher_suite,
                config_id: ctx.config_id,
                enc: PayloadU16::new(enc),
                payload: PayloadU16::new(payload),
            })
        }

        // The outer handshake is not permitted to resume a session. If we're resuming in the
        // inner handshake we remove the PSK extension from the outer hello, replacing it
        // with a GREASE PSK to implement the "ClientHello Malleability Mitigation" mentioned
        // in 10.12.3.
        if let Some(psk_offer) = outer_hello.preshared_key_offer.as_mut() {
            self.grease_psk(psk_offer, random)?;
        }

        // To compute the encoded AAD we add a placeholder extension with an empty payload.
        let placeholder = room.bytes(payload_len)?.zeroed();
        let (enc, enc_payment) = enc.into_parts();
        let (placeholder, placeholder_payment) = placeholder.into_parts();
        outer_hello.encrypted_client_hello = Some(outer_hello_ext(self, enc, placeholder));
        struct PaidOuter {
            hello: ClientHelloPayload,
            payments: [crate::budget::Paid; 2],
        }
        let mut outgoing = PaidOuter {
            hello: outer_hello,
            payments: [enc_payment, placeholder_payment],
        };

        // Next we compute the proper extension payload.
        let aad_len = checked_sum(&[sizes.1, 10, enc_len, payload_len])?;
        let aad_payment = room.bytes(aad_len)?;
        let mut aad = Vec::with_capacity(aad_len);
        outgoing.hello.encode(&mut aad);
        assert!(aad.len() <= aad_len);
        let aad = aad_payment.adopt(aad)?;
        let payload = self.sender.seal(&aad, &encoded_inner_hello, room)?;

        let Some(EncryptedClientHello::Outer(placeholder)) =
            outgoing.hello.encrypted_client_hello.take()
        else {
            unreachable!("the placeholder outer extension was just installed");
        };
        let enc = placeholder.enc.0;
        drop(placeholder.payload);
        let (payload, payload_payment) = payload.into_parts();

        // And then we replace the placeholder extension with the real one.
        outgoing.hello.encrypted_client_hello = Some(outer_hello_ext(self, enc, payload));
        outgoing.payments[1] = payload_payment;

        Ok((outgoing.hello, outgoing.payments))
    }

    /// Confirm whether an ECH offer was accepted based on examining the server hello.
    pub(crate) fn confirm_acceptance(
        self,
        ks: &mut KeyScheduleHandshakeStart,
        server_hello: &ServerHelloPayload,
        server_hello_encoded: &Payload<'_>,
        hash: &'static dyn Hash,
        server_name: &mut ClientName,
        common: &mut CommonState,
    ) -> Result<Option<EchAccepted>, Error> {
        // After a rejecting hello retry request the handshake continues with the outer hello
        // without consulting the server hello, see RFC 9849 section 6.1.6.
        if self.accepted_by_hello_retry_request == Some(false) {
            trace!("ECH rejected by server in hello retry request");
            *server_name = ClientName::dns(self.outer_name);
            return Ok(None);
        }

        // Start the inner transcript hash now that we know the hash algorithm to use.
        let inner_transcript =
            self.inner_hello_transcript
                .start_hash(hash, &mut common.crypto_room, false)?;

        let confirmation = Self::server_hello_conf(server_hello_encoded);
        let confirmation_hash = inner_transcript.hash_given(&confirmation);

        // Derive a confirmation secret from the inner hello random and the confirmation transcript.
        let derived = ks
            .server_ech_confirmation_secret(self.inner_hello_random.0.as_ref(), confirmation_hash);

        // Check that first 8 digits of the derived secret match the last 8 digits of the original
        // server random. This match signals that the server accepted the ECH offer.
        // Indexing safety: Random is [0; 32] by construction.

        match ConstantTimeEq::ct_eq(derived.as_ref(), server_hello.random.0[24..].as_ref()).into() {
            true => {
                trace!("ECH accepted by server");
                Ok(Some(EchAccepted {
                    transcript: inner_transcript,
                    random: self.inner_hello_random,
                    sent_extensions: self.sent_extensions,
                }))
            }
            // An accepting hello retry request requires an "illegal_parameter" alert here
            // -- <https://www.rfc-editor.org/info/rfc9849/#section-6.1.5>
            false if self.accepted_by_hello_retry_request == Some(true) => Err(common
                .send_fatal_alert(
                    AlertDescription::IllegalParameter,
                    PeerMisbehaved::EchAcceptanceVariedAfterRetry,
                )),
            false => {
                trace!("ECH rejected by server");

                // "If the server rejects ECH, the client proceeds with the handshake, authenticating
                // for ECHConfig.contents.public_name"
                // -- <https://www.rfc-editor.org/info/rfc9849/#section-6.1.6>
                *server_name = ClientName::dns(self.outer_name);

                Ok(None)
            }
        }
    }

    pub(crate) fn confirm_hrr_acceptance(
        &mut self,
        hrr: &HelloRetryRequest,
        cs: &Tls13CipherSuite,
        common: &mut CommonState,
    ) -> Result<bool, Error> {
        // The client checks for the "encrypted_client_hello" extension.
        let ech_conf = match &hrr.encrypted_client_hello {
            // If none is found, the server has implicitly rejected ECH.
            None => {
                self.accepted_by_hello_retry_request = Some(false);
                return Ok(false);
            }
            // Otherwise, if it has a length other than 8, the client aborts the
            // handshake with a "decode_error" alert.
            Some(ech_conf) if ech_conf.bytes().len() != 8 => {
                return Err({
                    common.send_fatal_alert(
                        AlertDescription::DecodeError,
                        PeerMisbehaved::IllegalHelloRetryRequestWithInvalidEch,
                    )
                });
            }
            Some(ech_conf) => ech_conf,
        };

        // Otherwise the client computes hrr_accept_confirmation as described in Section
        // 7.2.1
        let mut confirmation = Vec::new();
        hrr.encode_confirmation(&mut confirmation);

        let derived = server_ech_hrr_confirmation_secret(
            cs.hkdf_provider,
            &self.inner_hello_random.0,
            self.inner_hello_transcript
                .restarted_hash_given(cs.common.hash_provider, &confirmation)?,
        );

        let accepted = match ConstantTimeEq::ct_eq(derived.as_ref(), ech_conf.bytes()).into() {
            true => {
                trace!("ECH accepted by server in hello retry request");
                true
            }
            false => {
                trace!("ECH rejected by server in hello retry request");
                false
            }
        };
        self.accepted_by_hello_retry_request = Some(accepted);
        Ok(accepted)
    }

    /// Update the ECH context inner hello transcript based on a received hello retry request message.
    ///
    /// This will start the in-progress transcript using the given `hash`, convert it into an HRR
    /// buffer, and then add the hello retry message `m`.
    pub(crate) fn transcript_hrr_update(
        &mut self,
        hash: &'static dyn Hash,
        m: &Message<'_>,
    ) -> Result<(), Error> {
        trace!("Updating ECH inner transcript for HRR");

        let restarted = core::mem::replace(
            &mut self.inner_hello_transcript,
            HandshakeHashBuffer::new(&None),
        )
        .into_hrr_buffer(hash)?;
        self.inner_hello_transcript = restarted;
        self.inner_hello_transcript.add_message(m)
    }

    /// Makes room in the inner transcript for `more` bytes before the
    /// message that brings them is taken.
    pub(crate) fn admit(&mut self, more: usize) -> bool {
        self.inner_hello_transcript.admit(more)
    }

    // 5.1 "Encoding the ClientHelloInner"
    fn encode_inner_hello(
        &mut self,
        outer_hello: &ClientHelloPayload,
        retryreq: Option<&HelloRetryRequest>,
        resuming: &Option<Retrieved<&persist::Tls13ClientSessionValue>>,
        room: &mut CryptoRoom,
        sizes: (usize, usize),
    ) -> Result<CryptoBytes, Error> {
        let clone_room = checked_sum(&[
            outer_hello.extensions.clone_bytes()?,
            size_of::<ClientExtensions<'static>>(),
            outer_hello
                .cipher_suites
                .len()
                .checked_mul(size_of::<crate::CipherSuite>())
                .ok_or(Error::InvalidCryptoBudget)?,
            outer_hello
                .compression_methods
                .len()
                .checked_mul(size_of::<crate::msgs::enums::Compression>())
                .ok_or(Error::InvalidCryptoBudget)?,
            253,
        ])?;
        if clone_room > checked_sum(&[sizes.0, 253])? {
            return Err(Error::InvalidCryptoBudget);
        }
        let tree_payment = room.bytes(clone_room)?;
        let wire_room = inner_wire_room(sizes.1)?;
        let encoded_payment = room.bytes(wire_room)?;
        // Start building an inner hello using the outer_hello as a template.
        let mut inner_hello = ClientHelloPayload {
            // Some information is copied over as-is.
            client_version: outer_hello.client_version,
            session_id: outer_hello.session_id,
            compression_methods: outer_hello.compression_methods.clone(),

            // We will build up the included extensions ourselves.
            extensions: Box::new(ClientExtensions::default()),

            // Set the inner hello random to the one we generated when creating the ECH state.
            // We hold on to the inner_hello_random in the ECH state to use later for confirming
            // whether ECH was accepted or not.
            random: self.inner_hello_random,

            // We remove the empty renegotiation info SCSV from the outer hello's ciphersuite.
            // Similar to the TLS 1.2 specific extensions we will filter out, this is seen as a
            // TLS 1.2 only feature by bogo.
            cipher_suites: {
                let mut suites = Vec::with_capacity(outer_hello.cipher_suites.len());
                suites.extend(
                    outer_hello
                        .cipher_suites
                        .iter()
                        .copied()
                        .filter(|cs| *cs != TLS_EMPTY_RENEGOTIATION_INFO_SCSV),
                );
                suites
            },
        };

        inner_hello.order_seed = outer_hello.order_seed;

        // The inner hello will always have an inner variant of the ECH extension added.
        // See Section 6.1 rule 4.
        inner_hello.encrypted_client_hello = Some(EncryptedClientHello::Inner);

        let inner_name = self.inner_name.borrow();
        let inner_sni = match &inner_name {
            // The inner hello only gets a SNI value if enable_sni is true and the inner name
            // is a domain name (not an IP address).
            ServerName::DnsName(dns_name) if self.enable_sni => Some(dns_name),
            _ => None,
        };

        // Now we consider each of the outer hello's extensions - we can either:
        // 1. Omit the extension if it isn't appropriate (e.g. is a TLS 1.2 extension).
        // 2. Add the extension to the inner hello as-is.
        // 3. Compress the extension, by collecting it into a list of to-be-compressed
        //    extensions we'll handle separately.
        let outer_extensions = outer_hello.used_extensions_in_encoding_order();
        let mut compressed_exts = crate::msgs::handshake::ExtensionOrder::default();
        for ext in outer_extensions {
            // Some outer hello extensions are only useful in the context where a TLS 1.3
            // connection allows TLS 1.2. This isn't the case for ECH so we skip adding them
            // to the inner hello.
            if matches!(
                ext,
                ExtensionType::ExtendedMasterSecret
                    | ExtensionType::SessionTicket
                    | ExtensionType::ECPointFormats
            ) {
                continue;
            }

            if ext == ExtensionType::ServerName {
                // We may want to replace the outer hello SNI with our own inner hello specific SNI.
                if let Some(sni_value) = inner_sni {
                    inner_hello.server_name = Some(ServerNamePayload::from(sni_value));
                }
                // We don't want to add, or compress, the SNI from the outer hello.
                continue;
            }

            // Compressed extensions need to be put aside to include in one contiguous block.
            // Uncompressed extensions get added directly to the inner hello.
            if ext.ech_compress() {
                compressed_exts.push(ext);
            }

            inner_hello.clone_one(outer_hello, ext);
        }

        // We've added all the uncompressed extensions. Now we need to add the contiguous
        // block of to-be-compressed extensions.
        inner_hello.contiguous_extensions = compressed_exts;

        // Note which extensions we're sending in the inner hello. This may differ from
        // the outer hello (e.g. the inner hello may omit SNI while the outer hello will
        // always have the ECH cover name in SNI).
        self.sent_extensions = ExtensionSet::from_extensions(&inner_hello.extensions);

        // If we're resuming, we need to update the PSK binder in the inner hello.
        if let Some(resuming) = resuming.as_ref() {
            let mut chp = HandshakeMessagePayload(HandshakePayload::ClientHello(inner_hello));

            // Retain the early key schedule we get from processing the binder.
            self.early_data_key_schedule = Some(tls13::fill_in_psk_binder(
                resuming,
                &self.inner_hello_transcript,
                &mut chp,
            )?);

            // fill_in_psk_binder works on an owned HandshakeMessagePayload, so we need to
            // extract our inner hello back out of it to retain ownership.
            inner_hello = match chp.0 {
                HandshakePayload::ClientHello(chp) => chp,
                // Safety: we construct the HMP above and know its type unconditionally.
                _ => unreachable!(),
            };
        }

        trace!("ECH Inner Hello: {inner_hello:#?}");

        // Encode the inner hello according to the rules required for ECH. This differs
        // from the standard encoding in several ways. Notably this is where we will
        // replace the block of contiguous to-be-compressed extensions with a marker.
        let mut encoded_hello = inner_hello.ech_inner_encoding(compressed_exts, wire_room);

        // Calculate padding
        // max_name_len = L
        let max_name_len = usize::from(self.maximum_name_length);
        let max_name_len = if max_name_len > 0 { max_name_len } else { 255 };

        let name_padding_len = match &inner_hello.server_name {
            Some(ServerNamePayload::SingleDnsName(name)) => {
                // name.len() = D
                // max(0, L - D)
                Ord::max(0, max_name_len.saturating_sub(name.as_ref().len()))
            }
            // L + 9
            // "This is the length of a "server_name" extension with an L-byte name."
            _ => max_name_len + 9,
        };
        encoded_hello.extend(iter::repeat(0).take(name_padding_len));

        // Let L be the length of the EncodedClientHelloInner with all the padding computed so far
        // Let N = 31 - ((L - 1) % 32) and add N bytes of padding.
        let padding_len = 31 - ((encoded_hello.len() - 1) % 32);
        encoded_hello.extend(iter::repeat(0).take(padding_len));

        // Construct the inner hello message that will be used for the transcript.
        let inner_hello_msg = Message {
            version: match retryreq {
                // <https://datatracker.ietf.org/doc/html/rfc8446#section-5.1>:
                // "This value MUST be set to 0x0303 for all records generated
                //  by a TLS 1.3 implementation ..."
                Some(_) => ProtocolVersion::TLSv1_2,
                // "... other than an initial ClientHello (i.e., one not
                // generated after a HelloRetryRequest), where it MAY also be
                // 0x0301 for compatibility purposes"
                //
                // (retryreq == None means we're in the "initial ClientHello" case)
                None => ProtocolVersion::TLSv1_0,
            },
            payload: MessagePayload::handshake(HandshakeMessagePayload(
                HandshakePayload::ClientHello(inner_hello),
            )),
        };

        // Update the inner transcript buffer with the inner hello message.
        self.inner_hello_transcript.add_message(&inner_hello_msg)?;
        drop(inner_hello_msg);
        drop(tree_payment);
        Ok(encoded_payment.adopt(encoded_hello)?)
    }

    // See https://datatracker.ietf.org/doc/html/draft-ietf-tls-esni-18#name-grease-psk
    fn grease_psk(
        &self,
        psk_offer: &mut PresharedKeyOffer,
        random: &mut dyn SecureRandom,
    ) -> Result<(), Error> {
        for ident in psk_offer.identities.iter_mut() {
            // "For each PSK identity advertised in the ClientHelloInner, the
            // client generates a random PSK identity with the same length."
            random.fill(&mut ident.identity.0)?;
            // "It also generates a random, 32-bit, unsigned integer to use as
            // the obfuscated_ticket_age."
            let mut ticket_age = [0_u8; 4];
            random.fill(&mut ticket_age)?;
            ident.obfuscated_ticket_age = u32::from_be_bytes(ticket_age);
        }

        // "Likewise, for each inner PSK binder, the client generates a random string
        // of the same length."
        for binder in &mut psk_offer.binders {
            random.fill(binder.bytes_mut())?;
        }
        Ok(())
    }

    fn server_hello_conf(server_hello_encoded: &Payload<'_>) -> Vec<u8> {
        // The confirmation is computed over the server hello, which has had
        // its `random` field altered to zero the final 8 bytes.
        //
        // nb. we don't require that we can round-trip a `ServerHelloPayload`, to
        // allow for efficiency in its in-memory representation.  That means
        // we operate here on the received encoding, as the confirmation needs
        // to be computed on that.
        let mut encoded = server_hello_encoded.clone().into_vec();
        encoded[SERVER_HELLO_ECH_CONFIRMATION_SPAN].fill(0x00);

        encoded
    }
}

/// The last eight bytes of the ServerHello's random, taken from a Handshake message containing it.
///
/// This has:
/// - a HandshakeType (1 byte),
/// - an exterior length (3 bytes),
/// - the legacy_version (2 bytes), and
/// - the balance of the random field (24 bytes).
const SERVER_HELLO_ECH_CONFIRMATION_SPAN: core::ops::Range<usize> =
    (1 + 3 + 2 + 24)..(1 + 3 + 2 + 32);

/// Returned from EchState::check_acceptance when the server has accepted the ECH offer.
///
/// Holds the state required to continue the handshake with the inner hello from the ECH offer.
pub(crate) struct EchAccepted {
    pub(crate) transcript: HandshakeHash,
    pub(crate) random: Random,
    pub(crate) sent_extensions: ExtensionSet,
}

/// Moves the parsed list instead of copying it. The parse reservation
/// already covers its backing; only the concrete shared owner is new.
pub(crate) fn retain_retry_configs(
    configs: Vec<EchConfigPayload>,
    common: &mut CommonState,
) -> Result<crate::budget::crypto::PaidShared<Vec<EchConfigPayload>>, Error> {
    use crate::budget::crypto::{PaidShared, PaidValue};

    let mut bytes = configs
        .capacity()
        .checked_mul(size_of::<EchConfigPayload>())
        .ok_or(Error::InvalidCryptoBudget)?;
    for config in &configs {
        let nested = match config {
            EchConfigPayload::Unknown { contents, .. } => contents.0.capacity(),
            EchConfigPayload::V18(contents) => {
                let key = &contents.key_config;
                let mut nested =
                    key.public_key
                        .0
                        .capacity()
                        .checked_add(
                            key.symmetric_cipher_suites
                                .capacity()
                                .checked_mul(size_of::<HpkeSymmetricCipherSuite>())
                                .ok_or(Error::InvalidCryptoBudget)?,
                        )
                        .and_then(|bytes| bytes.checked_add(contents.public_name.as_ref().len()))
                        .and_then(|bytes| {
                            bytes.checked_add(contents.extensions.capacity().checked_mul(
                                size_of::<crate::msgs::handshake::EchConfigExtension>(),
                            )?)
                        })
                        .ok_or(Error::InvalidCryptoBudget)?;
                // The parser's DNS-name to_owned allocates exactly its length.
                // All other retained byte payloads expose their Vec capacity.
                for extension in &contents.extensions {
                    let crate::msgs::handshake::EchConfigExtension::Unknown(extension) = extension;
                    nested = nested
                        .checked_add(match &extension.payload {
                            Payload::Owned(bytes) => bytes.capacity(),
                            Payload::Borrowed(_) => 0,
                        })
                        .ok_or(Error::InvalidCryptoBudget)?;
                }
                nested
            }
        };
        bytes = bytes
            .checked_add(nested)
            .ok_or(Error::InvalidCryptoBudget)?;
    }
    let allocation = common
        .crypto_room
        .bytes(PaidShared::<Vec<EchConfigPayload>>::allocation_bytes()?)?;
    let paid = common.retain_parse(bytes)?;
    PaidValue::from_parsed(configs, paid).share(allocation)
}

pub(crate) fn fatal_alert_required(
    retry_configs: Option<crate::budget::crypto::PaidShared<Vec<EchConfigPayload>>>,
    common: &mut CommonState,
) -> Error {
    common.send_fatal_alert(
        AlertDescription::EncryptedClientHelloRequired,
        PeerIncompatible::ServerRejectedEncryptedClientHello(retry_configs),
    )
}

#[cfg(test)]
mod tests {
    use std::string::String;

    use super::*;

    fn hello_sizes(hello: &ClientHelloPayload) -> (usize, usize) {
        let tree = hello.extensions.clone_bytes().unwrap()
            + size_of::<ClientExtensions<'static>>()
            + hello.cipher_suites.len() * size_of::<CipherSuite>()
            + hello.compression_methods.len() * size_of::<Compression>()
            + 253;
        (tree, hello.get_encoding().len() + 253)
    }
    use crate::enums::CipherSuite;
    use crate::msgs::enums::{Compression, HpkeAead, HpkeKdf};
    use crate::msgs::handshake::{Random, ServerExtensions, SessionId};

    #[test]
    fn server_hello_conf_alters_server_hello_random() {
        let server_hello = ServerHelloPayload {
            legacy_version: ProtocolVersion::TLSv1_2,
            random: Random([0xffu8; 32]),
            session_id: SessionId::empty(),
            cipher_suite: CipherSuite::TLS13_AES_256_GCM_SHA384,
            compression_method: Compression::Null,
            extensions: Box::new(ServerExtensions::default()),
        };
        let message = Message {
            version: ProtocolVersion::TLSv1_3,
            payload: MessagePayload::handshake(HandshakeMessagePayload(
                HandshakePayload::ServerHello(server_hello.clone()),
            )),
        };
        let Message {
            payload:
                MessagePayload::Handshake {
                    encoded: server_hello_encoded_before,
                    ..
                },
            ..
        } = &message
        else {
            unreachable!("ServerHello is a handshake message");
        };

        let server_hello_encoded_after =
            Payload::Owned(EchState::server_hello_conf(server_hello_encoded_before));

        assert_eq!(
            std::format!("{server_hello_encoded_before:x?}"),
            "020000280303ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff001302000000",
            "beforehand eight bytes at end of Random should be 0xff here ^^^^^^^^^^^^^^^^            "
        );
        assert_eq!(
            std::format!("{server_hello_encoded_after:x?}"),
            "020000280303ffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000001302000000",
            "                          afterwards those bytes are zeroed ^^^^^^^^^^^^^^^^            "
        );
    }

    #[test]
    fn inner_client_hello_length_conceals_inner_name_length() {
        let base_inner_len = inner_hello_encoding_for_name(dns_name_of_len(1), true).len();
        assert!(
            base_inner_len % 32 == 0,
            "inner hello length must be 32-byte padded"
        );
        assert!(
            base_inner_len >= 256,
            "inner hello must include inner name and its padding"
        );

        for inner_name_len in 1..251 {
            assert_eq!(
                inner_hello_encoding_for_name(dns_name_of_len(inner_name_len), true).len(),
                base_inner_len,
                "all inner hello lengths must be invariant wrt inner name length"
            );
        }
    }

    #[test]
    fn inner_client_hello_length_does_not_leak_length_of_omitted_inner_name() {
        let base_inner_len = inner_hello_encoding_for_name(dns_name_of_len(1), false).len();
        assert!(
            base_inner_len % 32 == 0,
            "inner hello length must be 32-byte padded"
        );
        assert!(
            base_inner_len >= 256,
            "inner hello must include maximum_name_length bytes of padding"
        );

        for inner_name_len in 1..251 {
            assert_eq!(
                inner_hello_encoding_for_name(dns_name_of_len(inner_name_len), false).len(),
                base_inner_len,
                "all inner hello lengths must be invariant wrt inner name length"
            );
        }
    }

    #[macro_rules_attribute::apply(test_for_each_provider)]
    mod hello_retry_request {
        use super::*;
        use crate::common_state::Side;
        use crate::crypto::SharedSecret;
        use crate::msgs::base::PayloadU16;
        use crate::msgs::handshake::{HelloRetryRequestExtensions, SupportedProtocolVersions};
        use crate::tls13::key_schedule::KeySchedulePreHandshake;

        fn send_hello(state: &mut EchState, retry: Option<&HelloRetryRequest>) {
            let hello = outer_hello();
            let sizes = hello_sizes(&hello);
            let mut room = CryptoRoom::new(None);
            assert!(
                room.reserve(sealing_size(&MockHpke, sizes.0, sizes.1, retry.is_some()).unwrap())
            );
            state
                .ech_hello(hello, retry, &None, &mut room, sizes, &mut FixedRandom)
                .unwrap();
        }

        fn common_with_hash_room(hash: &dyn Hash) -> CommonState {
            let mut common = CommonState::new(Side::Client);
            assert!(common.crypto_room.reserve(hash.start_size()));
            common
        }

        #[test]
        fn ech_rejection_in_server_hello_after_acceptance_in_hello_retry_request() {
            let suite = tls13_suite();
            let hash = suite.common.hash_provider;
            let mut state = ech_state();

            // the server accepts our offer in its hello retry request...
            send_hello(&mut state, None);
            let hrr = accepting_hello_retry_request(&state, suite);
            assert!(state
                .confirm_hrr_acceptance(&hrr, suite, &mut common_with_hash_room(hash))
                .unwrap());
            state
                .transcript_hrr_update(hash, &hrr_message(&hrr))
                .unwrap();
            send_hello(&mut state, Some(&hrr));

            // ...but its server hello does not confirm that acceptance
            let server_hello = server_hello(suite);
            let mut server_name = inner_name();
            assert_eq!(
                state
                    .confirm_acceptance(
                        &mut handshake_key_schedule(suite),
                        &server_hello,
                        &encode(&server_hello),
                        hash,
                        &mut server_name,
                        &mut common_with_hash_room(hash),
                    )
                    .err(),
                Some(PeerMisbehaved::EchAcceptanceVariedAfterRetry.into())
            );
        }

        #[test]
        fn ech_acceptance_in_server_hello_after_rejection_in_hello_retry_request() {
            let suite = tls13_suite();
            let hash = suite.common.hash_provider;
            let mut key_schedule = handshake_key_schedule(suite);

            // without a hello retry request, a confirming server hello accepts ECH
            let mut state = ech_state();
            send_hello(&mut state, None);
            let server_hello = confirming_server_hello(&state, &mut key_schedule, suite);
            let mut server_name = inner_name();
            assert!(state
                .confirm_acceptance(
                    &mut key_schedule,
                    &server_hello,
                    &encode(&server_hello),
                    hash,
                    &mut server_name,
                    &mut common_with_hash_room(hash),
                )
                .unwrap()
                .is_some());
            assert_eq!(server_name.borrow(), inner_name().borrow());

            // but after a rejecting hello retry request, a confirming server hello cannot revive it
            let mut state = ech_state();
            send_hello(&mut state, None);
            let hrr = hello_retry_request(suite, None);
            assert!(!state
                .confirm_hrr_acceptance(&hrr, suite, &mut common_with_hash_room(hash))
                .unwrap());
            state
                .transcript_hrr_update(hash, &hrr_message(&hrr))
                .unwrap();
            let server_hello = confirming_server_hello(&state, &mut key_schedule, suite);
            let mut server_name = inner_name();
            assert!(state
                .confirm_acceptance(
                    &mut key_schedule,
                    &server_hello,
                    &encode(&server_hello),
                    hash,
                    &mut server_name,
                    &mut common_with_hash_room(hash),
                )
                .unwrap()
                .is_none());
            assert_eq!(server_name.borrow(), ServerName::from(public_name()));
        }

        fn tls13_suite() -> &'static Tls13CipherSuite {
            provider::cipher_suite::TLS13_AES_128_GCM_SHA256
                .tls13()
                .unwrap()
        }

        fn ech_state() -> EchState {
            let config = EchConfig {
                config: EchConfigPayload::V18(EchConfigContents {
                    key_config: HpkeKeyConfig {
                        config_id: 0,
                        kem_id: MockHpke::SUITE.kem,
                        public_key: PayloadU16::new(vec![0; 32]),
                        symmetric_cipher_suites: vec![MockHpke::SUITE.sym],
                    },
                    maximum_name_length: 255,
                    public_name: public_name(),
                    extensions: vec![],
                }),
                suite: &MockHpke,
            };

            let mut room = CryptoRoom::new(None);
            assert!(room.reserve(config.setup_size().unwrap()));
            let mut state = EchState::new(
                &config,
                inner_name(),
                false,
                &mut FixedRandom,
                true,
                &mut room,
            )
            .unwrap();
            // As starting a handshake does: room for the inner hellos.
            assert!(state.admit(1 << 12));
            state
        }

        fn inner_name() -> ClientName {
            ClientName::new(&ServerName::try_from("inner.example.com").unwrap()).unwrap()
        }

        fn public_name() -> DnsName<'static> {
            DnsName::try_from("public.example.com").unwrap()
        }

        fn outer_hello() -> ClientHelloPayload {
            ClientHelloPayload {
                client_version: ProtocolVersion::TLSv1_2,
                random: Random([0u8; 32]),
                session_id: SessionId::empty(),
                cipher_suites: vec![tls13_suite().common.suite],
                compression_methods: vec![Compression::Null],
                extensions: Box::new(ClientExtensions {
                    server_name: Some(ServerNamePayload::from(&public_name())),
                    supported_versions: Some(SupportedProtocolVersions {
                        tls13: true,
                        tls12: false,
                    }),
                    ..Default::default()
                }),
            }
        }

        fn hello_retry_request(
            suite: &'static Tls13CipherSuite,
            encrypted_client_hello: Option<Payload<'static>>,
        ) -> HelloRetryRequest {
            HelloRetryRequest {
                legacy_version: ProtocolVersion::TLSv1_2,
                session_id: SessionId::empty(),
                cipher_suite: suite.common.suite,
                extensions: HelloRetryRequestExtensions {
                    cookie: Some(PayloadU16::new(vec![1, 2, 3, 4])),
                    supported_versions: Some(ProtocolVersion::TLSv1_3),
                    encrypted_client_hello,
                    ..HelloRetryRequestExtensions::default()
                },
            }
        }

        fn hash_room(suite: &'static Tls13CipherSuite) -> CryptoRoom {
            let mut room = CryptoRoom::new(None);
            assert!(room.reserve(suite.common.hash_provider.start_size()));
            room
        }

        /// A hello retry request accepting the offer in `state`, see RFC 9849 section 7.2.1.
        fn accepting_hello_retry_request(
            state: &EchState,
            suite: &'static Tls13CipherSuite,
        ) -> HelloRetryRequest {
            let mut hrr = hello_retry_request(suite, Some(Payload::new(vec![0u8; 8])));
            let mut transcript = state
                .inner_hello_transcript
                .try_copy()
                .unwrap()
                .start_hash(suite.common.hash_provider, &mut hash_room(suite), false)
                .unwrap();
            transcript.rollup_for_hrr();
            let mut confirmation = Vec::new();
            hrr.encode_confirmation(&mut confirmation);
            transcript.add(&confirmation);
            let confirmation = server_ech_hrr_confirmation_secret(
                suite.hkdf_provider,
                &state.inner_hello_random.0,
                transcript.current_hash(),
            );
            hrr.encrypted_client_hello = Some(Payload::new(confirmation.to_vec()));
            hrr
        }

        fn hrr_message(hrr: &HelloRetryRequest) -> Message<'static> {
            Message {
                version: ProtocolVersion::TLSv1_2,
                payload: MessagePayload::handshake(HandshakeMessagePayload(
                    HandshakePayload::HelloRetryRequest(hrr.clone()),
                )),
            }
        }

        fn server_hello(suite: &'static Tls13CipherSuite) -> ServerHelloPayload {
            ServerHelloPayload {
                legacy_version: ProtocolVersion::TLSv1_2,
                random: Random([0x55u8; 32]),
                session_id: SessionId::empty(),
                cipher_suite: suite.common.suite,
                compression_method: Compression::Null,
                extensions: Box::new(ServerExtensions::default()),
            }
        }

        /// A server hello accepting the offer in `state`, see RFC 9849 section 7.2.
        fn confirming_server_hello(
            state: &EchState,
            key_schedule: &mut KeyScheduleHandshakeStart,
            suite: &'static Tls13CipherSuite,
        ) -> ServerHelloPayload {
            let mut server_hello = server_hello(suite);
            let mut transcript = state
                .inner_hello_transcript
                .try_copy()
                .unwrap()
                .start_hash(suite.common.hash_provider, &mut hash_room(suite), false)
                .unwrap();
            transcript.add(&EchState::server_hello_conf(&encode(&server_hello)));
            let confirmation = key_schedule.server_ech_confirmation_secret(
                &state.inner_hello_random.0,
                transcript.current_hash(),
            );
            server_hello.random.0[24..].copy_from_slice(&confirmation);
            server_hello
        }

        fn encode(server_hello: &ServerHelloPayload) -> Payload<'static> {
            Payload::new(
                HandshakeMessagePayload(HandshakePayload::ServerHello(server_hello.clone()))
                    .get_encoding(),
            )
        }

        fn handshake_key_schedule(suite: &'static Tls13CipherSuite) -> KeyScheduleHandshakeStart {
            let mut room = CryptoRoom::new(None);
            assert!(room.reserve(32));
            KeySchedulePreHandshake::new(suite)
                .into_handshake(SharedSecret::new(&[0u8; 32], room.bytes(32).unwrap()).unwrap())
        }
    }

    fn inner_hello_encoding_for_name(name: DnsName<'static>, enable_sni: bool) -> Vec<u8> {
        let config = EchConfig {
            config: EchConfigPayload::V18(EchConfigContents {
                key_config: HpkeKeyConfig {
                    config_id: 0,
                    kem_id: MockHpke::SUITE.kem,
                    public_key: PayloadU16::new(vec![0; 32]),
                    symmetric_cipher_suites: vec![],
                },
                maximum_name_length: 255,
                public_name: DnsName::try_from("public").unwrap(),
                extensions: vec![],
            }),
            suite: &MockHpke,
        };

        let mut room = CryptoRoom::new(None);
        assert!(room.reserve(config.setup_size().unwrap()));
        let mut state = EchState::new(
            &config,
            ClientName::new(&ServerName::from(name.borrow())).unwrap(),
            false,
            &mut FixedRandom,
            enable_sni,
            &mut room,
        )
        .unwrap();
        // As starting a handshake does: room for the inner hello.
        assert!(state.admit(1 << 12));
        let hello = ClientHelloPayload {
            client_version: ProtocolVersion::TLSv1_3,
            random: Random([0u8; 32]),
            session_id: SessionId::empty(),
            cipher_suites: vec![],
            compression_methods: vec![Compression::Null],
            extensions: Box::new(ClientExtensions {
                server_name: Some(ServerNamePayload::from(&name)),
                ..Default::default()
            }),
        };
        let sizes = hello_sizes(&hello);
        assert!(
            room.reserve(checked_sum(&[sizes.0, 253, inner_wire_room(sizes.1).unwrap()]).unwrap())
        );
        state
            .encode_inner_hello(&hello, None, &None, &mut room, sizes)
            .unwrap()
            .to_vec()
    }

    fn dns_name_of_len(mut len: usize) -> DnsName<'static> {
        let mut s = String::new();
        let labels = len.div_ceil(63);
        for _ in 0..labels {
            let chars = Ord::min(len, 63);
            len -= chars;
            for _ in 0..chars {
                s.push('a');
            }
            if len != 0 {
                s.push('.');
            }
        }
        DnsName::try_from(s).unwrap()
    }

    #[derive(Debug)]
    struct MockHpke;

    impl MockHpke {
        const SUITE: HpkeSuite = HpkeSuite {
            kem: HpkeKem::DHKEM_P256_HKDF_SHA256,
            sym: HpkeSymmetricCipherSuite {
                kdf_id: HpkeKdf::HKDF_SHA256,
                aead_id: HpkeAead::AES_128_GCM,
            },
        };
    }

    impl Hpke for MockHpke {
        fn encapsulated_secret_len(&self) -> usize {
            0
        }
        fn setup_size(&self, _: usize, _: usize) -> Result<usize, Error> {
            Ok(size_of::<MockHpkeSealer>())
        }

        fn seal_size(&self, _: usize, plaintext_len: usize) -> Result<usize, Error> {
            plaintext_len
                .checked_add(16)
                .ok_or(Error::InvalidCryptoBudget)
        }

        fn setup_sealer(
            &self,
            _info: &[u8],
            _pub_key: &[u8],
            room: &mut CryptoRoom,
            _random: &mut dyn SecureRandom,
        ) -> Result<(EncapsulatedSecret, CryptoBox<dyn HpkeSealer + 'static>), Error> {
            let sealer = room.boxed::<MockHpkeSealer>()?;
            let enc = room.bytes(0)?.zeroed();
            Ok((
                EncapsulatedSecret(enc),
                sealer.build(MockHpkeSealer).erase::<dyn HpkeSealer>(),
            ))
        }

        #[cfg_attr(coverage_nightly, coverage(off))]
        fn open(
            &self,
            _enc: &EncapsulatedSecret,
            _info: &[u8],
            _aad: &[u8],
            _ciphertext: &[u8],
            _secret_key: &crate::crypto::hpke::HpkePrivateKey,
        ) -> Result<Vec<u8>, Error> {
            todo!()
        }

        #[cfg_attr(coverage_nightly, coverage(off))]
        fn setup_opener(
            &self,
            _enc: &EncapsulatedSecret,
            _info: &[u8],
            _secret_key: &crate::crypto::hpke::HpkePrivateKey,
        ) -> Result<Box<dyn crate::crypto::hpke::HpkeOpener + 'static>, Error> {
            todo!()
        }

        #[cfg_attr(coverage_nightly, coverage(off))]
        fn generate_key_pair(
            &self,
        ) -> Result<(HpkePublicKey, crate::crypto::hpke::HpkePrivateKey), Error> {
            todo!()
        }

        fn suite(&self) -> HpkeSuite {
            Self::SUITE
        }
    }

    #[derive(Debug)]
    struct MockHpkeSealer;

    impl HpkeSealer for MockHpkeSealer {
        fn fork(&self) -> Box<dyn HpkeSealer> {
            Box::new(Self)
        }

        fn seal(
            &mut self,
            _aad: &[u8],
            plaintext: &[u8],
            room: &mut CryptoRoom,
        ) -> Result<CryptoBytes, Error> {
            // ciphertext length as if sealed with the AEAD named in `MockHpke::SUITE`
            let mut output = room
                .bytes(MockHpke.seal_size(_aad.len(), plaintext.len())?)?
                .zeroed();
            output.fill(0xff);
            Ok(output)
        }
    }

    #[derive(Debug)]
    struct FixedRandom;

    impl SecureRandom for FixedRandom {
        fn fork(&self) -> Box<dyn SecureRandom> {
            Box::new(Self)
        }
        fn fill(&mut self, buf: &mut [u8]) -> Result<(), crate::rand::GetRandomFailed> {
            buf.fill(0x55);
            Ok(())
        }
    }
}

#[cfg(all(test, feature = "std"))]
mod ownership_costs {
    use core::sync::atomic::{AtomicUsize, Ordering};

    use super::*;
    use crate::budget::costs::{
        alloc,
        cost::{Charged, Costs, Linear},
    };
    use crate::budget::crypto::PaidShared;
    use crate::budget::{BudgetHandle, BufferBudget};
    use crate::msgs::enums::{EchVersion, HpkeAead, HpkeKdf};
    use crate::msgs::handshake::{EchConfigExtension, UnknownExtension};

    struct Room {
        used: AtomicUsize,
        limit: usize,
    }

    impl BufferBudget for Room {
        fn take(&self, bytes: usize) -> bool {
            let used = self.used.load(Ordering::Relaxed);
            if bytes > self.limit - used {
                return false;
            }
            self.used.store(used + bytes, Ordering::Relaxed);
            true
        }

        fn give_back(&self, bytes: usize) {
            let left = self.used.fetch_sub(bytes, Ordering::Relaxed) - bytes;
            assert!(alloc::live_now() <= left as i128);
        }
    }

    #[test]
    fn parsed_retry_configurations_outlive_the_connection_and_error_clone() {
        let configs = vec![
            EchConfigPayload::Unknown {
                version: EchVersion::Unknown(7),
                contents: PayloadU16::new(vec![3; 17]),
            },
            EchConfigPayload::V18(EchConfigContents {
                key_config: HpkeKeyConfig {
                    config_id: 1,
                    kem_id: HpkeKem::Unknown(7),
                    public_key: PayloadU16::new(vec![8; 32]),
                    symmetric_cipher_suites: vec![HpkeSymmetricCipherSuite {
                        kdf_id: HpkeKdf::Unknown(7),
                        aead_id: HpkeAead::Unknown(7),
                    }],
                },
                maximum_name_length: 253,
                public_name: DnsName::try_from("example.com").unwrap().to_owned(),
                extensions: vec![EchConfigExtension::Unknown(UnknownExtension {
                    typ: ExtensionType::Unknown(7),
                    payload: Payload::new(vec![9; 11]),
                })],
            }),
        ];
        let wire = configs.get_encoding();
        let header = PaidShared::<Vec<EchConfigPayload>>::allocation_bytes().unwrap();
        for reversed in [false, true] {
            let required =
                crate::budget::parse_room(crate::common_state::Side::Client, wire.len()) + header;
            let room = Arc::new(Room {
                used: AtomicUsize::new(0),
                limit: required,
            });
            let account = Some(BudgetHandle::from_shared(room.clone()));
            let mut costs = Costs::new("parsed ECH retry error ownership");
            costs.step(
                wire.len(),
                0,
                Linear {
                    num: size_of::<EchConfigPayload>(),
                    den: 4,
                    fixed: 0,
                },
                || {
                    let mut common = CommonState::new(crate::Side::Client);
                    common.pay_from(account.clone());
                    assert!(common.reserve_parse(wire.len()));
                    assert!(common.crypto_room.reserve(header));
                    let parsed = Vec::<EchConfigPayload>::read_bytes(&wire).unwrap();
                    let owned = retain_retry_configs(parsed, &mut common).unwrap();
                    let first = Error::PeerIncompatible(
                        PeerIncompatible::ServerRejectedEncryptedClientHello(Some(owned)),
                    );
                    let second = first.clone();
                    common.release_parse();
                    common.crypto_room.release();
                    drop(common);
                    assert_eq!(alloc::live_now(), room.used.load(Ordering::Relaxed) as i128);
                    let survivor = if reversed {
                        drop(second);
                        first
                    } else {
                        drop(first);
                        second
                    };
                    let Error::PeerIncompatible(
                        PeerIncompatible::ServerRejectedEncryptedClientHello(Some(configs)),
                    ) = &survivor
                    else {
                        panic!("expected retained retry configurations");
                    };
                    assert_eq!(configs.len(), 2);
                    drop(survivor);
                    assert_eq!(room.used.load(Ordering::Relaxed), 0);
                    Charged::new((), required)
                },
            );
            costs.print();
        }
    }
}
