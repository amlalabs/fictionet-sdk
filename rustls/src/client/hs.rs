use alloc::borrow::ToOwned;
use alloc::boxed::Box;
use alloc::vec;
use alloc::vec::Vec;
use core::ops::Deref;
use fictionet_buf::Fork;

use pki_types::ServerName;

#[cfg(feature = "tls12")]
use super::tls12;
use super::{ResolvesClientCert, Tls12Resumption};
#[cfg(feature = "logging")]
use crate::bs_debug;
use crate::check::inappropriate_handshake_message;
use crate::client::client_conn::ClientConnectionData;
use crate::client::common::ClientHelloDetails;
use crate::client::ech::EchState;
use crate::client::{tls13, ClientConfig, EchMode, EchStatus};
use crate::common_state::{CommonState, HandshakeKind, KxState, Transition as State};
use crate::conn::ConnectionRandoms;
use crate::crypto::{ActiveExchange, KeyExchangeAlgorithm};
use crate::enums::{
    AlertDescription, CertificateCompressionAlgorithm, CertificateType, CipherSuite, ContentType,
    HandshakeType, ProtocolVersion, SignatureScheme,
};
use crate::error::{Error, PeerIncompatible, PeerMisbehaved};
use crate::hash_hs::HandshakeHashBuffer;
use crate::log::{debug, trace};
use crate::msgs::base::{NonEmpty, Payload, PayloadU16};
use crate::msgs::enums::{Compression, ExtensionType, NamedGroup};
use crate::msgs::handshake::{
    CertificateStatusRequest, ClientExtensions, ClientExtensionsInput, ClientHelloPayload,
    ClientSessionTicket, ClientTicketRequest, DistinguishedName, EncryptedClientHello,
    HandshakeMessagePayload, HandshakePayload, HelloRetryRequest, KeyShareEntry, ProtocolName,
    PskKeyExchangeModes, Random, ServerNamePayload, SessionId, SupportedEcPointFormats,
    SupportedProtocolVersions, TransportParameters,
};
use crate::msgs::message::{Message, MessagePayload};
use crate::msgs::persist;
use crate::sync::Arc;
use crate::tls13::key_schedule::KeyScheduleEarly;
use crate::verify::ServerCertVerifier;
use crate::SupportedCipherSuite;

pub(super) use super::state::NextState;
pub(super) type NextStateOrError<'a> = Result<NextState<'a>, Error>;

fn copy_retry_cookie(
    cookie: &PayloadU16<NonEmpty>,
    room: &mut crate::budget::crypto::CryptoRoom,
) -> Result<crate::budget::crypto::PaidValue<PayloadU16<NonEmpty>>, Error> {
    let payment = room.bytes(cookie.0.len())?;
    Ok(payment.value(cookie.clone()))
}

fn maximum_retry_cookie(session_id: &SessionId) -> usize {
    // HRR fixed body, echoed session id, supported version and cookie framing.
    const FIXED: usize = 2 + 32 + 1 + 2 + 1 + 2 + (4 + 2) + (4 + 2);
    crate::msgs::deframer::handshake::MAX_HANDSHAKE_SIZE - FIXED - session_id.as_ref().len()
}

#[cfg(kani)]
#[path = "../../../verification/tls/kani/cookie.rs"]
mod cookie_proofs;

#[cfg(all(test, feature = "std"))]
mod cookie_costs {
    use super::*;
    use crate::budget::costs::cost::{Charged, Costs, Linear};
    use crate::budget::crypto::CryptoRoom;
    use crate::budget::{testing::Limit, BudgetHandle};
    use crate::msgs::codec::Codec;
    use crate::msgs::deframer::buffers::Locator;
    use crate::msgs::deframer::handshake::{HandshakeDeframer, MAX_HANDSHAKE_SIZE};
    use crate::msgs::handshake::HelloRetryRequestExtensions;
    use crate::msgs::message::InboundPlainMessage;

    #[test]
    fn maximum_parsed_retry_cookie_is_copied_with_exact_payment() {
        let mut session = [0; 33];
        session[0] = 32;
        let session = SessionId::read_bytes(&session).unwrap();
        for (confirmation, key_share) in [
            (false, None),
            (false, Some(NamedGroup::secp256r1)),
            (true, None),
            (true, Some(NamedGroup::secp256r1)),
        ] {
            let maximum = maximum_retry_cookie(&session)
                - if confirmation { 4 + 8 } else { 0 }
                - if key_share.is_some() { 4 + 2 } else { 0 };
            for cookie_len in [1, maximum, maximum + 1] {
                let retry = HelloRetryRequest {
                    legacy_version: ProtocolVersion::TLSv1_2,
                    session_id: session,
                    cipher_suite: CipherSuite::TLS13_AES_128_GCM_SHA256,
                    extensions: HelloRetryRequestExtensions {
                        supported_versions: Some(ProtocolVersion::TLSv1_3),
                        cookie: Some(PayloadU16::new(vec![0x63; cookie_len])),
                        key_share,
                        encrypted_client_hello: confirmation.then(|| Payload::new(vec![0xa5; 8])),
                        ..Default::default()
                    },
                };
                let mut wire = HandshakeMessagePayload(HandshakePayload::HelloRetryRequest(retry))
                    .get_encoding();
                if cookie_len >= maximum {
                    assert_eq!(wire.len() - 4, MAX_HANDSHAKE_SIZE + cookie_len - maximum);
                }
                let mut deframer = HandshakeDeframer::default();
                let locator = Locator::new(&wire);
                for (index, chunk) in wire.chunks(16_384).enumerate() {
                    deframer.input_message(
                        InboundPlainMessage {
                            typ: ContentType::Handshake,
                            version: ProtocolVersion::TLSv1_2,
                            payload: chunk,
                        },
                        &locator,
                        index * 16_384 + chunk.len(),
                    );
                }
                if cookie_len > maximum {
                    assert!(matches!(
                        deframer.coalesce(&mut wire),
                        Err(crate::InvalidMessage::HandshakePayloadTooLarge)
                    ));
                    continue;
                }
                deframer.coalesce(&mut wire).unwrap();
                assert_eq!(deframer.ready_len(), Some(wire.len()));
                let (message, _) = deframer.iter(&wire).next().unwrap();
                let parsed = Message::try_from(message).unwrap();
                let MessagePayload::Handshake {
                    parsed: HandshakeMessagePayload(HandshakePayload::HelloRetryRequest(retry)),
                    ..
                } = parsed.payload
                else {
                    panic!("expected a parsed hello retry request");
                };
                let cookie = retry.cookie.as_ref().unwrap();
                assert_eq!(cookie.0.len(), cookie_len);
                assert_eq!(retry.key_share, key_share);
                // Transcript byte storage is a later component. Preallocate
                // that output here so this replay isolates parsed-tree copies.
                let mut encoded = Vec::with_capacity(wire.len());
                let mut encoding_costs = Costs::new("borrowed retry confirmation encoding");
                encoding_costs.step(
                    wire.len(),
                    0,
                    Linear {
                        num: 0,
                        den: 1,
                        fixed: 0,
                    },
                    || {
                        retry.encode_confirmation(&mut encoded);
                        assert_eq!(encoded.len(), wire.len());
                        Charged::new((), 0)
                    },
                );
                assert_eq!(encoding_costs.live(), 0);
                encoding_costs.print();
                let confirmation_message = Message::try_from(InboundPlainMessage {
                    typ: ContentType::Handshake,
                    version: ProtocolVersion::TLSv1_2,
                    payload: &encoded,
                })
                .unwrap();
                let MessagePayload::Handshake {
                    parsed: HandshakeMessagePayload(HandshakePayload::HelloRetryRequest(decoded)),
                    ..
                } = confirmation_message.payload
                else {
                    panic!("expected encoded retry confirmation");
                };
                assert_eq!(decoded.cookie.as_ref().unwrap().0, cookie.0);
                assert_eq!(decoded.key_share, key_share);
                if confirmation {
                    assert_eq!(
                        retry.encrypted_client_hello.as_ref().unwrap().bytes(),
                        [0xa5; 8]
                    );
                    assert_eq!(
                        decoded.encrypted_client_hello.as_ref().unwrap().bytes(),
                        [0; 8]
                    );
                }
                let limit = Limit::new(cookie_len);
                let mut costs = Costs::new("parsed retry cookie ownership");
                costs.step(
                    cookie_len,
                    0,
                    Linear {
                        num: 0,
                        den: 1,
                        fixed: 0,
                    },
                    || {
                        let mut room =
                            CryptoRoom::new(Some(BudgetHandle::from_shared(limit.clone())));
                        assert!(room.reserve(cookie_len - 1));
                        assert!(matches!(
                            copy_retry_cookie(cookie, &mut room),
                            Err(Error::InvalidCryptoBudget)
                        ));
                        Charged::new((), 0)
                    },
                );
                let copied = costs.step(
                    cookie_len,
                    0,
                    Linear {
                        num: 1,
                        den: 1,
                        fixed: 0,
                    },
                    || {
                        let mut room =
                            CryptoRoom::new(Some(BudgetHandle::from_shared(limit.clone())));
                        assert!(room.reserve(cookie_len));
                        let copied = copy_retry_cookie(cookie, &mut room).unwrap();
                        drop(room);
                        assert_eq!(copied.0, cookie.0);
                        assert_eq!(limit.used(), cookie_len);
                        Charged::new(copied, limit.used())
                    },
                );
                assert_eq!(costs.live(), cookie_len);
                costs.step(
                    0,
                    limit.used(),
                    Linear {
                        num: 0,
                        den: 1,
                        fixed: 0,
                    },
                    || {
                        drop(copied);
                        assert_eq!(limit.used(), 0);
                        Charged::new((), 0)
                    },
                );
                assert_eq!(costs.live(), 0);
                costs.print();
            }
        }
    }
}
pub(super) type ClientContext<'a> = crate::common_state::Context<'a, ClientConnectionData>;

impl ExpectServerHello {
    /// Makes room for the server's hello (`len` bytes) and, after a
    /// retry request, the hello this step sends again, in the transcripts
    /// kept as bytes until the hash is chosen.
    fn admit_transcripts(
        outer: &mut HandshakeHashBuffer,
        ech: &mut Option<EchState>,
        common: &CommonState,
        len: usize,
    ) -> bool {
        let more = len.saturating_add(common.handshake_room.0);
        outer.admit(more) && ech.as_mut().map_or(true, |ech| ech.admit(more))
    }
}

#[derive(Fork)]
pub(crate) struct ExpectServerHello {
    input: ClientHelloInput,
    transcript_buffer: HandshakeHashBuffer,
    // The key schedule for sending early data.
    //
    // If the server accepts the PSK used for early data then
    // this is used to compute the rest of the key schedule.
    // Otherwise, it is thrown away.
    //
    // If this is `None` then we do not support early data.
    early_data_key_schedule: Option<KeyScheduleEarly>,
    offered_key_share: Option<ActiveExchange>,
    suite: Option<SupportedCipherSuite>,
    ech_state: Option<EchState>,
}

#[derive(Fork)]
pub(crate) struct ExpectServerHelloOrHelloRetryRequest {
    next: ExpectServerHello,
    extra_exts: ClientExtensionsInput<'static>,
}

/// The configuration's borrowed verifier lists are declared once. Later
/// snapshots may shrink, but cannot consume unrelated cryptographic room.
#[derive(Clone, Copy, Fork)]
struct VerifierLimits {
    signatures: usize,
    authorities: usize,
    authority_bytes: usize,
}

impl VerifierLimits {
    fn new(
        signatures: &[SignatureScheme],
        authorities: &[DistinguishedName],
    ) -> Result<Self, Error> {
        let authority_bytes = authorities.iter().try_fold(0usize, |sum, name| {
            sum.checked_add(name.as_ref().len())
                .ok_or(Error::InvalidCryptoBudget)
        })?;
        Ok(Self {
            signatures: signatures.len(),
            authorities: authorities.len(),
            authority_bytes,
        })
    }

    fn covers(self, actual: Self) -> bool {
        actual.signatures <= self.signatures
            && actual.authorities <= self.authorities
            && actual.authority_bytes <= self.authority_bytes
    }
}

#[cfg(kani)]
mod declaration_proofs {
    use super::VerifierLimits;
    use crate::counting::{counted_proof, measure};

    // This proves the production declaration comparison. Runtime handshakes
    // separately exercise taking snapshots and applying this guard before
    // copying a verifier's borrowed lists.
    counted_proof! {
        #[kani::unwind(2)]
        fn verifier_declarations_accept_shrinkage_and_reject_each_growth() {
            let declared = VerifierLimits {
                signatures: kani::any(),
                authorities: kani::any(),
                authority_bytes: kani::any(),
            };
            let smaller = VerifierLimits {
                signatures: declared.signatures.min(kani::any()),
                authorities: declared.authorities.min(kani::any()),
                authority_bytes: declared.authority_bytes.min(kani::any()),
            };
            let growth: usize = kani::any();
            let ((), cost) = measure(|| {
                assert!(declared.covers(declared));
                assert!(declared.covers(smaller));
                if growth > declared.signatures {
                    assert!(!declared.covers(VerifierLimits { signatures: growth, ..declared }));
                }
                if growth > declared.authorities {
                    assert!(!declared.covers(VerifierLimits { authorities: growth, ..declared }));
                }
                if growth > declared.authority_bytes {
                    assert!(!declared.covers(VerifierLimits { authority_bytes: growth, ..declared }));
                }
            });
            assert_eq!(cost.peak, 0);
            assert_eq!(cost.requested, 0);
            assert_eq!(cost.live, 0);
        }
    }
}

#[derive(Fork)]
pub(super) struct ClientHelloInput {
    verifier_limits: VerifierLimits,
    #[fork(share)]
    pub(super) config: Arc<ClientConfig>,
    pub(super) resuming: Option<persist::Retrieved<ClientSessionValue>>,
    pub(super) random: Random,
    pub(super) sent_tls13_fake_ccs: bool,
    pub(super) hello: ClientHelloDetails,
    pub(super) session_id: SessionId,
    pub(super) server_name: super::common::ClientName,
    pub(super) prev_ech_ext: Option<crate::budget::crypto::PaidValue<EncryptedClientHello>>,
}

impl ClientHelloInput {
    pub(super) fn new(
        server_name: ServerName<'static>,
        extra_exts: &mut ClientExtensionsInput<'_>,
        cx: &mut ClientContext<'_>,
        config: Arc<ClientConfig>,
    ) -> Result<Self, Error> {
        let verifier_limits = VerifierLimits::new(
            config.verifier.supported_verify_schemes(),
            config.verifier.root_hint_subjects().unwrap_or_default(),
        )?;
        let mut resuming = ClientSessionValue::retrieve(&server_name, &config, cx);
        let retained_name = super::common::ClientName::new(&server_name)?;
        drop(server_name);
        let server_name = retained_name;
        let session_id = match &mut resuming {
            Some(_resuming) => {
                debug!("Resuming session");
                match &mut _resuming.value {
                    #[cfg(feature = "tls12")]
                    ClientSessionValue::Tls12(inner) => {
                        // If we have a ticket, we use the sessionid as a signal that
                        // we're  doing an abbreviated handshake.  See section 3.4 in
                        // RFC5077.
                        if !inner.ticket().is_empty() {
                            inner.session_id =
                                SessionId::random(config.provider.secure_random.as_ref())?;
                        }
                        Some(inner.session_id)
                    }
                    _ => None,
                }
            }
            _ => {
                debug!("Not resuming any session");
                None
            }
        };

        // https://tools.ietf.org/html/rfc8446#appendix-D.4
        // https://tools.ietf.org/html/draft-ietf-quic-tls-34#section-8.4
        let session_id = match session_id {
            Some(session_id) => session_id,
            None if cx.common.is_quic() => SessionId::empty(),
            None if !config.supports_version(ProtocolVersion::TLSv1_3, cx.common.protocol) => {
                SessionId::empty()
            }
            None => SessionId::random(config.provider.secure_random.as_ref())?,
        };

        let extension_order_seed = crate::rand::random_u16(config.provider.secure_random.as_ref())?;
        let hello = ClientHelloDetails::new(
            extra_exts.protocols.take().unwrap_or_default(),
            core::mem::take(&mut extra_exts.protocols_paid),
            extension_order_seed,
        );

        Ok(Self {
            verifier_limits,
            resuming,
            random: Random::new(config.provider.secure_random.as_ref())?,
            sent_tls13_fake_ccs: false,
            hello,
            session_id,
            server_name,
            prev_ech_ext: None,
            config,
        })
    }

    /// Concrete outer-hello backing and an encoded-length upper bound,
    /// before any of those fields are cloned. Key-share and HPKE outputs
    /// have their own payments; their wire bytes still belong in the bound.
    pub(super) fn hello_sizes(
        &self,
        extra: &ClientExtensionsInput<'_>,
        cookie_len: usize,
    ) -> Result<(usize, usize), Error> {
        fn add(total: &mut usize, bytes: usize) -> Result<(), Error> {
            *total = total.checked_add(bytes).ok_or(Error::InvalidCryptoBudget)?;
            Ok(())
        }
        fn product(count: usize, width: usize) -> Result<usize, Error> {
            count.checked_mul(width).ok_or(Error::InvalidCryptoBudget)
        }
        let config = &self.config;
        let groups = config.provider.kx_groups.len();
        let signatures = self.verifier_limits.signatures;
        let suites = config
            .provider
            .cipher_suites
            .len()
            .checked_add(1)
            .ok_or(Error::InvalidCryptoBudget)?;
        let authorities = self.verifier_limits.authorities;
        let mut storage = size_of::<ClientExtensions<'static>>()
            + size_of::<Compression>()
            + 253
            + 2 * size_of::<CertificateType>();
        for bytes in [
            product(groups, size_of::<NamedGroup>())?,
            product(signatures, size_of::<SignatureScheme>())?,
            product(suites, size_of::<CipherSuite>())?,
            product(
                config.cert_decompressors.len(),
                size_of::<CertificateCompressionAlgorithm>(),
            )?,
            product(self.hello.alpn_protocols.len(), size_of::<ProtocolName>())?,
            product(authorities, size_of::<DistinguishedName>())?,
            cookie_len,
        ] {
            add(&mut storage, bytes)?;
        }
        // Handshake header, legacy version/random/session id, cipher and
        // compression list lengths, null compression and extension length.
        const HELLO: usize = 4 + 2 + 32 + 1 + 32 + 2 + 1 + 1 + 2;
        // Extension contents apart from variable vectors: SNI prefixes
        // and its maximum name, OCSP request, group/signature/ALPN lengths,
        // supported versions, PSK modes, cookie length, compression length,
        // both raw-certificate type lists, EC point formats, ticket request,
        // PSK identity/binder prefixes and the authority-list length.
        const CONTENTS: usize = 5 + 253 + 5 + 2 + 2 + 2 + 5 + 3 + 2 + 1 + 2 + 2 + 2 + 2 + 11 + 2;
        let mut wire = HELLO + 4 * ClientExtensions::ALL_EXTENSIONS.len() + CONTENTS;
        for bytes in [
            product(groups, 2)?,
            product(signatures, 2)?,
            product(suites, 2)?,
            product(config.cert_decompressors.len(), 2)?,
            cookie_len,
        ] {
            add(&mut wire, bytes)?;
        }
        for protocol in &self.hello.alpn_protocols {
            add(&mut storage, protocol.as_ref().len())?;
            add(
                &mut wire,
                protocol
                    .as_ref()
                    .len()
                    .checked_add(1)
                    .ok_or(Error::InvalidCryptoBudget)?,
            )?;
        }
        add(&mut storage, self.verifier_limits.authority_bytes)?;
        add(&mut wire, self.verifier_limits.authority_bytes)?;
        add(&mut wire, product(authorities, 2)?)?;
        if config.needs_key_share() {
            let public = config
                .provider
                .kx_groups
                .iter()
                .map(|group| group.public_key_len())
                .max()
                .unwrap_or(0);
            // At most the selected share and its advertised hybrid component.
            add(
                &mut wire,
                2usize
                    .checked_add(product(
                        2,
                        public.checked_add(4).ok_or(Error::InvalidCryptoBudget)?,
                    )?)
                    .ok_or(Error::InvalidCryptoBudget)?,
            )?;
        }
        if let Some(params) = &extra.transport_parameters {
            let value = match params {
                TransportParameters::Quic(value) | TransportParameters::QuicDraft(value) => value,
            };
            add(&mut wire, value.bytes().len())?;
            if let Payload::Owned(bytes) = value {
                add(&mut storage, bytes.len())?;
            }
        }
        if let Some(resuming) = &self.resuming {
            add(&mut storage, resuming.ticket().len())?;
            add(&mut wire, resuming.ticket().len())?;
            if let Some(session) = resuming.tls13() {
                let binder = session.suite().common.hash_provider.output_len();
                add(
                    &mut storage,
                    size_of::<crate::msgs::handshake::PresharedKeyIdentity>()
                        + size_of::<crate::msgs::handshake::PresharedKeyBinder>(),
                )?;
                add(&mut storage, binder)?;
                add(&mut wire, binder)?;
            }
        }
        Ok((storage, wire))
    }

    pub(super) fn start_handshake(
        self,
        extra_exts: ClientExtensionsInput<'static>,
        cx: &mut ClientContext<'_>,
    ) -> NextStateOrError<'static> {
        let room = self.hello_room(&extra_exts, 0, None, self.config.needs_key_share(), true)?;
        if !cx.common.reserve_crypto(room.into()) {
            return Err(Error::BudgetExhausted);
        }
        let mut transcript_buffer = HandshakeHashBuffer::new(&cx.common.account);
        if self.config.client_auth_cert_resolver.has_certs() {
            transcript_buffer.set_client_auth_enabled();
        }
        // The hello the transcripts keep, before anything is built.
        let hello_bound = self.hello_sizes(&extra_exts, 0)?.1;
        if !transcript_buffer.admit(hello_bound) {
            return Err(Error::BudgetExhausted);
        }

        let key_share = if self.config.needs_key_share() {
            Some(tls13::initial_key_share(
                &self.config,
                &self.server_name.borrow(),
                cx.common,
            )?)
        } else {
            None
        };

        let mut ech_state = match self.config.ech_mode.as_ref() {
            Some(EchMode::Enable(ech_config)) => Some(ech_config.state(
                self.server_name,
                &self.config,
                &mut cx.common.crypto_room,
            )?),
            _ => None,
        };
        if !ech_state
            .as_mut()
            .map_or(true, |ech| ech.admit(hello_bound))
        {
            return Err(Error::BudgetExhausted);
        }

        emit_client_hello_for_retry(
            transcript_buffer,
            None,
            key_share,
            extra_exts,
            None,
            self,
            cx,
            ech_state,
        )
    }

    fn hello_room(
        &self,
        extra: &ClientExtensionsInput<'_>,
        cookie_len: usize,
        retry_ech: Option<&EchState>,
        new_exchange: bool,
        initial: bool,
    ) -> Result<usize, Error> {
        let (tree, wire) = self.hello_sizes(extra, cookie_len)?;
        let tree = tree
            .checked_add(self.key_share_copy_room()?)
            .ok_or(Error::InvalidCryptoBudget)?;
        let exchange = if new_exchange {
            self.config
                .provider
                .kx_room(false)
                .ok_or(Error::InvalidCryptoBudget)?
        } else {
            0
        };
        let cipher = if initial && self.config.needs_key_share() && self.config.enable_early_data {
            self.resuming
                .as_ref()
                .and_then(|session| session.tls13())
                .filter(|session| session.max_early_data_size() > 0)
                .map_or(0, |session| session.suite().aead_alg.encrypter_size())
        } else {
            0
        };
        let ech = match (retry_ech, self.config.ech_mode.as_ref()) {
            (Some(state), _) => state.retry_size(tree, wire)?,
            (None, Some(mode)) if initial => mode.initial_size(tree, wire)?,
            _ => 0,
        };
        // The encoded hello is built beside its tree.
        [tree, wire, exchange, cipher, ech]
            .into_iter()
            .try_fold(0usize, |sum, next| {
                sum.checked_add(next).ok_or(Error::InvalidCryptoBudget)
            })
    }

    fn key_share_copy_room(&self) -> Result<usize, Error> {
        if !self.config.needs_key_share() {
            return Ok(0);
        }
        let public = self
            .config
            .provider
            .kx_groups
            .iter()
            .map(|group| group.public_key_len())
            .max()
            .unwrap_or(0);
        size_of::<KeyShareEntry>()
            .checked_add(public)
            .and_then(|one| one.checked_mul(2))
            .ok_or(Error::InvalidCryptoBudget)
    }
}

/// Emits the initial ClientHello or a ClientHello in response to
/// a HelloRetryRequest.
///
/// `retryreq` and `suite` are `None` if this is the initial
/// ClientHello.
fn emit_client_hello_for_retry(
    mut transcript_buffer: HandshakeHashBuffer,
    retryreq: Option<&HelloRetryRequest>,
    key_share: Option<ActiveExchange>,
    extra_exts: ClientExtensionsInput<'static>,
    suite: Option<SupportedCipherSuite>,
    mut input: ClientHelloInput,
    cx: &mut ClientContext<'_>,
    mut ech_state: Option<EchState>,
) -> NextStateOrError<'static> {
    let cookie_len = retryreq
        .and_then(|request| request.cookie.as_ref())
        .map_or(0, |cookie| cookie.0.len());
    let config = &input.config;
    let signature_schemes = config.verifier.supported_verify_schemes();
    let authority_names = config.verifier.root_hint_subjects();
    let actual = VerifierLimits::new(signature_schemes, authority_names.unwrap_or_default())?;
    if !input.verifier_limits.covers(actual) {
        return Err(Error::InvalidCryptoBudget);
    }
    let (tree, wire) = input.hello_sizes(&extra_exts, cookie_len)?;
    let tree = tree
        .checked_add(input.key_share_copy_room()?)
        .ok_or(Error::InvalidCryptoBudget)?;
    let tree_payment = cx.common.crypto_room.bytes(
        tree.checked_sub(cookie_len)
            .ok_or(Error::InvalidCryptoBudget)?,
    )?;
    let mut cookie_payment = None;
    let hello_sizes = (tree, wire);
    // Defense in depth: the ECH state should be None if ECH is disabled based on config
    // builder semantics.
    let forbids_tls12 = cx.common.is_quic() || ech_state.is_some();

    let supported_versions = SupportedProtocolVersions {
        tls12: config.supports_version(ProtocolVersion::TLSv1_2, cx.common.protocol)
            && !forbids_tls12,
        tls13: config.supports_version(ProtocolVersion::TLSv1_3, cx.common.protocol),
    };

    // should be unreachable thanks to config builder
    assert!(supported_versions.any(|_| true));

    let mut carried_ech_payment = None;
    let mut exts = Box::new(ClientExtensions {
        // offer groups which are usable for any offered version
        named_groups: Some({
            let mut groups = Vec::with_capacity(config.provider.kx_groups.len());
            groups.extend(
                config
                    .provider
                    .kx_groups
                    .iter()
                    .filter(|group| {
                        supported_versions.any(|version| group.usable_for_version(version))
                    })
                    .map(|group| group.name()),
            );
            groups
        }),
        supported_versions: Some(supported_versions),
        signature_schemes: Some(signature_schemes.to_vec()),
        extended_master_secret_request: Some(()),
        certificate_status_request: Some(CertificateStatusRequest::build_ocsp()),
        protocols: (!input.hello.alpn_protocols.is_empty())
            .then(|| input.hello.alpn_protocols.clone()),
        ..Default::default()
    });

    if !config
        .crypto_provider()
        .cipher_suites
        .iter()
        .any(|cs| cs.tls13().is_some())
    {
        if let Some(schemes) = &mut exts.signature_schemes {
            schemes.retain(|scheme| scheme.algorithm().is_some());
        }
    }

    match extra_exts.transport_parameters.clone() {
        Some(TransportParameters::Quic(v)) => exts.transport_parameters = Some(v),
        Some(TransportParameters::QuicDraft(v)) => exts.transport_parameters_draft = Some(v),
        None => {}
    };

    if supported_versions.tls13 {
        if let Some(cas_extension) = authority_names {
            exts.certificate_authority_names = Some(cas_extension.to_owned());
        }
    }

    // Send the ECPointFormat extension only if we are proposing ECDHE
    if config
        .provider
        .kx_groups
        .iter()
        .any(|skxg| skxg.name().key_exchange_algorithm() == KeyExchangeAlgorithm::ECDHE)
    {
        exts.ec_point_formats = Some(SupportedEcPointFormats::default());
    }

    exts.server_name = match (ech_state.as_ref(), config.enable_sni) {
        // If we have ECH state we have a "cover name" to send in the outer hello
        // as the SNI domain name. This happens unconditionally so we ignore the
        // `enable_sni` value. That will be used later to decide what to do for
        // the protected inner hello's SNI.
        (Some(ech_state), _) => Some(ServerNamePayload::from(&ech_state.outer_name.borrow())),

        // If we have no ECH state, and SNI is enabled, try to use the input server_name
        // for the SNI domain name.
        (None, true) => match &input.server_name.borrow() {
            ServerName::DnsName(dns_name) => Some(ServerNamePayload::from(dns_name)),
            _ => None,
        },

        // If we have no ECH state, and SNI is not enabled, there's nothing to do.
        (None, false) => None,
    };

    if let Some(key_share) = &key_share {
        debug_assert!(supported_versions.tls13);
        let public_bound = config
            .provider
            .kx_groups
            .iter()
            .map(|group| group.public_key_len())
            .max()
            .unwrap_or(0);
        if key_share.pub_key().len() > public_bound {
            return Err(Error::InvalidCryptoBudget);
        }
        let mut shares = Vec::with_capacity(2);
        shares.push(KeyShareEntry::new(key_share.group(), key_share.pub_key()));

        if !retryreq
            .map(|rr| rr.key_share.is_some())
            .unwrap_or_default()
        {
            // Only for the initial client hello, or a HRR that does not specify a kx group,
            // see if we can send a second KeyShare for "free".  We only do this if the same
            // algorithm is also supported separately by our provider for this version
            // (`find_kx_group` looks that up).
            if let Some((component_group, component_share)) =
                key_share.hybrid_component().filter(|(group, _)| {
                    config
                        .find_kx_group(*group, ProtocolVersion::TLSv1_3)
                        .is_some()
                })
            {
                if component_share.len() > public_bound {
                    return Err(Error::InvalidCryptoBudget);
                }
                shares.push(KeyShareEntry::new(component_group, component_share));
            }
        }

        exts.key_shares = Some(shares);
    }

    if let Some(cookie) = retryreq.and_then(|hrr| hrr.cookie.as_ref()) {
        let (cookie, payment) = copy_retry_cookie(cookie, &mut cx.common.crypto_room)?.into_parts();
        exts.cookie = Some(cookie);
        cookie_payment = Some(payment);
    }

    if supported_versions.tls13 {
        // We could support PSK_KE here too. Such connections don't
        // have forward secrecy, and are similar to TLS1.2 resumption.
        exts.preshared_key_modes = Some(PskKeyExchangeModes {
            psk: false,
            psk_dhe: true,
        });

        if let Some(ticket_req) = &config.send_ticket_request {
            exts.ticket_request = Some(ClientTicketRequest {
                new_session_count: ticket_req.new_session_count,
                resumption_count: ticket_req.resumption_count,
            });
        }
    }

    input.hello.offered_cert_compression =
        if supported_versions.tls13 && !config.cert_decompressors.is_empty() {
            exts.certificate_compression_algorithms = Some(
                config
                    .cert_decompressors
                    .iter()
                    .map(|dec| dec.algorithm())
                    .collect(),
            );
            true
        } else {
            false
        };

    if config.client_auth_cert_resolver.only_raw_public_keys() {
        exts.client_certificate_types = Some(vec![CertificateType::RawPublicKey]);
    }

    if config.verifier.requires_raw_public_keys() {
        exts.server_certificate_types = Some(vec![CertificateType::RawPublicKey]);
    }

    // If this is a second client hello we're constructing in response to an HRR, and
    // we've rejected ECH or sent GREASE ECH, then we need to carry forward the
    // exact same ECH extension we used in the first hello.
    if matches!(cx.data.ech_status, EchStatus::Rejected | EchStatus::Grease) & retryreq.is_some() {
        if let Some(prev_ech_ext) = input.prev_ech_ext.take() {
            let (extension, paid) = prev_ech_ext.into_parts();
            exts.encrypted_client_hello = Some(extension);
            carried_ech_payment = Some(paid);
        }
    }

    // Do we have a SessionID or ticket cached for this host?
    let tls13_session = prepare_resumption(&input.resuming, &mut exts, suite, cx, config);

    // Extensions MAY be randomized
    // but they also need to keep the same order as the previous ClientHello
    exts.order_seed = input.hello.extension_order_seed;

    let mut cipher_suites = Vec::with_capacity(config.provider.cipher_suites.len() + 1);
    cipher_suites.extend(
        config
            .provider
            .cipher_suites
            .iter()
            .filter(|suite| suite.usable_for_protocol(cx.common.protocol))
            .map(|suite| suite.suite()),
    );

    if supported_versions.tls12 {
        // We don't do renegotiation at all, in fact.
        cipher_suites.push(CipherSuite::TLS_EMPTY_RENEGOTIATION_INFO_SCSV);
    }

    let mut ech_payments = None;
    let mut chp_payload = ClientHelloPayload {
        client_version: ProtocolVersion::TLSv1_2,
        random: input.random,
        session_id: input.session_id,
        cipher_suites,
        compression_methods: vec![Compression::Null],
        extensions: exts,
    };

    match (cx.data.ech_status, &mut ech_state) {
        // If we haven't offered ECH, or have offered ECH but got a non-rejecting HRR, then
        // we need to replace the client hello payload with an ECH client hello payload.
        (EchStatus::NotOffered | EchStatus::Offered, Some(ech_state)) => {
            // Replace the client hello payload with an ECH client hello payload.
            let (hello, payments) = ech_state.ech_hello(
                chp_payload,
                retryreq,
                &tls13_session,
                &mut cx.common.crypto_room,
                hello_sizes,
            )?;
            chp_payload = hello;
            ech_payments = Some(payments);
            cx.data.ech_status = EchStatus::Offered;
            // Store the ECH extension in case we need to carry it forward in a subsequent hello.
            input.prev_ech_ext = chp_payload
                .encrypted_client_hello
                .as_ref()
                .map(|extension| extension.clone_paid(&mut cx.common.crypto_room))
                .transpose()?;
        }
        // If we haven't offered ECH, and have no ECH state, then consider whether to use GREASE
        // ECH.
        (EchStatus::NotOffered, None) => {
            if let Some(EchMode::Grease(cfg)) = config.ech_mode.as_ref() {
                // Add the GREASE ECH extension.
                let (grease_ext, payments) = cfg.grease_ext(
                    config.provider.secure_random.clone(),
                    input.server_name,
                    &chp_payload,
                    &mut cx.common.crypto_room,
                    hello_sizes,
                )?;
                ech_payments = Some(payments);
                input.prev_ech_ext = Some(grease_ext.clone_paid(&mut cx.common.crypto_room)?);
                chp_payload.encrypted_client_hello = Some(grease_ext);
                cx.data.ech_status = EchStatus::Grease;
                // Store the GREASE ECH extension in case we need to carry it forward in a
                // subsequent hello.
            }
        }
        _ => {}
    }

    // Note what extensions we sent.
    input.hello.sent_extensions = super::common::ExtensionSet::from_extensions(&chp_payload);

    let mut chp = HandshakeMessagePayload(HandshakePayload::ClientHello(chp_payload));

    let tls13_early_data_key_schedule = match (ech_state.as_mut(), tls13_session) {
        // If we're performing ECH and resuming, then the PSK binder will have been dealt with
        // separately, and we need to take the early_data_key_schedule computed for the inner hello.
        (Some(ech_state), Some(tls13_session)) => ech_state
            .early_data_key_schedule
            .take()
            .map(|schedule| (tls13_session.suite(), schedule)),

        // When we're not doing ECH and resuming, then the PSK binder need to be filled in as
        // normal.
        (_, Some(tls13_session)) => Some((
            tls13_session.suite(),
            tls13::fill_in_psk_binder(&tls13_session, &transcript_buffer, &mut chp)?,
        )),

        // No early key schedule in other cases.
        _ => None,
    };

    let version = match retryreq {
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
    };

    if retryreq.is_some() {
        // send dummy CCS to fool middleboxes prior
        // to second client hello
        tls13::emit_fake_ccs(&mut input.sent_tls13_fake_ccs, cx.common);
    }

    trace!("Sending ClientHello {chp:#?}");

    // The hello is encoded into storage paid for its upper bound, from the
    // room charged for building it.
    let encoding_payment = cx.common.crypto_room.bytes(hello_sizes.1)?;
    let mut encoded = Vec::with_capacity(encoding_payment.len());
    crate::msgs::codec::Codec::encode(&chp, &mut encoded);
    drop(chp);
    let encoded = encoding_payment.adopt(encoded)?;
    transcript_buffer.add_encoded(&encoded)?;
    cx.common.send_msg(
        Message {
            version,
            payload: MessagePayload::HandshakeFlight(Payload::Borrowed(&encoded)),
        },
        false,
    );
    drop(encoded);
    drop(ech_payments);
    drop(tree_payment);
    drop(cookie_payment);
    drop(carried_ech_payment);

    // Calculate the hash of ClientHello and use it to derive EarlyTrafficSecret
    let early_data_key_schedule = tls13_early_data_key_schedule
        .map(|(resuming_suite, schedule)| -> Result<_, Error> {
            if !cx.data.early_data.is_enabled() {
                return Ok(schedule);
            }

            let (transcript_buffer, random) = match &ech_state {
                // When using ECH the early data key schedule is derived based on the inner
                // hello transcript and random.
                Some(ech_state) => (
                    &ech_state.inner_hello_transcript,
                    &ech_state.inner_hello_random.0,
                ),
                None => (&transcript_buffer, &input.random.0),
            };

            tls13::derive_early_traffic_secret(
                &*config.key_log,
                cx,
                resuming_suite.common.hash_provider,
                &schedule,
                &mut input.sent_tls13_fake_ccs,
                transcript_buffer,
                random,
            )?;
            Ok(schedule)
        })
        .transpose()?;

    let next = ExpectServerHello {
        input,
        transcript_buffer,
        early_data_key_schedule,
        offered_key_share: key_share,
        suite,
        ech_state,
    };

    Ok(if supported_versions.tls13 && retryreq.is_none() {
        NextState::from(ExpectServerHelloOrHelloRetryRequest {
            next,
            extra_exts: extra_exts.into_owned(),
        })
    } else {
        NextState::from(next)
    })
}

/// Prepares `exts` and `cx` with TLS 1.2 or TLS 1.3 session
/// resumption.
///
/// - `suite` is `None` if this is the initial ClientHello, or
///   `Some` if we're retrying in response to
///   a HelloRetryRequest.
///
/// This function will push onto `exts` to
///
/// (a) request a new ticket if we don't have one,
/// (b) send our TLS 1.2 ticket after retrieving an 1.2 session,
/// (c) send a request for 1.3 early data if allowed and
/// (d) send a 1.3 preshared key if we have one.
///
/// It returns the TLS 1.3 PSKs, if any, for further processing.
fn prepare_resumption<'a>(
    resuming: &'a Option<persist::Retrieved<ClientSessionValue>>,
    exts: &mut ClientExtensions<'_>,
    suite: Option<SupportedCipherSuite>,
    cx: &mut ClientContext<'_>,
    config: &ClientConfig,
) -> Option<persist::Retrieved<&'a persist::Tls13ClientSessionValue>> {
    // Check whether we're resuming with a non-empty ticket.
    let resuming = match resuming {
        Some(resuming) if !resuming.ticket().is_empty() => resuming,
        _ => {
            if config.supports_version(ProtocolVersion::TLSv1_2, cx.common.protocol)
                && config.resumption.tls12_resumption == Tls12Resumption::SessionIdOrTickets
            {
                // If we don't have a ticket, request one.
                exts.session_ticket = Some(ClientSessionTicket::Request);
            }
            return None;
        }
    };

    let Some(tls13) = resuming.map(|csv| csv.tls13()) else {
        // TLS 1.2; send the ticket if we have support this protocol version
        if config.supports_version(ProtocolVersion::TLSv1_2, cx.common.protocol)
            && config.resumption.tls12_resumption == Tls12Resumption::SessionIdOrTickets
        {
            exts.session_ticket = Some(ClientSessionTicket::Offer(Payload::new(resuming.ticket())));
        }
        return None; // TLS 1.2, so nothing to return here
    };

    if !config.supports_version(ProtocolVersion::TLSv1_3, cx.common.protocol) {
        return None;
    }

    // If the server selected TLS 1.2, we can't resume.
    let suite = match suite {
        Some(SupportedCipherSuite::Tls13(suite)) => Some(suite),
        #[cfg(feature = "tls12")]
        Some(SupportedCipherSuite::Tls12(_)) => return None,
        None => None,
    };

    // If the selected cipher suite can't select from the session's, we can't resume.
    if let Some(suite) = suite {
        suite.can_resume_from(tls13.suite())?;
    }

    tls13::prepare_resumption(config, cx, &tls13, exts, suite.is_some());
    Some(tls13)
}

pub(super) fn process_alpn_protocol(
    common: &mut CommonState,
    offered_protocols: &[ProtocolName],
    selected: Option<&ProtocolName>,
    check_selected_offered: bool,
) -> Result<(), Error> {
    common.alpn_protocol = selected
        .map(|protocol| crate::common_state::SelectedProtocol::new(protocol.as_ref()))
        .transpose()?;

    if let Some(alpn_protocol) = &common.alpn_protocol {
        if check_selected_offered
            && !offered_protocols
                .iter()
                .any(|offered| offered.as_ref() == alpn_protocol.as_ref())
        {
            return Err(common.send_fatal_alert(
                AlertDescription::IllegalParameter,
                PeerMisbehaved::SelectedUnofferedApplicationProtocol,
            ));
        }
    }

    // RFC 9001 says: "While ALPN only specifies that servers use this alert, QUIC clients MUST
    // use error 0x0178 to terminate a connection when ALPN negotiation fails." We judge that
    // the user intended to use ALPN (rather than some out-of-band protocol negotiation
    // mechanism) if and only if any ALPN protocols were configured. This defends against badly-behaved
    // servers which accept a connection that requires an application-layer protocol they do not
    // understand.
    if common.is_quic() && common.alpn_protocol.is_none() && !offered_protocols.is_empty() {
        return Err(common.send_fatal_alert(
            AlertDescription::NoApplicationProtocol,
            Error::NoApplicationProtocol,
        ));
    }

    debug!(
        "ALPN protocol is {:?}",
        common
            .alpn_protocol
            .as_ref()
            .map(|v| bs_debug::BsDebug(v.as_ref()))
    );
    Ok(())
}

pub(super) fn process_server_cert_type_extension(
    common: &mut CommonState,
    config: &ClientConfig,
    server_cert_extension: Option<&CertificateType>,
) -> Result<Option<(ExtensionType, CertificateType)>, Error> {
    process_cert_type_extension(
        common,
        config.verifier.requires_raw_public_keys(),
        server_cert_extension.copied(),
        ExtensionType::ServerCertificateType,
    )
}

pub(super) fn process_client_cert_type_extension(
    common: &mut CommonState,
    config: &ClientConfig,
    client_cert_extension: Option<&CertificateType>,
) -> Result<Option<(ExtensionType, CertificateType)>, Error> {
    process_cert_type_extension(
        common,
        config.client_auth_cert_resolver.only_raw_public_keys(),
        client_cert_extension.copied(),
        ExtensionType::ClientCertificateType,
    )
}

impl State<ClientConnectionData> for ExpectServerHello {
    type Next<'a> = NextState<'a>;
    fn admit(&mut self, common: &CommonState, len: usize) -> bool {
        Self::admit_transcripts(
            &mut self.transcript_buffer,
            &mut self.ech_state,
            common,
            len,
        )
    }
    fn crypto_room(&self) -> Result<crate::common_state::CryptoRequirements, Error> {
        self.input
            .config
            .provider
            .hash_room(if self.ech_state.is_some() { 2 } else { 1 })
            .ok_or(Error::InvalidCryptoBudget)?
            .checked_add(self.input.config.provider.cipher_room(1, 1)?)
            .map(Into::into)
            .ok_or(Error::InvalidCryptoBudget)
    }

    fn handle<'m>(mut self, cx: &mut ClientContext<'_>, m: Message<'m>) -> NextStateOrError<'m>
    where
        Self: 'm,
    {
        let server_hello =
            require_handshake_msg!(m, HandshakeType::ServerHello, HandshakePayload::ServerHello)?;
        trace!("We got ServerHello {server_hello:#?}");

        use crate::ProtocolVersion::{TLSv1_2, TLSv1_3};
        let config = &self.input.config;
        let tls13_supported = config.supports_version(TLSv1_3, cx.common.protocol);

        let server_version = if server_hello.legacy_version == TLSv1_2 {
            server_hello
                .selected_version
                .unwrap_or(server_hello.legacy_version)
        } else {
            server_hello.legacy_version
        };

        let version = match server_version {
            TLSv1_3 if tls13_supported => TLSv1_3,
            TLSv1_2 if config.supports_version(TLSv1_2, cx.common.protocol) => {
                if cx.data.early_data.is_enabled() && cx.common.early_traffic {
                    // The client must fail with a dedicated error code if the server
                    // responds with TLS 1.2 when offering 0-RTT.
                    return Err(PeerMisbehaved::OfferedEarlyDataWithOldProtocolVersion.into());
                }

                if server_hello.selected_version.is_some() {
                    return Err({
                        cx.common.send_fatal_alert(
                            AlertDescription::IllegalParameter,
                            PeerMisbehaved::SelectedTls12UsingTls13VersionExtension,
                        )
                    });
                }

                TLSv1_2
            }
            _ => {
                let reason = match server_version {
                    TLSv1_2 | TLSv1_3 => PeerIncompatible::ServerTlsVersionIsDisabledByOurConfig,
                    _ => PeerIncompatible::ServerDoesNotSupportTls12Or13,
                };
                return Err(cx
                    .common
                    .send_fatal_alert(AlertDescription::ProtocolVersion, reason));
            }
        };

        if server_hello.compression_method != Compression::Null {
            return Err({
                cx.common.send_fatal_alert(
                    AlertDescription::IllegalParameter,
                    PeerMisbehaved::SelectedUnofferedCompression,
                )
            });
        }

        let allowed_unsolicited = [ExtensionType::RenegotiationInfo];
        if self
            .input
            .hello
            .server_sent_unsolicited_extensions(server_hello, &allowed_unsolicited)
        {
            return Err(cx.common.send_fatal_alert(
                AlertDescription::UnsupportedExtension,
                PeerMisbehaved::UnsolicitedServerHelloExtension,
            ));
        }

        cx.common.negotiated_version = Some(version);

        // Extract ALPN protocol
        if !cx.common.is_tls13() {
            process_alpn_protocol(
                cx.common,
                &self.input.hello.alpn_protocols,
                server_hello.selected_protocol.as_ref().map(|s| s.as_ref()),
                self.input.config.check_selected_alpn,
            )?;
        }

        // If ECPointFormats extension is supplied by the server, it must contain
        // Uncompressed.  But it's allowed to be omitted.
        if let Some(point_fmts) = &server_hello.ec_point_formats {
            if !point_fmts.uncompressed {
                return Err(cx.common.send_fatal_alert(
                    AlertDescription::HandshakeFailure,
                    PeerMisbehaved::ServerHelloMustOfferUncompressedEcPoints,
                ));
            }
        }

        // The offer is exactly the provider's suites usable for this
        // protocol, plus SCSV. SCSV is not a provider suite and is rejected.
        let Some(suite) = config.find_cipher_suite(server_hello.cipher_suite, cx.common.protocol)
        else {
            return Err(cx.common.send_fatal_alert(
                AlertDescription::HandshakeFailure,
                PeerMisbehaved::SelectedUnofferedCipherSuite,
            ));
        };

        if version != suite.version().version {
            return Err({
                cx.common.send_fatal_alert(
                    AlertDescription::IllegalParameter,
                    PeerMisbehaved::SelectedUnusableCipherSuiteForVersion,
                )
            });
        }

        match self.suite {
            Some(prev_suite) if prev_suite != suite => {
                return Err({
                    cx.common.send_fatal_alert(
                        AlertDescription::IllegalParameter,
                        PeerMisbehaved::SelectedDifferentCipherSuiteAfterRetry,
                    )
                });
            }
            _ => {
                debug!("Using ciphersuite {suite:?}");
                self.suite = Some(suite);
                cx.common.suite = Some(suite);
            }
        }

        // Start our handshake hash, and input the server-hello.
        let mut transcript = self.transcript_buffer.start_hash(
            suite.hash_provider(),
            &mut cx.common.crypto_room,
            suite.tls13().is_none(),
        )?;
        transcript.add_message(&m);

        let randoms = ConnectionRandoms::new(self.input.random, server_hello.random);
        // For TLS1.3, start message encryption using
        // handshake_traffic_secret.
        match suite {
            SupportedCipherSuite::Tls13(suite) => {
                tls13::handle_server_hello(
                    cx,
                    server_hello,
                    randoms,
                    suite,
                    transcript,
                    self.early_data_key_schedule,
                    // We always send a key share when TLS 1.3 is enabled.
                    self.offered_key_share.unwrap(),
                    &m,
                    self.ech_state,
                    self.input,
                )
            }
            #[cfg(feature = "tls12")]
            SupportedCipherSuite::Tls12(suite) => tls12::CompleteServerHelloHandling {
                randoms,
                transcript,
                input: self.input,
            }
            .handle_server_hello(cx, suite, server_hello, tls13_supported),
        }
    }

    fn into_owned(self) -> NextState<'static> {
        self.into()
    }
}

impl ExpectServerHelloOrHelloRetryRequest {
    fn into_expect_server_hello(self) -> NextState<'static> {
        NextState::from(self.next)
    }

    fn handle_hello_retry_request(
        mut self,
        cx: &mut ClientContext<'_>,
        m: Message<'_>,
    ) -> NextStateOrError<'static> {
        let hrr = require_handshake_msg!(
            m,
            HandshakeType::HelloRetryRequest,
            HandshakePayload::HelloRetryRequest
        )?;
        trace!("Got HRR {hrr:?}");

        cx.common.check_aligned_handshake()?;

        // We always send a key share when TLS 1.3 is enabled.
        let offered_key_share = self.next.offered_key_share.unwrap();

        // A retry request is illegal if it contains no cookie and asks for
        // retry of a group we already sent.
        let config = &self.next.input.config;

        if let (None, Some(req_group)) = (&hrr.cookie, hrr.key_share) {
            let offered_hybrid = offered_key_share
                .hybrid_component()
                .and_then(|(group_name, _)| {
                    config.find_kx_group(group_name, ProtocolVersion::TLSv1_3)
                })
                .map(|skxg| skxg.name());

            if req_group == offered_key_share.group() || Some(req_group) == offered_hybrid {
                return Err({
                    cx.common.send_fatal_alert(
                        AlertDescription::IllegalParameter,
                        PeerMisbehaved::IllegalHelloRetryRequestWithOfferedGroup,
                    )
                });
            }
        }

        // Or has an empty cookie.
        if let Some(cookie) = &hrr.cookie {
            if cookie.0.is_empty() {
                return Err({
                    cx.common.send_fatal_alert(
                        AlertDescription::IllegalParameter,
                        PeerMisbehaved::IllegalHelloRetryRequestWithEmptyCookie,
                    )
                });
            }
        }

        // Or asks us to change nothing.
        if hrr.cookie.is_none() && hrr.key_share.is_none() {
            return Err({
                cx.common.send_fatal_alert(
                    AlertDescription::IllegalParameter,
                    PeerMisbehaved::IllegalHelloRetryRequestWithNoChanges,
                )
            });
        }

        // Or does not echo the session_id from our ClientHello:
        //
        // > the HelloRetryRequest has the same format as a ServerHello message,
        // > and the legacy_version, legacy_session_id_echo, cipher_suite, and
        // > legacy_compression_method fields have the same meaning
        // <https://www.rfc-editor.org/rfc/rfc8446#section-4.1.4>
        //
        // and
        //
        // > A client which receives a legacy_session_id_echo field that does not
        // > match what it sent in the ClientHello MUST abort the handshake with an
        // > "illegal_parameter" alert.
        // <https://www.rfc-editor.org/rfc/rfc8446#section-4.1.3>
        if hrr.session_id != self.next.input.session_id {
            return Err({
                cx.common.send_fatal_alert(
                    AlertDescription::IllegalParameter,
                    PeerMisbehaved::IllegalHelloRetryRequestWithWrongSessionId,
                )
            });
        }

        // Or asks us to talk a protocol we didn't offer, or doesn't support HRR at all.
        match hrr.supported_versions {
            Some(ProtocolVersion::TLSv1_3) => {
                cx.common.negotiated_version = Some(ProtocolVersion::TLSv1_3);
            }
            _ => {
                return Err({
                    cx.common.send_fatal_alert(
                        AlertDescription::IllegalParameter,
                        PeerMisbehaved::IllegalHelloRetryRequestWithUnsupportedVersion,
                    )
                });
            }
        }

        // Or asks us to use a ciphersuite we didn't offer.
        let Some(cs) = config.find_cipher_suite(hrr.cipher_suite, cx.common.protocol) else {
            return Err({
                cx.common.send_fatal_alert(
                    AlertDescription::IllegalParameter,
                    PeerMisbehaved::IllegalHelloRetryRequestWithUnofferedCipherSuite,
                )
            });
        };

        // Or offers ECH related extensions when we didn't offer ECH.
        if cx.data.ech_status == EchStatus::NotOffered && hrr.encrypted_client_hello.is_some() {
            return Err({
                cx.common.send_fatal_alert(
                    AlertDescription::UnsupportedExtension,
                    PeerMisbehaved::IllegalHelloRetryRequestWithInvalidEch,
                )
            });
        }

        // HRR selects the ciphersuite.
        cx.common.suite = Some(cs);
        cx.common.handshake_kind = Some(HandshakeKind::FullWithHelloRetryRequest);

        // If we offered ECH, we need to confirm that the server accepted it.
        if let Some(ech_state) = self.next.ech_state.as_mut() {
            let Some(tls13_cs) = cs.tls13() else {
                unreachable!("ECH state should only be set when TLS 1.3 was negotiated")
            };

            if !ech_state.confirm_hrr_acceptance(hrr, tls13_cs, cx.common)? {
                // If the server did not confirm, then note the new ECH status but
                // continue the handshake. We will abort with an ECH required error
                // at the end.
                cx.data.ech_status = EchStatus::Rejected;
            }
        }

        // This is the draft19 change where the transcript became a tree
        let mut transcript_buffer = self
            .next
            .transcript_buffer
            .into_hrr_buffer(cs.hash_provider())?;
        transcript_buffer.add_message(&m)?;

        // If we offered ECH and the server accepted, we also need to update the separate
        // ECH transcript with the hello retry request message.
        if let Some(ech_state) = self.next.ech_state.as_mut() {
            ech_state.transcript_hrr_update(cs.hash_provider(), &m)?;
        }

        // Early data is not allowed after HelloRetryrequest
        if cx.data.early_data.is_enabled() {
            cx.data.early_data.rejected();
        }

        let key_share = match hrr.key_share {
            Some(group) if group != offered_key_share.group() => {
                let Some(skxg) = config.find_kx_group(group, ProtocolVersion::TLSv1_3) else {
                    return Err(cx.common.send_fatal_alert(
                        AlertDescription::IllegalParameter,
                        PeerMisbehaved::IllegalHelloRetryRequestWithUnofferedNamedGroup,
                    ));
                };

                cx.common.kx_state = KxState::Start(skxg.clone());
                skxg.start(&mut cx.common.crypto_room, &*config.provider.secure_random)?
            }
            _ => offered_key_share,
        };

        emit_client_hello_for_retry(
            transcript_buffer,
            Some(hrr),
            Some(key_share),
            self.extra_exts,
            Some(cs),
            self.next.input,
            cx,
            self.next.ech_state,
        )
    }
}

impl State<ClientConnectionData> for ExpectServerHelloOrHelloRetryRequest {
    type Next<'a> = NextState<'a>;
    fn admit(&mut self, common: &CommonState, len: usize) -> bool {
        self.next.admit(common, len)
    }
    fn crypto_room(&self) -> Result<crate::common_state::CryptoRequirements, Error> {
        // HRR's fixed body, echoed session id, supported version and cookie
        // framing consume part of the deframer's body limit. Selecting a
        // new group adds another six bytes, so its cookie maximum is smaller.
        let cookie = maximum_retry_cookie(&self.next.input.session_id);
        let unchanged = self
            .next
            .input
            .hello_room(&self.extra_exts, cookie, None, false, false)?;
        let replaced =
            self.next
                .input
                .hello_room(&self.extra_exts, cookie - (4 + 2), None, true, false)?;
        let mut hello = unchanged.max(replaced);
        if let Some(ech) = &self.next.ech_state {
            // Continuing ECH also requires the eight-byte confirmation
            // extension. Without it the outer-only retry above is used.
            let cookie = cookie - (4 + 8);
            hello = hello.max(self.next.input.hello_room(
                &self.extra_exts,
                cookie,
                Some(ech),
                false,
                false,
            )?);
            hello = hello.max(self.next.input.hello_room(
                &self.extra_exts,
                cookie - (4 + 2),
                Some(ech),
                true,
                false,
            )?);
        }
        Ok(hello.max(self.next.crypto_room()?.bytes).into())
    }

    fn handle<'m>(self, cx: &mut ClientContext<'_>, m: Message<'m>) -> NextStateOrError<'m>
    where
        Self: 'm,
    {
        match m.payload {
            MessagePayload::Handshake {
                parsed: HandshakeMessagePayload(HandshakePayload::ServerHello(..)),
                ..
            } => self.into_expect_server_hello().handle(cx, m),
            MessagePayload::Handshake {
                parsed: HandshakeMessagePayload(HandshakePayload::HelloRetryRequest(..)),
                ..
            } => self.handle_hello_retry_request(cx, m),
            payload => Err(inappropriate_handshake_message(
                &payload,
                &[ContentType::Handshake],
                &[HandshakeType::ServerHello, HandshakeType::HelloRetryRequest],
            )),
        }
    }

    fn into_owned(self) -> NextState<'static> {
        self.into()
    }
}

fn process_cert_type_extension(
    common: &mut CommonState,
    client_expects: bool,
    server_negotiated: Option<CertificateType>,
    extension_type: ExtensionType,
) -> Result<Option<(ExtensionType, CertificateType)>, Error> {
    match (client_expects, server_negotiated) {
        (true, Some(CertificateType::RawPublicKey)) => {
            Ok(Some((extension_type, CertificateType::RawPublicKey)))
        }
        (true, _) => Err(common.send_fatal_alert(
            AlertDescription::HandshakeFailure,
            Error::PeerIncompatible(PeerIncompatible::IncorrectCertificateTypeExtension),
        )),
        (_, Some(CertificateType::RawPublicKey)) => {
            unreachable!("Caught by `PeerMisbehaved::UnsolicitedEncryptedExtension`")
        }
        (_, _) => Ok(None),
    }
}

#[derive(Fork)]
pub(super) enum ClientSessionValue {
    Tls13(persist::Tls13ClientSessionValue),
    #[cfg(feature = "tls12")]
    Tls12(persist::Tls12ClientSessionValue),
}

impl ClientSessionValue {
    fn retrieve(
        server_name: &ServerName<'static>,
        config: &ClientConfig,
        cx: &mut ClientContext<'_>,
    ) -> Option<persist::Retrieved<Self>> {
        let found = config
            .resumption
            .store
            .take_tls13_ticket(server_name)
            .map(ClientSessionValue::Tls13)
            .or_else(|| {
                #[cfg(feature = "tls12")]
                {
                    config
                        .resumption
                        .store
                        .tls12_session(server_name)
                        .map(ClientSessionValue::Tls12)
                }

                #[cfg(not(feature = "tls12"))]
                None
            })
            .and_then(|resuming| {
                resuming.compatible_config(&config.verifier, &config.client_auth_cert_resolver)
            })
            // A QUIC ticket only resumes a connection of its own version.
            .filter(|resuming| match resuming {
                Self::Tls13(ticket) => {
                    ticket.quic_version() == cx.common.is_quic().then_some(cx.common.quic.version)
                }
                #[cfg(feature = "tls12")]
                Self::Tls12(_) => true,
            })
            .and_then(|resuming| {
                let now = config
                    .current_time()
                    .map_err(|_err| debug!("Could not get current time: {_err}"))
                    .ok()?;

                let retrieved = persist::Retrieved::new(resuming, now);
                match retrieved.has_expired() {
                    false => Some(retrieved),
                    true => None,
                }
            })
            .or_else(|| {
                debug!("No cached session for {server_name:?}");
                None
            });

        if let Some(resuming) = &found {
            if cx.common.is_quic() {
                cx.common.quic.params = resuming.tls13().map(|v| v.quic_params().to_vec());
            }
        }

        found
    }

    fn common(&self) -> &persist::ClientSessionCommon {
        match self {
            Self::Tls13(inner) => &inner.common,
            #[cfg(feature = "tls12")]
            Self::Tls12(inner) => &inner.common,
        }
    }

    fn tls13(&self) -> Option<&persist::Tls13ClientSessionValue> {
        match self {
            Self::Tls13(v) => Some(v),
            #[cfg(feature = "tls12")]
            Self::Tls12(_) => None,
        }
    }

    fn compatible_config(
        self,
        server_cert_verifier: &Arc<dyn ServerCertVerifier>,
        client_creds: &Arc<dyn ResolvesClientCert>,
    ) -> Option<Self> {
        match &self {
            Self::Tls13(v) => v
                .compatible_config(server_cert_verifier, client_creds)
                .then_some(self),
            #[cfg(feature = "tls12")]
            Self::Tls12(v) => v
                .compatible_config(server_cert_verifier, client_creds)
                .then_some(self),
        }
    }
}

impl Deref for ClientSessionValue {
    type Target = persist::ClientSessionCommon;

    fn deref(&self) -> &Self::Target {
        self.common()
    }
}
