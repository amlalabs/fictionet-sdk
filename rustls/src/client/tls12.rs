use alloc::vec::Vec;
use fictionet_buf::Fork;

pub(super) use server_hello::CompleteServerHelloHandling;
use subtle::ConstantTimeEq;

use super::client_conn::ClientConnectionData;
use super::hs::ClientContext;
use crate::budget::crypto::CryptoBytes;
use crate::budget::keep::{store_chain, PeerChain};
use crate::budget::ticket;
use crate::check::{inappropriate_handshake_message, inappropriate_message};
use crate::client::common::{ClientAuthDetails, ServerCertDetails};
use crate::client::{hs, ClientConfig};
use crate::common_state::{CommonState, HandshakeKind, KxState, Side, Transition as State};
use crate::conn::kernel::{Direction, KernelContext, KernelState};
use crate::conn::ConnectionRandoms;
use crate::crypto::KeyExchangeAlgorithm;
use crate::enums::{AlertDescription, ContentType, HandshakeType, ProtocolVersion};
use crate::error::{Error, InvalidMessage, PeerIncompatible, PeerMisbehaved};
use crate::hash_hs::HandshakeHash;
use crate::log::{debug, trace, warn};
use crate::msgs::base::Payload;
use crate::msgs::ccs::ChangeCipherSpecPayload;
use crate::msgs::enums::NamedGroup;
use crate::msgs::handshake::{
    HandshakeMessagePayload, HandshakePayload, NewSessionTicketPayloadTls13,
    ServerKeyExchangeParams, SessionId,
};
use crate::msgs::message::{Message, MessagePayload};
use crate::msgs::persist;
use crate::sign::Signer;
use crate::suites::{PartiallyExtractedSecrets, SupportedCipherSuite};
use crate::sync::Arc;
use crate::tls12::{self, ConnectionSecrets, Tls12CipherSuite};
use crate::verify::{self, DigitallySignedStruct};
use crate::ConnectionTrafficSecrets;

mod server_hello {
    use super::*;
    use crate::client::hs::{ClientHelloInput, ClientSessionValue};
    use crate::msgs::handshake::ServerHelloPayload;

    pub(in crate::client) struct CompleteServerHelloHandling {
        pub(in crate::client) randoms: ConnectionRandoms,
        pub(in crate::client) transcript: HandshakeHash,
        pub(in crate::client) input: ClientHelloInput,
    }

    impl CompleteServerHelloHandling {
        pub(in crate::client) fn handle_server_hello(
            mut self,
            cx: &mut ClientContext<'_>,
            suite: &'static Tls12CipherSuite,
            server_hello: &ServerHelloPayload,
            tls13_supported: bool,
        ) -> hs::NextStateOrError<'static> {
            self.randoms
                .server
                .clone_from_slice(&server_hello.random.0[..]);

            // Look for TLS1.3 downgrade signal in server random
            // both the server random and TLS12_DOWNGRADE_SENTINEL are
            // public values and don't require constant time comparison
            let has_downgrade_marker = self.randoms.server[24..] == tls12::DOWNGRADE_SENTINEL;
            if tls13_supported && has_downgrade_marker {
                return Err({
                    cx.common.send_fatal_alert(
                        AlertDescription::IllegalParameter,
                        PeerMisbehaved::AttemptedDowngradeToTls12WhenTls13IsSupported,
                    )
                });
            }

            // If we didn't have an input session to resume, and we sent a session ID,
            // that implies we sent a TLS 1.3 legacy_session_id for compatibility purposes.
            // In this instance since we're now continuing a TLS 1.2 handshake the server
            // should not have echoed it back: it's a randomly generated session ID it couldn't
            // have known.
            if self.input.resuming.is_none()
                && !self.input.session_id.is_empty()
                && self.input.session_id == server_hello.session_id
            {
                return Err({
                    cx.common.send_fatal_alert(
                        AlertDescription::IllegalParameter,
                        PeerMisbehaved::ServerEchoedCompatibilitySessionId,
                    )
                });
            }

            let ClientHelloInput {
                config,
                server_name,
                ..
            } = self.input;

            let resuming_session = self
                .input
                .resuming
                .and_then(|resuming| match resuming.value {
                    ClientSessionValue::Tls12(inner) => Some(inner),
                    ClientSessionValue::Tls13(_) => None,
                });

            // Doing EMS?
            let using_ems = server_hello.extended_master_secret_ack.is_some();
            if config.require_ems && !using_ems {
                return Err({
                    cx.common.send_fatal_alert(
                        AlertDescription::HandshakeFailure,
                        PeerIncompatible::ExtendedMasterSecretExtensionRequired,
                    )
                });
            }

            // Might the server send a ticket?
            let must_issue_new_ticket = if server_hello.session_ticket_ack.is_some() {
                debug!("Server supports tickets");
                true
            } else {
                false
            };

            // Might the server send a CertificateStatus between Certificate and
            // ServerKeyExchange?
            let may_send_cert_status = server_hello.certificate_status_request_ack.is_some();
            if may_send_cert_status {
                debug!("Server may staple OCSP response");
            }

            // See if we're successfully resuming.
            if let Some(resuming) = resuming_session {
                if resuming.session_id == server_hello.session_id {
                    debug!("Server agreed to resume");

                    // Is the server telling lies about the ciphersuite?
                    if resuming.suite() != suite {
                        return Err(PeerMisbehaved::ResumptionOfferedWithVariedCipherSuite.into());
                    }

                    // And about EMS support?
                    if resuming.extended_ms() != using_ems {
                        return Err(PeerMisbehaved::ResumptionOfferedWithVariedEms.into());
                    }

                    let secrets =
                        ConnectionSecrets::new_resume(self.randoms, suite, resuming.secret());
                    config.key_log.log(
                        "CLIENT_RANDOM",
                        &secrets.randoms.client,
                        &secrets.master_secret,
                    );
                    cx.common.start_encryption_tls12(&secrets, Side::Client)?;

                    // Since we're resuming, we verified the certificate and
                    // proof of possession in the prior session.
                    cx.common.peer_certificates = resuming.server_cert_chain().cloned();
                    cx.common.handshake_kind = Some(HandshakeKind::Resumed);
                    let cert_verified = verify::ServerCertVerified::assertion();
                    let sig_verified = verify::HandshakeSignatureValid::assertion();

                    return if must_issue_new_ticket {
                        Ok(hs::NextState::from(ExpectNewTicket {
                            config,
                            secrets,
                            resuming_session: Some(resuming),
                            session_id: server_hello.session_id,
                            server_name,
                            using_ems,
                            transcript: self.transcript,
                            resuming: true,
                            cert_verified,
                            sig_verified,
                        }))
                    } else {
                        Ok(hs::NextState::from(ExpectCcs {
                            config,
                            secrets,
                            resuming_session: Some(resuming),
                            session_id: server_hello.session_id,
                            server_name,
                            using_ems,
                            transcript: self.transcript,
                            ticket: None,
                            resuming: true,
                            cert_verified,
                            sig_verified,
                        }))
                    };
                }
            }

            cx.common.handshake_kind = Some(HandshakeKind::Full);
            Ok(hs::NextState::from(ExpectCertificate {
                config,
                resuming_session: None,
                session_id: server_hello.session_id,
                server_name,
                randoms: self.randoms,
                using_ems,
                transcript: self.transcript,
                suite,
                may_send_cert_status,
                must_issue_new_ticket,
            }))
        }
    }
}

#[derive(Fork)]
pub(crate) struct ExpectCertificate {
    #[fork(share)]
    config: Arc<ClientConfig>,
    resuming_session: Option<persist::Tls12ClientSessionValue>,
    session_id: SessionId,
    server_name: super::common::ClientName,
    randoms: ConnectionRandoms,
    using_ems: bool,
    transcript: HandshakeHash,
    pub(super) suite: &'static Tls12CipherSuite,
    may_send_cert_status: bool,
    must_issue_new_ticket: bool,
}

impl State<ClientConnectionData> for ExpectCertificate {
    type Next<'a> = hs::NextState<'a>;
    fn admit(&mut self, common: &CommonState, len: usize) -> bool {
        // The message and this step's output may join a TLS 1.2
        // client-authentication transcript.
        self.transcript
            .admit(len.saturating_add(common.handshake_room.0))
    }
    fn handle<'m>(mut self, cx: &mut ClientContext<'_>, m: Message<'m>) -> hs::NextStateOrError<'m>
    where
        Self: 'm,
    {
        self.transcript.add_message(&m);
        let server_cert_chain = require_handshake_msg_move!(
            m,
            HandshakeType::Certificate,
            HandshakePayload::Certificate
        )?;
        let server_cert_chain = cx.common.keep_chain(server_cert_chain.iter())?;

        if self.may_send_cert_status {
            Ok(hs::NextState::from(ExpectCertificateStatusOrServerKx {
                config: self.config,
                resuming_session: self.resuming_session,
                session_id: self.session_id,
                server_name: self.server_name,
                randoms: self.randoms,
                using_ems: self.using_ems,
                transcript: self.transcript,
                suite: self.suite,
                server_cert_chain,
                must_issue_new_ticket: self.must_issue_new_ticket,
            }))
        } else {
            let server_cert = ServerCertDetails::without_ocsp(server_cert_chain);

            Ok(hs::NextState::from(ExpectServerKx {
                config: self.config,
                resuming_session: self.resuming_session,
                session_id: self.session_id,
                server_name: self.server_name,
                randoms: self.randoms,
                using_ems: self.using_ems,
                transcript: self.transcript,
                suite: self.suite,
                server_cert,
                must_issue_new_ticket: self.must_issue_new_ticket,
            }))
        }
    }

    fn into_owned(self) -> hs::NextState<'static> {
        self.into()
    }
}

#[derive(Fork)]
pub(crate) struct ExpectCertificateStatusOrServerKx {
    #[fork(share)]
    config: Arc<ClientConfig>,
    resuming_session: Option<persist::Tls12ClientSessionValue>,
    session_id: SessionId,
    server_name: super::common::ClientName,
    randoms: ConnectionRandoms,
    using_ems: bool,
    transcript: HandshakeHash,
    suite: &'static Tls12CipherSuite,
    server_cert_chain: PeerChain,
    must_issue_new_ticket: bool,
}

impl State<ClientConnectionData> for ExpectCertificateStatusOrServerKx {
    type Next<'a> = hs::NextState<'a>;
    fn admit(&mut self, common: &CommonState, len: usize) -> bool {
        // The message and this step's output may join a TLS 1.2
        // client-authentication transcript.
        self.transcript
            .admit(len.saturating_add(common.handshake_room.0))
    }
    fn handle<'m>(self, cx: &mut ClientContext<'_>, m: Message<'m>) -> hs::NextStateOrError<'m>
    where
        Self: 'm,
    {
        match m.payload {
            MessagePayload::Handshake {
                parsed: HandshakeMessagePayload(HandshakePayload::ServerKeyExchange(..)),
                ..
            } => (ExpectServerKx {
                config: self.config,
                resuming_session: self.resuming_session,
                session_id: self.session_id,
                server_name: self.server_name,
                randoms: self.randoms,
                using_ems: self.using_ems,
                transcript: self.transcript,
                suite: self.suite,
                server_cert: ServerCertDetails::without_ocsp(self.server_cert_chain),
                must_issue_new_ticket: self.must_issue_new_ticket,
            })
            .handle(cx, m),
            MessagePayload::Handshake {
                parsed: HandshakeMessagePayload(HandshakePayload::CertificateStatus(..)),
                ..
            } => (ExpectCertificateStatus {
                config: self.config,
                resuming_session: self.resuming_session,
                session_id: self.session_id,
                server_name: self.server_name,
                randoms: self.randoms,
                using_ems: self.using_ems,
                transcript: self.transcript,
                suite: self.suite,
                server_cert_chain: self.server_cert_chain,
                must_issue_new_ticket: self.must_issue_new_ticket,
            })
            .handle(cx, m),
            payload => Err(inappropriate_handshake_message(
                &payload,
                &[ContentType::Handshake],
                &[
                    HandshakeType::ServerKeyExchange,
                    HandshakeType::CertificateStatus,
                ],
            )),
        }
    }

    fn into_owned(self) -> hs::NextState<'static> {
        self.into()
    }
}

#[derive(Fork)]
pub(crate) struct ExpectCertificateStatus {
    #[fork(share)]
    config: Arc<ClientConfig>,
    resuming_session: Option<persist::Tls12ClientSessionValue>,
    session_id: SessionId,
    server_name: super::common::ClientName,
    randoms: ConnectionRandoms,
    using_ems: bool,
    transcript: HandshakeHash,
    suite: &'static Tls12CipherSuite,
    server_cert_chain: PeerChain,
    must_issue_new_ticket: bool,
}

impl State<ClientConnectionData> for ExpectCertificateStatus {
    type Next<'a> = hs::NextState<'a>;
    fn admit(&mut self, common: &CommonState, len: usize) -> bool {
        // The message and this step's output may join a TLS 1.2
        // client-authentication transcript.
        self.transcript
            .admit(len.saturating_add(common.handshake_room.0))
    }
    fn handle<'m>(mut self, cx: &mut ClientContext<'_>, m: Message<'m>) -> hs::NextStateOrError<'m>
    where
        Self: 'm,
    {
        self.transcript.add_message(&m);
        let status = require_handshake_msg!(
            m,
            HandshakeType::CertificateStatus,
            HandshakePayload::CertificateStatus
        )?;
        let server_cert_ocsp_response = cx.common.keep_bytes(status.ocsp_response.0.bytes())?;

        trace!(
            "Server stapled OCSP response is {:?}",
            server_cert_ocsp_response
        );

        let server_cert = ServerCertDetails::new(self.server_cert_chain, server_cert_ocsp_response);

        Ok(hs::NextState::from(ExpectServerKx {
            config: self.config,
            resuming_session: self.resuming_session,
            session_id: self.session_id,
            server_name: self.server_name,
            randoms: self.randoms,
            using_ems: self.using_ems,
            transcript: self.transcript,
            suite: self.suite,
            server_cert,
            must_issue_new_ticket: self.must_issue_new_ticket,
        }))
    }

    fn into_owned(self) -> hs::NextState<'static> {
        self.into()
    }
}

#[derive(Fork)]
pub(crate) struct ExpectServerKx {
    #[fork(share)]
    config: Arc<ClientConfig>,
    resuming_session: Option<persist::Tls12ClientSessionValue>,
    session_id: SessionId,
    server_name: super::common::ClientName,
    randoms: ConnectionRandoms,
    using_ems: bool,
    transcript: HandshakeHash,
    suite: &'static Tls12CipherSuite,
    server_cert: ServerCertDetails,
    must_issue_new_ticket: bool,
}

impl State<ClientConnectionData> for ExpectServerKx {
    type Next<'a> = hs::NextState<'a>;
    fn admit(&mut self, common: &CommonState, len: usize) -> bool {
        // The message and this step's output may join a TLS 1.2
        // client-authentication transcript.
        self.transcript
            .admit(len.saturating_add(common.handshake_room.0))
    }
    fn handle<'m>(mut self, cx: &mut ClientContext<'_>, m: Message<'m>) -> hs::NextStateOrError<'m>
    where
        Self: 'm,
    {
        let opaque_kx = require_handshake_msg!(
            m,
            HandshakeType::ServerKeyExchange,
            HandshakePayload::ServerKeyExchange
        )?;
        self.transcript.add_message(&m);

        let server_kx = ServerKxDetails::decode(opaque_kx, self.suite.kx, cx.common)?;

        Ok(hs::NextState::from(ExpectServerDoneOrCertReq {
            config: self.config,
            resuming_session: self.resuming_session,
            session_id: self.session_id,
            server_name: self.server_name,
            randoms: self.randoms,
            using_ems: self.using_ems,
            transcript: self.transcript,
            suite: self.suite,
            server_cert: self.server_cert,
            server_kx,
            must_issue_new_ticket: self.must_issue_new_ticket,
        }))
    }

    fn into_owned(self) -> hs::NextState<'static> {
        self.into()
    }
}

fn emit_certificate(
    transcript: &mut HandshakeHash,
    cert_chain: &[pki_types::CertificateDer<'_>],
    common: &mut CommonState,
) {
    common.send_encoded(
        Some(transcript),
        ProtocolVersion::TLSv1_2,
        |bytes| crate::msgs::handshake::encode_certificate(None, cert_chain, bytes),
        false,
    );
}

fn emit_client_kx(
    transcript: &mut HandshakeHash,
    group: NamedGroup,
    common: &mut CommonState,
    pub_key: &[u8],
) -> Result<(), Error> {
    let (encoded, payment) =
        tls12::client_kx_payload(group, pub_key, &mut common.crypto_room)?.into_parts();
    common.send_handshake(
        Some(transcript),
        ProtocolVersion::TLSv1_2,
        HandshakeMessagePayload(HandshakePayload::ClientKeyExchange(Payload::new(encoded))),
        false,
    );
    drop(payment);
    Ok(())
}

fn emit_certverify(
    transcript: &mut HandshakeHash,
    signer: &dyn Signer,
    common: &mut CommonState,
    random: &mut dyn crate::crypto::SecureRandom,
) -> Result<(), Error> {
    let message = transcript
        .take_handshake_buf()
        .ok_or_else(|| Error::General("Expected transcript".into()))?;

    let scheme = signer.scheme();
    let (sig, payment) = signer
        .sign(message.bytes()?, &mut common.crypto_room, random)?
        .into_parts();
    drop(message);
    let body = DigitallySignedStruct::new(scheme, sig);

    common.send_handshake(
        Some(transcript),
        ProtocolVersion::TLSv1_2,
        HandshakeMessagePayload(HandshakePayload::CertificateVerify(body)),
        false,
    );
    drop(payment);
    Ok(())
}

fn emit_ccs(common: &mut CommonState) {
    let ccs = Message {
        version: ProtocolVersion::TLSv1_2,
        payload: MessagePayload::ChangeCipherSpec(ChangeCipherSpecPayload {}),
    };

    common.send_msg(ccs, false);
}

fn emit_finished(
    secrets: &ConnectionSecrets,
    transcript: &mut HandshakeHash,
    common: &mut CommonState,
) {
    let vh = transcript.current_hash();
    let verify_data = secrets.client_verify_data(&vh);
    let verify_data_payload = Payload::Borrowed(&verify_data);

    common.send_handshake(
        Some(transcript),
        ProtocolVersion::TLSv1_2,
        HandshakeMessagePayload(HandshakePayload::Finished(verify_data_payload)),
        true,
    );
}

#[derive(Fork)]
struct ServerKxDetails {
    kx_params: Vec<u8>,
    kx_sig: DigitallySignedStruct,
    _payment: crate::budget::Paid,
}

impl ServerKxDetails {
    fn decode(
        opaque_kx: &crate::msgs::handshake::ServerKeyExchangePayload,
        algorithm: KeyExchangeAlgorithm,
        common: &mut CommonState,
    ) -> Result<Self, Error> {
        let kx = opaque_kx.unwrap_given_kxa(algorithm).ok_or_else(|| {
            common.send_fatal_alert(
                AlertDescription::DecodeError,
                InvalidMessage::MissingKeyExchange,
            )
        })?;

        // The raw payload, nested decoded values and exact reserialization
        // together use at most three times the wire length. They fit the
        // parsing reservation; move the retained part out before allocating.
        let params_len = kx.params.encoded_len();
        let retained = params_len
            .checked_add(kx.dss.signature_capacity())
            .ok_or(Error::InvalidCryptoBudget)?;
        let payment = common.retain_parse(retained)?;
        let mut kx_params = Vec::with_capacity(params_len);
        kx.params.encode(&mut kx_params);
        assert_eq!(kx_params.len(), params_len);
        let server_kx = Self::new(kx_params, kx.dss, payment);

        #[cfg_attr(not(feature = "logging"), allow(unused_variables))]
        {
            match &kx.params {
                ServerKeyExchangeParams::Ecdh(ecdhe) => {
                    debug!("ECDHE curve is {:?}", ecdhe.curve_params)
                }
                ServerKeyExchangeParams::Dh(dhe) => {
                    debug!("DHE params are p = {:?}, g = {:?}", dhe.dh_p, dhe.dh_g)
                }
            }
        }

        Ok(server_kx)
    }

    fn new(
        params: Vec<u8>,
        sig: DigitallySignedStruct,
        payment: Option<crate::budget::BufferCharge>,
    ) -> Self {
        Self {
            kx_params: params,
            kx_sig: sig,
            _payment: payment.into(),
        }
    }
}

// --- Either a CertificateRequest, or a ServerHelloDone. ---
// Existence of the CertificateRequest tells us the server is asking for
// client auth.  Otherwise we go straight to ServerHelloDone.
#[derive(Fork)]
pub(crate) struct ExpectServerDoneOrCertReq {
    #[fork(share)]
    config: Arc<ClientConfig>,
    resuming_session: Option<persist::Tls12ClientSessionValue>,
    session_id: SessionId,
    server_name: super::common::ClientName,
    randoms: ConnectionRandoms,
    using_ems: bool,
    transcript: HandshakeHash,
    suite: &'static Tls12CipherSuite,
    server_cert: ServerCertDetails,
    server_kx: ServerKxDetails,
    must_issue_new_ticket: bool,
}

impl State<ClientConnectionData> for ExpectServerDoneOrCertReq {
    type Next<'a> = hs::NextState<'a>;
    fn admit(&mut self, common: &CommonState, len: usize) -> bool {
        // The message and this step's output may join a TLS 1.2
        // client-authentication transcript.
        self.transcript
            .admit(len.saturating_add(common.handshake_room.0))
    }
    fn crypto_room(&self) -> Result<crate::common_state::CryptoRequirements, Error> {
        let signing = self.config.client_auth_cert_resolver.signing_size()?;
        Ok(crate::common_state::CryptoRequirements {
            bytes: self
                .config
                .provider
                .client_kx_room()?
                .checked_add(self.suite.cipher_room().ok_or(Error::InvalidCryptoBudget)?)
                .ok_or(Error::InvalidCryptoBudget)?
                .max(signing),
            signing: Some(signing),
        })
    }

    fn handle<'m>(mut self, cx: &mut ClientContext<'_>, m: Message<'m>) -> hs::NextStateOrError<'m>
    where
        Self: 'm,
    {
        if matches!(
            m.payload,
            MessagePayload::Handshake {
                parsed: HandshakeMessagePayload(HandshakePayload::CertificateRequest(_)),
                ..
            }
        ) {
            (ExpectCertificateRequest {
                config: self.config,
                resuming_session: self.resuming_session,
                session_id: self.session_id,
                server_name: self.server_name,
                randoms: self.randoms,
                using_ems: self.using_ems,
                transcript: self.transcript,
                suite: self.suite,
                server_cert: self.server_cert,
                server_kx: self.server_kx,
                must_issue_new_ticket: self.must_issue_new_ticket,
            })
            .handle(cx, m)
        } else {
            self.transcript.abandon_client_auth();

            (ExpectServerDone {
                config: self.config,
                resuming_session: self.resuming_session,
                session_id: self.session_id,
                server_name: self.server_name,
                randoms: self.randoms,
                using_ems: self.using_ems,
                transcript: self.transcript,
                suite: self.suite,
                server_cert: self.server_cert,
                server_kx: self.server_kx,
                client_auth: None,
                must_issue_new_ticket: self.must_issue_new_ticket,
            })
            .handle(cx, m)
        }
    }

    fn into_owned(self) -> hs::NextState<'static> {
        self.into()
    }
}

#[derive(Fork)]
pub(crate) struct ExpectCertificateRequest {
    #[fork(share)]
    config: Arc<ClientConfig>,
    resuming_session: Option<persist::Tls12ClientSessionValue>,
    session_id: SessionId,
    server_name: super::common::ClientName,
    randoms: ConnectionRandoms,
    using_ems: bool,
    transcript: HandshakeHash,
    suite: &'static Tls12CipherSuite,
    server_cert: ServerCertDetails,
    server_kx: ServerKxDetails,
    must_issue_new_ticket: bool,
}

impl State<ClientConnectionData> for ExpectCertificateRequest {
    type Next<'a> = hs::NextState<'a>;
    fn admit(&mut self, common: &CommonState, len: usize) -> bool {
        // The message and this step's output may join a TLS 1.2
        // client-authentication transcript.
        self.transcript
            .admit(len.saturating_add(common.handshake_room.0))
    }
    fn crypto_room(&self) -> Result<crate::common_state::CryptoRequirements, Error> {
        let signing = self.config.client_auth_cert_resolver.signing_size()?;
        Ok(crate::common_state::CryptoRequirements {
            bytes: signing,
            signing: Some(signing),
        })
    }
    fn handle<'m>(mut self, cx: &mut ClientContext<'_>, m: Message<'m>) -> hs::NextStateOrError<'m>
    where
        Self: 'm,
    {
        self.transcript.add_message(&m);
        let mut certreq = require_handshake_msg_move!(
            m,
            HandshakeType::CertificateRequest,
            HandshakePayload::CertificateRequest
        )?;
        debug!("Got CertificateRequest {certreq:?}");

        // The RFC jovially describes the design here as 'somewhat complicated'
        // and 'somewhat underspecified'.  So thanks for that.
        //
        // We ignore certreq.certtypes as a result, since the information it contains
        // is entirely duplicated in certreq.sigschemes.

        // Filter out signature schemes that don't have an associated `SignatureAlgorithm`;
        // we use this to select only signature schemes that are allowed on 1.2.
        certreq
            .sigschemes
            .retain(|scheme| scheme.algorithm().is_some());

        const NO_CONTEXT: Option<Vec<u8>> = None; // TLS 1.2 doesn't use a context.
        let no_compression = None; // or compression
        let client_auth = ClientAuthDetails::resolve(
            self.config.client_auth_cert_resolver.as_ref(),
            Some(&certreq.canames),
            &certreq.sigschemes,
            NO_CONTEXT,
            no_compression,
            &mut cx.common.crypto_room,
            cx.common
                .crypto_signing_bound
                .ok_or(Error::InvalidCryptoBudget)?,
        )?;

        // The client's Certificate goes in a later step's output.
        if let ClientAuthDetails::Verify { certkey, .. } = &client_auth {
            cx.common.bound_chain(&certkey.cert, None);
        }

        Ok(hs::NextState::from(ExpectServerDone {
            config: self.config,
            resuming_session: self.resuming_session,
            session_id: self.session_id,
            server_name: self.server_name,
            randoms: self.randoms,
            using_ems: self.using_ems,
            transcript: self.transcript,
            suite: self.suite,
            server_cert: self.server_cert,
            server_kx: self.server_kx,
            client_auth: Some(client_auth),
            must_issue_new_ticket: self.must_issue_new_ticket,
        }))
    }

    fn into_owned(self) -> hs::NextState<'static> {
        self.into()
    }
}

#[derive(Fork)]
pub(crate) struct ExpectServerDone {
    #[fork(share)]
    config: Arc<ClientConfig>,
    resuming_session: Option<persist::Tls12ClientSessionValue>,
    session_id: SessionId,
    server_name: super::common::ClientName,
    randoms: ConnectionRandoms,
    using_ems: bool,
    transcript: HandshakeHash,
    suite: &'static Tls12CipherSuite,
    server_cert: ServerCertDetails,
    server_kx: ServerKxDetails,
    client_auth: Option<ClientAuthDetails>,
    must_issue_new_ticket: bool,
}

impl State<ClientConnectionData> for ExpectServerDone {
    type Next<'a> = hs::NextState<'a>;
    fn admit(&mut self, common: &CommonState, len: usize) -> bool {
        // The message and this step's output may join a TLS 1.2
        // client-authentication transcript.
        self.transcript
            .admit(len.saturating_add(common.handshake_room.0))
    }
    fn crypto_room(&self) -> Result<crate::common_state::CryptoRequirements, Error> {
        self.config
            .provider
            .client_kx_room()?
            .checked_add(self.suite.cipher_room().ok_or(Error::InvalidCryptoBudget)?)
            .ok_or(Error::InvalidCryptoBudget)?
            .checked_add(
                self.client_auth
                    .as_ref()
                    .map_or(0, ClientAuthDetails::signing_size),
            )
            .map(Into::into)
            .ok_or(Error::InvalidCryptoBudget)
    }

    fn handle<'m>(self, cx: &mut ClientContext<'_>, m: Message<'m>) -> hs::NextStateOrError<'m>
    where
        Self: 'm,
    {
        match m.payload {
            MessagePayload::Handshake {
                parsed: HandshakeMessagePayload(HandshakePayload::ServerHelloDone),
                ..
            } => {}
            payload => {
                return Err(inappropriate_handshake_message(
                    &payload,
                    &[ContentType::Handshake],
                    &[HandshakeType::ServerHelloDone],
                ));
            }
        }

        let mut st = self;
        st.transcript.add_message(&m);

        cx.common.check_aligned_handshake()?;

        trace!("Server cert is {:?}", st.server_cert.cert_chain);
        debug!("Server DNS name is {:?}", st.server_name);

        let suite = st.suite;

        // 1. Verify the cert chain.
        // 2. Verify that the top certificate signed their kx.
        // 3. If doing client auth, send our Certificate.
        // 4. Complete the key exchange:
        //    a) generate our kx pair
        //    b) emit a ClientKeyExchange containing it
        //    c) if doing client auth, emit a CertificateVerify
        //    d) derive the shared keys
        //    e) emit a CCS
        //    f) use the derived keys to start encryption
        // 5. emit a Finished, our first encrypted message under the new keys.

        // 1.
        let (end_entity, intermediates) = st
            .server_cert
            .cert_chain
            .split_first()
            .ok_or(Error::NoCertificatesPresented)?;

        let now = cx.shared.now;

        let cert_verified = st
            .config
            .verifier
            .verify_server_cert(
                end_entity,
                intermediates,
                &st.server_name.borrow(),
                &st.server_cert.ocsp_response,
                now,
            )
            .map_err(|err| cx.common.send_cert_verify_error_alert(err))?;

        // 2.
        // Build up the contents of the signed message.
        // It's ClientHello.random || ServerHello.random || ServerKeyExchange.params
        let sig_verified = {
            // Check the signature is compatible with the ciphersuite.
            let sig = &st.server_kx.kx_sig;
            let Some(sig_alg) = sig.scheme.algorithm() else {
                return Err(cx.common.send_fatal_alert(
                    AlertDescription::IllegalParameter,
                    PeerMisbehaved::SignedKxWithWrongAlgorithm,
                ));
            };

            let mut message = Vec::new();
            message.extend_from_slice(&st.randoms.client);
            message.extend_from_slice(&st.randoms.server);
            message.extend_from_slice(&st.server_kx.kx_params);

            if !SupportedCipherSuite::from(suite).usable_for_signature_algorithm(sig_alg) {
                warn!(
                    "peer signed kx with wrong algorithm (got {:?} expect {:?})",
                    sig.scheme.algorithm(),
                    suite.sign
                );
                return Err(cx.common.send_fatal_alert(
                    AlertDescription::IllegalParameter,
                    PeerMisbehaved::SignedKxWithWrongAlgorithm,
                ));
            }

            st.config
                .verifier
                .verify_tls12_signature(&message, end_entity, sig)
                .map_err(|err| cx.common.send_cert_verify_error_alert(err))?
        };
        cx.common.peer_certificates = Some(st.server_cert.cert_chain);

        // 3.
        if let Some(client_auth) = &st.client_auth {
            let certs = match client_auth {
                ClientAuthDetails::Empty { .. } => &[][..],
                ClientAuthDetails::Verify { certkey, .. } => &certkey.cert[..],
            };
            emit_certificate(&mut st.transcript, certs, cx.common);
        }

        // 4a.
        let kx_params = tls12::decode_kx_params::<ServerKeyExchangeParams>(
            st.suite.kx,
            cx.common,
            &st.server_kx.kx_params,
        )?;
        let maybe_skxg = match &kx_params {
            ServerKeyExchangeParams::Ecdh(ecdh) => st
                .config
                .find_kx_group(ecdh.curve_params.named_group, ProtocolVersion::TLSv1_2),
            ServerKeyExchangeParams::Dh(dh) => {
                let ffdhe_group = dh.as_ffdhe_group();

                st.config
                    .provider
                    .kx_groups
                    .iter()
                    .find(|kxg| kxg.ffdhe_group() == Some(ffdhe_group))
                    .cloned()
            }
        };
        let Some(skxg) = maybe_skxg else {
            return Err(cx.common.send_fatal_alert(
                AlertDescription::IllegalParameter,
                PeerMisbehaved::SelectedUnofferedKxGroup,
            ));
        };
        cx.common.kx_state = KxState::Start(skxg.clone());
        let kx = skxg.start(&mut cx.common.crypto_room, cx.shared.random.as_mut())?;
        if kx.group() != skxg.name() || kx.pub_key().len() > skxg.public_key_len() {
            return Err(Error::InvalidCryptoBudget);
        }

        // 4b.
        let mut transcript = st.transcript;
        emit_client_kx(&mut transcript, kx.group(), cx.common, kx.pub_key())?;
        // Note: EMS handshake hash only runs up to ClientKeyExchange.
        let ems_seed = st.using_ems.then(|| transcript.current_hash());

        // 4c.
        if let Some(ClientAuthDetails::Verify { signer, .. }) = &st.client_auth {
            emit_certverify(
                &mut transcript,
                &**signer,
                cx.common,
                cx.shared.random.as_mut(),
            )?;
        }

        // 4d. Derive secrets.
        // An alert at this point will be sent in plaintext.  That must happen
        // prior to the CCS, or else the peer will try to decrypt it.
        let secrets = ConnectionSecrets::from_key_exchange(
            kx,
            kx_params.pub_key(),
            ems_seed,
            st.randoms,
            suite,
        )
        .map_err(|err| {
            cx.common
                .send_fatal_alert(AlertDescription::IllegalParameter, err)
        })?;
        cx.common.kx_state.complete();

        // 4e. CCS. We are definitely going to switch on encryption.
        emit_ccs(cx.common);

        // 4f. Now commit secrets.
        st.config.key_log.log(
            "CLIENT_RANDOM",
            &secrets.randoms.client,
            &secrets.master_secret,
        );
        cx.common.start_encryption_tls12(&secrets, Side::Client)?;
        cx.common.record_layer.start_encrypting();

        // 5.
        emit_finished(&secrets, &mut transcript, cx.common);

        if st.must_issue_new_ticket {
            Ok(hs::NextState::from(ExpectNewTicket {
                config: st.config,
                secrets,
                resuming_session: st.resuming_session,
                session_id: st.session_id,
                server_name: st.server_name,
                using_ems: st.using_ems,
                transcript,
                resuming: false,
                cert_verified,
                sig_verified,
            }))
        } else {
            Ok(hs::NextState::from(ExpectCcs {
                config: st.config,
                secrets,
                resuming_session: st.resuming_session,
                session_id: st.session_id,
                server_name: st.server_name,
                using_ems: st.using_ems,
                transcript,
                ticket: None,
                resuming: false,
                cert_verified,
                sig_verified,
            }))
        }
    }

    fn into_owned(self) -> hs::NextState<'static> {
        self.into()
    }
}

#[derive(Fork)]
pub(crate) struct ExpectNewTicket {
    #[fork(share)]
    config: Arc<ClientConfig>,
    secrets: ConnectionSecrets,
    resuming_session: Option<persist::Tls12ClientSessionValue>,
    session_id: SessionId,
    server_name: super::common::ClientName,
    using_ems: bool,
    transcript: HandshakeHash,
    resuming: bool,
    cert_verified: verify::ServerCertVerified,
    sig_verified: verify::HandshakeSignatureValid,
}

impl State<ClientConnectionData> for ExpectNewTicket {
    type Next<'a> = hs::NextState<'a>;
    fn handle<'m>(mut self, cx: &mut ClientContext<'_>, m: Message<'m>) -> hs::NextStateOrError<'m>
    where
        Self: 'm,
    {
        self.transcript.add_message(&m);

        let nst = require_handshake_msg_move!(
            m,
            HandshakeType::NewSessionTicket,
            HandshakePayload::NewSessionTicket
        )?;
        // Kept until the session is saved, in storage charged to the
        // connection; a budget without room for it keeps no ticket.
        let ticket =
            ticket::copy_bytes(&cx.common.account, &nst.ticket.0).map(|ticket| ReceivedTicket {
                ticket,
                lifetime: nst.lifetime_hint,
            });

        Ok(hs::NextState::from(ExpectCcs {
            config: self.config,
            secrets: self.secrets,
            resuming_session: self.resuming_session,
            session_id: self.session_id,
            server_name: self.server_name,
            using_ems: self.using_ems,
            transcript: self.transcript,
            ticket,
            resuming: self.resuming,
            cert_verified: self.cert_verified,
            sig_verified: self.sig_verified,
        }))
    }

    fn into_owned(self) -> hs::NextState<'static> {
        self.into()
    }
}

/// A ticket the server sent, kept until the session is saved.
#[derive(Fork)]
struct ReceivedTicket {
    ticket: CryptoBytes,
    lifetime: u32,
}

// -- Waiting for their CCS --
#[derive(Fork)]
pub(crate) struct ExpectCcs {
    #[fork(share)]
    config: Arc<ClientConfig>,
    secrets: ConnectionSecrets,
    resuming_session: Option<persist::Tls12ClientSessionValue>,
    session_id: SessionId,
    server_name: super::common::ClientName,
    using_ems: bool,
    transcript: HandshakeHash,
    ticket: Option<ReceivedTicket>,
    resuming: bool,
    cert_verified: verify::ServerCertVerified,
    sig_verified: verify::HandshakeSignatureValid,
}

impl State<ClientConnectionData> for ExpectCcs {
    type Next<'a> = hs::NextState<'a>;
    fn handle<'m>(self, cx: &mut ClientContext<'_>, m: Message<'m>) -> hs::NextStateOrError<'m>
    where
        Self: 'm,
    {
        match m.payload {
            MessagePayload::ChangeCipherSpec(..) => {}
            payload => {
                return Err(inappropriate_message(
                    &payload,
                    &[ContentType::ChangeCipherSpec],
                ));
            }
        }
        // CCS should not be received interleaved with fragmented handshake-level
        // message.
        cx.common.check_aligned_handshake()?;

        // Note: msgs layer validates trivial contents of CCS.
        cx.common.record_layer.start_decrypting();

        Ok(hs::NextState::from(ExpectFinished {
            config: self.config,
            secrets: self.secrets,
            resuming_session: self.resuming_session,
            session_id: self.session_id,
            server_name: self.server_name,
            using_ems: self.using_ems,
            transcript: self.transcript,
            ticket: self.ticket,
            resuming: self.resuming,
            cert_verified: self.cert_verified,
            sig_verified: self.sig_verified,
        }))
    }

    fn into_owned(self) -> hs::NextState<'static> {
        self.into()
    }
}

#[derive(Fork)]
pub(crate) struct ExpectFinished {
    #[fork(share)]
    config: Arc<ClientConfig>,
    resuming_session: Option<persist::Tls12ClientSessionValue>,
    session_id: SessionId,
    server_name: super::common::ClientName,
    using_ems: bool,
    transcript: HandshakeHash,
    ticket: Option<ReceivedTicket>,
    secrets: ConnectionSecrets,
    resuming: bool,
    cert_verified: verify::ServerCertVerified,
    sig_verified: verify::HandshakeSignatureValid,
}

impl ExpectFinished {
    // -- Waiting for their finished --
    fn save_session(&mut self, cx: &mut ClientContext<'_>) {
        // Save a ticket.  If we got a new ticket, save that.  Otherwise, save the
        // original ticket again.
        let received = self.ticket.take();
        let (mut ticket, lifetime) = match &received {
            Some(received) => (&received.ticket[..], received.lifetime),
            None => (&[][..], 0),
        };

        if ticket.is_empty() {
            if let Some(resuming_session) = &self.resuming_session {
                ticket = resuming_session.ticket();
            }
        }

        if self.session_id.is_empty() && ticket.is_empty() {
            debug!("Session not saved: server didn't allocate id or ticket");
            return;
        }

        let now = cx.shared.now;

        // The session is built in storage paid from the store's own
        // budget, its chain too: a session kept never holds this
        // connection charged. Refusal keeps no session.
        let Some(store) = self.config.session_store(cx.shared) else {
            return;
        };
        let account = store.budget();
        let Some(chain) = store_chain(cx.common.peer_certificates.as_ref(), &account) else {
            return;
        };
        let Some(session_value) = persist::Tls12ClientSessionValue::new(
            &account,
            self.secrets.suite(),
            self.session_id,
            ticket,
            self.secrets.master_secret(),
            chain,
            &self.config.verifier,
            &self.config.client_auth_cert_resolver,
            now,
            lifetime,
            self.using_ems,
        ) else {
            return;
        };

        store.set_tls12_session(&self.server_name.borrow(), session_value);
    }
}

impl State<ClientConnectionData> for ExpectFinished {
    type Next<'a> = hs::NextState<'a>;
    fn handle<'m>(self, cx: &mut ClientContext<'_>, m: Message<'m>) -> hs::NextStateOrError<'m>
    where
        Self: 'm,
    {
        let mut st = self;
        let finished =
            require_handshake_msg!(m, HandshakeType::Finished, HandshakePayload::Finished)?;

        cx.common.check_aligned_handshake()?;

        // Work out what verify_data we expect.
        let vh = st.transcript.current_hash();
        let expect_verify_data = st.secrets.server_verify_data(&vh);

        // Constant-time verification of this is relatively unimportant: they only
        // get one chance.  But it can't hurt.
        let _fin_verified =
            match ConstantTimeEq::ct_eq(&expect_verify_data[..], finished.bytes()).into() {
                true => verify::FinishedMessageVerified::assertion(),
                false => {
                    return Err(cx
                        .common
                        .send_fatal_alert(AlertDescription::DecryptError, Error::DecryptError));
                }
            };

        // Hash this message too.
        st.transcript.add_message(&m);

        st.save_session(cx);

        if st.resuming {
            emit_ccs(cx.common);
            cx.common.record_layer.start_encrypting();
            emit_finished(&st.secrets, &mut st.transcript, cx.common);
        }

        cx.common.start_traffic(&mut cx.sendable_plaintext);
        Ok(hs::NextState::from(ExpectTraffic {
            secrets: st.secrets,
            _cert_verified: st.cert_verified,
            _sig_verified: st.sig_verified,
            _fin_verified,
        }))
    }

    // we could not decrypt the encrypted handshake message with session resumption
    // this might mean that the ticket was invalid for some reason, so we remove it
    // from the store to restart a session from scratch
    fn handle_decrypt_error(&self, shared: &mut crate::RunState) {
        if !self.resuming {
            return;
        }
        if let Some(store) = self.config.session_store(shared) {
            store.remove_tls12_session(&self.server_name.borrow());
        }
    }

    fn into_owned(self) -> hs::NextState<'static> {
        self.into()
    }
}

// -- Traffic transit state --
#[derive(Fork)]
pub(crate) struct ExpectTraffic {
    secrets: ConnectionSecrets,
    _cert_verified: verify::ServerCertVerified,
    _sig_verified: verify::HandshakeSignatureValid,
    _fin_verified: verify::FinishedMessageVerified,
}

impl State<ClientConnectionData> for ExpectTraffic {
    type Next<'a> = hs::NextState<'a>;
    fn handle<'m>(self, cx: &mut ClientContext<'_>, m: Message<'m>) -> hs::NextStateOrError<'m>
    where
        Self: 'm,
    {
        match m.payload {
            MessagePayload::ApplicationData(_) => cx.common.accept_received_plaintext(),
            payload => {
                return Err(inappropriate_message(
                    &payload,
                    &[ContentType::ApplicationData],
                ));
            }
        }
        Ok(self.into())
    }

    fn export_keying_material(
        &self,
        output: &mut [u8],
        label: &[u8],
        context: Option<&[u8]>,
    ) -> Result<(), Error> {
        self.secrets.export_keying_material(output, label, context);
        Ok(())
    }

    fn extract_secrets(&self) -> Result<PartiallyExtractedSecrets, Error> {
        self.secrets.extract_secrets(Side::Client)
    }

    fn kernel(&mut self) -> Option<&mut dyn KernelState> {
        Some(self)
    }

    fn into_owned(self) -> hs::NextState<'static> {
        self.into()
    }
}

impl KernelState for ExpectTraffic {
    fn update_secrets(&mut self, _: Direction) -> Result<ConnectionTrafficSecrets, Error> {
        Err(Error::General(
            "TLS 1.2 connections do not support traffic secret updates".into(),
        ))
    }

    fn handle_new_session_ticket(
        &mut self,
        _cx: &mut KernelContext<'_>,
        _message: &NewSessionTicketPayloadTls13,
    ) -> Result<(), Error> {
        Err(Error::General(
            "TLS 1.2 session tickets may not be sent once the handshake has completed".into(),
        ))
    }
}

#[cfg(all(test, feature = "std", feature = "ring"))]
mod retained_costs {
    use super::*;
    use crate::budget::costs::alloc;
    use crate::budget::costs::cost::{Charged, Costs, Linear};
    use crate::budget::crypto::CryptoRoom;
    use crate::budget::testing::Limit;
    use crate::budget::{BudgetHandle, BufferBudget};
    use crate::msgs::handshake::{ServerKeyExchange, ServerKeyExchangePayload};
    use crate::verify::DigitallySignedStruct;
    use core::sync::atomic::{AtomicUsize, Ordering};

    struct Checked {
        limit: Arc<Limit>,
        previous_live: AtomicUsize,
    }
    impl BufferBudget for Checked {
        fn take(&self, bytes: usize) -> bool {
            self.limit.take(bytes)
        }
        fn give_back(&self, bytes: usize) {
            self.limit.give_back(bytes);
            let live = self.previous_live.load(Ordering::Relaxed) as i128 + alloc::live_now();
            assert!(
                live <= self.limit.used() as i128,
                "retained exchange refunded live storage"
            );
        }
    }

    #[test]
    fn real_exchange_and_maximum_signature_survive_parse_refund() {
        let provider = crate::crypto::ring::default_provider();
        let key = provider
            .key_provider
            .load_private_key(pki_types::PrivateKeyDer::Pkcs8(
                include_bytes!("../testdata/rsa4096key.pkcs8.der")
                    .to_vec()
                    .into(),
            ))
            .unwrap();
        let no_requests = Linear {
            num: 0,
            den: 1,
            fixed: 0,
        };
        for group in provider.kx_groups {
            let mut fixture_room = CryptoRoom::new(None);
            assert!(fixture_room.reserve(group.start_room() + key.signing_size().unwrap()));
            let exchange = group
                .start(&mut fixture_room, &mut crate::crypto::ring::Ring)
                .unwrap();
            let params = ServerKeyExchangeParams::new(&*exchange);
            let params_len = params.encoded_len();
            let mut message = ::alloc::vec![0; 64];
            params.encode(&mut message);
            let signer = key
                .choose_scheme(&[crate::SignatureScheme::RSA_PSS_SHA512], &mut fixture_room)
                .unwrap()
                .unwrap();
            let (signature, payment) = signer
                .sign(&message, &mut fixture_room, &mut crate::crypto::ring::Ring)
                .unwrap()
                .into_parts();
            assert_eq!(signature.len(), 512);
            let signature_len = signature.len();
            let known = ServerKeyExchange {
                params,
                dss: DigitallySignedStruct::new(signer.scheme(), signature),
            };
            let mut wire = Vec::new();
            known.encode(&mut wire);
            drop((known, payment));
            let wire_len = wire.len();
            let payload = ServerKeyExchangePayload::Unknown(Payload::new(wire));
            let allocated = exchange.pub_key().len() + signature_len + params_len;
            let retained = signature_len + params_len;
            let limit = Limit::new(crate::budget::parse_room(Side::Client, wire_len));
            let checked = Arc::new(Checked {
                limit: limit.clone(),
                previous_live: AtomicUsize::new(0),
            });
            let mut costs = Costs::new("TLS12 retained peer exchange and signature");
            let details = costs.step(wire_len, 0, no_requests, || {
                let mut common = CommonState::new(Side::Client);
                common.pay_from(Some(BudgetHandle::from_shared(checked.clone())));
                assert!(common.reserve_parse(wire_len));
                let details = ServerKxDetails::decode(
                    &payload,
                    group.name().key_exchange_algorithm(),
                    &mut common,
                )
                .unwrap();
                drop(common);
                assert_eq!(details.kx_params.len(), params_len);
                assert_eq!(
                    &details.kx_params[params_len - exchange.pub_key().len()..],
                    exchange.pub_key()
                );
                assert_eq!(details.kx_sig.signature().len(), signature_len);
                assert_eq!(limit.used(), retained);
                Charged::new(details, allocated)
            });
            assert_eq!(costs.live(), retained);
            checked.previous_live.store(costs.live(), Ordering::Relaxed);
            costs.step(0, retained, no_requests, || {
                drop(details);
                assert_eq!(limit.used(), 0);
                Charged::new((), 0)
            });
            assert_eq!(costs.live(), 0);
            costs.print();
        }
    }
}
