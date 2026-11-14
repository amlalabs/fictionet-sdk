use alloc::vec;
use alloc::vec::Vec;
use fictionet_buf::Fork;

pub(super) use client_hello::CompleteClientHelloHandling;
use pki_types::UnixTime;
use subtle::ConstantTimeEq;

use super::common::ActiveCertifiedKey;
use super::hs::{self, ServerContext};
use super::server_conn::{ServerConfig, ServerConnectionData};
use crate::budget::keep::PeerChain;
use crate::budget::ticket;
use crate::check::inappropriate_message;
use crate::common_state::{
    CommonState, HandshakeFlightTls12, HandshakeKind, Side, Transition as State,
};
use crate::conn::kernel::{Direction, KernelContext, KernelState};
use crate::conn::ConnectionRandoms;
use crate::crypto::ActiveExchange;
use crate::enums::{AlertDescription, ContentType, HandshakeType, ProtocolVersion};
use crate::error::{Error, PeerIncompatible, PeerMisbehaved};
use crate::hash_hs::HandshakeHash;
use crate::log::{debug, trace};
use crate::msgs::base::Payload;
use crate::msgs::ccs::ChangeCipherSpecPayload;
use crate::msgs::codec::Codec;
use crate::msgs::handshake::{
    ClientKeyExchangeParams, HandshakeMessagePayload, HandshakePayload, NewSessionTicketPayload,
    NewSessionTicketPayloadTls13, SessionId,
};
use crate::msgs::message::{Message, MessagePayload};
use crate::msgs::persist;
use crate::suites::PartiallyExtractedSecrets;
use crate::sync::Arc;
use crate::tls12::{self, ConnectionSecrets, Tls12CipherSuite};
use crate::{verify, ConnectionTrafficSecrets};

#[cfg(all(test, feature = "std", feature = "ring"))]
#[test]
fn ccs_transition_reuses_paid_state_without_allocating() {
    let mut shared = crate::run_state::test_state();
    use crate::budget::costs::cost::{Charged, Costs, Linear};
    use crate::budget::{testing::Limit, BudgetHandle};
    use crate::conn::state::StateBox;
    use crate::hash_hs::HandshakeHashBuffer;
    use crate::msgs::handshake::Random;

    let suite = crate::crypto::ring::cipher_suite::TLS_ECDHE_RSA_WITH_AES_128_GCM_SHA256;
    let crate::SupportedCipherSuite::Tls12(suite) = suite else {
        unreachable!()
    };
    let secrets = ConnectionSecrets::new_resume(
        ConnectionRandoms::new(Random([1; 32]), Random([2; 32])),
        suite,
        &[3; 48],
    );
    let mut common = CommonState::new(Side::Server);
    let mut fixture_room = crate::budget::crypto::CryptoRoom::new(None);
    assert!(fixture_room.reserve(suite.cipher_room().unwrap()));
    let (decrypter, _) = secrets
        .make_cipher_pair(Side::Server, &mut fixture_room)
        .unwrap();
    common.record_layer.prepare_message_decrypter(decrypter);
    let mut data = ServerConnectionData::default();
    // Crypto and configuration are fixtures for this state-backing replay.
    // The actual state box is constructed in its first measured step.
    let mut crypto_room = crate::budget::crypto::CryptoRoom::new(None);
    assert!(crypto_room.reserve(suite.common.hash_provider.start_size()));
    let state = hs::NextState::from(ExpectCcs {
        config: crate::budget::tests::server_config(),
        secrets,
        transcript: HandshakeHashBuffer::new(&None)
            .start_hash(suite.common.hash_provider, &mut crypto_room, true)
            .unwrap(),
        session_id: SessionId::empty(),
        using_ems: true,
        resuming: false,
        send_ticket: false,
    });
    let room = Limit::new(crate::budget::SERVER_STATE_BYTES);
    let account = Some(BudgetHandle::from_shared(room.clone()));
    let linear = Linear {
        num: 0,
        den: 1,
        fixed: 0,
    };
    let mut costs = Costs::new("real server CCS state transition");
    let state = costs.step(0, 0, linear, || {
        let paid = StateBox::<ServerConnectionData>::reserve(&account).unwrap();
        Charged::new(
            StateBox::<ServerConnectionData>::new(state, paid),
            room.used(),
        )
    });
    let state = costs.step(1, room.used(), linear, || {
        let mut cx = ServerContext {
            shared: &mut shared,
            common: &mut common,
            data: &mut data,
            sendable_plaintext: None,
        };
        let next = state
            .handle(
                &mut cx,
                Message {
                    version: ProtocolVersion::TLSv1_2,
                    payload: MessagePayload::ChangeCipherSpec(ChangeCipherSpecPayload),
                },
            )
            .unwrap();
        assert!(common.record_layer.is_decrypting());
        Charged::new(next, 0)
    });
    costs.step(0, room.used(), linear, || {
        drop(state);
        Charged::new((), 0)
    });
    assert_eq!(room.used(), 0);
    assert_eq!(costs.live(), 0);
    costs.print();
}

mod client_hello {
    use pki_types::CertificateDer;

    use super::*;
    use crate::common_state::KxState;
    use crate::crypto::SupportedKxGroup;
    use crate::enums::SignatureScheme;
    use crate::msgs::enums::{ClientCertificateType, Compression};
    use crate::msgs::handshake::{
        CertificateRequestPayload, CertificateStatus, ClientHelloPayload, ClientSessionTicket,
        Random, ServerExtensionsInput, ServerHelloPayload,
    };
    use crate::sign;
    use crate::verify::DigitallySignedStruct;

    pub(in crate::server) struct CompleteClientHelloHandling {
        pub(in crate::server) config: Arc<ServerConfig>,
        pub(in crate::server) transcript: HandshakeHash,
        pub(in crate::server) session_id: SessionId,
        pub(in crate::server) suite: &'static Tls12CipherSuite,
        pub(in crate::server) using_ems: bool,
        pub(in crate::server) randoms: ConnectionRandoms,
        pub(in crate::server) send_ticket: bool,
        pub(in crate::server) extra_exts: ServerExtensionsInput<'static>,
    }

    impl CompleteClientHelloHandling {
        pub(in crate::server) fn handle_client_hello(
            mut self,
            cx: &mut ServerContext<'_>,
            server_key: ActiveCertifiedKey<'_>,
            chm: &Message<'_>,
            client_hello: &ClientHelloPayload,
            selected_kxg: Arc<dyn SupportedKxGroup>,
            sigschemes_ext: &mut Vec<SignatureScheme>,
            tls13_enabled: bool,
        ) -> hs::NextStateOrError<'static> {
            // -- TLS1.2 only from hereon in --
            self.transcript.add_message(chm);

            if client_hello.extended_master_secret_request.is_some() {
                self.using_ems = true;
            } else if self.config.require_ems {
                return Err(cx.common.send_fatal_alert(
                    AlertDescription::HandshakeFailure,
                    PeerIncompatible::ExtendedMasterSecretExtensionRequired,
                ));
            }

            // "RFC 4492 specified that if this extension is missing,
            // it means that only the uncompressed point format is
            // supported"
            // - <https://datatracker.ietf.org/doc/html/rfc8422#section-5.1.2>
            let supported_ec_point_formats = client_hello.ec_point_formats.unwrap_or_default();

            trace!("ecpoints {supported_ec_point_formats:?}");

            if !supported_ec_point_formats.uncompressed {
                return Err(cx.common.send_fatal_alert(
                    AlertDescription::IllegalParameter,
                    PeerIncompatible::UncompressedEcPointsRequired,
                ));
            }

            // -- If TLS1.3 is enabled, signal the downgrade in the server random
            if tls13_enabled {
                self.randoms.server[24..].copy_from_slice(&tls12::DOWNGRADE_SENTINEL);
            }

            // -- Check for resumption --
            // We can do this either by (in order of preference):
            // 1. receiving a ticket that decrypts
            // 2. receiving a sessionid that is in our cache
            //
            // If we receive a ticket, the sessionid won't be in our
            // cache, so don't check.
            //
            // If either works, we end up with a ServerConnectionValue
            // which is passed to start_resumption and concludes
            // our handling of the ClientHello.
            //
            // The session is opened into storage paid from the
            // connection's budget ([`ticket::open_ticket`]) and read from
            // it where it lies.
            let mut ticket_received = false;
            let opened = client_hello
                .session_ticket
                .as_ref()
                .and_then(|ticket_ext| match ticket_ext {
                    ClientSessionTicket::Offer(ticket) => Some(ticket),
                    _ => None,
                })
                .and_then(|ticket| {
                    ticket_received = true;
                    debug!("Ticket received");
                    let data = ticket::open_ticket(
                        &cx.common.account,
                        ticket.bytes(),
                        ticket::Lookup::Unseal(cx.shared.ticketer.as_mut()),
                        cx.shared.random.as_mut(),
                        cx.shared.now,
                    );
                    if data.is_none() {
                        debug!("Ticket didn't decrypt");
                    }
                    data
                })
                .or_else(|| {
                    // Perhaps resume?  If we received a ticket, the sessionid
                    // does not correspond to a real session.
                    if client_hello.session_id.is_empty() || ticket_received {
                        return None;
                    }

                    ticket::open_ticket(
                        &cx.common.account,
                        client_hello.session_id.as_ref(),
                        ticket::Lookup::Get(cx.shared.server_sessions.as_ref()),
                        cx.shared.random.as_mut(),
                        cx.shared.now,
                    )
                });
            let resume_data = opened
                .as_deref()
                .and_then(|x| persist::ServerSessionValue::read_bytes(x).ok())
                .filter(|resumedata| {
                    hs::can_resume(
                        self.suite.into(),
                        cx.data.get_sni_str(),
                        self.using_ems,
                        resumedata,
                    )
                });

            // The resumed session's chain is copied for the connection; a
            // budget without room for it declines the resumption.
            let resume_data = resume_data.and_then(|data| match data.client_cert_chain {
                None => Some((data, None)),
                Some(chain) => cx
                    .common
                    .charge_chain(chain.certs())
                    .map(|chain| (data, Some(chain))),
            });
            if let Some((data, chain)) = resume_data {
                return self.start_resumption(
                    cx,
                    client_hello,
                    &client_hello.session_id,
                    data,
                    chain,
                );
            }

            // Now we have chosen a ciphersuite, we can make kx decisions.
            sigschemes_ext.retain(|scheme| self.suite.sign.contains(scheme));
            sigschemes_ext.sort_unstable_by_key(|scheme| {
                self.suite
                    .sign
                    .iter()
                    .position(|preferred| preferred == scheme)
            });
            sigschemes_ext.dedup();
            let sigschemes = sigschemes_ext.as_slice();

            if sigschemes.is_empty() {
                return Err(cx.common.send_fatal_alert(
                    AlertDescription::HandshakeFailure,
                    PeerIncompatible::NoSignatureSchemesInCommon,
                ));
            }

            let mut ocsp_response = server_key.get_ocsp();

            // If we're not offered a ticket or a potential session ID, allocate a session ID.
            if !cx.shared.server_sessions.can_cache() {
                self.session_id = SessionId::empty();
            } else if self.session_id.is_empty() && !ticket_received {
                self.session_id = SessionId::random(cx.shared.random.as_mut())?;
            }

            cx.common.kx_state = KxState::Start(selected_kxg.clone());
            cx.common.handshake_kind = Some(HandshakeKind::Full);

            let mut flight = HandshakeFlightTls12::new(&mut self.transcript, cx.common);

            self.send_ticket = emit_server_hello(
                &mut flight,
                &self.config,
                cx,
                self.session_id,
                self.suite,
                self.using_ems,
                &mut ocsp_response,
                client_hello,
                None,
                &self.randoms,
                self.extra_exts,
            )?;
            emit_certificate(&mut flight, server_key.get_cert());
            if let Some(ocsp_response) = ocsp_response {
                emit_cert_status(&mut flight, ocsp_response);
            }
            let server_kx = emit_server_kx(
                &mut flight,
                sigschemes,
                selected_kxg,
                server_key.get_key(),
                &self.randoms,
                &mut cx.common.crypto_room,
                cx.shared.random.as_mut(),
            )?;
            let doing_client_auth = emit_certificate_req(&mut flight, &self.config)?;
            emit_server_hello_done(&mut flight);

            flight.finish(cx.common);

            if doing_client_auth {
                Ok(hs::NextState::from(ExpectCertificate {
                    config: self.config,
                    transcript: self.transcript,
                    randoms: self.randoms,
                    session_id: self.session_id,
                    suite: self.suite,
                    using_ems: self.using_ems,
                    server_kx,
                    send_ticket: self.send_ticket,
                }))
            } else {
                Ok(hs::NextState::from(ExpectClientKx {
                    config: self.config,
                    transcript: self.transcript,
                    randoms: self.randoms,
                    session_id: self.session_id,
                    suite: self.suite,
                    using_ems: self.using_ems,
                    server_kx,
                    client_cert: None,
                    send_ticket: self.send_ticket,
                }))
            }
        }

        fn start_resumption(
            mut self,
            cx: &mut ServerContext<'_>,
            client_hello: &ClientHelloPayload,
            id: &SessionId,
            resumedata: persist::ServerSessionValue<'_>,
            resumed_chain: Option<PeerChain>,
        ) -> hs::NextStateOrError<'static> {
            debug!("Resuming connection");

            if resumedata.extended_ms && !self.using_ems {
                return Err(cx.common.send_fatal_alert(
                    AlertDescription::IllegalParameter,
                    PeerMisbehaved::ResumptionAttemptedWithVariedEms,
                ));
            }

            self.session_id = *id;
            let mut flight = HandshakeFlightTls12::new(&mut self.transcript, cx.common);
            self.send_ticket = emit_server_hello(
                &mut flight,
                &self.config,
                cx,
                self.session_id,
                self.suite,
                self.using_ems,
                &mut None,
                client_hello,
                Some(&resumedata),
                &self.randoms,
                self.extra_exts,
            )?;
            flight.finish(cx.common);

            let secrets =
                ConnectionSecrets::new_resume(self.randoms, self.suite, resumedata.master_secret);
            self.config.key_log.log(
                "CLIENT_RANDOM",
                &secrets.randoms.client,
                &secrets.master_secret,
            );
            cx.common.start_encryption_tls12(&secrets, Side::Server)?;
            cx.common.peer_certificates = resumed_chain;
            cx.common.handshake_kind = Some(HandshakeKind::Resumed);

            if self.send_ticket {
                let now = cx.shared.now;

                emit_ticket(&secrets, &mut self.transcript, self.using_ems, cx, now)?;
            }
            emit_ccs(cx.common);
            cx.common.record_layer.start_encrypting();
            emit_finished(&secrets, &mut self.transcript, cx.common);

            Ok(hs::NextState::from(ExpectCcs {
                config: self.config,
                secrets,
                transcript: self.transcript,
                session_id: self.session_id,
                using_ems: self.using_ems,
                resuming: true,
                send_ticket: self.send_ticket,
            }))
        }
    }

    fn emit_server_hello(
        flight: &mut HandshakeFlightTls12<'_>,
        config: &ServerConfig,
        cx: &mut ServerContext<'_>,
        session_id: SessionId,
        suite: &'static Tls12CipherSuite,
        using_ems: bool,
        ocsp_response: &mut Option<&[u8]>,
        hello: &ClientHelloPayload,
        resumedata: Option<&persist::ServerSessionValue<'_>>,
        randoms: &ConnectionRandoms,
        extra_exts: ServerExtensionsInput<'static>,
    ) -> Result<bool, Error> {
        let mut ep = hs::ExtensionProcessing::new(extra_exts, &mut cx.common.crypto_room)?;
        ep.process_common(config, cx, ocsp_response, hello, resumedata)?;
        ep.process_tls12(cx.shared, hello, using_ems);

        let sh = HandshakeMessagePayload(HandshakePayload::ServerHello(ServerHelloPayload {
            legacy_version: ProtocolVersion::TLSv1_2,
            random: Random::from(randoms.server),
            session_id,
            cipher_suite: suite.common.suite,
            compression_method: Compression::Null,
            extensions: ep.extensions,
        }));
        trace!("sending server hello {sh:?}");
        flight.add(sh);
        drop((ep.extensions_payment, ep.protocol_payment));

        Ok(ep.send_ticket)
    }

    fn emit_certificate(
        flight: &mut HandshakeFlightTls12<'_>,
        cert_chain: &[CertificateDer<'static>],
    ) {
        flight.add_certificate(None, cert_chain);
    }

    fn emit_cert_status(flight: &mut HandshakeFlightTls12<'_>, ocsp: &[u8]) {
        flight.add(HandshakeMessagePayload(
            HandshakePayload::CertificateStatus(CertificateStatus::new(ocsp)),
        ));
    }

    fn emit_server_kx(
        flight: &mut HandshakeFlightTls12<'_>,
        sigschemes: &[SignatureScheme],
        selected_group: Arc<dyn SupportedKxGroup>,
        signing_key: &dyn sign::SigningKey,
        randoms: &ConnectionRandoms,
        room: &mut crate::budget::crypto::CryptoRoom,
        random: &mut dyn crate::crypto::SecureRandom,
    ) -> Result<ActiveExchange, Error> {
        let declared = tls12::server_kx_sizes(
            selected_group.name(),
            selected_group.public_key_len(),
            selected_group.ffdhe_group(),
        )?;
        let kx = selected_group.start(room, random)?;
        if kx.group() != selected_group.name() {
            return Err(Error::InvalidCryptoBudget);
        }
        let input = tls12::ServerKxInput::new(&*kx, declared, randoms, room)?;

        let signer =
            signing_key
                .choose_scheme(sigschemes, room)?
                .ok_or(Error::PeerIncompatible(
                    PeerIncompatible::NoSignatureSchemesInCommon,
                ))?;
        let sigscheme = signer.scheme();
        let (sig, payment) = signer.sign(input.message(), room, random)?.into_parts();
        input.emit(DigitallySignedStruct::new(sigscheme, sig), flight);
        drop(payment);
        Ok(kx)
    }

    fn emit_certificate_req(
        flight: &mut HandshakeFlightTls12<'_>,
        config: &ServerConfig,
    ) -> Result<bool, Error> {
        let client_auth = &config.verifier;

        if !client_auth.offer_client_auth() {
            return Ok(false);
        }

        let mut verify_schemes = client_auth.supported_verify_schemes().to_vec();
        verify_schemes.retain(|scheme| scheme.algorithm().is_some());

        let names = config.verifier.root_hint_subjects().to_vec();

        let cr = CertificateRequestPayload {
            certtypes: vec![
                ClientCertificateType::RSASign,
                ClientCertificateType::ECDSASign,
            ],
            sigschemes: verify_schemes,
            canames: names,
        };

        let creq = HandshakeMessagePayload(HandshakePayload::CertificateRequest(cr));

        trace!("Sending CertificateRequest {creq:?}");
        flight.add(creq);
        Ok(true)
    }

    fn emit_server_hello_done(flight: &mut HandshakeFlightTls12<'_>) {
        flight.add(HandshakeMessagePayload(HandshakePayload::ServerHelloDone));
    }
}

// --- Process client's Certificate for client auth ---
#[derive(Fork)]
pub(crate) struct ExpectCertificate {
    #[fork(share)]
    config: Arc<ServerConfig>,
    transcript: HandshakeHash,
    randoms: ConnectionRandoms,
    session_id: SessionId,
    suite: &'static Tls12CipherSuite,
    using_ems: bool,
    server_kx: ActiveExchange,
    send_ticket: bool,
}

impl State<ServerConnectionData> for ExpectCertificate {
    type Next<'a> = hs::NextState<'a>;
    fn admit(&mut self, common: &CommonState, len: usize) -> bool {
        // The message and this step's output may join a TLS 1.2
        // client-authentication transcript.
        self.transcript
            .admit(len.saturating_add(common.handshake_room.0))
    }
    fn handle<'m>(mut self, cx: &mut ServerContext<'_>, m: Message<'m>) -> hs::NextStateOrError<'m>
    where
        Self: 'm,
    {
        self.transcript.add_message(&m);
        let cert_chain = require_handshake_msg_move!(
            m,
            HandshakeType::Certificate,
            HandshakePayload::Certificate
        )?;

        // If we can't determine if the auth is mandatory, abort
        let mandatory = self.config.verifier.client_auth_mandatory();

        trace!("certs {cert_chain:?}");

        let client_cert = match cert_chain.split_first() {
            None if mandatory => {
                return Err(cx.common.send_fatal_alert(
                    AlertDescription::CertificateRequired,
                    Error::NoCertificatesPresented,
                ));
            }
            None => {
                debug!("client auth requested but no certificate supplied");
                self.transcript.abandon_client_auth();
                None
            }
            Some((end_entity, intermediates)) => {
                let now = cx.shared.now;

                self.config
                    .verifier
                    .verify_client_cert(end_entity, intermediates, now)
                    .map_err(|err| cx.common.send_cert_verify_error_alert(err))?;

                Some(cx.common.keep_chain(cert_chain.iter())?)
            }
        };

        Ok(hs::NextState::from(ExpectClientKx {
            config: self.config,
            transcript: self.transcript,
            randoms: self.randoms,
            session_id: self.session_id,
            suite: self.suite,
            using_ems: self.using_ems,
            server_kx: self.server_kx,
            client_cert,
            send_ticket: self.send_ticket,
        }))
    }

    fn into_owned(self) -> hs::NextState<'static> {
        self.into()
    }
}

// --- Process client's KeyExchange ---
#[derive(Fork)]
pub(crate) struct ExpectClientKx {
    #[fork(share)]
    config: Arc<ServerConfig>,
    transcript: HandshakeHash,
    randoms: ConnectionRandoms,
    session_id: SessionId,
    suite: &'static Tls12CipherSuite,
    using_ems: bool,
    server_kx: ActiveExchange,
    client_cert: Option<PeerChain>,
    send_ticket: bool,
}

impl State<ServerConnectionData> for ExpectClientKx {
    type Next<'a> = hs::NextState<'a>;
    fn admit(&mut self, common: &CommonState, len: usize) -> bool {
        // The message and this step's output may join a TLS 1.2
        // client-authentication transcript.
        self.transcript
            .admit(len.saturating_add(common.handshake_room.0))
    }
    fn crypto_room(&self) -> Result<crate::common_state::CryptoRequirements, Error> {
        self.suite
            .cipher_room()
            .map(Into::into)
            .ok_or(Error::InvalidCryptoBudget)
    }
    fn handle<'m>(mut self, cx: &mut ServerContext<'_>, m: Message<'m>) -> hs::NextStateOrError<'m>
    where
        Self: 'm,
    {
        let client_kx = require_handshake_msg!(
            m,
            HandshakeType::ClientKeyExchange,
            HandshakePayload::ClientKeyExchange
        )?;
        self.transcript.add_message(&m);
        let ems_seed = self.using_ems.then(|| self.transcript.current_hash());

        // Complete key agreement, and set up encryption with the
        // resulting premaster secret.
        let peer_kx_params = tls12::decode_kx_params::<ClientKeyExchangeParams>(
            self.suite.kx,
            cx.common,
            client_kx.bytes(),
        )?;
        let secrets = ConnectionSecrets::from_key_exchange(
            self.server_kx,
            peer_kx_params.pub_key(),
            ems_seed,
            self.randoms,
            self.suite,
        )
        .map_err(|err| {
            cx.common
                .send_fatal_alert(AlertDescription::IllegalParameter, err)
        })?;
        cx.common.kx_state.complete();

        self.config.key_log.log(
            "CLIENT_RANDOM",
            &secrets.randoms.client,
            &secrets.master_secret,
        );
        cx.common.start_encryption_tls12(&secrets, Side::Server)?;

        match self.client_cert {
            Some(client_cert) => Ok(hs::NextState::from(ExpectCertificateVerify {
                config: self.config,
                secrets,
                transcript: self.transcript,
                session_id: self.session_id,
                using_ems: self.using_ems,
                client_cert,
                send_ticket: self.send_ticket,
            })),
            _ => Ok(hs::NextState::from(ExpectCcs {
                config: self.config,
                secrets,
                transcript: self.transcript,
                session_id: self.session_id,
                using_ems: self.using_ems,
                resuming: false,
                send_ticket: self.send_ticket,
            })),
        }
    }

    fn into_owned(self) -> hs::NextState<'static> {
        self.into()
    }
}

// --- Process client's certificate proof ---
#[derive(Fork)]
pub(crate) struct ExpectCertificateVerify {
    #[fork(share)]
    config: Arc<ServerConfig>,
    secrets: ConnectionSecrets,
    transcript: HandshakeHash,
    session_id: SessionId,
    using_ems: bool,
    client_cert: PeerChain,
    send_ticket: bool,
}

impl State<ServerConnectionData> for ExpectCertificateVerify {
    type Next<'a> = hs::NextState<'a>;
    fn handle<'m>(mut self, cx: &mut ServerContext<'_>, m: Message<'m>) -> hs::NextStateOrError<'m>
    where
        Self: 'm,
    {
        let rc = {
            let sig = require_handshake_msg!(
                m,
                HandshakeType::CertificateVerify,
                HandshakePayload::CertificateVerify
            )?;

            match self.transcript.take_handshake_buf() {
                Some(msgs) => {
                    let certs = &self.client_cert;
                    self.config.verifier.verify_tls12_signature(
                        msgs.bytes().map_err(|error| {
                            cx.common
                                .send_fatal_alert(AlertDescription::InternalError, error)
                        })?,
                        &certs[0],
                        sig,
                    )
                }
                None => {
                    // This should be unreachable; the handshake buffer was initialized with
                    // client authentication if the verifier wants to offer it.
                    // `transcript.abandon_client_auth()` can extract it, but its only caller in
                    // this flow will also set `ExpectClientKx::client_cert` to `None`, making it
                    // impossible to reach this state.
                    return Err(cx.common.send_fatal_alert(
                        AlertDescription::AccessDenied,
                        Error::General("client authentication not set up".into()),
                    ));
                }
            }
        };

        if let Err(e) = rc {
            return Err(cx.common.send_cert_verify_error_alert(e));
        }

        trace!("client CertificateVerify OK");
        cx.common.peer_certificates = Some(self.client_cert);

        self.transcript.add_message(&m);
        Ok(hs::NextState::from(ExpectCcs {
            config: self.config,
            secrets: self.secrets,
            transcript: self.transcript,
            session_id: self.session_id,
            using_ems: self.using_ems,
            resuming: false,
            send_ticket: self.send_ticket,
        }))
    }

    fn into_owned(self) -> hs::NextState<'static> {
        self.into()
    }
}

// --- Process client's ChangeCipherSpec ---
#[derive(Fork)]
pub(crate) struct ExpectCcs {
    #[fork(share)]
    config: Arc<ServerConfig>,
    secrets: ConnectionSecrets,
    transcript: HandshakeHash,
    session_id: SessionId,
    using_ems: bool,
    resuming: bool,
    send_ticket: bool,
}

impl State<ServerConnectionData> for ExpectCcs {
    type Next<'a> = hs::NextState<'a>;
    fn handle<'m>(self, cx: &mut ServerContext<'_>, m: Message<'m>) -> hs::NextStateOrError<'m>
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

        cx.common.record_layer.start_decrypting();
        Ok(hs::NextState::from(ExpectFinished {
            config: self.config,
            secrets: self.secrets,
            transcript: self.transcript,
            session_id: self.session_id,
            using_ems: self.using_ems,
            resuming: self.resuming,
            send_ticket: self.send_ticket,
        }))
    }

    fn into_owned(self) -> hs::NextState<'static> {
        self.into()
    }
}

// --- Process client's Finished ---
/// The session a ticket or session id names, borrowed from the connection.
fn get_server_connection_value_tls12<'a>(
    secrets: &'a ConnectionSecrets,
    using_ems: bool,
    common: &'a CommonState,
    data: &'a ServerConnectionData,
    time_now: UnixTime,
) -> persist::ServerSessionValue<'a> {
    let mut v = persist::ServerSessionValue::new(
        data.sni.as_ref().map(|name| name.as_dns_name()),
        ProtocolVersion::TLSv1_2,
        secrets.suite().common.suite,
        secrets.master_secret(),
        common.peer_certificates.as_deref().map(|chain| &chain[..]),
        common
            .alpn_protocol
            .as_ref()
            .map(|protocol| protocol.as_ref()),
        &data.resumption_data,
        time_now,
        0,
    );

    if using_ems {
        v.set_extended_ms_used();
    }

    v
}

fn emit_ticket(
    secrets: &ConnectionSecrets,
    transcript: &mut HandshakeHash,
    using_ems: bool,
    cx: &mut ServerContext<'_>,
    now: UnixTime,
) -> Result<(), Error> {
    let account = cx.common.account.clone();
    let session = get_server_connection_value_tls12(secrets, using_ems, cx.common, cx.data, now);
    // If we can't produce a ticket for some reason, we can't
    // report an error. Send an empty one.
    let made = ticket::make_ticket(
        &account,
        &session,
        ticket::Issue::Seal(cx.shared.ticketer.as_mut()),
        &[],
        cx.shared.random.as_mut(),
        cx.shared.now,
    )?;
    let (ticket, paid) = match made {
        Some(made) => made.ticket.into_parts(),
        None => Default::default(),
    };
    let ticket_lifetime = cx.shared.ticketer.lifetime();

    cx.common.send_handshake(
        Some(transcript),
        ProtocolVersion::TLSv1_2,
        HandshakeMessagePayload(HandshakePayload::NewSessionTicket(
            NewSessionTicketPayload::new(ticket_lifetime, ticket),
        )),
        false,
    );
    // The message is encoded and freed; then its storage's payment.
    drop(paid);
    Ok(())
}

fn emit_ccs(common: &mut CommonState) {
    let m = Message {
        version: ProtocolVersion::TLSv1_2,
        payload: MessagePayload::ChangeCipherSpec(ChangeCipherSpecPayload {}),
    };

    common.send_msg(m, false);
}

fn emit_finished(
    secrets: &ConnectionSecrets,
    transcript: &mut HandshakeHash,
    common: &mut CommonState,
) {
    let vh = transcript.current_hash();
    let verify_data = secrets.server_verify_data(&vh);
    let verify_data_payload = Payload::Borrowed(&verify_data);

    common.send_handshake(
        Some(transcript),
        ProtocolVersion::TLSv1_2,
        HandshakeMessagePayload(HandshakePayload::Finished(verify_data_payload)),
        true,
    );
}

#[derive(Fork)]
pub(crate) struct ExpectFinished {
    #[fork(share)]
    config: Arc<ServerConfig>,
    secrets: ConnectionSecrets,
    transcript: HandshakeHash,
    session_id: SessionId,
    using_ems: bool,
    resuming: bool,
    send_ticket: bool,
}

impl State<ServerConnectionData> for ExpectFinished {
    type Next<'a> = hs::NextState<'a>;
    fn handle<'m>(mut self, cx: &mut ServerContext<'_>, m: Message<'m>) -> hs::NextStateOrError<'m>
    where
        Self: 'm,
    {
        let finished =
            require_handshake_msg!(m, HandshakeType::Finished, HandshakePayload::Finished)?;

        cx.common.check_aligned_handshake()?;

        let vh = self.transcript.current_hash();
        let expect_verify_data = self.secrets.client_verify_data(&vh);

        let _fin_verified =
            match ConstantTimeEq::ct_eq(&expect_verify_data[..], finished.bytes()).into() {
                true => verify::FinishedMessageVerified::assertion(),
                false => {
                    return Err(cx
                        .common
                        .send_fatal_alert(AlertDescription::DecryptError, Error::DecryptError));
                }
            };

        // Save connection, perhaps
        if !self.resuming && !self.session_id.is_empty() {
            let now = cx.shared.now;

            let value = get_server_connection_value_tls12(
                &self.secrets,
                self.using_ems,
                cx.common,
                cx.data,
                now,
            );

            let worked = ticket::store_session(
                &cx.common.account,
                &value,
                cx.shared.server_sessions.as_mut(),
                self.session_id.as_ref(),
            )?;
            #[cfg_attr(not(feature = "logging"), allow(clippy::if_same_then_else))]
            if worked {
                debug!("Session saved");
            } else {
                debug!("Session not saved");
            }
        }

        // Send our CCS and Finished.
        self.transcript.add_message(&m);
        if !self.resuming {
            if self.send_ticket {
                let now = cx.shared.now;
                emit_ticket(&self.secrets, &mut self.transcript, self.using_ems, cx, now)?;
            }
            emit_ccs(cx.common);
            cx.common.record_layer.start_encrypting();
            emit_finished(&self.secrets, &mut self.transcript, cx.common);
        }

        cx.common.start_traffic(&mut cx.sendable_plaintext);
        Ok(hs::NextState::from(ExpectTraffic {
            secrets: self.secrets,
            _fin_verified,
        }))
    }

    fn into_owned(self) -> hs::NextState<'static> {
        self.into()
    }
}

// --- Process traffic ---
#[derive(Fork)]
pub(crate) struct ExpectTraffic {
    secrets: ConnectionSecrets,
    _fin_verified: verify::FinishedMessageVerified,
}

impl ExpectTraffic {}

impl State<ServerConnectionData> for ExpectTraffic {
    type Next<'a> = hs::NextState<'a>;
    fn handle<'m>(self, cx: &mut ServerContext<'_>, m: Message<'m>) -> hs::NextStateOrError<'m>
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
        self.secrets.extract_secrets(Side::Server)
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
        unreachable!(
            "server connections should never have handle_new_session_ticket called on them"
        )
    }
}
