import Lake
open Lake DSL

require byteStreamSpec from "../../../core/verification/byte-stream-spec"
require protoTlsSpec from "../../../protocols/tls/verification/spec"
require protoKeysSpec from "../../../protocols/keys/verification/spec"
require protoX509Spec from "../../../protocols/x509/verification/spec"
require asn1Spec from "../../../protocols/asn1/verification/spec"
require cryptoSpec from "../../../core/verification/crypto-spec"

package tlsSpec where
  packagesDir := (run_io do return System.FilePath.mk ((← IO.getEnv "AENEAS_LEAN").getD "/home/souvik/tools/aeneas-xcrate/backends/lean")) / ".lake/packages"
  leanOptions := #[⟨`warningAsError, true⟩]

@[default_target] lean_lib TlsEngineSpec

-- Spec done checks: facts shared by the proofs below.
@[default_target] lean_lib TlsEngineFacts

-- What every reachable state keeps.
@[default_target] lean_lib TlsInvariant

-- Spec done check 1: memory bound.
@[default_target] lean_lib TlsCapacity

-- Spec done check 4: no deadlock.
@[default_target] lean_lib TlsProgress

@[default_target] lean_lib TlsRecordRefinement

-- RFC 8446 sections 4.4.4 and 6: every alert goes under the key Tls.RecordKeyOk names.
@[default_target] lean_lib TlsAlertKey

@[default_target] lean_lib TlsWireCapacity

@[default_target] lean_lib TlsKeyUpdateFacts

@[default_target] lean_lib TlsByteStream

@[default_target] lean_lib TlsRecordCodec

@[default_target] lean_lib TlsRecordFraming

@[default_target] lean_lib TlsIngress

@[default_target] lean_lib TlsApplication

-- RFC 8446 section 5.1: the send cursor (review finding S10).
@[default_target] lean_lib TlsSendCursor

@[default_target] lean_lib TlsEgress

@[default_target] lean_lib TlsHandshakeFraming

-- Spec done check 2: the protocol connection rules one event at a time.
@[default_target] lean_lib TlsTraceSnoc

-- Spec done check 2: every run satisfies the protocol connection rules.
@[default_target] lean_lib TlsRuntime

@[default_target] lean_lib TlsAlertCodes

-- The protocol client policy an engine client stands for.
@[default_target] lean_lib TlsSenderPolicy

-- Spec done check 2: every engine run satisfies Tls.RuntimeTraceOk.
@[default_target] lean_lib TlsRuntimeRun

-- Parser completeness for the record and alert decoders.
@[default_target] lean_lib TlsCompleteness

-- Parser completeness for the handshake decoder: exact or rejected.
@[default_target] lean_lib TlsHandshakeCompleteness

-- Spec done check 2: the run's record keys by protocol name.
@[default_target] lean_lib TlsRunKeys

-- Accepted early data: client alert key, early runs.
@[default_target] lean_lib TlsEarlyDataExample

-- Decision 1: the clock stays below 2^64.
@[default_target] lean_lib TlsClock

-- Protected records are opened under readTraffic or not delivered.
@[default_target] lean_lib TlsReceiveOpened

-- The interface TLS provides to QUIC (RFC 9001).
@[default_target] lean_lib TlsQuicInterface

-- Spec done check 2: the message log replays through the protocol message order.
@[default_target] lean_lib TlsHistory

-- The X.509 wiring accepts a valid type-0 path.
@[default_target] lean_lib TlsX509Example

-- X.509 certificates are accepted only through path validation (RFC 8446 section 4.4.2.4).
@[default_target] lean_lib TlsCertificateX509

-- Spec done check 1: the transcripts are bounded by handshake rank.
@[default_target] lean_lib TlsTranscript

-- RFC 8446 section 3: the presentation-language grammars are prefix-free.
@[default_target] lean_lib TlsGrammarPrefix

-- RFC 8446 section 4.2.8: every local key share comes from a generated private value.
@[default_target] lean_lib TlsSharesGenerated

-- Spec done check 2: the engine's first ClientHello meets Tls.ClientHelloOk.
@[default_target] lean_lib TlsClientHello

-- Spec done check 2: every ClientHello a run sends meets the protocol sender rules.
@[default_target] lean_lib TlsSentHellos

-- Spec done check 2: the engine's second ClientHello meets Tls.SecondClientHelloOk.
@[default_target] lean_lib TlsSecondHello

-- Spec done check 2: a run's second ClientHello meets Tls.SecondClientHelloOk.
@[default_target] lean_lib TlsHelloRun

-- Spec done check 2: the server policy an engine server stands for.
@[default_target] lean_lib TlsServerPolicy

-- Spec done check 2: the engine's HelloRetryRequest meets Tls.ServerReplyOk.
@[default_target] lean_lib TlsServerRetry

-- Spec done check 2: the engine's ServerHello answers meet Tls.ServerReplyOk.
@[default_target] lean_lib TlsServerHello

-- A retried handshake meets the hypotheses of the second-hello bridge.
@[default_target] lean_lib TlsRetryExample

-- A PSK-only ClientHello answered with a HelloRetryRequest meets Tls.ServerReplyOk.
@[default_target] lean_lib TlsPskRetryExample

-- A server run that answers with a ServerHello meets Tls.ServerReplyOk.
@[default_target] lean_lib TlsServerHelloExample

-- A server run whose selected binder fails meets Tls.ServerReplyOk .abort.
@[default_target] lean_lib TlsBadBinderExample

-- Spec done check 2: the engine's EncryptedExtensions meet Tls.ServerReplyOk.
@[default_target] lean_lib TlsEncryptedExtensions

-- A concrete handshake environment that agrees with the example servers.
@[default_target] lean_lib TlsEnvironmentExample

-- Spec done check 2: one server policy per ClientHello, read off the run.
@[default_target] lean_lib TlsServerFor

-- The server events with one policy per ClientHello, on example runs.
@[default_target] lean_lib TlsServerForExample

-- Spec done check 2: the NewSessionTicket and KeyUpdate cases of Tls.SentHandshakeEventOk.
@[default_target] lean_lib TlsSentEvents

-- A client run that sends a KeyUpdate meets LabeledRun.keyUpdateEventOk.
@[default_target] lean_lib TlsKeyUpdateExample

-- A PSK-only server run that sends a NewSessionTicket meets LabeledRun.newSessionTicketEventOk.
@[default_target] lean_lib TlsTicketExample

-- RFC 8446 section 4.4.1: the engine transcript is the protocol transcript of its log.
@[default_target] lean_lib TlsTranscriptHistory

-- Spec done check 2: the Finished case of Tls.SentHandshakeEventOk.
@[default_target] lean_lib TlsFinished

-- A PSK-only server run whose Finished meets LabeledRun.finishedEventOk.
@[default_target] lean_lib TlsFinishedExample

-- RFC 8446 sections 4.4.1 and 4.6.2: post-handshake responses follow the log.
@[default_target] lean_lib TlsPostHistory

-- A client answers a post-handshake CertificateRequest: LabeledRun.postFinishedEventOk is met.
@[default_target] lean_lib TlsPostAuthExample

-- RFC 8446 sections 4.2.3, 4.4.2 and 4.4.3: the held hello, PSK choice and own certificate follow the log.
@[default_target] lean_lib TlsAuthHistory

-- Spec done check 2: the server and client CertificateVerify cases of Tls.SentHandshakeEventOk.
@[default_target] lean_lib TlsCertificateVerify

-- A server run with an X.509 credential meets LabeledRun.serverVerifyEventOk.
@[default_target] lean_lib TlsServerCertificateExample

-- A client answers a post-handshake CertificateRequest with a certificate: LabeledRun.clientVerifyEventOk is met.
@[default_target] lean_lib TlsClientVerifyExample

-- RFC 9001 section 8.2: one ClientHello and one EncryptedExtensions with quic_transport_parameters meet the engine and protocol rules over QUIC and fail them over a stream.
@[default_target] lean_lib TlsQuicHelloExample

-- RFC 9001 sections 4.1.3 to 4.1.5, 4.6.1 and 8.2: QUIC services that are walks of the engine.
@[default_target] lean_lib TlsQuicServiceExample

-- Review finding S10: a 100,048-octet Certificate goes out through an output queue of six.
@[default_target] lean_lib TlsLargeCertificateExample

-- RFC 8446 sections 4.3.2 and 4.4.2: request contexts and certificate types follow the log.
@[default_target] lean_lib TlsNegotiationHistory

-- Spec done check 2: the CertificateRequest case of Tls.SentHandshakeEventOk.
@[default_target] lean_lib TlsCertificateRequest

-- A server run that sends a CertificateRequest meets LabeledRun.certificateRequestEventOk.
@[default_target] lean_lib TlsCertificateRequestExample

-- Spec done check 2: the server Certificate case of Tls.SentHandshakeEventOk.
@[default_target] lean_lib TlsCertificateEvent

-- certRun meets LabeledRun.serverCertificateEventOk.
@[default_target] lean_lib TlsCertificateEventExample

-- RFC 8701 GREASE in a CertificateRequest.
@[default_target] lean_lib TlsGreaseExample

-- Spec done check 2: the client Certificate sender event.
@[default_target] lean_lib TlsClientCertificateEvent

-- The client Certificate event on real runs.
@[default_target] lean_lib TlsClientCertificateExample

-- Spec done check 2: sender events by log index, the client policy and the ticket ages of a run.
@[default_target] lean_lib TlsEventIndex

-- Spec done check 2: every own message of a run meets Tls.SentHandshakeEventOk.
@[default_target] lean_lib TlsSentEventsRun

-- The receive-side twin of CommitPoint: where a peer message was checked.
@[default_target] lean_lib TlsReceivePoint

-- LabeledRun.sentEventsOk on cvRun, retryRun, ticketRun and certRun.
@[default_target] lean_lib TlsSentEventsExample

-- A client Certificate in the main handshake: mainAuthRun.
@[default_target] lean_lib TlsMainAuthExample

-- A received Finished checked against the run's keys: cvRun, mainAuthRun.
@[default_target] lean_lib TlsReceivePointExample

@[default_target] lean_lib TlsServerFinishedExample

@[default_target] lean_lib TlsServerPostAuthExample

-- Spec done check 6: the planned client_flight_enabled, its three obstacles.
@[default_target] lean_lib TlsFlightEnabled

-- Fable's findings 4 to 6: why `Supported` has `CredentialsOk`.
@[default_target] lean_lib TlsCredentialsOk

-- The client window: write flags, records per message, the window invariants.
@[default_target] lean_lib TlsClientWindow

-- Witnesses of the client window on mainAuthRun.
@[default_target] lean_lib TlsClientFlightRun

-- Accepted early data and a main-handshake CertificateRequest exclude each other.
@[default_target] lean_lib TlsNoEarlyRequest

-- Which Finished messages each phase has seen.
@[default_target] lean_lib TlsWindowShape

-- A server reading accepted early data holds the early key.
@[default_target] lean_lib TlsEarlyRead

-- Every state that reads with a key name holds the same key.
@[default_target] lean_lib TlsKeyStability
@[default_target] lean_lib TlsKeyStabilityRun

-- Key stability, write side (fork C).
@[default_target] lean_lib TlsKeyStabilityWrite
@[default_target] lean_lib TlsKeyStabilityWriteRun

-- Decision 1: every reachable state fits the machine integers (fork C).
@[default_target] lean_lib TlsMachineFits

-- Check 1: the secrets (fork C).
@[default_target] lean_lib TlsSecretBytes

-- Decision 3: the service laws of `Supported`, negative checks (fork C).
@[default_target] lean_lib TlsServiceLaws

-- Decision 1: the alert key always has a record left (fork C).
@[default_target] lean_lib TlsAlertRoom

-- Decisions 11 and 12: when an endpoint reads a record.
@[default_target] lean_lib TlsReadAdmission

@[default_target] lean_lib TlsSkipAfterReplyExample

-- Decision 5, as amended by 12: a fatal alert never crosses a gap.
@[default_target] lean_lib TlsAbortOrder

@[default_target] lean_lib TlsAbortOrderExample

@[default_target] lean_lib TlsKeyUpdateAlertExample

-- Decision 1: both cancel branches at the record boundary, by induction.
@[default_target] lean_lib TlsCancelBoundary

-- Fable's client-window message invariant and `client_messages_enabled`.
@[default_target] lean_lib TlsClientMessages

-- `client_messages_enabled`: the client's last flight has its messages.
@[default_target] lean_lib TlsClientEnabled

-- Fable's client-window record invariant.
@[default_target] lean_lib TlsClientRecords

-- Fable's client-window record budget (`ClientRecordsInv`).
@[default_target] lean_lib TlsClientBudget

-- Fable's `client_flight_enabled`: the client's last flight goes out.
@[default_target] lean_lib TlsClientFlight

-- Witnesses for `client_flight_enabled` on `mainAuthRun`.
@[default_target] lean_lib TlsClientFlightWitness

-- RFC 8446 4.5: a client with accepted early data holds and writes under the early key.
@[default_target] lean_lib TlsEarlyWrite

-- Crypto services whose record protection depends on the key; the early-data codec.
@[default_target] lean_lib TlsKeyedCrypto

-- earlyRun: a server that accepts early data, over keyedCrypto.
@[default_target] lean_lib TlsEarlyRunExample

-- The refusal on earlyRun: a handshake-key record while early data is read.
@[default_target] lean_lib TlsEarlyRefusalExample

-- earlyRun meets KeysAgree on keys written by value.
@[default_target] lean_lib TlsEarlyKeysExample

-- earlyClientRun: a client that sends early data and cancels.
@[default_target] lean_lib TlsEarlyClientExample

-- mainCertRun: a main-handshake client Certificate, CertificateVerify and Finished.
@[default_target] lean_lib TlsMainCertRun

-- earlyFlightRun: a client sends early data, EndOfEarlyData and its Finished.
@[default_target] lean_lib TlsEarlyFlightRun

-- quiet_reachable, the client window: own QUIC events reach a quiet state.
@[default_target] lean_lib TlsQuietClient
@[default_target] lean_lib TlsQuietClientWitness

-- The receive frames of a run (Tls.ReceiveFrame), and their totality.
@[default_target] lean_lib TlsReceiveFrames

-- The frames of earlyRun: its four received records, in order.
@[default_target] lean_lib TlsReceiveFramesExample

-- Decision 14: every installed secret is one hash long; the exporter secret.
@[default_target] lean_lib TlsSecretsHeld

-- Decision 17: the client window of quiet_reachable at a QUIC service position.
@[default_target] lean_lib TlsQuietWalk

-- Decision 16: h3Service, a QUIC client walk that negotiates h3 (for the QUIC lane).
@[default_target] lean_lib TlsQuicH3Hello
@[default_target] lean_lib TlsQuicH3Example

-- Decision 24, fork A's work in progress: the h3 walk over SHA-256, HMAC, HKDF
-- and Ed25519 from CryptoSpec. The base, the signature, the values, the
-- credential and the states build. TlsQuicH3CryptoKnown, Checks, Finished and
-- TlsQuicH3Crypto do not (`state4` does not reduce, for `rfl` or for
-- `decide +kernel`); they are kept at tag archive/wip/tls-h3-crypto-20261119.
@[default_target] lean_lib TlsQuicH3CryptoBase
@[default_target] lean_lib TlsQuicH3CryptoSignature
@[default_target] lean_lib TlsQuicH3CryptoValues
@[default_target] lean_lib TlsQuicH3CryptoCredential
@[default_target] lean_lib TlsQuicH3CryptoStates

-- R6: quiet_client_position at a position of h3Service.
@[default_target] lean_lib TlsQuietWalkWitness

-- Decision 14: the exporter step exists under its old premises on reachable states.
@[default_target] lean_lib TlsExporterEnabled

-- Decision 17: where the server twin of quiet_reachable fails as planned.

@[default_target] lean_lib TlsQuietServerWitness

-- The sent side of the frames is total (R3).
@[default_target] lean_lib TlsReceiveFramesSent

-- R3 witness: the sent records of earlyClientRun's frames, with their keys.
@[default_target] lean_lib TlsReceiveFramesSentExample

-- Fork B: read sequence numbers move only by reads (RFC 8446 section 5.3).
@[default_target] lean_lib TlsReadSequence

-- Fork B: Tls.ReadRunOk on the receive frames (RFC 8446 section 5.3).
@[default_target] lean_lib TlsReadRunOk

-- Fork B: Tls.ReadRunOk on earlyRun.
@[default_target] lean_lib TlsReadRunOkExample

-- Fork B: decision 10, data after the peer user_canceled.
@[default_target] lean_lib TlsCanceledData

-- Decisions 19 and 22: a closed write side reads; aborts are functional.
@[default_target] lean_lib TlsReadAfterClose

-- Decision 19 witnesses: a client and a server close, then read.
@[default_target] lean_lib TlsCloseReadExample

-- R8: own actions reach an endpoint that reads (client half).
@[default_target] lean_lib TlsReadReachable

-- A held queue is not all records: the notifications of a held send.
@[default_target] lean_lib TlsHeldNoticeExample

-- Review 2307 item 13: two KeyUpdates cancel under keyedCrypto.
@[default_target] lean_lib TlsKeyedTwoUpdates

-- The client window in a QUIC mode with 0-RTT: early data refused, and the stuck case.
@[default_target] lean_lib TlsQuietEarly

-- The server Finished as an own message (server_messages_enabled, the part with no open decision).
@[default_target] lean_lib TlsServerMessages

-- Fork B: review 1907 must-fix 1, the early environment of a connection.
@[default_target] lean_lib TlsEarlyEnvironment

-- Fork B: the early environment of earlyRun.
@[default_target] lean_lib TlsEarlyEnvironmentExample
