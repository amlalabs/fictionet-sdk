import Tls.Spec.ConnectionRun
import Tls.Spec.Should.Receivers
import Tls.Spec.Should.Inputs
import Tls.Spec.Should.ClientHello
import Tls.Spec.Should.ServerAnswer
import Tls.Spec.Should.Certificates
import Tls.Spec.Should.NewSessionTicket
import Tls.Spec.Should.Records
import Tls.Spec.Should.Connections
import Tls.Spec.Should.RuntimeEvents
import Tls.Spec.Should.AcrossConnections
import Tls.Spec.Should.Implementation

section

/-!
# TLS 1.3: the SHOULD, SHOULD NOT, RECOMMENDED and NOT RECOMMENDED rules

`TlsProtoSpec` states conformance to the MUST rules of RFC 8446 and the
RFCs of its scope. This file states the SHOULD rules beside them, so that
both relations exist and are kept apart:

* Receivers. `Strength` has `should` (SHOULD reject) and `shouldNot` (the
  RFC allows this rejection or alert but recommends against it) beside
  `must` and `may`. `Receive` is conformance to the MUST rules: it accepts
  exactly when no `must` rule fires and rejects with any alert of any rule
  that fires. `ReceiveShould` is conformance to the SHOULD rules as well:
  it accepts only when no `must` or `should` rule fires, rejects only with
  an alert of a rule that is not `shouldNot`, and never closes without an
  alert (§6.2 "it SHOULD send an appropriate fatal alert").
  `receiveShould_receive`: SHOULD conformance implies MUST conformance.
* Senders and runs. Each SHOULD is a named predicate here (`…Should`),
  kept apart from the MUST predicates (`…Ok`). The SHOULD-level relations
  (`ServerReplyShould`, `ConnectionRunShould`, `RuntimeTraceShould`,
  `RuntimeTerminatedShould`) are the MUST-level relation and the SHOULD
  predicates together.

Facts a SHOULD refers to that no TLS message carries (a server's group
preference, the name the client located the server by, the server's
startup time, ...) are inputs, collected in `ShouldInputs`.

## SHOULD table

Section numbers are RFC 8446 unless another RFC is named.

| RFC section | SHOULD rule | Definition |
| --- | --- | --- |
| 2.2 | A client offering resumption also sends "key_share". | `ResumptionKeyShareShould` |
| 4.1.2 | A cached pre-TLS 1.3 session ID is sent as legacy_session_id. | `CachedSessionIdShould` |
| 4.1.2 | A PSK offer lists a cipher suite with the PSK's hash. | `PskSuiteShould` |
| 4.1.4 | A HelloRetryRequest carries only the extensions the retry needs. | `HelloRetryMinimalShould` |
| 4.1.4 | The second ClientHello offers no PSK of another hash than the retry's suite. | `RetryPskHashShould` |
| 4.2.3 | Endpoints do not negotiate the legacy SHA-1 algorithms. | `NoSha1Should` |
| 4.2.4 | "certificate_authorities" guides the server's certificate selection. | `CaGuidedServerShould` |
| 4.2.7 | A server preferring a group not in the client's shares sends "supported_groups" listing all its groups. | `GroupsUpdateShould` |
| 4.2.9 | NewSessionTicket tickets suit the client's PSK modes. | `TicketModesShould` |
| 4.2.10 | A stale ticket age rejects 0-RTT. | `StaleTicketShould` |
| 4.2.10 | No automatic resending of early data. | `NoAutomaticResendShould` |
| 4.2.11 | External PSK identities use obfuscated_ticket_age 0. | `ExternalPskAgeShould` |
| 4.2.11 | Clients store the SNI with a ticket PSK. | `SniStoredShould` |
| 4.2.11 | Unknown PSKs are ignored; with no acceptable PSK the server does a non-PSK handshake if possible. | `ServerAbort.unknownPskAvoidable`, `NonPskPossible`, `ServerReplyShould` |
| 4.2.11 | Servers validate only the binder of the single PSK they select. | `SingleBinderShould`, `ServerPolicy.checkedBinders`, `ServerReplyShould` |
| 4.2.11 | External PSKs influence suite selection when backward compatibility matters. | `ExternalPskSuiteShould` |
| 4.2.11, 6.2 | A failed binder aborts with "decrypt_error". | `ServerAbort.badBinder`, `ServerAbort.badBinderOtherAlert` |
| 4.2.9, 6.2 | "pre_shared_key" without modes aborts with "missing_extension". | `ClientHelloFault.pskWithoutModes`, `ClientHelloFault.pskWithoutModesOtherAlert` |
| 4.4.2 | Each certificate directly certifies the one before it. | `ChainOrderShould`, `CertificateCertifies` |
| 4.4.2 | Chain-wide entry extensions are in the first CertificateEntry. | `ChainExtensionsFirstShould` |
| 4.4.2 | Receivers handle extraneous certificates and any order after the end-entity one. | `ChainOrderTolerantShould` |
| 4.4.2.2 | Clients send "server_name" when applicable (also RFC 6066 section 3). | `ServerNameSentShould` |
| 4.4.2.2 | A server that cannot produce a chain signed only by the client's algorithms continues with a chain of its choice. | `ServerAbort.noAdvertisedChain`, `ServerAbort.noAdvertisedChainOtherAlert`, `ServerReplyShould` |
| 4.4.2.2 | The fallback chain does not use SHA-1. | `NoSha1Should` |
| 4.4.2.3 | A client certificate chain has a certificate issued by a listed CA. | `CaIssuedClientShould`, `IssuedByListed` |
| 4.4.2.4 | A certificate needing SHA-1 to validate is rejected with "bad_certificate". | `CertificateFault.sha1` |
| 4.6.1 | Clients resume only with the original SNI unless told otherwise. | `ResumeSameSniShould` |
| 4.6.1 | A server receiving more than max_early_data_size terminates with "unexpected_message". | `AppDataFault.tooMuchEarlyData`, `EarlyDataLimitShould` |
| 4.6.1 | Limits on the total lifetime of resumption keying material. | `KeyingMaterialLifetimeShould` |
| 5.1 | The record of an initial ClientHello has version 0x0301. | `InitialHelloRecordShould` |
| 5.5 | Key update before the AES-GCM limit. | `AesGcmKeyLimitShould` |
| 6 | close_notify is indicated as end-of-data; an error alert as an error. | `EndOfDataShould`, `ErrorIndicationShould` |
| 6 | Ticket PSKs of failed connections are discarded. | `TicketDiscardShould` |
| 6.1 | user_canceled is followed by close_notify. | `UserCanceledShould` |
| 6.2 | A fatal error sends a fatal alert. | `FatalAlertShould`, `ReceiveShould`, `ReceiveRecordShould`, `ReceiveBoundHandshakeShould` |
| 7.2 | Old application traffic secrets and keys are deleted. | `ApplicationSecretDeletionShould` |
| 8 | A deployment accepts each 0-RTT handshake at most once. | `DeploymentZeroRttShould` |
| 8.2 | A freshly started server rejects 0-RTT while its window overlaps the startup. | `FreshStartShould` |
| 9.1 | Implement AES-256-GCM, ChaCha20-Poly1305 and X25519. | `SuitesShould`, `X25519Should` |
| 9.2 | A server requiring "server_name" aborts with "missing_extension". | `ServerAbort.requireSni`, `ServerAbort.requireSniOtherAlert` |
| Appendix A.1 | Client alerts after ServerHello use handshake keys if possible. | `ClientAlertRekeyShould` |
| Appendix C.2 | Applications enforce minimum and maximum key sizes. | `CertificateFault.keySize`, `ChainResult.keySizeOutOfRange` |
| Appendix C.4 | Clients do not reuse a ticket; servers issue enough new tickets on every connection. | `ClientTicketReuseShould`, `TicketIssuanceShould` |
| Appendix D.1, D.3 | Resume with the earlier version; send 0-RTT only to a known TLS 1.3 server; no fallback attempts; never disable TLS 1.3 (met by the MUST relation of a TLS 1.3-only client). | `clientHelloOk_tls13_only`, `clientEarlyDataOk_origin` |
| RFC 6066 section 3 | An unrecognized name aborts with fatal unrecognized_name or continues; no warning-level alert. | `ServerAbort.unknownName`, `unrecognizedName_fatal` |
| RFC 6066 section 3 | A server_name after an application-protocol name carries that name. | `ApplicationNameShould` |
| RFC 6066 section 8 | The server's OCSP request uses the client's responders and request extensions. | `OcspFetchShould` |
| RFC 6962 section 3.3.1 | A client supporting SCTs sends an empty "signed_certificate_timestamp", also when resuming. | `SctRequestShould` |
| RFC 7301 section 3.2 | The server selects its most preferred protocol the client offers. | `AlpnPreferenceShould` |
| RFC 8701 section 7 | No retry with GREASE disabled. | `GreaseRetryShould` |

## Not stated, with reasons

* §4.1.2 "This value need not be random but SHOULD be unpredictable"
  (RFC 8446 §4.1.2), §4.3.2 "the server SHOULD make the context
  unpredictable" (RFC 8446 §4.3.2), RFC 8701 section 5 "SHOULD select them
  at random" and "SHOULD balance diversity in GREASE advertisements with
  determinism" (RFC 8701 section 5), Appendix C.1 "It is RECOMMENDED to use
  an existing CSPRNG implementation" (RFC 8446 Appendix C.1), Appendix C.3
  "deterministic ECDSA": properties of how values are generated, which no
  message or trace shows (the module header of `TlsProtoSpec` leaves random
  generation to the supplied primitives).
* §4.1.3 "TLS 1.2 servers SHOULD" (RFC 8446 §4.1.3) and "TLS 1.2 clients
  SHOULD" (RFC 8446 §4.1.3), §4.2.1 "Implementations of TLS 1.3 which
  choose to support prior versions of TLS SHOULD support TLS 1.2" (RFC 8446
  §4.2.1), §4.2.3 "TLS 1.2 implementations SHOULD also process this
  extension" (RFC 8446 §4.2.3), Appendix D (record version when
  negotiating TLS 1.0-1.2, path validation in prior versions' handshakes,
  Extended Master Secret in APIs), Appendix D.5 "SHOULD prefer forward
  secret and AEAD cipher suites" (RFC 8446 Appendix D.5) and "NOT
  RECOMMENDED to accept an SSL version 2.0 compatible CLIENT-HELLO"
  (RFC 8446 Appendix D.5): rules for endpoints negotiating TLS 1.2 or older,
  which this TLS 1.3-only spec does not do (a version 2.0 CLIENT-HELLO is
  in any case an undefined record type, `PlainRecordFault.undefinedType`).
* Appendix D.5 "Implementations SHOULD NOT accept any records with a version
  less than 0x0300" (RFC 8446 Appendix D.5): §5.1 and Appendix D say
  legacy_record_version "MUST be ignored for all purposes" (RFC 8446 §5.1) /
  "MUST be ignored by all implementations" (RFC 8446 Appendix D); rejecting by
  it would break that MUST, so the SHOULD NOT cannot be met by a TLS 1.3
  receiver and is not stated.
* §4.2.10 "SHOULD NOT take any other action that assumes that this ClientHello
  is fresh" (RFC 8446 §4.2.10): beyond rejecting 0-RTT (`StaleTicketShould`)
  the RFC names no action, and none is visible.
* §4.4.2.4 "All endpoints are RECOMMENDED to transition to SHA-256 or better
  as soon as possible" (RFC 8446 §4.4.2.4), Appendix D.3 "multi-server
  deployments SHOULD ensure a uniform and stable deployment of TLS 1.3 without
  0-RTT prior to enabling 0-RTT" (RFC 8446 Appendix D.3): operational advice
  on deployment over time, not behavior on a connection.
* §4.6.1 "clients SHOULD NOT depend on being able to send large quantities of
  padding in early data records" (RFC 8446 §4.6.1): dependence is not
  behavior.
* §5.3 sequence wrap and the §6.2 sentence "SHOULD send the alert indicated by
  the descriptions below" (RFC 8446 §6.2): stated for the two RFC 8446 aborts
  with no named alert whose §6.2 description is unambiguous
  (`pskWithoutModes`, `badBinder`); for the receiver's wrapped read sequence
  number (`ProtectedRecordFault.seqWrap`) no §6.2 description indicates an
  alert. RFC 8701's "fail the connection" is not one of the phrases that §6.2
  sentence covers.
* §6.2 "The implementation SHOULD provide a way to facilitate logging the
  sending and receiving of alerts" (RFC 8446 §6.2), §7.5 "A separate
  interface for the early exporter is RECOMMENDED" (RFC 8446 §7.5) and "New
  uses of exporters SHOULD provide a context" (RFC 8446 §7.5), Appendix
  E.5.1 "the early exporter SHOULD NOT be used to generate server-to-client
  encryption keys" (RFC 8446 Appendix E.5.1), RFC 6066 section 3 "the
  client SHOULD NOT attempt to request a different server name at the
  application layer": API and application-layer duties outside the TLS
  messages and runtime events stated here.
* §7.1 "that secret SHOULD be erased" (RFC 8446 §7.1), §7.4.2 "SHOULD use
  the approach specified in [RFC7748]" (RFC 8446 §7.4.2) and "SHOULD
  perform the additional checks specified in Section 7 of [RFC7748]"
  (RFC 8446 §7.4.2), Appendix E.1.1 "one SHOULD NOT use an output of
  HKDF-Extract as an input to another application of HKDF-Extract"
  (RFC 8446 Appendix E.1.1), Appendix E.1.4 "they SHOULD be erased as soon as
  possible" (RFC 8446 Appendix E.1.4) and "SHOULD pre-compute the inner
  Derive-Secret stage" (RFC 8446 Appendix E.1.4): the key schedule and the
  primitives are §7 and RFC 7748, stated in
  `CryptoSpec` (see `TlsProtoSpec`, "Left out"); their intermediate values
  are not observed here. §7.2's deletion of old application traffic
  secrets is stated, over named inputs (`ApplicationSecretDeletionShould`).
* RFC 6066 section 3 "The client SHOULD include the same server_name
  extension in the session resumption request as it did in the full
  handshake": TLS 1.2 session resumption; RFC 8446 §4.2.11 replaces it for
  TLS 1.3 ("In TLS 1.3, the SNI value is always explicitly specified in the
  resumption handshake"), whose SHOULD is `ResumeSameSniShould`.
* RFC 7685 and RFC 7250 contain no SHOULD or RECOMMENDED rule (only their
  key-word boilerplate).
-/

end
