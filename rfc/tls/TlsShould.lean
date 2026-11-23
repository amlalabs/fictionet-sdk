import TlsConnectionRun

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

namespace Tls

/-! ## Receivers -/

/- RFC text (verbatim):
RFC 8446 6.2:
   Whenever an implementation encounters a fatal error condition, it
   SHOULD send an appropriate fatal alert and MUST close the connection
   without sending or receiving any additional data.  In the rest of
   this specification, when the phrases "terminate the connection" and
   "abort the handshake" are used without a specific alert it means that
   the implementation SHOULD send the alert indicated by the
   descriptions below.  The phrases "terminate the connection with an X
   alert" and "abort the handshake with an X alert" mean that the
   implementation MUST send alert X if it sends any alert.  All alerts
   defined below in this section, as well as all unknown alerts, are
   universally considered fatal as of TLS 1.3 (see Section 6).  The
   implementation SHOULD provide a way to facilitate logging the sending
   and receiving of alerts.

RFC 2119 3:
3. SHOULD   This word, or the adjective "RECOMMENDED", mean that there
   may exist valid reasons in particular circumstances to ignore a
   particular item, but the full implications must be understood and
   carefully weighed before choosing a different course.

RFC 2119 4:
4. SHOULD NOT   This phrase, or the phrase "NOT RECOMMENDED" mean that
   there may exist valid reasons in particular circumstances when the
   particular behavior is acceptable or even useful, but the full
   implications should be understood and the case carefully weighed
   before implementing any behavior described with this label.
-/
/-- Conformance to the SHOULD rules of a receiver: a value is accepted only
when no `must` and no `should` rule fires; a rejection uses the alert of a
rule that fires and is not `shouldNot`; closing without an alert (§6.2
"it SHOULD send an appropriate fatal alert") does not conform. -/
def ReceiveShould {α : Type} (parses : Bytes → α → Prop)
    (fault : α → Strength → UInt8 → Prop) (b : Bytes) : Outcome α → Prop
  | .accept v => parses b v ∧ ∀ a, ¬ fault v .must a ∧ ¬ fault v .should a
  | .reject a =>
    Alert.IsError a ∧
      (((¬ ∃ v, parses b v) ∧ a = Alert.decodeError) ∨
       (∃ v, parses b v ∧ ∃ s, s ≠ .shouldNot ∧ fault v s a))
  | .close => False

/- No RFC rule: SHOULD conformance includes MUST conformance (RFC 2119:
a SHOULD never relaxes a MUST). -/
theorem receiveShould_receive {α : Type} {parses : Bytes → α → Prop}
    {fault : α → Strength → UInt8 → Prop} {b : Bytes} {o : Outcome α}
    (h : ReceiveShould parses fault b o) : Receive parses fault b o := by
  cases o with
  | accept v => exact ⟨h.1, fun a => (h.2 a).1⟩
  | reject a =>
    refine ⟨h.1, ?_⟩
    rcases h.2 with bad | ⟨v, p, s, _, f⟩
    · exact Or.inl bad
    · exact Or.inr ⟨v, p, s, f⟩
  | close => exact h.elim

/- RFC text (verbatim):
RFC 8446 6.2:
   Whenever an implementation encounters a fatal error condition, it
   SHOULD send an appropriate fatal alert and MUST close the connection
   without sending or receiving any additional data.  In the rest of
   this specification, when the phrases "terminate the connection" and
   "abort the handshake" are used without a specific alert it means that
   the implementation SHOULD send the alert indicated by the
   descriptions below.  The phrases "terminate the connection with an X
   alert" and "abort the handshake with an X alert" mean that the
   implementation MUST send alert X if it sends any alert.  All alerts
   defined below in this section, as well as all unknown alerts, are
   universally considered fatal as of TLS 1.3 (see Section 6).  The
   implementation SHOULD provide a way to facilitate logging the sending
   and receiving of alerts.
-/
/-- §6.2 at the SHOULD level for a ClientHello. -/
def ServerReceivesClientHelloShould (ctx : ServerHelloCtx) (b : Bytes) :
    Outcome ClientHello → Prop :=
  ReceiveShould clientHelloG.Parses (ClientHelloFault ctx) b

/- RFC text (verbatim):
RFC 8446 6.2:
   Whenever an implementation encounters a fatal error condition, it
   SHOULD send an appropriate fatal alert and MUST close the connection
   without sending or receiving any additional data.  In the rest of
   this specification, when the phrases "terminate the connection" and
   "abort the handshake" are used without a specific alert it means that
   the implementation SHOULD send the alert indicated by the
   descriptions below.  The phrases "terminate the connection with an X
   alert" and "abort the handshake with an X alert" mean that the
   implementation MUST send alert X if it sends any alert.  All alerts
   defined below in this section, as well as all unknown alerts, are
   universally considered fatal as of TLS 1.3 (see Section 6).  The
   implementation SHOULD provide a way to facilitate logging the sending
   and receiving of alerts.
-/
/-- §6.2 at the SHOULD level for a server_hello message, with the version
check first as in `ClientReceivesServerHello`. -/
def ClientReceivesServerHelloShould (ctx : ClientHelloCtx) (b : Bytes) :
    Outcome ServerHello → Prop :=
  ReceiveShould serverHelloG.Parses
    (fun sh s a => HelloVersionFault ctx sh s a ∨
      ((∀ error, ¬ HelloVersionFault ctx sh .must error) ∧
        ((sh.IsRetry ∧ RetryFault ctx sh s a) ∨
         (¬ sh.IsRetry ∧ ServerHelloFault ctx sh s a)))) b

/- RFC text (verbatim):
RFC 8446 6.2:
   Whenever an implementation encounters a fatal error condition, it
   SHOULD send an appropriate fatal alert and MUST close the connection
   without sending or receiving any additional data.  In the rest of
   this specification, when the phrases "terminate the connection" and
   "abort the handshake" are used without a specific alert it means that
   the implementation SHOULD send the alert indicated by the
   descriptions below.  The phrases "terminate the connection with an X
   alert" and "abort the handshake with an X alert" mean that the
   implementation MUST send alert X if it sends any alert.  All alerts
   defined below in this section, as well as all unknown alerts, are
   universally considered fatal as of TLS 1.3 (see Section 6).  The
   implementation SHOULD provide a way to facilitate logging the sending
   and receiving of alerts.
-/
/-- §6.2 at the SHOULD level for EncryptedExtensions. -/
def ClientReceivesEncryptedExtensionsShould (ctx : ClientEeCtx) (b : Bytes) :
    Outcome (List Extension) → Prop :=
  ReceiveShould encryptedExtensionsG.Parses (EncryptedExtensionsFault ctx) b

/- RFC text (verbatim):
RFC 8446 6.2:
   Whenever an implementation encounters a fatal error condition, it
   SHOULD send an appropriate fatal alert and MUST close the connection
   without sending or receiving any additional data.  In the rest of
   this specification, when the phrases "terminate the connection" and
   "abort the handshake" are used without a specific alert it means that
   the implementation SHOULD send the alert indicated by the
   descriptions below.  The phrases "terminate the connection with an X
   alert" and "abort the handshake with an X alert" mean that the
   implementation MUST send alert X if it sends any alert.  All alerts
   defined below in this section, as well as all unknown alerts, are
   universally considered fatal as of TLS 1.3 (see Section 6).  The
   implementation SHOULD provide a way to facilitate logging the sending
   and receiving of alerts.
-/
/-- §6.2 at the SHOULD level for a CertificateRequest. The §4.6.2 MUST-send
rule of `ClientReceivesCertificateRequest` holds here because no outcome
closes without an alert. -/
def ClientReceivesCertificateRequestShould (ctx : ClientCrCtx) (b : Bytes) :
    Outcome CertificateRequest → Prop :=
  ReceiveShould certificateRequestG.Parses (CertificateRequestFault ctx) b

/- RFC text (verbatim):
RFC 8446 6.2:
   Whenever an implementation encounters a fatal error condition, it
   SHOULD send an appropriate fatal alert and MUST close the connection
   without sending or receiving any additional data.  In the rest of
   this specification, when the phrases "terminate the connection" and
   "abort the handshake" are used without a specific alert it means that
   the implementation SHOULD send the alert indicated by the
   descriptions below.  The phrases "terminate the connection with an X
   alert" and "abort the handshake with an X alert" mean that the
   implementation MUST send alert X if it sends any alert.  All alerts
   defined below in this section, as well as all unknown alerts, are
   universally considered fatal as of TLS 1.3 (see Section 6).  The
   implementation SHOULD provide a way to facilitate logging the sending
   and receiving of alerts.

RFC 8446 4.4.2.4:
   Any endpoint receiving any certificate which it would need to
   validate using any signature algorithm using an MD5 hash MUST abort
   the handshake with a "bad_certificate" alert.  SHA-1 is deprecated,
   and it is RECOMMENDED that any endpoint receiving any certificate
   which it would need to validate using any signature algorithm using a
   SHA-1 hash abort the handshake with a "bad_certificate" alert.  For
   clarity, this means that endpoints can accept these algorithms for
   certificates that are self-signed or are trust anchors.
-/
/-- §6.2 and §4.4.2.4 at the SHOULD level for a Certificate: a chain that
needs SHA-1 is rejected (`CertificateFault.sha1`). -/
def ReceivesCertificateShould (ctx : CertificateCtx) (b : Bytes) :
    Outcome Certificate → Prop :=
  ReceiveShould certificateG.Parses (CertificateFault ctx) b

/- RFC text (verbatim):
RFC 8446 6.2:
   Whenever an implementation encounters a fatal error condition, it
   SHOULD send an appropriate fatal alert and MUST close the connection
   without sending or receiving any additional data.  In the rest of
   this specification, when the phrases "terminate the connection" and
   "abort the handshake" are used without a specific alert it means that
   the implementation SHOULD send the alert indicated by the
   descriptions below.  The phrases "terminate the connection with an X
   alert" and "abort the handshake with an X alert" mean that the
   implementation MUST send alert X if it sends any alert.  All alerts
   defined below in this section, as well as all unknown alerts, are
   universally considered fatal as of TLS 1.3 (see Section 6).  The
   implementation SHOULD provide a way to facilitate logging the sending
   and receiving of alerts.
-/
/-- §6.2 at the SHOULD level for a CertificateVerify. -/
def ReceivesCertificateVerifyShould (ctx : CertificateVerifyCtx) (b : Bytes) :
    Outcome CertificateVerify → Prop :=
  ReceiveShould certificateVerifyG.Parses (CertificateVerifyFault ctx) b

/- RFC text (verbatim):
RFC 8446 6.2:
   Whenever an implementation encounters a fatal error condition, it
   SHOULD send an appropriate fatal alert and MUST close the connection
   without sending or receiving any additional data.  In the rest of
   this specification, when the phrases "terminate the connection" and
   "abort the handshake" are used without a specific alert it means that
   the implementation SHOULD send the alert indicated by the
   descriptions below.  The phrases "terminate the connection with an X
   alert" and "abort the handshake with an X alert" mean that the
   implementation MUST send alert X if it sends any alert.  All alerts
   defined below in this section, as well as all unknown alerts, are
   universally considered fatal as of TLS 1.3 (see Section 6).  The
   implementation SHOULD provide a way to facilitate logging the sending
   and receiving of alerts.
-/
/-- §6.2 at the SHOULD level for a Finished. -/
def ReceivesFinishedShould (ctx : FinishedCtx) (b : Bytes) : Outcome Bytes → Prop :=
  ReceiveShould (finishedG ctx.alg).Parses (FinishedFault ctx) b

/- RFC text (verbatim):
RFC 8446 6.2:
   Whenever an implementation encounters a fatal error condition, it
   SHOULD send an appropriate fatal alert and MUST close the connection
   without sending or receiving any additional data.  In the rest of
   this specification, when the phrases "terminate the connection" and
   "abort the handshake" are used without a specific alert it means that
   the implementation SHOULD send the alert indicated by the
   descriptions below.  The phrases "terminate the connection with an X
   alert" and "abort the handshake with an X alert" mean that the
   implementation MUST send alert X if it sends any alert.  All alerts
   defined below in this section, as well as all unknown alerts, are
   universally considered fatal as of TLS 1.3 (see Section 6).  The
   implementation SHOULD provide a way to facilitate logging the sending
   and receiving of alerts.
-/
/-- §6.2 at the SHOULD level for a NewSessionTicket. -/
def ClientReceivesNewSessionTicketShould (recog : Recognition) (b : Bytes) :
    Outcome NewSessionTicket → Prop :=
  ReceiveShould newSessionTicketG.Parses (NewSessionTicketFault recog) b

/- RFC text (verbatim):
RFC 8446 6.2:
   Whenever an implementation encounters a fatal error condition, it
   SHOULD send an appropriate fatal alert and MUST close the connection
   without sending or receiving any additional data.  In the rest of
   this specification, when the phrases "terminate the connection" and
   "abort the handshake" are used without a specific alert it means that
   the implementation SHOULD send the alert indicated by the
   descriptions below.  The phrases "terminate the connection with an X
   alert" and "abort the handshake with an X alert" mean that the
   implementation MUST send alert X if it sends any alert.  All alerts
   defined below in this section, as well as all unknown alerts, are
   universally considered fatal as of TLS 1.3 (see Section 6).  The
   implementation SHOULD provide a way to facilitate logging the sending
   and receiving of alerts.
-/
/-- §6.2 at the SHOULD level for a KeyUpdate. -/
def ReceivesKeyUpdateShould (b : Bytes) : Outcome UInt8 → Prop :=
  ReceiveShould keyUpdateG.Parses KeyUpdateFault b

/- RFC text (verbatim):
RFC 8446 6.2:
   Whenever an implementation encounters a fatal error condition, it
   SHOULD send an appropriate fatal alert and MUST close the connection
   without sending or receiving any additional data.  In the rest of
   this specification, when the phrases "terminate the connection" and
   "abort the handshake" are used without a specific alert it means that
   the implementation SHOULD send the alert indicated by the
   descriptions below.  The phrases "terminate the connection with an X
   alert" and "abort the handshake with an X alert" mean that the
   implementation MUST send alert X if it sends any alert.  All alerts
   defined below in this section, as well as all unknown alerts, are
   universally considered fatal as of TLS 1.3 (see Section 6).  The
   implementation SHOULD provide a way to facilitate logging the sending
   and receiving of alerts.
-/
/-- §6.2 at the SHOULD level for an EndOfEarlyData. -/
def ReceivesEndOfEarlyDataShould (b : Bytes) : Outcome Unit → Prop :=
  ReceiveShould endOfEarlyDataG.Parses (fun _ _ _ => False) b

/- RFC text (verbatim):
RFC 8446 6.2:
   Whenever an implementation encounters a fatal error condition, it
   SHOULD send an appropriate fatal alert and MUST close the connection
   without sending or receiving any additional data.  In the rest of
   this specification, when the phrases "terminate the connection" and
   "abort the handshake" are used without a specific alert it means that
   the implementation SHOULD send the alert indicated by the
   descriptions below.  The phrases "terminate the connection with an X
   alert" and "abort the handshake with an X alert" mean that the
   implementation MUST send alert X if it sends any alert.  All alerts
   defined below in this section, as well as all unknown alerts, are
   universally considered fatal as of TLS 1.3 (see Section 6).  The
   implementation SHOULD provide a way to facilitate logging the sending
   and receiving of alerts.
-/
/-- §4.1–§4.6 with §6.2: the receivers of `HandshakeReceiver.receives` at
the SHOULD level. -/
def HandshakeReceiver.receivesShould (receiver : HandshakeReceiver) (bytes : Bytes) :
    Outcome Body → Prop :=
  match receiver with
  | .clientHello ctx => LiftOutcome .clientHello (ServerReceivesClientHelloShould ctx bytes)
  | .serverHello ctx => LiftOutcome .serverHello (ClientReceivesServerHelloShould ctx bytes)
  | .encryptedExtensions ctx =>
    LiftOutcome .encryptedExtensions (ClientReceivesEncryptedExtensionsShould ctx bytes)
  | .certificateRequest ctx =>
    LiftOutcome .certificateRequest (ClientReceivesCertificateRequestShould ctx bytes)
  | .certificate ctx => LiftOutcome .certificate (ReceivesCertificateShould ctx bytes)
  | .certificateVerify ctx =>
    LiftOutcome .certificateVerify (ReceivesCertificateVerifyShould ctx bytes)
  | .finished ctx => LiftOutcome .finished (ReceivesFinishedShould ctx bytes)
  | .newSessionTicket recog =>
    LiftOutcome .newSessionTicket (ClientReceivesNewSessionTicketShould recog bytes)
  | .endOfEarlyData => LiftOutcome (fun _ => .endOfEarlyData) (ReceivesEndOfEarlyDataShould bytes)
  | .keyUpdate => LiftOutcome .keyUpdate (ReceivesKeyUpdateShould bytes)

/- RFC text (verbatim):
RFC 8446 6.2:
   Whenever an implementation encounters a fatal error condition, it
   SHOULD send an appropriate fatal alert and MUST close the connection
   without sending or receiving any additional data.  In the rest of
   this specification, when the phrases "terminate the connection" and
   "abort the handshake" are used without a specific alert it means that
   the implementation SHOULD send the alert indicated by the
   descriptions below.  The phrases "terminate the connection with an X
   alert" and "abort the handshake with an X alert" mean that the
   implementation MUST send alert X if it sends any alert.  All alerts
   defined below in this section, as well as all unknown alerts, are
   universally considered fatal as of TLS 1.3 (see Section 6).  The
   implementation SHOULD provide a way to facilitate logging the sending
   and receiving of alerts.
-/
/-- `ReceiveBoundHandshake` at the SHOULD level: the same fixed dispatch
and connection-bound contexts, with the receivers at the SHOULD level, no
`shouldNot` alert, and no closing without an alert. -/
def ReceiveBoundHandshakeShould (env : HandshakeEnvironment) (history : List HandshakeEvent)
    (fromServer : Bool) (m : Handshake) : Outcome Body → Prop
  | .accept b => ∃ receiver : HandshakeReceiver, receiver.msgType = m.msgType ∧
      receiver.Bound env history fromServer ∧
      (∃ s next, HandshakeHistory history s ∧ s.Next ⟨fromServer, b⟩ next) ∧
      (∀ ctx c, receiver = .certificate ctx → b = .certificate c →
        ctx.chain = env.chainResult ctx.certificateType c) ∧
      ReceiveHandshake (HistoryExpects history fromServer)
        (fun _ bytes => receiver.receivesShould bytes) m (.accept b)
  | .reject a => Alert.IsError a ∧
      (RequiredPostAuthAlert history fromServer m → a = Alert.unexpectedMessage) ∧
      ((∃ s, s ≠ .shouldNot ∧ HeaderFault (HistoryExpects history fromServer) m.msgType s a) ∨
        ∃ receiver : HandshakeReceiver, receiver.msgType = m.msgType ∧
          receiver.Bound env history fromServer ∧
          (∀ ctx c, receiver = .certificate ctx → certificateG.Parses m.body c →
            ctx.chain = env.chainResult ctx.certificateType c) ∧
          receiver.receivesShould m.body (.reject a))
  | .close => False

/- No RFC rule: a lifted outcome keeps an implication between relations. -/
theorem liftOutcome_mono {α : Type} {wrap : α → Body} {R S : Outcome α → Prop}
    (h : ∀ o, R o → S o) {o : Outcome Body} (r : LiftOutcome wrap R o) : LiftOutcome wrap S o := by
  cases o with
  | accept b =>
    obtain ⟨v, e, rv⟩ := r
    exact ⟨v, e, h _ rv⟩
  | reject a => exact h _ r
  | close => exact h _ r

/- No RFC rule: each receiver's SHOULD conformance includes its MUST
conformance. -/
theorem HandshakeReceiver.receivesShould_receives (receiver : HandshakeReceiver) (bytes : Bytes)
    (o : Outcome Body) (h : receiver.receivesShould bytes o) : receiver.receives bytes o := by
  cases receiver <;>
    dsimp only [HandshakeReceiver.receivesShould, HandshakeReceiver.receives] at h ⊢
  case certificateRequest ctx =>
    refine liftOutcome_mono ?_ h
    intro o' r
    exact ⟨receiveShould_receive r, fun closed => by
      subst closed
      exact (r : False).elim⟩
  case clientHello ctx =>
    refine liftOutcome_mono ?_ h
    intro o' r
    exact ⟨receiveShould_receive r, fun closed => by
      subst closed
      exact (r : False).elim⟩
  case encryptedExtensions ctx =>
    refine liftOutcome_mono ?_ h
    intro o' r
    exact ⟨receiveShould_receive r, fun closed => by
      subst closed
      exact (r : False).elim⟩
  all_goals
    refine liftOutcome_mono ?_ h
    intro _ r
    exact receiveShould_receive r

/- No RFC rule: SHOULD conformance of a handshake message includes its
MUST conformance. -/
theorem receiveBoundHandshakeShould_receiveBoundHandshake {env : HandshakeEnvironment}
    {history : List HandshakeEvent} {fromServer : Bool} {m : Handshake} {o : Outcome Body}
    (h : ReceiveBoundHandshakeShould env history fromServer m o) :
    ReceiveBoundHandshake env history fromServer m o := by
  cases o with
  | accept b =>
    obtain ⟨receiver, ty, bound, next, chain, syn, parses, expects, known, body⟩ := h
    exact ⟨receiver, ty, bound, next, chain, syn, parses, expects, known,
      receiver.receivesShould_receives _ _ body⟩
  | reject a =>
    obtain ⟨err, post, header | ⟨receiver, ty, bound, chain, body⟩⟩ := h
    · obtain ⟨s, _, fault⟩ := header
      exact ⟨err, post, Or.inl ⟨s, fault⟩⟩
    · exact ⟨err, post, Or.inr ⟨receiver, ty, bound, chain,
        receiver.receivesShould_receives _ _ body⟩⟩
  | close => exact (h : False).elim

/- RFC text (verbatim):
RFC 8446 6.2:
   Whenever an implementation encounters a fatal error condition, it
   SHOULD send an appropriate fatal alert and MUST close the connection
   without sending or receiving any additional data.  In the rest of
   this specification, when the phrases "terminate the connection" and
   "abort the handshake" are used without a specific alert it means that
   the implementation SHOULD send the alert indicated by the
   descriptions below.  The phrases "terminate the connection with an X
   alert" and "abort the handshake with an X alert" mean that the
   implementation MUST send alert X if it sends any alert.  All alerts
   defined below in this section, as well as all unknown alerts, are
   universally considered fatal as of TLS 1.3 (see Section 6).  The
   implementation SHOULD provide a way to facilitate logging the sending
   and receiving of alerts.
-/
/-- `ReceiveRecord` at the SHOULD level: no record is delivered or dropped
when a `should` rule fires, no rejection uses a `shouldNot` alert, and no
record closes the connection without an alert. -/
def ReceiveRecordShould (ctx : RecordCtx) (rc : ReadCrypto) (b : Bytes) : RecordOutcome → Prop
  | .close => False
  | .reject a =>
    Alert.IsError a ∧ if ctx.readProtected then
      ((¬ ∃ r, tlsCiphertextG.Parses b r) ∧ a = Alert.decodeError) ∨
      (∃ r, tlsCiphertextG.Parses b r ∧ ∃ s, s ≠ .shouldNot ∧ ProtectedRecordFault ctx rc r s a)
    else
      ((¬ ∃ r, tlsPlaintextG.Parses b r) ∧ a = Alert.decodeError) ∨
      (∃ r, tlsPlaintextG.Parses b r ∧ ∃ s, s ≠ .shouldNot ∧ PlainRecordFault ctx r s a)
  | o => ReceiveRecord ctx rc b o ∧
    (if ctx.readProtected then
      ∀ r a, tlsCiphertextG.Parses b r → ¬ ProtectedRecordFault ctx rc r .should a
    else ∀ r a, tlsPlaintextG.Parses b r → ¬ PlainRecordFault ctx r .should a)

/-! ## Inputs the SHOULD rules refer to -/

/- No RFC rule: facts the SHOULD rules refer to that no TLS message carries; each field has its RFC text -/
/-- Facts a SHOULD rule refers to that the TLS messages do not carry. -/
structure ShouldInputs where
  /- RFC text (verbatim):
RFC 8446 4.4.2.2:
   -  The "server_name" [RFC6066] and "certificate_authorities"
      extensions are used to guide certificate selection.  As servers
      MAY require the presence of the "server_name" extension, clients
      SHOULD send this extension, when applicable.

RFC 6066 3:
   It is RECOMMENDED that clients include an extension of type
   "server_name" in the client hello whenever they locate a server by a
   supported name type.
  -/
  /-- The DNS host name by which the client located the server, if any. -/
  locatedBy : Option Bytes
  /- RFC text (verbatim):
RFC 6066 3:
   If an application negotiates a server name using an application
   protocol and then upgrades to TLS, and if a server_name extension is
   sent, then the extension SHOULD contain the same name that was
   negotiated in the application protocol.  If the server_name is
   established in the TLS session handshake, the client SHOULD NOT
   attempt to request a different server name at the application layer.
  -/
  /-- A server name the application negotiated before upgrading to TLS. -/
  applicationName : Option Bytes
  /- RFC text (verbatim):
RFC 8446 4.2.11:
   In TLS versions prior to TLS 1.3, the Server Name Identification
   (SNI) value was intended to be associated with the session (Section 3
   of [RFC6066]), with the server being required to enforce that the SNI
   value associated with the session matches the one specified in the
   resumption handshake.  However, in reality the implementations were
   not consistent on which of two supplied SNI values they would use,
   leading to the consistency requirement being de facto enforced by the
   clients.  In TLS 1.3, the SNI value is always explicitly specified in
   the resumption handshake, and there is no need for the server to
   associate an SNI value with the ticket.  Clients, however, SHOULD
   store the SNI with the PSK to fulfill the requirements of
   Section 4.6.1.

RFC 8446 4.6.1:
   Clients MUST only resume if the new SNI value is valid for the server
   certificate presented in the original session and SHOULD only resume
   if the SNI value matches the one used in the original session.  The
   latter is a performance optimization: normally, there is no reason to
   expect that different servers covered by a single certificate would
   be able to accept each other's tickets; hence, attempting resumption
   in that case would waste a single-use ticket.  If such an indication
   is provided (externally or by any other means), clients MAY resume
   with a different SNI value.
  -/
  /-- The SNI stored with the PSK offered at each identity index (the host
  name of the original connection, `none` inside when it sent none); the
  outer `none` when the client stored none. -/
  storedSni : Nat → Option (Option Bytes)
  /- RFC text (verbatim):
RFC 8446 4.6.1:
   Clients MUST only resume if the new SNI value is valid for the server
   certificate presented in the original session and SHOULD only resume
   if the SNI value matches the one used in the original session.  The
   latter is a performance optimization: normally, there is no reason to
   expect that different servers covered by a single certificate would
   be able to accept each other's tickets; hence, attempting resumption
   in that case would waste a single-use ticket.  If such an indication
   is provided (externally or by any other means), clients MAY resume
   with a different SNI value.
  -/
  /-- An indication, "externally or by any other means", that the PSK at
  this index may resume with a different SNI value. -/
  otherSniIndicated : Nat → Bool
  /- RFC text (verbatim):
RFC 6962 3.3.1:
   Clients that support the extension SHOULD send a ClientHello
   extension with the appropriate type and empty "extension_data".
  -/
  /-- The client supports the signed_certificate_timestamp extension. -/
  supportsSct : Bool
  /- RFC text (verbatim):
RFC 8446 4.2.7:
   As of TLS 1.3, servers are permitted to send the "supported_groups"
   extension to the client.  Clients MUST NOT act upon any information
   found in "supported_groups" prior to successful completion of the
   handshake but MAY use the information learned from a successfully
   completed handshake to change what groups they use in their
   "key_share" extension in subsequent connections.  If the server has a
   group it prefers to the ones in the "key_share" extension but is
   still willing to accept the ClientHello, it SHOULD send
   "supported_groups" to update the client's view of its preferences;
   this extension SHOULD contain all groups the server supports,
   regardless of whether they are currently supported by the client.
  -/
  /-- The server's group preference: `prefers g h` when it prefers `g` to
  `h`. -/
  prefers : UInt16 → UInt16 → Prop
  /- RFC text (verbatim):
RFC 8446 4.1.4:
   The server's extensions MUST contain "supported_versions".
   Additionally, it SHOULD contain the minimal set of extensions
   necessary for the client to generate a correct ClientHello pair.  As
   with the ServerHello, a HelloRetryRequest MUST NOT contain any
   extensions that were not first offered by the client in its
   ClientHello, with the exception of optionally the "cookie" (see
   Section 4.2.2) extension.
  -/
  /-- The server needs the client to return a cookie to complete the retry. -/
  needsCookie : Bool
  /- RFC text (verbatim):
RFC 8446 4.2.11:
   Implementor's note: When session resumption is the primary use case
   of PSKs, the most straightforward way to implement the PSK/cipher
   suite matching requirements is to negotiate the cipher suite first
   and then exclude any incompatible PSKs.  Any unknown PSKs (e.g., ones
   not in the PSK database or encrypted with an unknown key) SHOULD
   simply be ignored.  If no acceptable PSKs are found, the server
   SHOULD perform a non-PSK handshake if possible.  If backward
   compatibility is important, client-provided, externally established
   PSKs SHOULD influence cipher suite selection.
  -/
  /-- Backward compatibility is important to the server. -/
  compatImportant : Bool
  /- RFC text (verbatim):
RFC 8446 4.2.9:
   A client MUST provide a "psk_key_exchange_modes" extension if it
   offers a "pre_shared_key" extension.  If clients offer
   "pre_shared_key" without a "psk_key_exchange_modes" extension,
   servers MUST abort the handshake.  Servers MUST NOT select a key
   exchange mode that is not listed by the client.  This extension also
   restricts the modes for use with PSK resumption.  Servers SHOULD NOT
   send NewSessionTicket with tickets that are not compatible with the
   advertised modes; however, if a server does so, the impact will just
   be that the client's attempts at resumption fail.
  -/
  /-- The PSK key exchange modes the server can resume each ticket with. -/
  ticketModes : NewSessionTicket → List UInt8
  /- RFC text (verbatim):
RFC 8446 4.6.1:
   Note that in principle it is possible to continue issuing new tickets
   which indefinitely extend the lifetime of the keying material
   originally derived from an initial non-PSK handshake (which was most
   likely tied to the peer's certificate).  It is RECOMMENDED that
   implementations place limits on the total lifetime of such keying
   material; these limits should take into account the lifetime of the
   peer's certificate, the likelihood of intervening revocation, and the
   time since the peer's online CertificateVerify signature.
  -/
  /-- The server's limit, in seconds, on the total lifetime of keying
  material first derived from a non-PSK handshake. -/
  lifetimeLimitSec : Nat
  /- RFC text (verbatim):
RFC 8446 4.6.1:
   Note that in principle it is possible to continue issuing new tickets
   which indefinitely extend the lifetime of the keying material
   originally derived from an initial non-PSK handshake (which was most
   likely tied to the peer's certificate).  It is RECOMMENDED that
   implementations place limits on the total lifetime of such keying
   material; these limits should take into account the lifetime of the
   peer's certificate, the likelihood of intervening revocation, and the
   time since the peer's online CertificateVerify signature.
  -/
  /-- The age, in seconds, of the keying material a ticket extends when the
  ticket is issued (time since its original non-PSK handshake). -/
  materialAgeSec : NewSessionTicket → Nat
  /- RFC text (verbatim):
RFC 8446 8.2:
   When implementations are freshly started, they SHOULD reject 0-RTT as
   long as any portion of their recording window overlaps the startup
   time.  Otherwise, they run the risk of accepting replays which were
   originally sent during that period.
  -/
  /-- The server's startup time, in milliseconds on its clock. -/
  startupMs : Nat
  /- RFC text (verbatim):
RFC 8446 8.2:
   When implementations are freshly started, they SHOULD reject 0-RTT as
   long as any portion of their recording window overlaps the startup
   time.  Otherwise, they run the risk of accepting replays which were
   originally sent during that period.
  -/
  /-- The server's ClientHello recording window, as the first and last
  millisecond it covers, at each time on its clock. -/
  recordingWindow : Nat → Nat × Nat
  /- RFC text (verbatim):
RFC 6066 8:
   Servers that receive a client hello containing the "status_request"
   extension MAY return a suitable certificate status response to the
   client along with their certificate.  If OCSP is requested, they
   SHOULD use the information contained in the extension when selecting
   an OCSP responder and SHOULD include request_extensions in the OCSP
   request.
  -/
  /-- The OCSP request the server made to obtain the status it staples: the
  ResponderID of the responder it asked and the extensions of its request. -/
  ocspFetch : Option (Bytes × List X509Spec.Extension)
  /- RFC text (verbatim):
RFC 8446 4.4.2:
   extensions:  A set of extension values for the CertificateEntry.  The
      "Extension" format is defined in Section 4.2.  Valid extensions
      for server certificates at present include the OCSP Status
      extension [RFC6066] and the SignedCertificateTimestamp extension
      [RFC6962]; future extensions may be defined for this message as
      well.  Extensions in the Certificate message from the server MUST
      correspond to ones from the ClientHello message.  Extensions in
      the Certificate message from the client MUST correspond to
      extensions in the CertificateRequest message from the server.  If
      an extension applies to the entire chain, it SHOULD be included in
      the first CertificateEntry.
  -/
  /-- The CertificateEntry extension types that apply to an entire chain. -/
  appliesToChain : UInt16 → Prop
  /- RFC text (verbatim):
RFC 5280 6.1:
      (a)  for all x in {1, ..., n-1}, the subject of certificate x is
           the issuer of certificate x+1;
  -/
  /-- Distinguished-name matching (RFC 5280 section 7.1). -/
  nameMatching : X509Spec.NameMatching
  /- RFC text (verbatim):
RFC 5280 6.1.3:
         (1)  The signature on the certificate can be verified using
              working_public_key_algorithm, the working_public_key, and
              the working_public_key_parameters.
  -/
  /-- Certificate signature verification: algorithm, issuer key, signed
  bytes, signature. -/
  verify : X509Spec.AlgorithmIdentifier → X509Spec.SubjectPublicKeyInfo → Bytes → List Bool → Prop
  /- RFC text (verbatim):
RFC 8446 5.5:
   There are cryptographic limits on the amount of plaintext which can
   be safely encrypted under a given set of keys.  [AEAD-LIMITS]
   provides an analysis of these limits under the assumption that the
   underlying primitive (AES or ChaCha20) has no weaknesses.
   Implementations SHOULD do a key update as described in Section 4.6.3
   prior to reaching these limits.
  -/
  /-- The cipher suite each traffic key was derived for. -/
  keySuite : TrafficKey → UInt16
  /- RFC text (verbatim):
RFC 8446 Appendix C.4:
   Clients SHOULD NOT reuse a ticket for multiple connections.  Reuse of
   a ticket allows passive observers to correlate different connections.
   Servers that issue tickets SHOULD offer at least as many tickets as
   the number of connections that a client might use; for example, a web
   browser using HTTP/1.1 [RFC7230] might open six connections to a
   server.  Servers SHOULD issue new tickets with every connection.
   This ensures that clients are always able to use a new ticket when
   creating a new connection.
  -/
  /-- The number of connections the server expects a client might use. -/
  ticketsExpected : Nat
  /- RFC text (verbatim):
RFC 8446 7.2:
   Once client_/server_application_traffic_secret_N+1 and its associated
   traffic keys have been computed, implementations SHOULD delete
   client_/server_application_traffic_secret_N and its associated
   traffic keys.
  -/
  /-- The application traffic secret of each direction (`true`: the
  server's) and generation, with its traffic keys. -/
  applicationMaterial : Bool → Nat → List Bytes

/-! ## ClientHello -/

/- RFC text (verbatim):
RFC 8446 2.2:
   As the server is authenticating via a PSK, it does not send a
   Certificate or a CertificateVerify message.  When a client offers
   resumption via a PSK, it SHOULD also supply a "key_share" extension
   to the server to allow the server to decline resumption and fall back
   to a full handshake, if needed.  The server responds with a
   "pre_shared_key" extension to negotiate the use of PSK key
   establishment and can (as shown here) respond with a "key_share"
   extension to do (EC)DHE key establishment, thus providing forward
   secrecy.
-/
/-- §2.2: a ClientHello offering resumption (a ticket PSK) has "key_share". -/
def ResumptionKeyShareShould (pol : ClientPolicy) (ch : ClientHello) : Prop :=
  ∀ o, OfferedPsksOf ch o →
    (∃ (i : Nat), ∃ t age suite alpn cert, pol.pskOrigins[i]? = some (.ticket t age suite alpn cert)) →
    HasExt ch.exts ExtType.keyShare

/- RFC text (verbatim):
RFC 8446 4.1.2:
   legacy_session_id:  Versions of TLS before TLS 1.3 supported a
      "session resumption" feature which has been merged with pre-shared
      keys in this version (see Section 2.2).  A client which has a
      cached session ID set by a pre-TLS 1.3 server SHOULD set this
      field to that value.  In compatibility mode (see Appendix D.4),
      this field MUST be non-empty, so a client not offering a
      pre-TLS 1.3 session MUST generate a new 32-byte value.  This value
      need not be random but SHOULD be unpredictable to avoid
      implementations fixating on a specific value (also known as
      ossification).  Otherwise, it MUST be set as a zero-length vector
      (i.e., a zero-valued single byte length field).
-/
/-- §4.1.2: a cached pre-TLS 1.3 session ID is the legacy_session_id. -/
def CachedSessionIdShould (pol : ClientPolicy) (ch : ClientHello) : Prop :=
  ∀ sessionId, pol.cachedSessionId = some sessionId → ch.legacySessionId = sessionId

/- RFC text (verbatim):
RFC 8446 4.1.2:
   cipher_suites:  A list of the symmetric cipher options supported by
      the client, specifically the record protection algorithm
      (including secret key length) and a hash to be used with HKDF, in
      descending order of client preference.  Values are defined in
      Appendix B.4.  If the list contains cipher suites that the server
      does not recognize, support, or wish to use, the server MUST
      ignore those cipher suites and process the remaining ones as
      usual.  If the client is attempting a PSK key establishment, it
      SHOULD advertise at least one cipher suite indicating a Hash
      associated with the PSK.
-/
/-- §4.1.2: for each offered PSK, a suite whose hash is the PSK's. -/
def PskSuiteShould (pol : ClientPolicy) (ch : ClientHello) : Prop :=
  ∀ o, OfferedPsksOf ch o → ∀ (k : Nat) p, k < o.identities.length → pol.psks[k]? = some p →
    ∃ s ∈ ch.cipherSuites, suiteHash s = some p.1

/- No RFC rule: an identity the client holds as an external PSK. -/
def ExternalIdentity (pol : ClientPolicy) (identity : Bytes) : Prop :=
  ∃ h suite alpn allowed, PskOrigin.external identity h suite alpn allowed ∈ pol.pskOrigins

/- RFC text (verbatim):
RFC 8446 4.2.11:
   obfuscated_ticket_age:  An obfuscated version of the age of the key.
      Section 4.2.11.1 describes how to form this value for identities
      established via the NewSessionTicket message.  For identities
      established externally, an obfuscated_ticket_age of 0 SHOULD be
      used, and servers MUST ignore the value.
-/
/-- §4.2.11: an external PSK's obfuscated_ticket_age is 0. -/
def ExternalPskAgeShould (pol : ClientPolicy) (ch : ClientHello) : Prop :=
  ∀ o, OfferedPsksOf ch o → ∀ i ∈ o.identities, ExternalIdentity pol i.identity →
    i.obfuscatedTicketAge = 0

/- RFC text (verbatim):
RFC 8446 4.4.2.2:
   -  The "server_name" [RFC6066] and "certificate_authorities"
      extensions are used to guide certificate selection.  As servers
      MAY require the presence of the "server_name" extension, clients
      SHOULD send this extension, when applicable.

RFC 6066 3:
   It is RECOMMENDED that clients include an extension of type
   "server_name" in the client hello whenever they locate a server by a
   supported name type.
-/
/-- §4.4.2.2, RFC 6066 section 3: a client that located the server by a
host name sends it in "server_name". -/
def ServerNameSentShould (locatedBy : Option Bytes) (ch : ClientHello) : Prop :=
  ∀ host, locatedBy = some host → ch.ServerName (some host)

/- RFC text (verbatim):
RFC 6066 3:
   If an application negotiates a server name using an application
   protocol and then upgrades to TLS, and if a server_name extension is
   sent, then the extension SHOULD contain the same name that was
   negotiated in the application protocol.  If the server_name is
   established in the TLS session handshake, the client SHOULD NOT
   attempt to request a different server name at the application layer.
-/
/-- RFC 6066 section 3: a "server_name" sent after an application protocol
negotiated a name carries that name. -/
def ApplicationNameShould (applicationName : Option Bytes) (ch : ClientHello) : Prop :=
  ∀ host, applicationName = some host → HasExt ch.exts ExtType.serverName →
    ch.ServerName (some host)

/- RFC text (verbatim):
RFC 8446 4.2.11:
   In TLS versions prior to TLS 1.3, the Server Name Identification
   (SNI) value was intended to be associated with the session (Section 3
   of [RFC6066]), with the server being required to enforce that the SNI
   value associated with the session matches the one specified in the
   resumption handshake.  However, in reality the implementations were
   not consistent on which of two supplied SNI values they would use,
   leading to the consistency requirement being de facto enforced by the
   clients.  In TLS 1.3, the SNI value is always explicitly specified in
   the resumption handshake, and there is no need for the server to
   associate an SNI value with the ticket.  Clients, however, SHOULD
   store the SNI with the PSK to fulfill the requirements of
   Section 4.6.1.
-/
/-- §4.2.11: the client stored the SNI with every ticket PSK it offers. -/
def SniStoredShould (pol : ClientPolicy) (storedSni : Nat → Option (Option Bytes)) : Prop :=
  ∀ (i : Nat) t age suite alpn cert, pol.pskOrigins[i]? = some (.ticket t age suite alpn cert) →
    storedSni i ≠ none

/- RFC text (verbatim):
RFC 8446 4.6.1:
   Clients MUST only resume if the new SNI value is valid for the server
   certificate presented in the original session and SHOULD only resume
   if the SNI value matches the one used in the original session.  The
   latter is a performance optimization: normally, there is no reason to
   expect that different servers covered by a single certificate would
   be able to accept each other's tickets; hence, attempting resumption
   in that case would waste a single-use ticket.  If such an indication
   is provided (externally or by any other means), clients MAY resume
   with a different SNI value.
-/
/-- §4.6.1: a ticket is offered only with the SNI of its original session,
unless an indication allows another. -/
def ResumeSameSniShould (pol : ClientPolicy) (storedSni : Nat → Option (Option Bytes))
    (otherSniIndicated : Nat → Bool) (ch : ClientHello) : Prop :=
  ∀ o, OfferedPsksOf ch o → ∀ (i : Nat) t age suite alpn cert original,
    pol.pskOrigins[i]? = some (.ticket t age suite alpn cert) →
    storedSni i = some original → otherSniIndicated i = false →
    ch.ServerName original

/- RFC text (verbatim):
RFC 6962 3.3.1:
   Clients that support the extension SHOULD send a ClientHello
   extension with the appropriate type and empty "extension_data".

RFC 6962 3.3.1:
   Session resumption uses the original session information: clients
   SHOULD include the extension type in the ClientHello, but if the
   session is resumed, the server is not expected to process it or
   include the extension in the ServerHello.
-/
/-- RFC 6962 section 3.3.1: a client supporting SCTs sends the extension
with empty extension_data, in every ClientHello including resumption. -/
def SctRequestShould (supportsSct : Bool) (ch : ClientHello) : Prop :=
  supportsSct = true →
    ∃ e ∈ ch.exts, e.etype = ExtType.signedCertificateTimestamp ∧ e.data = []

/- RFC text (verbatim):
RFC 8446 4.1.2:
   legacy_session_id:  Versions of TLS before TLS 1.3 supported a
      "session resumption" feature which has been merged with pre-shared
      keys in this version (see Section 2.2).  A client which has a
      cached session ID set by a pre-TLS 1.3 server SHOULD set this
      field to that value.  In compatibility mode (see Appendix D.4),
      this field MUST be non-empty, so a client not offering a
      pre-TLS 1.3 session MUST generate a new 32-byte value.  This value
      need not be random but SHOULD be unpredictable to avoid
      implementations fixating on a specific value (also known as
      ossification).  Otherwise, it MUST be set as a zero-length vector
      (i.e., a zero-valued single byte length field).

RFC 8446 4.1.2:
   cipher_suites:  A list of the symmetric cipher options supported by
      the client, specifically the record protection algorithm
      (including secret key length) and a hash to be used with HKDF, in
      descending order of client preference.  Values are defined in
      Appendix B.4.  If the list contains cipher suites that the server
      does not recognize, support, or wish to use, the server MUST
      ignore those cipher suites and process the remaining ones as
      usual.  If the client is attempting a PSK key establishment, it
      SHOULD advertise at least one cipher suite indicating a Hash
      associated with the PSK.
-/
/-- The SHOULD rules on a first ClientHello. -/
def ClientHelloShould (pol : ClientPolicy) (inp : ShouldInputs) (ch : ClientHello) : Prop :=
  ResumptionKeyShareShould pol ch ∧ CachedSessionIdShould pol ch ∧ PskSuiteShould pol ch ∧
  ExternalPskAgeShould pol ch ∧ ServerNameSentShould inp.locatedBy ch ∧
  ApplicationNameShould inp.applicationName ch ∧ SniStoredShould pol inp.storedSni ∧
  ResumeSameSniShould pol inp.storedSni inp.otherSniIndicated ch ∧
  SctRequestShould inp.supportsSct ch

/- RFC text (verbatim):
RFC 8446 4.1.4:
   In addition, in its updated ClientHello, the client SHOULD NOT offer
   any pre-shared keys associated with a hash other than that of the
   selected cipher suite.  This allows the client to avoid having to
   compute partial hash transcripts for multiple hashes in the second
   ClientHello.
-/
/-- §4.1.4: every PSK in the second ClientHello has the hash of the
HelloRetryRequest's cipher suite. -/
def RetryPskHashShould (pol : ClientPolicy) (hrr : ServerHello) (ch2 : ClientHello) : Prop :=
  ∀ o, OfferedPsksOf ch2 o → ∀ i ∈ o.identities, ∀ (k : Nat) origin p,
    pol.pskOrigins[k]? = some origin → origin.identity = i.identity → pol.psks[k]? = some p →
    suiteHash hrr.cipherSuite = some p.1

/- RFC text (verbatim):
RFC 8446 4.1.4:
   In addition, in its updated ClientHello, the client SHOULD NOT offer
   any pre-shared keys associated with a hash other than that of the
   selected cipher suite.  This allows the client to avoid having to
   compute partial hash transcripts for multiple hashes in the second
   ClientHello.

RFC 8446 4.2.11:
   obfuscated_ticket_age:  An obfuscated version of the age of the key.
      Section 4.2.11.1 describes how to form this value for identities
      established via the NewSessionTicket message.  For identities
      established externally, an obfuscated_ticket_age of 0 SHOULD be
      used, and servers MUST ignore the value.
-/
/-- The SHOULD rules on a second ClientHello: those of the first, then no
PSK of another hash, external ages 0, and the SCT request again. -/
def SecondClientHelloShould (pol : ClientPolicy) (inp : ShouldInputs) (ch1 : ClientHello)
    (hrr : ServerHello) (ch2 : ClientHello) : Prop :=
  ClientHelloShould pol inp ch1 ∧ RetryPskHashShould pol hrr ch2 ∧
  ExternalPskAgeShould pol ch2 ∧ SctRequestShould inp.supportsSct ch2

/-! ## The server's answer to a ClientHello -/

/- RFC text (verbatim):
RFC 8446 4.1.4:
   The server's extensions MUST contain "supported_versions".
   Additionally, it SHOULD contain the minimal set of extensions
   necessary for the client to generate a correct ClientHello pair.  As
   with the ServerHello, a HelloRetryRequest MUST NOT contain any
   extensions that were not first offered by the client in its
   ClientHello, with the exception of optionally the "cookie" (see
   Section 4.2.2) extension.
-/
/-- §4.1.4: the HelloRetryRequest carries "supported_versions" and, beyond
it, only "key_share" and, when the server needs it back, "cookie". -/
def HelloRetryMinimalShould (needsCookie : Bool) (hrr : ServerHello) : Prop :=
  ∀ e ∈ hrr.exts, e.etype = ExtType.supportedVersions ∨ e.etype = ExtType.keyShare ∨
    (e.etype = ExtType.cookie ∧ needsCookie = true)

/- RFC text (verbatim):
RFC 8446 4.2.7:
   As of TLS 1.3, servers are permitted to send the "supported_groups"
   extension to the client.  Clients MUST NOT act upon any information
   found in "supported_groups" prior to successful completion of the
   handshake but MAY use the information learned from a successfully
   completed handshake to change what groups they use in their
   "key_share" extension in subsequent connections.  If the server has a
   group it prefers to the ones in the "key_share" extension but is
   still willing to accept the ClientHello, it SHOULD send
   "supported_groups" to update the client's view of its preferences;
   this extension SHOULD contain all groups the server supports,
   regardless of whether they are currently supported by the client.
-/
/-- §4.2.7: a server preferring one of its groups to every group of the
client's shares sends "supported_groups", and a "supported_groups" it sends
lists every group it supports. Both need the client to have sent
"supported_groups" (§4.2: no unsolicited responses). -/
def GroupsUpdateShould (pol : ServerPolicy) (prefers : UInt16 → UInt16 → Prop)
    (ch : ClientHello) (ee : List Extension) : Prop :=
  HasExt ch.exts ExtType.supportedGroups →
    ((∃ g ∈ pol.groups, ∀ ks, ExtIs ch.exts ExtType.keyShare keyShareCH ks →
        ∀ e ∈ ks, prefers g e.group) →
      HasExt ee ExtType.supportedGroups) ∧
    ∀ gs, ExtIs ee ExtType.supportedGroups namedGroupListG gs → ∀ g ∈ pol.groups, g ∈ gs

/- RFC text (verbatim):
RFC 7301 3.2:
   It is expected that a server will have a list of protocols that it
   supports, in preference order, and will only select a protocol if the
   client supports it.  In that case, the server SHOULD select the most
   highly preferred protocol that it supports and that is also
   advertised by the client.  In the event that the server supports no
   protocols that the client advertises, then the server SHALL respond
   with a fatal "no_application_protocol" alert.
-/
/-- RFC 7301 section 3.2: with protocols in common, the server selects the
first one in its preference order (`ServerPolicy.alpn`) the client offers. -/
def AlpnPreferenceShould (pol : ServerPolicy) (ch : ClientHello) (ee : List Extension) : Prop :=
  (∃ n ∈ pol.alpn, OffersAlpn ch n ∧ ¬ IsGreaseAlpn n) →
    ∃ (n : Bytes), ∃ (j : Nat), AlpnSelected ee n ∧ pol.alpn[j]? = some n ∧ OffersAlpn ch n ∧
      ¬ IsGreaseAlpn n ∧
      ∀ (i : Nat) m, i < j → pol.alpn[i]? = some m → ¬ OffersAlpn ch m ∨ IsGreaseAlpn m

/- RFC text (verbatim):
RFC 8446 4.2.10:
   For PSKs provisioned via NewSessionTicket, a server MUST validate
   that the ticket age for the selected PSK identity (computed by
   subtracting ticket_age_add from PskIdentity.obfuscated_ticket_age
   modulo 2^32) is within a small tolerance of the time since the ticket
   was issued (see Section 8).  If it is not, the server SHOULD proceed
   with the handshake but reject 0-RTT, and SHOULD NOT take any other
   action that assumes that this ClientHello is fresh.
-/
/-- §4.2.10: when the selected ticket's age is outside the tolerance, the
server proceeds without 0-RTT (it has no abort for this: `ServerAbort`). -/
def StaleTicketShould (pol : ServerPolicy) (ee : List Extension) : Prop :=
  (∃ i age, pol.selectedPsk = some i ∧ (i, age, false) ∈ pol.ticketAgeChecks) →
    ¬ HasExt ee ExtType.earlyData

/- RFC text (verbatim):
RFC 8446 8.2:
   When implementations are freshly started, they SHOULD reject 0-RTT as
   long as any portion of their recording window overlaps the startup
   time.  Otherwise, they run the risk of accepting replays which were
   originally sent during that period.
-/
/-- §8.2: while the recording window overlaps the startup time, no 0-RTT. -/
def FreshStartShould (startupMs : Nat) (recordingWindow : Nat → Nat × Nat)
    (pol : ServerPolicy) (ee : List Extension) : Prop :=
  (recordingWindow pol.answeredAt).1 ≤ startupMs → startupMs ≤ (recordingWindow pol.answeredAt).2 →
    ¬ HasExt ee ExtType.earlyData

/- No RFC rule: an offered identity index the server knows as an external
PSK of hash `h` (`ServerPolicy.pskTicket` is `none` for external PSKs). -/
def ExternalPskOffered (pol : ServerPolicy) (ch : ClientHello) (i : Nat) (h : HashAlg) : Prop :=
  ∃ o, OfferedPsksOf ch o ∧ i < o.identities.length ∧ pol.pskTicket i = none ∧
    pol.pskHash i = some h

/- RFC text (verbatim):
RFC 8446 4.2.11:
   Implementor's note: When session resumption is the primary use case
   of PSKs, the most straightforward way to implement the PSK/cipher
   suite matching requirements is to negotiate the cipher suite first
   and then exclude any incompatible PSKs.  Any unknown PSKs (e.g., ones
   not in the PSK database or encrypted with an unknown key) SHOULD
   simply be ignored.  If no acceptable PSKs are found, the server
   SHOULD perform a non-PSK handshake if possible.  If backward
   compatibility is important, client-provided, externally established
   PSKs SHOULD influence cipher suite selection.
-/
/-- §4.2.11: when backward compatibility is important and a suite fits an
offered external PSK, the selected suite has the hash of such a PSK. -/
def ExternalPskSuiteShould (compatImportant : Bool) (pol : ServerPolicy) (ch : ClientHello)
    (sh : ServerHello) : Prop :=
  compatImportant = true →
    (∃ i h s, ExternalPskOffered pol ch i h ∧ s ∈ ch.cipherSuites ∧ s ∈ pol.suites ∧
      suiteHash s = some h) →
    ∃ i h, ExternalPskOffered pol ch i h ∧ suiteHash sh.cipherSuite = some h

/- RFC text (verbatim):
RFC 8446 4.2.11:
   Prior to accepting PSK key establishment, the server MUST validate
   the corresponding binder value (see Section 4.2.11.2 below).  If this
   value is not present or does not validate, the server MUST abort the
   handshake.  Servers SHOULD NOT attempt to validate multiple binders;
   rather, they SHOULD select a single PSK and validate solely the
   binder that corresponds to that PSK.  See Section 8.2 and
   Appendix E.6 for the security rationale for this requirement.  In
   order to accept PSK key establishment, the server sends a
   "pre_shared_key" extension indicating the selected identity.
-/
/-- §4.2.11: the server validates no binder other than the one of the
single PSK it selected (`ServerPolicy.checkedBinders`,
`ServerPolicy.selectedPsk`). The MUST rules allow validating more. -/
def SingleBinderShould (pol : ServerPolicy) : Prop :=
  ∀ i ∈ pol.checkedBinders, pol.selectedPsk = some i

/- RFC text (verbatim):
RFC 8446 4.2.11:
   Implementor's note: When session resumption is the primary use case
   of PSKs, the most straightforward way to implement the PSK/cipher
   suite matching requirements is to negotiate the cipher suite first
   and then exclude any incompatible PSKs.  Any unknown PSKs (e.g., ones
   not in the PSK database or encrypted with an unknown key) SHOULD
   simply be ignored.  If no acceptable PSKs are found, the server
   SHOULD perform a non-PSK handshake if possible.  If backward
   compatibility is important, client-provided, externally established
   PSKs SHOULD influence cipher suite selection.

RFC 8446 4.2.11:
   Prior to accepting PSK key establishment, the server MUST validate
   the corresponding binder value (see Section 4.2.11.2 below).  If this
   value is not present or does not validate, the server MUST abort the
   handshake.  Servers SHOULD NOT attempt to validate multiple binders;
   rather, they SHOULD select a single PSK and validate solely the
   binder that corresponds to that PSK.  See Section 8.2 and
   Appendix E.6 for the security rationale for this requirement.  In
   order to accept PSK key establishment, the server sends a
   "pre_shared_key" extension indicating the selected identity.

RFC 8446 4.4.2.2:
   If the server cannot produce a certificate chain that is signed only
   via the indicated supported algorithms, then it SHOULD continue the
   handshake by sending the client a certificate chain of its choice
   that may include algorithms that are not known to be supported by the
   client.  This fallback chain SHOULD NOT use the deprecated SHA-1 hash
   algorithm in general, but MAY do so if the client's advertisement
   permits it, and MUST NOT do so otherwise.

RFC 8446 9.2:
   Additionally, all implementations MUST support the use of the
   "server_name" extension with applications capable of using it.
   Servers MAY require clients to send a valid "server_name" extension.
   Servers requiring this extension SHOULD respond to a ClientHello
   lacking a "server_name" extension by terminating the connection with
   a "missing_extension" alert.

RFC 8446 6.2:
   Whenever an implementation encounters a fatal error condition, it
   SHOULD send an appropriate fatal alert and MUST close the connection
   without sending or receiving any additional data.  In the rest of
   this specification, when the phrases "terminate the connection" and
   "abort the handshake" are used without a specific alert it means that
   the implementation SHOULD send the alert indicated by the
   descriptions below.  The phrases "terminate the connection with an X
   alert" and "abort the handshake with an X alert" mean that the
   implementation MUST send alert X if it sends any alert.  All alerts
   defined below in this section, as well as all unknown alerts, are
   universally considered fatal as of TLS 1.3 (see Section 6).  The
   implementation SHOULD provide a way to facilitate logging the sending
   and receiving of alerts.
-/
/-- The server's answer at the SHOULD level: `ServerReplyOk`, an abort only
with the alert of a rule that is not `shouldNot` (so "decrypt_error" for a
failed binder, "missing_extension" for a required "server_name", no abort
for unknown PSKs when a non-PSK handshake is possible, and no abort when
the server cannot produce a chain signed only by the client's algorithms,
`ServerAbort.noAdvertisedChain`: it continues with a chain of its
choice), a single validated binder (`SingleBinderShould`), and the SHOULD
rules on the HelloRetryRequest, the ServerHello and the
EncryptedExtensions. -/
def ServerReplyShould (inp : ShouldInputs) (pol : ServerPolicy) (retried : Option ServerHello)
    (ch : ClientHello) : ServerReply → Prop
  | .retry hrr => ServerReplyOk pol retried ch (.retry hrr) ∧ SingleBinderShould pol ∧
      HelloRetryMinimalShould inp.needsCookie hrr
  | .hello sh ee => ServerReplyOk pol retried ch (.hello sh ee) ∧ SingleBinderShould pol ∧
      GroupsUpdateShould pol inp.prefers ch ee ∧ AlpnPreferenceShould pol ch ee ∧
      StaleTicketShould pol ee ∧ FreshStartShould inp.startupMs inp.recordingWindow pol ee ∧
      ExternalPskSuiteShould inp.compatImportant pol ch sh
  | .abort a => ServerReplyOk pol retried ch (.abort a) ∧ SingleBinderShould pol ∧
      ∃ s, s ≠ .shouldNot ∧ ServerAbort pol ch s a

/- No RFC rule: the SHOULD-level answer is an answer the MUST rules allow. -/
theorem serverReplyShould_ok {inp : ShouldInputs} {pol : ServerPolicy}
    {retried : Option ServerHello} {ch : ClientHello} {r : ServerReply}
    (h : ServerReplyShould inp pol retried ch r) : ServerReplyOk pol retried ch r := by
  cases r <;> exact h.1

/- RFC text (verbatim):
RFC 6066 3:
   The ServerNameList MUST NOT contain more than one name of the same
   name_type.  If the server understood the ClientHello extension but
   does not recognize the server name, the server SHOULD take one of two
   actions: either abort the handshake by sending a fatal-level
   unrecognized_name(112) alert or continue the handshake.  It is NOT
   RECOMMENDED to send a warning-level unrecognized_name(112) alert,
   because the client's behavior in response to warning-level alerts is
   unpredictable.  If there is a mismatch between the server name used
   by the client application and the server name of the credential
   chosen by the server, this mismatch will become apparent when the
   client application performs the server endpoint identification, at
   which point the client application will have to decide whether to
   proceed with the communication.  TLS implementations are encouraged
   to make information available to application callers about warning-
   level alerts that were received or sent during a TLS handshake.  Such
   information can be useful for diagnostic purposes.

RFC 8446 6:
   All the alerts listed in Section 6.2 MUST be sent with
   AlertLevel=fatal and MUST be treated as error alerts when received
   regardless of the AlertLevel in the message.  Unknown Alert types
   MUST be treated as error alerts.
-/
/-- RFC 6066 section 3: "It is NOT RECOMMENDED to send a warning-level
unrecognized_name(112) alert". RFC 8446 §6 makes it a MUST: every alert
of §6.2 is sent at fatal level (`AlertSendOk`). The SHOULD "take one of
two actions" is `ServerAbort.unknownName` (`may`: aborting with
"unrecognized_name" and continuing both conform). -/
theorem unrecognizedName_fatal (a : AlertMsg) (ok : AlertSendOk a)
    (unrecognized : a.description = Alert.unrecognizedName) : a.level = AlertLevel.fatal :=
  ok.1 (by rw [unrecognized]; decide)

/-! ## Certificates -/

/- RFC text (verbatim):
RFC 8446 4.4.2:
   If the corresponding certificate type extension
   ("server_certificate_type" or "client_certificate_type") was not
   negotiated in EncryptedExtensions, or the X.509 certificate type was
   negotiated, then each CertificateEntry contains a DER-encoded X.509
   certificate.  The sender's certificate MUST come in the first
   CertificateEntry in the list.  Each following certificate SHOULD
   directly certify the one immediately preceding it.  Because
   certificate validation requires that trust anchors be distributed
   independently, a certificate that specifies a trust anchor MAY be
   omitted from the chain, provided that supported peers are known to
   possess any omitted certificates.

RFC 5280 6.1:
      (a)  for all x in {1, ..., n-1}, the subject of certificate x is
           the issuer of certificate x+1;

RFC 5280 6.1.3:
         (1)  The signature on the certificate can be verified using
              working_public_key_algorithm, the working_public_key, and
              the working_public_key_parameters.
-/
/-- §4.4.2: certificate `issuer` directly certifies certificate `subject`:
the subject's issuer name matches the issuer's subject name, and the
subject's signature verifies with the issuer's public key. -/
def CertificateCertifies (M : X509Spec.NameMatching)
    (verify : X509Spec.AlgorithmIdentifier → X509Spec.SubjectPublicKeyInfo → Bytes → List Bool → Prop)
    (issuer subject : Bytes) : Prop :=
  ∃ ci cs : X509Spec.Certificate, X509Spec.Denotes issuer ci ∧ X509Spec.Denotes subject cs ∧
    X509Spec.DnMatch M cs.tbsCertificate.issuer ci.tbsCertificate.subject ∧
    verify cs.signatureAlgorithm ci.tbsCertificate.subjectPublicKeyInfo
      cs.tbsCertificate.der.encode cs.signatureValue

/- RFC text (verbatim):
RFC 8446 4.4.2:
   If the corresponding certificate type extension
   ("server_certificate_type" or "client_certificate_type") was not
   negotiated in EncryptedExtensions, or the X.509 certificate type was
   negotiated, then each CertificateEntry contains a DER-encoded X.509
   certificate.  The sender's certificate MUST come in the first
   CertificateEntry in the list.  Each following certificate SHOULD
   directly certify the one immediately preceding it.  Because
   certificate validation requires that trust anchors be distributed
   independently, a certificate that specifies a trust anchor MAY be
   omitted from the chain, provided that supported peers are known to
   possess any omitted certificates.
-/
/-- §4.4.2: in an X.509 chain each following certificate directly
certifies the one before it. -/
def ChainOrderShould (M : X509Spec.NameMatching)
    (verify : X509Spec.AlgorithmIdentifier → X509Spec.SubjectPublicKeyInfo → Bytes → List Bool → Prop)
    (c : Certificate) (certificateType : UInt8) : Prop :=
  certificateType = CertificateType.x509 →
    ∀ (i : Nat) e e', c.certificateList[i]? = some e → c.certificateList[i + 1]? = some e' →
      CertificateCertifies M verify e'.certData e.certData

/- RFC text (verbatim):
RFC 8446 4.4.2:
   extensions:  A set of extension values for the CertificateEntry.  The
      "Extension" format is defined in Section 4.2.  Valid extensions
      for server certificates at present include the OCSP Status
      extension [RFC6066] and the SignedCertificateTimestamp extension
      [RFC6962]; future extensions may be defined for this message as
      well.  Extensions in the Certificate message from the server MUST
      correspond to ones from the ClientHello message.  Extensions in
      the Certificate message from the client MUST correspond to
      extensions in the CertificateRequest message from the server.  If
      an extension applies to the entire chain, it SHOULD be included in
      the first CertificateEntry.
-/
/-- §4.4.2: an extension applying to the entire chain is in the first
CertificateEntry only. -/
def ChainExtensionsFirstShould (appliesToChain : UInt16 → Prop) (c : Certificate) : Prop :=
  ∀ e ∈ c.certificateList.drop 1, ∀ x ∈ e.extensions, ¬ appliesToChain x.etype

/- RFC text (verbatim):
RFC 8446 4.2.3:
   Legacy algorithms:  Indicates algorithms which are being deprecated
      because they use algorithms with known weaknesses, specifically
      SHA-1 which is used in this context with either (1) RSA using
      RSASSA-PKCS1-v1_5 or (2) ECDSA.  These values refer solely to
      signatures which appear in certificates (see Section 4.4.2.2) and
      are not defined for use in signed TLS handshake messages, although
      they MAY appear in "signature_algorithms" and
      "signature_algorithms_cert" for backward compatibility with
      TLS 1.2.  Endpoints SHOULD NOT negotiate these algorithms but are
      permitted to do so solely for backward compatibility.  Clients
      offering these values MUST list them as the lowest priority
      (listed after all other algorithms in SignatureSchemeList).
      TLS 1.3 servers MUST NOT offer a SHA-1 signed certificate unless
      no valid certificate chain can be produced without it (see
      Section 4.4.2.2).

RFC 8446 4.4.2.2:
   If the server cannot produce a certificate chain that is signed only
   via the indicated supported algorithms, then it SHOULD continue the
   handshake by sending the client a certificate chain of its choice
   that may include algorithms that are not known to be supported by the
   client.  This fallback chain SHOULD NOT use the deprecated SHA-1 hash
   algorithm in general, but MAY do so if the client's advertisement
   permits it, and MUST NOT do so otherwise.

RFC 8446 4.4.2.4:
   Any endpoint receiving any certificate which it would need to
   validate using any signature algorithm using an MD5 hash MUST abort
   the handshake with a "bad_certificate" alert.  SHA-1 is deprecated,
   and it is RECOMMENDED that any endpoint receiving any certificate
   which it would need to validate using any signature algorithm using a
   SHA-1 hash abort the handshake with a "bad_certificate" alert.  For
   clarity, this means that endpoints can accept these algorithms for
   certificates that are self-signed or are trust anchors.
-/
/-- §4.2.3 "Endpoints SHOULD NOT negotiate these algorithms" and §4.4.2.2
"This fallback chain SHOULD NOT use the deprecated SHA-1 hash algorithm":
no certificate validated as part of the chain is signed with SHA-1
(certificates that begin a path are not validated, §4.4.2.2). -/
def NoSha1Should (facts : CertFacts) (c : Certificate) (certificateType : UInt8) : Prop :=
  certificateType = CertificateType.x509 →
    ∀ e ∈ c.certificateList, ¬ facts.beginsPath e.certData → ¬ facts.usesSha1 e.certData

/- RFC text (verbatim):
RFC 8446 4.2.4:
   The "certificate_authorities" extension is used to indicate the
   certificate authorities (CAs) which an endpoint supports and which
   SHOULD be used by the receiving endpoint to guide certificate
   selection.

RFC 8446 4.4.2.3:
   -  If the "certificate_authorities" extension in the
      CertificateRequest message was present, at least one of the
      certificates in the certificate chain SHOULD be issued by one of
      the listed CAs.
-/
/-- §4.2.4, §4.4.2.3: an X.509 certificate issued by one of the listed
certificate authorities (the DER `DistinguishedName` values). -/
def IssuedByListed (M : X509Spec.NameMatching) (cas : List Bytes) (cert : Bytes) : Prop :=
  ∃ (x : X509Spec.Certificate) (dn : X509Spec.DName), X509Spec.Denotes cert x ∧
    dn.der.encode ∈ cas ∧ X509Spec.DnMatch M x.tbsCertificate.issuer dn

/- RFC text (verbatim):
RFC 8446 4.2.4:
   The "certificate_authorities" extension is used to indicate the
   certificate authorities (CAs) which an endpoint supports and which
   SHOULD be used by the receiving endpoint to guide certificate
   selection.
-/
/-- §4.2.4: the ClientHello's "certificate_authorities" guides the server:
when one of its valid chains has a certificate issued by a listed CA, the
chain it sends has one. -/
def CaGuidedServerShould (M : X509Spec.NameMatching) (facts : CertFacts) (ch : ClientHello)
    (c : Certificate) (certificateType : UInt8) : Prop :=
  certificateType = CertificateType.x509 →
    ∀ cas, ExtIs ch.exts ExtType.certificateAuthorities certificateAuthoritiesG cas →
      (∃ chain ∈ facts.availableChains, facts.validChain chain ∧ chain ≠ [] ∧
        ∃ cert ∈ chain, IssuedByListed M cas cert) →
      ∃ e ∈ c.certificateList, IssuedByListed M cas e.certData

/- RFC text (verbatim):
RFC 8446 4.4.2.3:
   -  If the "certificate_authorities" extension in the
      CertificateRequest message was present, at least one of the
      certificates in the certificate chain SHOULD be issued by one of
      the listed CAs.
-/
/-- §4.4.2.3: a non-empty client chain answering a CertificateRequest with
"certificate_authorities" has a certificate issued by a listed CA. -/
def CaIssuedClientShould (M : X509Spec.NameMatching) (cr : CertificateRequest)
    (c : Certificate) (certificateType : UInt8) : Prop :=
  certificateType = CertificateType.x509 → c.certificateList ≠ [] →
    ∀ cas, ExtIs cr.extensions ExtType.certificateAuthorities certificateAuthoritiesG cas →
      ∃ e ∈ c.certificateList, IssuedByListed M cas e.certData

/- RFC text (verbatim):
RFC 6066 8:
   Servers that receive a client hello containing the "status_request"
   extension MAY return a suitable certificate status response to the
   client along with their certificate.  If OCSP is requested, they
   SHOULD use the information contained in the extension when selecting
   an OCSP responder and SHOULD include request_extensions in the OCSP
   request.

RFC 6066 8:
   In the OCSPStatusRequest, the "ResponderIDs" provides a list of OCSP
   responders that the client trusts.  A zero-length "responder_id_list"
   sequence has the special meaning that the responders are implicitly
   known to the server, e.g., by prior arrangement.  "Extensions" is a
   DER encoding of OCSP request extensions.
-/
/-- RFC 6066 section 8: the server's OCSP request asks a responder from a
non-empty responder_id_list and carries the client's request_extensions. -/
def OcspFetchShould (fetch : Option (Bytes × List X509Spec.Extension)) (ch : ClientHello) : Prop :=
  ∀ ids requestExtensions responder sent,
    ExtIs ch.exts ExtType.statusRequest statusRequestCH (.ocsp ids requestExtensions) →
    fetch = some (responder, sent) →
    (ids ≠ [] → responder ∈ ids) ∧
    ∀ extensions : List X509Spec.Extension,
      (X509Spec.seqDer (extensions.map X509Spec.Extension.der)).encode = requestExtensions →
      ∀ x ∈ extensions, x ∈ sent

/- RFC text (verbatim):
RFC 8446 4.4.2:
   extensions:  A set of extension values for the CertificateEntry.  The
      "Extension" format is defined in Section 4.2.  Valid extensions
      for server certificates at present include the OCSP Status
      extension [RFC6066] and the SignedCertificateTimestamp extension
      [RFC6962]; future extensions may be defined for this message as
      well.  Extensions in the Certificate message from the server MUST
      correspond to ones from the ClientHello message.  Extensions in
      the Certificate message from the client MUST correspond to
      extensions in the CertificateRequest message from the server.  If
      an extension applies to the entire chain, it SHOULD be included in
      the first CertificateEntry.

RFC 8446 4.4.2:
   If the corresponding certificate type extension
   ("server_certificate_type" or "client_certificate_type") was not
   negotiated in EncryptedExtensions, or the X.509 certificate type was
   negotiated, then each CertificateEntry contains a DER-encoded X.509
   certificate.  The sender's certificate MUST come in the first
   CertificateEntry in the list.  Each following certificate SHOULD
   directly certify the one immediately preceding it.  Because
   certificate validation requires that trust anchors be distributed
   independently, a certificate that specifies a trust anchor MAY be
   omitted from the chain, provided that supported peers are known to
   possess any omitted certificates.
-/
/-- The SHOULD rules on a server's Certificate. -/
def ServerCertificateShould (inp : ShouldInputs) (facts : CertFacts) (ch : ClientHello)
    (c : Certificate) (certificateType : UInt8) : Prop :=
  NoSha1Should facts c certificateType ∧
  ChainOrderShould inp.nameMatching inp.verify c certificateType ∧
  ChainExtensionsFirstShould inp.appliesToChain c ∧
  CaGuidedServerShould inp.nameMatching facts ch c certificateType ∧
  OcspFetchShould inp.ocspFetch ch

/- RFC text (verbatim):
RFC 8446 4.4.2:
   extensions:  A set of extension values for the CertificateEntry.  The
      "Extension" format is defined in Section 4.2.  Valid extensions
      for server certificates at present include the OCSP Status
      extension [RFC6066] and the SignedCertificateTimestamp extension
      [RFC6962]; future extensions may be defined for this message as
      well.  Extensions in the Certificate message from the server MUST
      correspond to ones from the ClientHello message.  Extensions in
      the Certificate message from the client MUST correspond to
      extensions in the CertificateRequest message from the server.  If
      an extension applies to the entire chain, it SHOULD be included in
      the first CertificateEntry.

RFC 8446 4.4.2:
   If the corresponding certificate type extension
   ("server_certificate_type" or "client_certificate_type") was not
   negotiated in EncryptedExtensions, or the X.509 certificate type was
   negotiated, then each CertificateEntry contains a DER-encoded X.509
   certificate.  The sender's certificate MUST come in the first
   CertificateEntry in the list.  Each following certificate SHOULD
   directly certify the one immediately preceding it.  Because
   certificate validation requires that trust anchors be distributed
   independently, a certificate that specifies a trust anchor MAY be
   omitted from the chain, provided that supported peers are known to
   possess any omitted certificates.
-/
/-- The SHOULD rules on a client's Certificate. -/
def ClientCertificateShould (inp : ShouldInputs) (facts : CertFacts) (cr : CertificateRequest)
    (c : Certificate) (certificateType : UInt8) : Prop :=
  NoSha1Should facts c certificateType ∧
  ChainOrderShould inp.nameMatching inp.verify c certificateType ∧
  ChainExtensionsFirstShould inp.appliesToChain c ∧
  CaIssuedClientShould inp.nameMatching cr c certificateType

/- RFC text (verbatim):
RFC 8446 4.4.2:
   Note: Prior to TLS 1.3, "certificate_list" ordering required each
   certificate to certify the one immediately preceding it; however,
   some implementations allowed some flexibility.  Servers sometimes
   send both a current and deprecated intermediate for transitional
   purposes, and others are simply configured incorrectly, but these
   cases can nonetheless be validated properly.  For maximum
   compatibility, all implementations SHOULD be prepared to handle
   potentially extraneous certificates and arbitrary orderings from any
   TLS version, with the exception of the end-entity certificate which
   MUST be first.
-/
/-- §4.4.2: the receiver's chain validation (`HandshakeEnvironment.chainResult`)
accepts a chain whose end-entity certificate comes first followed by the
other certificates of an acceptable chain in any order, with extraneous
certificates added. -/
def ChainOrderTolerantShould (result : UInt8 → Certificate → ChainResult) : Prop :=
  ∀ certificateType (c c' : Certificate) e rest rest',
    c.certificateList = e :: rest → c'.certificateList = e :: rest' → c'.context = c.context →
    (∀ x ∈ rest, ∃ y ∈ rest', y.certData = x.certData) →
    result certificateType c = .acceptable → result certificateType c' = .acceptable

/-! ## NewSessionTicket -/

/- RFC text (verbatim):
RFC 8446 4.2.9:
   A client MUST provide a "psk_key_exchange_modes" extension if it
   offers a "pre_shared_key" extension.  If clients offer
   "pre_shared_key" without a "psk_key_exchange_modes" extension,
   servers MUST abort the handshake.  Servers MUST NOT select a key
   exchange mode that is not listed by the client.  This extension also
   restricts the modes for use with PSK resumption.  Servers SHOULD NOT
   send NewSessionTicket with tickets that are not compatible with the
   advertised modes; however, if a server does so, the impact will just
   be that the client's attempts at resumption fail.
-/
/-- §4.2.9: a ticket can be used with a PSK mode the client advertised. -/
def TicketModesShould (ticketModes : NewSessionTicket → List UInt8) (ch : ClientHello)
    (t : NewSessionTicket) : Prop :=
  ∃ m ∈ ticketModes t, OffersPskMode ch m

/- RFC text (verbatim):
RFC 8446 4.6.1:
   Note that in principle it is possible to continue issuing new tickets
   which indefinitely extend the lifetime of the keying material
   originally derived from an initial non-PSK handshake (which was most
   likely tied to the peer's certificate).  It is RECOMMENDED that
   implementations place limits on the total lifetime of such keying
   material; these limits should take into account the lifetime of the
   peer's certificate, the likelihood of intervening revocation, and the
   time since the peer's online CertificateVerify signature.
-/
/-- §4.6.1: a ticket does not extend its keying material past the
server's total-lifetime limit. -/
def KeyingMaterialLifetimeShould (limitSec : Nat) (materialAgeSec : NewSessionTicket → Nat)
    (t : NewSessionTicket) : Prop :=
  materialAgeSec t + t.ticketLifetime.toNat ≤ limitSec

/- RFC text (verbatim):
RFC 8446 4.2.9:
   A client MUST provide a "psk_key_exchange_modes" extension if it
   offers a "pre_shared_key" extension.  If clients offer
   "pre_shared_key" without a "psk_key_exchange_modes" extension,
   servers MUST abort the handshake.  Servers MUST NOT select a key
   exchange mode that is not listed by the client.  This extension also
   restricts the modes for use with PSK resumption.  Servers SHOULD NOT
   send NewSessionTicket with tickets that are not compatible with the
   advertised modes; however, if a server does so, the impact will just
   be that the client's attempts at resumption fail.

RFC 8446 4.6.1:
   Note that in principle it is possible to continue issuing new tickets
   which indefinitely extend the lifetime of the keying material
   originally derived from an initial non-PSK handshake (which was most
   likely tied to the peer's certificate).  It is RECOMMENDED that
   implementations place limits on the total lifetime of such keying
   material; these limits should take into account the lifetime of the
   peer's certificate, the likelihood of intervening revocation, and the
   time since the peer's online CertificateVerify signature.
-/
/-- The SHOULD rules on a NewSessionTicket. -/
def NewSessionTicketShould (inp : ShouldInputs) (ch : ClientHello) (t : NewSessionTicket) : Prop :=
  TicketModesShould inp.ticketModes ch t ∧
  KeyingMaterialLifetimeShould inp.lifetimeLimitSec inp.materialAgeSec t

/-! ## Records -/

/- RFC text (verbatim):
RFC 8446 5.1:
   This document describes TLS 1.3, which uses the version 0x0304.  This
   version value is historical, deriving from the use of 0x0301 for
   TLS 1.0 and 0x0300 for SSL 3.0.  In order to maximize backward
   compatibility, a record containing an initial ClientHello SHOULD have
   version 0x0301 (reflecting TLS 1.0) and a record containing a second
   ClientHello or a ServerHello MUST have version 0x0303 (reflecting
   TLS 1.2).  When negotiating prior versions of TLS, endpoints follow
   the procedure and requirements provided in Appendix D.
-/
/-- §5.1: the unprotected records of a client's initial ClientHello carry
legacy_record_version 0x0301 (the records `SentRecordsWitnessOk` calls
`initialClientHello`). -/
def InitialHelloRecordShould (fromServer : Bool) (tr : List SendEv) (content : Nat → Bytes)
    (msgs : List Handshake) : Prop :=
  fromServer = false → ∀ j c wire (r : TLSPlaintext) m,
    tr[j]? = some (.record .plaintext c wire) → msgs.head? = some m →
    m.msgType = HsType.clientHello →
    (sentHandshakeBytes tr content j).length < (handshakeG.enc m).length →
    (∃ ms, c = .handshake ms) → tlsPlaintextG.Parses wire r →
    r.legacyRecordVersion = Version.tls10

/- No RFC rule: the plaintext octets a sender protected under key `k`. -/
def plaintextUnder (tr : List SendEv) (content : Nat → Bytes) (k : TrafficKey) : Nat :=
  ((List.range tr.length).filterMap fun j => match (tr[j]? : Option SendEv) with
    | some (SendEv.record key _ _) => if key = k then some (content j).length else none
    | _ => none).sum

/- RFC text (verbatim):
RFC 8446 5.5:
   There are cryptographic limits on the amount of plaintext which can
   be safely encrypted under a given set of keys.  [AEAD-LIMITS]
   provides an analysis of these limits under the assumption that the
   underlying primitive (AES or ChaCha20) has no weaknesses.
   Implementations SHOULD do a key update as described in Section 4.6.3
   prior to reaching these limits.

RFC 8446 5.5:
   For AES-GCM, up to 2^24.5 full-size records (about 24 million) may be
   encrypted on a given connection while keeping a safety margin of
   approximately 2^-57 for Authenticated Encryption (AE) security.  For
   ChaCha20/Poly1305, the record sequence number would wrap before the
   safety limit is reached.
-/
/-- §5.5: under an AES-GCM key, the sender updates the key before it has
protected the plaintext of 2^24.5 full-size (2^14-octet, §5.1) records:
the octets protected under one key are at most 2^24.5 · 2^14, stated as
their square at most 2^77. -/
def AesGcmKeyLimitShould (keySuite : TrafficKey → UInt16) (tr : List SendEv)
    (content : Nat → Bytes) : Prop :=
  ∀ k, k ≠ .plaintext →
    (keySuite k = Suite.aes128GcmSha256 ∨ keySuite k = Suite.aes256GcmSha384) →
    plaintextUnder tr content k * plaintextUnder tr content k ≤ 2 ^ 77

/- RFC text (verbatim):
RFC 8446 Appendix A.1:
   Note that with the transitions as shown above, clients may send
   alerts that derive from post-ServerHello messages in the clear or
   with the early data keys.  If clients need to send such alerts, they
   SHOULD first rekey to the handshake keys if possible.
-/
/-- Appendix A.1: after the ServerHello a client alert is never sent in the
clear, and uses the early key only while the server reads early data (it
accepted 0-RTT); otherwise the client has rekeyed to its handshake keys. -/
def ClientAlertRekeyShould (fromServer : Bool) (tr : List SendEv) : Prop :=
  fromServer = false →
    (∀ j wire, tr[j]? = some (.record .early .alert wire) →
      HappenedBefore tr j .recvServerHello →
      ∃ quic, HappenedBefore tr j (.recvEncryptedExtensions true quic)) ∧
    (∀ j wire, tr[j]? = some (.record .plaintext .alert wire) →
      ¬ HappenedBefore tr j .recvServerHello)

/- RFC text (verbatim):
RFC 8446 5.1:
   This document describes TLS 1.3, which uses the version 0x0304.  This
   version value is historical, deriving from the use of 0x0301 for
   TLS 1.0 and 0x0300 for SSL 3.0.  In order to maximize backward
   compatibility, a record containing an initial ClientHello SHOULD have
   version 0x0301 (reflecting TLS 1.0) and a record containing a second
   ClientHello or a ServerHello MUST have version 0x0303 (reflecting
   TLS 1.2).  When negotiating prior versions of TLS, endpoints follow
   the procedure and requirements provided in Appendix D.

RFC 8446 5.5:
   There are cryptographic limits on the amount of plaintext which can
   be safely encrypted under a given set of keys.  [AEAD-LIMITS]
   provides an analysis of these limits under the assumption that the
   underlying primitive (AES or ChaCha20) has no weaknesses.
   Implementations SHOULD do a key update as described in Section 4.6.3
   prior to reaching these limits.

RFC 8446 Appendix A.1:
   Note that with the transitions as shown above, clients may send
   alerts that derive from post-ServerHello messages in the clear or
   with the early data keys.  If clients need to send such alerts, they
   SHOULD first rekey to the handshake keys if possible.
-/
/-- The SHOULD rules on a sender's records. -/
def SentRecordsShould (fromServer : Bool) (keySuite : TrafficKey → UInt16) (tr : List SendEv)
    (content : Nat → Bytes) (msgs : List Handshake) : Prop :=
  InitialHelloRecordShould fromServer tr content msgs ∧ AesGcmKeyLimitShould keySuite tr content ∧
  ClientAlertRekeyShould fromServer tr

/-! ## Connections -/

/- RFC text (verbatim):
RFC 8446 4.1.2:
   legacy_session_id:  Versions of TLS before TLS 1.3 supported a
      "session resumption" feature which has been merged with pre-shared
      keys in this version (see Section 2.2).  A client which has a
      cached session ID set by a pre-TLS 1.3 server SHOULD set this
      field to that value.  In compatibility mode (see Appendix D.4),
      this field MUST be non-empty, so a client not offering a
      pre-TLS 1.3 session MUST generate a new 32-byte value.  This value
      need not be random but SHOULD be unpredictable to avoid
      implementations fixating on a specific value (also known as
      ossification).  Otherwise, it MUST be set as a zero-length vector
      (i.e., a zero-valued single byte length field).

RFC 8446 4.1.4:
   The server's extensions MUST contain "supported_versions".
   Additionally, it SHOULD contain the minimal set of extensions
   necessary for the client to generate a correct ClientHello pair.  As
   with the ServerHello, a HelloRetryRequest MUST NOT contain any
   extensions that were not first offered by the client in its
   ClientHello, with the exception of optionally the "cookie" (see
   Section 4.2.2) extension.

RFC 8446 4.4.2:
   If the corresponding certificate type extension
   ("server_certificate_type" or "client_certificate_type") was not
   negotiated in EncryptedExtensions, or the X.509 certificate type was
   negotiated, then each CertificateEntry contains a DER-encoded X.509
   certificate.  The sender's certificate MUST come in the first
   CertificateEntry in the list.  Each following certificate SHOULD
   directly certify the one immediately preceding it.  Because
   certificate validation requires that trust anchors be distributed
   independently, a certificate that specifies a trust anchor MAY be
   omitted from the chain, provided that supported peers are known to
   possess any omitted certificates.

RFC 8446 4.6.1:
   Note that in principle it is possible to continue issuing new tickets
   which indefinitely extend the lifetime of the keying material
   originally derived from an initial non-PSK handshake (which was most
   likely tied to the peer's certificate).  It is RECOMMENDED that
   implementations place limits on the total lifetime of such keying
   material; these limits should take into account the lifetime of the
   peer's certificate, the likelihood of intervening revocation, and the
   time since the peer's online CertificateVerify signature.
-/
/-- The SHOULD rules on each handshake message an endpoint sends,
dispatched on the actual body and history as in `SentHandshakeEventOk`. -/
def SentHandshakeEventShould (env : HandshakeEnvironment) (client : ClientPolicy)
    (serverFor : Bool → ServerPolicy) (inp : ShouldInputs)
    (history : List HandshakeEvent) (e : HandshakeEvent) : Prop :=
  match e.body with
  | .clientHello ch =>
    (match historyRetry history with
     | none => ClientHelloShould client inp ch
     | some hrr => ∃ first, (historyClientHellos history).head? = some first ∧
         SecondClientHelloShould client inp first hrr ch)
  | .serverHello sh =>
    ∃ ch, (historyClientHellos history).getLast? = some ch ∧
      ((sh.IsRetry ∧
          ServerReplyShould inp (serverFor (historyRetry history).isSome) (historyRetry history) ch
            (.retry sh)) ∨
       (¬ sh.IsRetry ∧ ∃ ee,
         ServerReplyShould inp (serverFor (historyRetry history).isSome) (historyRetry history) ch
           (.hello sh ee)))
  | .encryptedExtensions ee =>
    ∃ ch sh, (historyClientHellos history).getLast? = some ch ∧
      (historyServerHellos history).getLast? = some sh ∧ ¬ sh.IsRetry ∧
      ServerReplyShould inp (serverFor (historyRetry history).isSome) (historyRetry history) ch
        (.hello sh ee)
  | .certificate c =>
    ∃ certificateType ee,
      (⟨true, .encryptedExtensions ee⟩ : HandshakeEvent) ∈ history ∧
      NegotiatedCertificateType ee e.fromServer certificateType ∧
      (if e.fromServer then
        ∃ ch, (historyClientHellos history).getLast? = some ch ∧
          ServerCertificateShould inp env.facts ch c certificateType
       else ∃ cr ∈ outstandingRequests history, cr.context = c.context ∧
          ClientCertificateShould inp env.facts cr c certificateType)
  | .newSessionTicket t =>
    ∃ ch, (historyClientHellos history).getLast? = some ch ∧ NewSessionTicketShould inp ch t
  | _ => True

/- No RFC rule: the 0-RTT Application Data payload octets a server
delivered (read under the client's early key). -/
def earlyDataReceived (run : List ReceiveFrame) : Nat :=
  (run.filterMap fun f =>
    if f.record.ctx.readKey = .early then
      match f.outcome with
      | .deliver t bytes => if t = ContentType.applicationData then some bytes.length else none
      | _ => none
    else none).sum

/- RFC text (verbatim):
RFC 8446 4.6.1:
   max_early_data_size:  The maximum amount of 0-RTT data that the
      client is allowed to send when using this ticket, in bytes.  Only
      Application Data payload (i.e., plaintext but not padding or the
      inner content type byte) is counted.  A server receiving more than
      max_early_data_size bytes of 0-RTT data SHOULD terminate the
      connection with an "unexpected_message" alert.  Note that servers
      that reject early data due to lack of cryptographic material will
      be unable to differentiate padding from content, so clients
      SHOULD NOT depend on being able to send large quantities of
      padding in early data records.
-/
/-- §4.6.1: a server does not go on accepting 0-RTT data past the
max_early_data_size of the ticket it accepted early data with
(`AppDataFault.tooMuchEarlyData`). -/
def EarlyDataLimitShould (pol : ServerPolicy) (run : List ReceiveFrame) : Prop :=
  ∀ (limit : UInt32) p suite alpn, pol.earlyDataOrigin = some p →
    p.EarlyParameters suite alpn (some limit) → earlyDataReceived run ≤ limit.toNat

/- RFC text (verbatim):
RFC 8446 6.2:
   Whenever an implementation encounters a fatal error condition, it
   SHOULD send an appropriate fatal alert and MUST close the connection
   without sending or receiving any additional data.  In the rest of
   this specification, when the phrases "terminate the connection" and
   "abort the handshake" are used without a specific alert it means that
   the implementation SHOULD send the alert indicated by the
   descriptions below.  The phrases "terminate the connection with an X
   alert" and "abort the handshake with an X alert" mean that the
   implementation MUST send alert X if it sends any alert.  All alerts
   defined below in this section, as well as all unknown alerts, are
   universally considered fatal as of TLS 1.3 (see Section 6).  The
   implementation SHOULD provide a way to facilitate logging the sending
   and receiving of alerts.

RFC 8446 4.6.1:
   max_early_data_size:  The maximum amount of 0-RTT data that the
      client is allowed to send when using this ticket, in bytes.  Only
      Application Data payload (i.e., plaintext but not padding or the
      inner content type byte) is counted.  A server receiving more than
      max_early_data_size bytes of 0-RTT data SHOULD terminate the
      connection with an "unexpected_message" alert.  Note that servers
      that reject early data due to lack of cryptographic material will
      be unable to differentiate padding from content, so clients
      SHOULD NOT depend on being able to send large quantities of
      padding in early data records.
-/
/-- The SHOULD rules on the read side of a run: each received handshake
message is accepted at the SHOULD level, and a server stays within the
early data limit. `fromServer` is the peer's side, as in
`AcceptedReceiveRunOk`. -/
def AcceptedReceiveRunShould (env : HandshakeEnvironment) (fromServer : Bool)
    (serverFor : Bool → ServerPolicy) (run : List ReceiveFrame) : Prop :=
  (∀ i f j e, run[i]? = some f → f.received[j]? = some e →
    ReceiveBoundHandshakeShould env (frameHistory run i ++ f.received.take j) fromServer
      e.message (.accept e.body)) ∧
  (fromServer = false → EarlyDataLimitShould (serverFor false) run)

/- RFC text (verbatim):
RFC 8446 6.2:
   Whenever an implementation encounters a fatal error condition, it
   SHOULD send an appropriate fatal alert and MUST close the connection
   without sending or receiving any additional data.  In the rest of
   this specification, when the phrases "terminate the connection" and
   "abort the handshake" are used without a specific alert it means that
   the implementation SHOULD send the alert indicated by the
   descriptions below.  The phrases "terminate the connection with an X
   alert" and "abort the handshake with an X alert" mean that the
   implementation MUST send alert X if it sends any alert.  All alerts
   defined below in this section, as well as all unknown alerts, are
   universally considered fatal as of TLS 1.3 (see Section 6).  The
   implementation SHOULD provide a way to facilitate logging the sending
   and receiving of alerts.
-/
/-- A connection run conforming to the SHOULD rules: `ConnectionRunOk`
with the SHOULD rules on every received and sent message, on the sent
records (with a record witness shared by the MUST and SHOULD rules), and
on the receiver's chain validation. -/
def ConnectionRunShould (env : HandshakeEnvironment) (client : ClientPolicy)
    (serverFor : Bool → ServerPolicy) (ages : Nat → Nat)
    (policy : ReceivePolicy) (fromServer : Bool) (rc : ReadCrypto)
    (encrypt : TrafficKey → Bytes → Bytes → Bytes → Bytes) (iv : TrafficKey → Bytes)
    (inp : ShouldInputs) (run : List ReceiveFrame) (after : List SendEv)
    (afterMessages : List HandshakeEvent) (gen : SecureRandom)
    (validation : CertificateValidation) (schedule : ScheduleInputs)
    (validated : Option ReferenceIdentifier) : Prop :=
  ConnectionRunOk env client serverFor ages policy fromServer rc encrypt iv run after
    afterMessages gen validation schedule validated ∧
  AcceptedReceiveRunShould env fromServer serverFor run ∧
  (∀ (i : Nat) (f : ReceiveFrame) (j : Nat) (e : HandshakeEvent),
    run[i]? = some f → f.sentMessages[j]? = some e →
    SentHandshakeEventShould env client serverFor inp
      (((run.take i).flatMap fun prior => prior.sentMessages ++ prior.received) ++
        f.sentMessages.take j) e) ∧
  (∀ (j : Nat) (e : HandshakeEvent), afterMessages[j]? = some e →
    SentHandshakeEventShould env client serverFor inp
      (receiveRunHistory run ++ afterMessages.take j) e) ∧
  (∃ content msgs earlyOffered,
    (earlyOffered = true ↔
      fromServer = true ∧ HistoryEarlyOffered (receiveRunHistory run ++ afterMessages)) ∧
    SentRecordsWitnessOk (!fromServer) earlyOffered encrypt iv
      (sentRecordsThrough run run.length ++ after) content msgs ∧
    SentRecordsShould (!fromServer) inp.keySuite (sentRecordsThrough run run.length ++ after)
      content msgs) ∧
  ChainOrderTolerantShould env.chainResult

/-! ## Runtime events -/

/- RFC text (verbatim):
RFC 8446 4.2.10:
   A TLS implementation SHOULD NOT automatically resend early data;
   applications are in a better position to decide when retransmission
   is appropriate.  A TLS implementation MUST NOT automatically resend
   early data unless the negotiated connection selects the same ALPN
   protocol.
-/
/-- §4.2.10: no automatic resending of early data. -/
def NoAutomaticResendShould (tr : List RuntimeStep) : Prop :=
  ∀ step ∈ tr, step.event ≠ .automaticallyResendEarlyData

/- RFC text (verbatim):
RFC 8446 6.2:
   Whenever an implementation encounters a fatal error condition, it
   SHOULD send an appropriate fatal alert and MUST close the connection
   without sending or receiving any additional data.  In the rest of
   this specification, when the phrases "terminate the connection" and
   "abort the handshake" are used without a specific alert it means that
   the implementation SHOULD send the alert indicated by the
   descriptions below.  The phrases "terminate the connection with an X
   alert" and "abort the handshake with an X alert" mean that the
   implementation MUST send alert X if it sends any alert.  All alerts
   defined below in this section, as well as all unknown alerts, are
   universally considered fatal as of TLS 1.3 (see Section 6).  The
   implementation SHOULD provide a way to facilitate logging the sending
   and receiving of alerts.
-/
/-- §6.2: between a fatal error and the close, an error alert is sent. -/
def FatalAlertShould (tr : List RuntimeStep) : Prop :=
  ∀ (i j : Nat) a b, i < j → tr[i]? = some a → a.event = .fatalError →
    tr[j]? = some b → b.event = .closeWrite →
    ∃ (k : Nat), ∃ c m, i < k ∧ k < j ∧ tr[k]? = some c ∧ c.event = .sendAlert m ∧
      Alert.IsError m.description

/- RFC text (verbatim):
RFC 8446 7.2:
   Once client_/server_application_traffic_secret_N+1 and its associated
   traffic keys have been computed, implementations SHOULD delete
   client_/server_application_traffic_secret_N and its associated
   traffic keys.
-/
/-- §7.2: once a direction's application traffic secret of generation
N+1 is computed (after its N+1-th KeyUpdate), generation N's secret and
keys (`applicationMaterial`) are not retained. -/
def ApplicationSecretDeletionShould (applicationMaterial : Bool → Nat → List Bytes)
    (tr : List RuntimeStep) : Prop :=
  ∀ (i : Nat) step, tr[i]? = some step → ∀ (direction : Bool) (n : Nat),
    n < historyKeyUpdates direction (runtimeHistory (tr.take (i + 1))) →
    ∀ x ∈ applicationMaterial direction n, x ∉ step.retainedConnectionSecrets

/- RFC text (verbatim):
RFC 8446 6:
   Alert messages convey a description of the alert and a legacy field
   that conveyed the severity level of the message in previous versions
   of TLS.  Alerts are divided into two classes: closure alerts and
   error alerts.  In TLS 1.3, the severity is implicit in the type of
   alert being sent, and the "level" field can safely be ignored.  The
   "close_notify" alert is used to indicate orderly closure of one
   direction of the connection.  Upon receiving such an alert, the TLS
   implementation SHOULD indicate end-of-data to the application.
-/
/-- §6: a received close_notify is later indicated as end-of-data. -/
def EndOfDataShould (tr : List RuntimeStep) : Prop :=
  ∀ (i : Nat) step a, tr[i]? = some step → step.event = .receiveAlert a →
    a.description = Alert.closeNotify →
    ∃ (j : Nat), ∃ later, i < j ∧ tr[j]? = some later ∧ later.event = .indicateEndOfData

/- RFC text (verbatim):
RFC 8446 6:
   Error alerts indicate abortive closure of the connection (see
   Section 6.2).  Upon receiving an error alert, the TLS implementation
   SHOULD indicate an error to the application and MUST NOT allow any
   further data to be sent or received on the connection.  Servers and
   clients MUST forget the secret values and keys established in failed
   connections, with the exception of the PSKs associated with session
   tickets, which SHOULD be discarded if possible.
-/
/-- §6: a received error alert is later indicated as an error. -/
def ErrorIndicationShould (tr : List RuntimeStep) : Prop :=
  ∀ (i : Nat) step a, tr[i]? = some step → step.event = .receiveAlert a →
    Alert.IsError a.description →
    ∃ (j : Nat), ∃ later, i < j ∧ tr[j]? = some later ∧ later.event = .indicateError

/- RFC text (verbatim):
RFC 8446 6:
   Error alerts indicate abortive closure of the connection (see
   Section 6.2).  Upon receiving an error alert, the TLS implementation
   SHOULD indicate an error to the application and MUST NOT allow any
   further data to be sent or received on the connection.  Servers and
   clients MUST forget the secret values and keys established in failed
   connections, with the exception of the PSKs associated with session
   tickets, which SHOULD be discarded if possible.
-/
/-- §6: in a failed connection the PSKs of the tickets it cached are
discarded after the failure. -/
def TicketDiscardShould (tr : List RuntimeStep) : Prop :=
  ∀ (i f : Nat) cached failed t age, tr[i]? = some cached → cached.event = .cacheTicket t age →
    tr[f]? = some failed → failed.event.Fails →
    ∃ (j : Nat), ∃ later, i < j ∧ f < j ∧ tr[j]? = some later ∧ later.event = .discardTicket t

/- RFC text (verbatim):
RFC 8446 6.1:
   user_canceled:  This alert notifies the recipient that the sender is
      canceling the handshake for some reason unrelated to a protocol
      failure.  If a user cancels an operation after the handshake is
      complete, just closing the connection by sending a "close_notify"
      is more appropriate.  This alert SHOULD be followed by a
      "close_notify".  This alert generally has AlertLevel=warning.
-/
/-- §6.1: a sent user_canceled is followed by a sent close_notify. -/
def UserCanceledShould (tr : List RuntimeStep) : Prop :=
  ∀ (i : Nat) step a, tr[i]? = some step → step.event = .sendAlert a →
    a.description = Alert.userCanceled →
    ∃ (j : Nat), ∃ later b, i < j ∧ tr[j]? = some later ∧ later.event = .sendAlert b ∧
      b.description = Alert.closeNotify

/- No RFC rule: the NewSessionTickets a server sent in a run. -/
def ticketsSent (tr : List RuntimeStep) : Nat :=
  (tr.filter fun step => match step.event with
    | .handshake ⟨true, .newSessionTicket _⟩ => true
    | _ => false).length

/- RFC text (verbatim):
RFC 8446 Appendix C.4:
   Clients SHOULD NOT reuse a ticket for multiple connections.  Reuse of
   a ticket allows passive observers to correlate different connections.
   Servers that issue tickets SHOULD offer at least as many tickets as
   the number of connections that a client might use; for example, a web
   browser using HTTP/1.1 [RFC7230] might open six connections to a
   server.  Servers SHOULD issue new tickets with every connection.
   This ensures that clients are always able to use a new ticket when
   creating a new connection.
-/
/-- Appendix C.4: a server issues new tickets with every completed
connection, at least as many as the connections a client might use. -/
def TicketIssuanceShould (fromServer : Bool) (ticketsExpected : Nat) (tr : List RuntimeStep) :
    Prop :=
  fromServer = true → MainComplete (runtimeHistory tr) →
    1 ≤ ticketsSent tr ∧ ticketsExpected ≤ ticketsSent tr

/- RFC text (verbatim):
RFC 8446 4.2.10:
   A TLS implementation SHOULD NOT automatically resend early data;
   applications are in a better position to decide when retransmission
   is appropriate.  A TLS implementation MUST NOT automatically resend
   early data unless the negotiated connection selects the same ALPN
   protocol.

RFC 8446 6.2:
   Whenever an implementation encounters a fatal error condition, it
   SHOULD send an appropriate fatal alert and MUST close the connection
   without sending or receiving any additional data.  In the rest of
   this specification, when the phrases "terminate the connection" and
   "abort the handshake" are used without a specific alert it means that
   the implementation SHOULD send the alert indicated by the
   descriptions below.  The phrases "terminate the connection with an X
   alert" and "abort the handshake with an X alert" mean that the
   implementation MUST send alert X if it sends any alert.  All alerts
   defined below in this section, as well as all unknown alerts, are
   universally considered fatal as of TLS 1.3 (see Section 6).  The
   implementation SHOULD provide a way to facilitate logging the sending
   and receiving of alerts.

RFC 8446 7.2:
   Once client_/server_application_traffic_secret_N+1 and its associated
   traffic keys have been computed, implementations SHOULD delete
   client_/server_application_traffic_secret_N and its associated
   traffic keys.
-/
/-- A runtime trace (any prefix) conforming to the SHOULD rules. -/
def RuntimeTraceShould (fromServer transportContinues : Bool) (client : ClientPolicy)
    (inp : ShouldInputs) (tr : List RuntimeStep) : Prop :=
  RuntimeTraceOk fromServer transportContinues client tr ∧
  NoAutomaticResendShould tr ∧ FatalAlertShould tr ∧
  ApplicationSecretDeletionShould inp.applicationMaterial tr

/- RFC text (verbatim):
RFC 8446 6:
   Alert messages convey a description of the alert and a legacy field
   that conveyed the severity level of the message in previous versions
   of TLS.  Alerts are divided into two classes: closure alerts and
   error alerts.  In TLS 1.3, the severity is implicit in the type of
   alert being sent, and the "level" field can safely be ignored.  The
   "close_notify" alert is used to indicate orderly closure of one
   direction of the connection.  Upon receiving such an alert, the TLS
   implementation SHOULD indicate end-of-data to the application.

RFC 8446 6:
   Error alerts indicate abortive closure of the connection (see
   Section 6.2).  Upon receiving an error alert, the TLS implementation
   SHOULD indicate an error to the application and MUST NOT allow any
   further data to be sent or received on the connection.  Servers and
   clients MUST forget the secret values and keys established in failed
   connections, with the exception of the PSKs associated with session
   tickets, which SHOULD be discarded if possible.

RFC 8446 6.1:
   user_canceled:  This alert notifies the recipient that the sender is
      canceling the handshake for some reason unrelated to a protocol
      failure.  If a user cancels an operation after the handshake is
      complete, just closing the connection by sending a "close_notify"
      is more appropriate.  This alert SHOULD be followed by a
      "close_notify".  This alert generally has AlertLevel=warning.

RFC 8446 Appendix C.4:
   Clients SHOULD NOT reuse a ticket for multiple connections.  Reuse of
   a ticket allows passive observers to correlate different connections.
   Servers that issue tickets SHOULD offer at least as many tickets as
   the number of connections that a client might use; for example, a web
   browser using HTTP/1.1 [RFC7230] might open six connections to a
   server.  Servers SHOULD issue new tickets with every connection.
   This ensures that clients are always able to use a new ticket when
   creating a new connection.
-/
/-- A completed execution conforming to the SHOULD rules. -/
def RuntimeTerminatedShould (fromServer transportContinues : Bool) (client : ClientPolicy)
    (inp : ShouldInputs) (tr : List RuntimeStep) : Prop :=
  RuntimeTerminatedOk fromServer transportContinues client tr ∧
  RuntimeTraceShould fromServer transportContinues client inp tr ∧
  EndOfDataShould tr ∧ ErrorIndicationShould tr ∧ TicketDiscardShould tr ∧
  UserCanceledShould tr ∧ TicketIssuanceShould fromServer inp.ticketsExpected tr

/-! ## Across connections -/

/- No RFC rule: ticket `x` offered in a connection's first ClientHello. -/
def OffersTicket (conn : ClientPolicy × ClientHello) (x : Bytes) : Prop :=
  (∃ (k : Nat), ∃ t age suite alpn cert, conn.1.pskOrigins[k]? = some (.ticket t age suite alpn cert) ∧
    t.ticket = x) ∧
  ∃ o, OfferedPsksOf conn.2 o ∧ ∃ i ∈ o.identities, i.identity = x

/- RFC text (verbatim):
RFC 8446 Appendix C.4:
   Clients SHOULD NOT reuse a ticket for multiple connections.  Reuse of
   a ticket allows passive observers to correlate different connections.
   Servers that issue tickets SHOULD offer at least as many tickets as
   the number of connections that a client might use; for example, a web
   browser using HTTP/1.1 [RFC7230] might open six connections to a
   server.  Servers SHOULD issue new tickets with every connection.
   This ensures that clients are always able to use a new ticket when
   creating a new connection.
-/
/-- Appendix C.4: over a client's connections (policy and first
ClientHello of each), no ticket is offered in two of them. -/
def ClientTicketReuseShould (conns : List (ClientPolicy × ClientHello)) : Prop :=
  ∀ (i j : Nat) a b x, i ≠ j → conns[i]? = some a → conns[j]? = some b →
    OffersTicket a x → ¬ OffersTicket b x

/- RFC text (verbatim):
RFC 8446 8:
   The first class of attack can be prevented by sharing state to
   guarantee that the 0-RTT data is accepted at most once.  Servers
   SHOULD provide that level of replay safety by implementing one of the
   methods described in this section or by equivalent means.  It is
   understood, however, that due to operational concerns not all
   deployments will maintain state at that level.  Therefore, in normal
   operation, clients will not know which, if any, of these mechanisms
   servers actually implement and hence MUST only send early data which
   they deem safe to be replayed.

RFC 8446 8:
   In addition to the direct effects of replays, there is a class of
   attacks where even operations normally considered idempotent could be
   exploited by a large number of replays (timing attacks, resource
   limit exhaustion and others, as described in Appendix E.5).  Those
   can be mitigated by ensuring that every 0-RTT payload can be replayed
   only a limited number of times.  The server MUST ensure that any
   instance of it (be it a machine, a thread, or any other entity within
   the relevant serving infrastructure) would accept 0-RTT for the same
   0-RTT handshake at most once; this limits the number of replays to
   the number of server instances in the deployment.  Such a guarantee
   can be accomplished by locally recording data from recently received
   ClientHellos and rejecting repeats, or by any other method that

   provides the same or a stronger guarantee.  The "at most once per
   server instance" guarantee is a minimum requirement; servers SHOULD
   limit 0-RTT replays further when feasible.
-/
/-- §8: across every instance of a deployment (each a list of handshakes,
as in `InstanceZeroRttOk`), 0-RTT is accepted for the same 0-RTT handshake
at most once. This is the replay safety the first SHOULD asks for and the
furthest limit the second ("limit 0-RTT replays further") can reach. -/
def DeploymentZeroRttShould (instances : List (List ZeroRttHandshake)) : Prop :=
  (zeroRttRecord instances.flatten).Nodup

/- No RFC rule: a ClientHello advertises some GREASE value (RFC 8701
section 3.1 lists where a client may). -/
def AdvertisesGrease (ch : ClientHello) : Prop :=
  (∃ s ∈ ch.cipherSuites, IsGrease s) ∨ (∃ e ∈ ch.exts, IsGrease e.etype) ∨
  (∃ gs, ExtIs ch.exts ExtType.supportedGroups namedGroupListG gs ∧ ∃ g ∈ gs, IsGrease g) ∨
  (∃ ss, ExtIs ch.exts ExtType.signatureAlgorithms signatureSchemeListG ss ∧ ∃ s ∈ ss, IsGrease s) ∨
  (∃ ss, ExtIs ch.exts ExtType.signatureAlgorithmsCert signatureSchemeListG ss ∧
    ∃ s ∈ ss, IsGrease s) ∨
  (∃ vs, ExtIs ch.exts ExtType.supportedVersions supportedVersionsCH vs ∧ ∃ v ∈ vs, IsGrease v) ∨
  (∃ m, OffersPskMode ch m ∧ IsGreasePskMode m) ∨
  (∃ n, OffersAlpn ch n ∧ IsGreaseAlpn n)

/- RFC text (verbatim):
RFC 8701 7:
   Historically, when interoperability problems arise in deploying new
   TLS features, implementations have used a fallback retry on error
   with the feature disabled.  This allows an active attacker to
   silently disable the new feature.  By preventing a class of such
   interoperability problems, GREASE reduces the need for this kind of
   fallback.  Implementations SHOULD NOT retry with GREASE disabled on
   connection failure.  While allowing an attacker to disable GREASE is
   unlikely to have immediate security consequences, such a fallback
   would prevent GREASE from defending against extensibility failures.
-/
/-- RFC 8701 section 7: over a client's consecutive connection attempts
(first ClientHello, and whether the attempt failed), an attempt after a
failed one that advertised GREASE advertises GREASE too. -/
def GreaseRetryShould (attempts : List (ClientHello × Bool)) : Prop :=
  ∀ (i : Nat) ch next, attempts[i]? = some (ch, true) → AdvertisesGrease ch →
    attempts[i + 1]? = some next → AdvertisesGrease next.1

/-! ## Implementation -/

/- RFC text (verbatim):
RFC 8446 9.1:
   A TLS-compliant application MUST implement the TLS_AES_128_GCM_SHA256
   [GCM] cipher suite and SHOULD implement the TLS_AES_256_GCM_SHA384
   [GCM] and TLS_CHACHA20_POLY1305_SHA256 [RFC8439] cipher suites (see
   Appendix B.4).
-/
/-- §9.1: the implementation offers TLS_AES_256_GCM_SHA384 and
TLS_CHACHA20_POLY1305_SHA256. -/
def SuitesShould (impl : Implementation) : Prop :=
  Suite.aes256GcmSha384 ∈ impl.suites ∧ Suite.chacha20Poly1305Sha256 ∈ impl.suites

/- RFC text (verbatim):
RFC 8446 9.1:
   A TLS-compliant application MUST support digital signatures with
   rsa_pkcs1_sha256 (for certificates), rsa_pss_rsae_sha256 (for
   CertificateVerify and certificates), and ecdsa_secp256r1_sha256.  A
   TLS-compliant application MUST support key exchange with secp256r1
   (NIST P-256) and SHOULD support key exchange with X25519 [RFC7748].
-/
/-- §9.1: the implementation supports key exchange with X25519. -/
def X25519Should (impl : Implementation) : Prop := Group.x25519 ∈ impl.groups

/-! ## Appendix D: met by the MUST relation of a TLS 1.3-only endpoint -/

/- RFC text (verbatim):
RFC 8446 Appendix D.1:
   A TLS 1.3 client who wishes to negotiate with servers that do not
   support TLS 1.3 will send a normal TLS 1.3 ClientHello containing
   0x0303 (TLS 1.2) in ClientHello.legacy_version but with the correct
   version(s) in the "supported_versions" extension.  If the server does
   not support TLS 1.3, it will respond with a ServerHello containing an
   older version number.  If the client agrees to use this version, the
   negotiation will proceed as appropriate for the negotiated protocol.
   A client using a ticket for resumption SHOULD initiate the connection
   using the version that was previously negotiated.

RFC 8446 Appendix D.1:
   Some legacy server implementations are known to not implement the TLS
   specification properly and might abort connections upon encountering
   TLS extensions or versions which they are not aware of.
   Interoperability with buggy servers is a complex topic beyond the
   scope of this document.  Multiple connection attempts may be required
   in order to negotiate a backward-compatible connection; however, this
   practice is vulnerable to downgrade attacks and is NOT RECOMMENDED.

RFC 8446 Appendix D.3:
   A client that attempts to send 0-RTT data MUST fail a connection if
   it receives a ServerHello with TLS 1.2 or older.  It can then retry
   the connection with 0-RTT disabled.  To avoid a downgrade attack, the
   client SHOULD NOT disable TLS 1.3, only 0-RTT.
-/
/-- Appendix D.1, D.3: every ClientHello of this spec offers TLS 1.3 and no
older version, so a client resuming a ticket uses the version negotiated
before (only TLS 1.3 issues NewSessionTicket), never makes a fallback
attempt with an older version, and never disables TLS 1.3. -/
theorem clientHelloOk_tls13_only {pol : ClientPolicy} {ch : ClientHello}
    (ok : ClientHelloOk pol ch) :
    ∃ vs, ExtIs ch.exts ExtType.supportedVersions supportedVersionsCH vs ∧
      Version.tls13 ∈ vs ∧ ∀ v ∈ vs, v = Version.tls13 ∨ IsGrease v :=
  ok.2.2.2.2.2.2.2.2.2.2.1

/- RFC text (verbatim):
RFC 8446 Appendix D.1:
   Note that 0-RTT data is not compatible with older servers and
   SHOULD NOT be sent absent knowledge that the server supports TLS 1.3.
   See Appendix D.3.
-/
/-- Appendix D.1: 0-RTT data is sent only with the first PSK's stored
parameters, from a TLS 1.3 NewSessionTicket or an external PSK provisioned
for early data (`PskOrigin.EarlyParameters`), so the client knows the
server supports TLS 1.3. -/
theorem clientEarlyDataOk_origin {pol : ClientPolicy} {ch : ClientHello} {identity : Bytes}
    {suite : UInt16} {alpn : Option Bytes} {limit : Option UInt32}
    (ok : ClientEarlyDataOk pol ch identity suite alpn limit) :
    ∃ p, pol.pskOrigins.head? = some p ∧
      ((∃ t age s a cert, p = .ticket t age s a cert) ∨
       (∃ id h s a, p = .external id h s a true)) := by
  obtain ⟨_, p, _, _, head, _, _, _, _, params, _⟩ := ok
  refine ⟨p, head, ?_⟩
  cases p with
  | ticket t age s a cert => exact Or.inl ⟨t, age, s, a, cert, rfl⟩
  | external id h s a allowed =>
    obtain ⟨allowedTrue, _⟩ := params
    exact Or.inr ⟨id, h, s, a, by rw [allowedTrue]⟩

end Tls
