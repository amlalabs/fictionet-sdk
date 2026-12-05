import Tls.Spec.ServerHelloOk

section
namespace Tls

/-! ## §8 0-RTT and anti-replay -/

/- RFC text (verbatim):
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
/-- §8: one handshake of a server instance: the ClientHello it answered and
whether it accepted 0-RTT for it. -/
structure ZeroRttHandshake where
  /- No RFC rule: the ClientHello of one handshake, a datum -/
  hello : ClientHello
  /- No RFC rule: whether 0-RTT was accepted in one handshake, a datum -/
  accepted : Bool

/- RFC text (verbatim):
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

RFC 8446 8.2:
   If the expected_arrival_time is in the window, then the server checks
   to see if it has recorded a matching ClientHello.  If one is found,
   it either aborts the handshake with an "illegal_parameter" alert or
   accepts the PSK but rejects 0-RTT.  If no matching ClientHello is
   found, then it accepts 0-RTT and then stores the ClientHello for as
   long as the expected_arrival_time is inside the window.  Servers MAY
   also implement data stores with false positives, such as Bloom
   filters, in which case they MUST respond to apparent replay by
   rejecting 0-RTT but MUST NOT abort the handshake.
-/
/-- §8: the ClientHellos a server instance accepted 0-RTT for, over its
handshakes in the order it answered them. -/
def zeroRttRecord (hs : List ZeroRttHandshake) : List ClientHello :=
  (hs.filter (·.accepted)).map (·.hello)

/- RFC text (verbatim):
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
/-- §8: "The server MUST ensure that any instance of it (be it a machine, a
thread, or any other entity within the relevant serving infrastructure)
would accept 0-RTT for the same 0-RTT handshake at most once". A replayed
0-RTT handshake is the same ClientHello: any other ClientHello derives
another client_early_traffic_secret (§7.1 hashes the ClientHello), under
which the replayed early data does not open. -/
def InstanceZeroRttOk (hs : List ZeroRttHandshake) : Prop := (zeroRttRecord hs).Nodup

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
/-- §4.2.11 "the server SHOULD perform a non-PSK handshake if possible": a
non-PSK handshake is possible when the server can choose a suite and an
(EC)DHE group for this ClientHello (`KeyChoiceOk` for `.dhe`, possibly
through a HelloRetryRequest) and the client sent "signature_algorithms",
which certificate authentication needs (§4.2.3). -/
def NonPskPossible (pol : ServerPolicy) (ch : ClientHello) : Prop :=
  ∃ suite g, suite ∈ ch.cipherSuites ∧ suite ∈ pol.suites ∧
    KeyChoiceOk pol ch suite (.dhe g) ∧ HasExt ch.exts ExtType.signatureAlgorithms

/- RFC text (verbatim):
RFC 8446 4.4.2.2:
   All certificates provided by the server MUST be signed by a signature
   algorithm advertised by the client if it is able to provide such a
   chain (see Section 4.2.3).  Certificates that are self-signed or
   certificates that are expected to be trust anchors are not validated
   as part of the chain and therefore MAY be signed with any algorithm.

RFC 8446 4.4.2.2:
   If the server cannot produce a certificate chain that is signed only
   via the indicated supported algorithms, then it SHOULD continue the
   handshake by sending the client a certificate chain of its choice
   that may include algorithms that are not known to be supported by the
   client.  This fallback chain SHOULD NOT use the deprecated SHA-1 hash
   algorithm in general, but MAY do so if the client's advertisement
   permits it, and MUST NOT do so otherwise.
-/
/-- §4.4.2.2: the server "is able to provide" a chain signed only via the
algorithms the client advertised: one of its available valid chains whose
certificates, other than those that begin a path, each carry a signature
scheme the client advertised for certificates (`CertSigAdvertised`). -/
def AdvertisedChainAvailable (facts : CertFacts) (ch : ClientHello) : Prop :=
  ∃ chain ∈ facts.availableChains, facts.validChain chain ∧ chain ≠ [] ∧
    ∀ cert ∈ chain, ¬ facts.beginsPath cert →
      ∃ s, facts.sigScheme cert = some s ∧ CertSigAdvertised ch.exts s

/- RFC text (verbatim):
RFC 8446 4.1.1:
   If the server is unable to negotiate a supported set of parameters
   (i.e., there is no overlap between the client and server parameters),
   it MUST abort the handshake with either a "handshake_failure" or
   "insufficient_security" fatal alert (see Section 6).

RFC 8446 4.1.1:
   If the server does not select a PSK, then the first three of these
   options are entirely orthogonal: the server independently selects a
   cipher suite, an (EC)DHE group and key share for key establishment,
   and a signature algorithm/certificate pair to authenticate itself to
   the client.  If there is no overlap between the received
   "supported_groups" and the groups supported by the server, then the
   server MUST abort the handshake with a "handshake_failure" or an
   "insufficient_security" alert.

RFC 7301 3.2:
   It is expected that a server will have a list of protocols that it
   supports, in preference order, and will only select a protocol if the
   client supports it.  In that case, the server SHOULD select the most
   highly preferred protocol that it supports and that is also
   advertised by the client.  In the event that the server supports no
   protocols that the client advertises, then the server SHALL respond
   with a fatal "no_application_protocol" alert.
-/
/-- §4.1.1, RFC 7301 §3.2: the aborts a server may or must make for a
ClientHello it parsed and accepted, given its policy. -/
inductive ServerAbort (pol : ServerPolicy) (ch : ClientHello) : Strength → UInt8 → Prop where
  /- RFC text (verbatim):
  RFC 8446 4.1.1:
     If the server is unable to negotiate a supported set of parameters
     (i.e., there is no overlap between the client and server parameters),
     it MUST abort the handshake with either a "handshake_failure" or
     "insufficient_security" fatal alert (see Section 6).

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
  /-- §4.1.1 "If the server is unable to negotiate a supported set of
  parameters (i.e., there is no overlap between the client and server
  parameters), it MUST abort the handshake with either a
  "handshake_failure" or "insufficient_security" fatal alert". No common
  TLS 1.3 cipher suite: -/
  | noSuite (a : UInt8) :
      (∀ s ∈ ch.cipherSuites, s ∉ pol.suites ∨ suiteHash s = none) →
      (a = Alert.handshakeFailure ∨ a = Alert.insufficientSecurity) →
      ServerAbort pol ch .must a
  /- RFC text (verbatim):
  RFC 8446 4.1.1:
     If the server does not select a PSK, then the first three of these
     options are entirely orthogonal: the server independently selects a
     cipher suite, an (EC)DHE group and key share for key establishment,
     and a signature algorithm/certificate pair to authenticate itself to
     the client.  If there is no overlap between the received
     "supported_groups" and the groups supported by the server, then the
     server MUST abort the handshake with a "handshake_failure" or an
     "insufficient_security" alert.

  RFC 8446 4.1.1:
     If the server selects a PSK, then it MUST also select a key
     establishment mode from the set indicated by the client's
     "psk_key_exchange_modes" extension (at present, PSK alone or with
     (EC)DHE).  Note that if the PSK can be used without (EC)DHE, then
     non-overlap in the "supported_groups" parameters need not be fatal,
     as it is in the non-PSK case discussed in the previous paragraph.

  RFC 8446 4.1.1:
     If the server is unable to negotiate a supported set of parameters
     (i.e., there is no overlap between the client and server parameters),
     it MUST abort the handshake with either a "handshake_failure" or
     "insufficient_security" fatal alert (see Section 6).
  -/
  /-- §4.1.1 no key exchange: no usable PSK and "If there is no overlap
  between the received "supported_groups" and the groups supported by the
  server, then the server MUST abort the handshake with a
  "handshake_failure" or an "insufficient_security" alert." -/
  | noKeyExchange (a : UInt8) :
      (∀ s k, s ∈ ch.cipherSuites → s ∈ pol.suites → ¬ KeyChoiceOk pol ch s k) →
      (a = Alert.handshakeFailure ∨ a = Alert.insufficientSecurity) →
      ServerAbort pol ch .must a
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
  /-- RFC 7301 §3.2 "In the event that the server supports no protocols
  that the client advertises, then the server SHALL respond with a fatal
  "no_application_protocol" alert." -/
  | noProtocol :
      pol.alpn ≠ [] → HasExt ch.exts ExtType.alpn →
      (∀ n, OffersAlpn ch n → n ∉ pol.alpn) →
      ServerAbort pol ch .must Alert.noApplicationProtocol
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

  RFC 8446 E.6:
     Because implementations respond to an invalid PSK binder by aborting
     the handshake, it may be possible for an attacker to verify whether a
     given PSK identity is valid.  Specifically, if a server accepts both
     external-PSK handshakes and certificate-based handshakes, a valid PSK
     identity will result in a failed handshake, whereas an invalid
     identity will just be skipped and result in a successful certificate
     handshake.  Servers which solely support PSK handshakes may be able
     to resist this form of attack by treating the cases where there is no
     valid PSK identity and where there is an identity but it has an
     invalid binder identically.

  RFC 8446 6.2:
     decrypt_error:  A handshake (not record layer) cryptographic
        operation failed, including being unable to correctly verify a
        signature or validate a Finished message or a PSK binder.
  -/
  /-- §4.2.11 "Prior to accepting PSK key establishment, the server MUST
  validate the corresponding binder value (see Section 4.2.11.2 below). If
  this value is not present or does not validate, the server MUST abort the
  handshake." Every binder the server validates (`pol.checkedBinders`,
  which holds the selected PSK's, `ServerPolicy.selectedChecked`) is
  validated prior to accepting that PSK; one that is absent or does not
  validate aborts the handshake (Appendix E.6 "implementations respond to
  an invalid PSK binder by aborting the handshake"), with no fallback to
  another PSK or to a full handshake (`ServerReplyOk` allows a ServerHello
  only when every validated binder validates). Validating more than one
  binder is allowed at the MUST level ("Servers SHOULD NOT attempt to
  validate multiple binders" is `SingleBinderShould` in `TlsShould`). No
  alert is named; §6.2 describes "decrypt_error" ("unable to correctly
  verify ... a PSK binder"), the alert the server SHOULD send
  (`badBinderOtherAlert` for any other). -/
  | badBinder (i : Nat) :
      i ∈ pol.checkedBinders → ¬ pol.binderValid ch i →
      ServerAbort pol ch .must Alert.decryptError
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

RFC 8446 6.2:
   decrypt_error:  A handshake (not record layer) cryptographic
      operation failed, including being unable to correctly verify a
      signature or validate a Finished message or a PSK binder.
  -/
  /-- §4.2.11 with §6.2: the abort is a MUST, the "decrypt_error" alert
  §6.2 describes for a PSK binder only a SHOULD. Any other error alert
  conforms to the MUST rules, not to the SHOULD rules. -/
  | badBinderOtherAlert (i : Nat) (a : UInt8) :
      i ∈ pol.checkedBinders → ¬ pol.binderValid ch i → a ≠ Alert.decryptError →
      ServerAbort pol ch .shouldNot a
  /- RFC text (verbatim):
  RFC 8446 4.2.8.1:
     Peers MUST validate each other's public key Y by ensuring that 1 < Y
     < p-1.  This check ensures that the remote peer is properly behaved
     and isn't forcing the local system into a small subgroup.

  RFC 8446 4.2.8.2:
     For the curves secp256r1, secp384r1, and secp521r1, peers MUST
     validate each other's public value Q by ensuring that the point is a
     valid point on the elliptic curve.  The appropriate validation
     procedures are defined in Section 4.3.7 of [ECDSA] and alternatively
     in Section 5.6.2.3 of [KEYAGREEMENT].  This process consists of three
     steps: (1) verify that Q is not the point at infinity (O), (2) verify
     that for Q = (x, y) both integers x and y are in the correct
     interval, and (3) ensure that (x, y) is a correct solution to the
     elliptic curve equation.  For these curves, implementors do not need
     to verify membership in the correct subgroup.

  RFC 8446 6.2:
     illegal_parameter:  A field in the handshake was incorrect or
        inconsistent with other fields.  This alert is used for errors
        which conform to the formal protocol syntax but are otherwise
        incorrect.
  -/
  /-- §4.2.8.1, §4.2.8.2, §6 ("a DHE share of p - 1" is the example of
  "illegal_parameter"): the client sent an invalid share. The server must
  not use it (`ServerHelloOk`), so when every answer open to it would, this
  is the abort left to it. -/
  | invalidShare (ks : List KeyShareEntry) (e : KeyShareEntry) :
      ExtIs ch.exts ExtType.keyShare keyShareCH ks → e ∈ ks →
      ¬ ShareValid e.group e.keyExchange →
      ServerAbort pol ch .may Alert.illegalParameter
  /- RFC text (verbatim):
  RFC 8446 6.2:
     unknown_psk_identity:  Sent by servers when PSK key establishment is
        desired but no acceptable PSK identity is provided by the client.
        Sending this alert is OPTIONAL; servers MAY instead choose to send
        a "decrypt_error" alert to merely indicate an invalid PSK
        identity.
  -/
  /-- §6.2 "unknown_psk_identity: Sent by servers when PSK key
  establishment is desired but no acceptable PSK identity is provided by
  the client. Sending this alert is OPTIONAL; servers MAY instead choose to
  send a "decrypt_error" alert". -/
  | unknownPsk (a : UInt8) :
      HasExt ch.exts ExtType.preSharedKey → (∀ i, pol.pskHash i = none) →
      ¬ NonPskPossible pol ch →
      (a = Alert.unknownPskIdentity ∨ a = Alert.decryptError) →
      ServerAbort pol ch .may a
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

RFC 8446 6.2:
   unknown_psk_identity:  Sent by servers when PSK key establishment is
      desired but no acceptable PSK identity is provided by the client.
      Sending this alert is OPTIONAL; servers MAY instead choose to send
      a "decrypt_error" alert to merely indicate an invalid PSK
      identity.
  -/
  /-- §4.2.11: "Any unknown PSKs (e.g., ones not in the PSK database or
  encrypted with an unknown key) SHOULD simply be ignored. If no acceptable
  PSKs are found, the server SHOULD perform a non-PSK handshake if
  possible." When a non-PSK handshake is possible, aborting for the
  unknown PSKs conforms to the MUST rules, not to the SHOULD rules. -/
  | unknownPskAvoidable (a : UInt8) :
      HasExt ch.exts ExtType.preSharedKey → (∀ i, pol.pskHash i = none) →
      NonPskPossible pol ch →
      (a = Alert.unknownPskIdentity ∨ a = Alert.decryptError) →
      ServerAbort pol ch .shouldNot a
  /-- §9.2 "Servers MAY require clients to send a valid "server_name"
  extension. Servers requiring this extension SHOULD respond to a
  ClientHello lacking a "server_name" extension by terminating the
  connection with a "missing_extension" alert." -/
  | requireSni :
      ¬ HasExt ch.exts ExtType.serverName →
      ServerAbort pol ch .may Alert.missingExtension
  /- RFC text (verbatim):
RFC 8446 9.2:
   Additionally, all implementations MUST support the use of the
   "server_name" extension with applications capable of using it.
   Servers MAY require clients to send a valid "server_name" extension.
   Servers requiring this extension SHOULD respond to a ClientHello
   lacking a "server_name" extension by terminating the connection with
   a "missing_extension" alert.
  -/
  /-- §9.2: requiring "server_name" is a MAY and its "missing_extension"
  alert a SHOULD. Any other error alert conforms to the MUST rules, not to
  the SHOULD rules. -/
  | requireSniOtherAlert (a : UInt8) :
      ¬ HasExt ch.exts ExtType.serverName → a ≠ Alert.missingExtension →
      ServerAbort pol ch .shouldNot a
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
  -/
  /-- RFC 6066 §3: a server that "does not recognize the server name"
  SHOULD "either abort the handshake by sending a fatal-level
  unrecognized_name(112) alert or continue the handshake". -/
  | unknownName :
      (∃ ns n, ExtIs ch.exts ExtType.serverName serverNameListG ns ∧ n ∈ ns ∧
        n.nameType = hostNameType ∧ ¬ pol.recognizesName n.name) →
      ServerAbort pol ch .may Alert.unrecognizedName
  /- RFC text (verbatim):
  RFC 8446 4.2.3:
     TLS 1.3 provides two extensions for indicating which signature
     algorithms may be used in digital signatures.  The
     "signature_algorithms_cert" extension applies to signatures in
     certificates, and the "signature_algorithms" extension, which
     originally appeared in TLS 1.2, applies to signatures in
     CertificateVerify messages.  The keys found in certificates MUST also
     be of appropriate type for the signature algorithms they are used
     with.  This is a particular issue for RSA keys and PSS signatures, as
     described below.  If no "signature_algorithms_cert" extension is
     present, then the "signature_algorithms" extension also applies to
     signatures appearing in certificates.  Clients which desire the
     server to authenticate itself via a certificate MUST send the
     "signature_algorithms" extension.  If a server is authenticating via
     a certificate and the client has not sent a "signature_algorithms"
     extension, then the server MUST abort the handshake with a
     "missing_extension" alert (see Section 9.2).

  RFC 8446 4.1.1:
     If the server successfully selects parameters and does not require a
     HelloRetryRequest, it indicates the selected parameters in the
     ServerHello as follows:

     -  If PSK is being used, then the server will send a "pre_shared_key"
        extension indicating the selected key.

     -  When (EC)DHE is in use, the server will also provide a "key_share"
        extension.  If PSK is not being used, then (EC)DHE and
        certificate-based authentication are always used.

     -  When authenticating via a certificate, the server will send the
        Certificate (Section 4.4.2) and CertificateVerify (Section 4.4.3)
        messages.  In TLS 1.3 as defined by this document, either a PSK or
        a certificate is always used, but not both.  Future documents may
        define how to use them together.
  -/
  /-- §4.2.3: "If a server is authenticating via a certificate and the
  client has not sent a "signature_algorithms" extension, then the server
  MUST abort the handshake with a "missing_extension" alert". Whether to
  authenticate with a certificate (rather than a PSK) is the server's
  choice; without any usable PSK it has no other. -/
  | noSigAlgsForCertificate :
      ¬ HasExt ch.exts ExtType.signatureAlgorithms →
      ServerAbort pol ch .may Alert.missingExtension
  /- RFC text (verbatim):
  RFC 8446 4.2.3:
     TLS 1.3 provides two extensions for indicating which signature
     algorithms may be used in digital signatures.  The
     "signature_algorithms_cert" extension applies to signatures in
     certificates, and the "signature_algorithms" extension, which
     originally appeared in TLS 1.2, applies to signatures in
     CertificateVerify messages.  The keys found in certificates MUST also
     be of appropriate type for the signature algorithms they are used
     with.  This is a particular issue for RSA keys and PSS signatures, as
     described below.  If no "signature_algorithms_cert" extension is
     present, then the "signature_algorithms" extension also applies to
     signatures appearing in certificates.  Clients which desire the
     server to authenticate itself via a certificate MUST send the
     "signature_algorithms" extension.  If a server is authenticating via
     a certificate and the client has not sent a "signature_algorithms"
     extension, then the server MUST abort the handshake with a
     "missing_extension" alert (see Section 9.2).

  RFC 8446 4.1.1:
     If the server successfully selects parameters and does not require a
     HelloRetryRequest, it indicates the selected parameters in the
     ServerHello as follows:

     -  If PSK is being used, then the server will send a "pre_shared_key"
        extension indicating the selected key.

     -  When (EC)DHE is in use, the server will also provide a "key_share"
        extension.  If PSK is not being used, then (EC)DHE and
        certificate-based authentication are always used.

     -  When authenticating via a certificate, the server will send the
        Certificate (Section 4.4.2) and CertificateVerify (Section 4.4.3)
        messages.  In TLS 1.3 as defined by this document, either a PSK or
        a certificate is always used, but not both.  Future documents may
        define how to use them together.
  -/
  | noSigAlgsNoPsk :
      ¬ HasExt ch.exts ExtType.signatureAlgorithms →
      (∀ s k, s ∈ ch.cipherSuites → s ∈ pol.suites → KeyChoiceOk pol ch s k → k.psk? = none) →
      ServerAbort pol ch .must Alert.missingExtension
  /- RFC text (verbatim):
  RFC 8446 8.2:
     In order to implement this, when a ClientHello is received, the
     server first verifies the PSK binder as described in Section 4.2.11.
     It then computes the expected_arrival_time as described in the next
     section and rejects 0-RTT if it is outside the recording window,
     falling back to the 1-RTT handshake.

  RFC 8446 8.2:
     If the expected_arrival_time is in the window, then the server checks
     to see if it has recorded a matching ClientHello.  If one is found,
     it either aborts the handshake with an "illegal_parameter" alert or
     accepts the PSK but rejects 0-RTT.  If no matching ClientHello is
     found, then it accepts 0-RTT and then stores the ClientHello for as
     long as the expected_arrival_time is inside the window.  Servers MAY
     also implement data stores with false positives, such as Bloom
     filters, in which case they MUST respond to apparent replay by
     rejecting 0-RTT but MUST NOT abort the handshake.

  RFC 8446 8.2:
     The server MUST derive the storage key only from validated sections
     of the ClientHello.  If the ClientHello contains multiple PSK
     identities, then an attacker can create multiple ClientHellos with
     different binder values for the less-preferred identity on the
     assumption that the server will not verify it (as recommended by
     Section 4.2.11).  I.e., if the client sends PSKs A and B but the
     server prefers A, then the attacker can change the binder for B
     without affecting the binder for A.  If the binder for B is part of
     the storage key, then this ClientHello will not appear as a
     duplicate, which will cause the ClientHello to be accepted, and may
     cause side effects such as replay cache pollution, although any 0-RTT
     data will not be decryptable because it will use different keys.  If
     the validated binder or the ClientHello.random is used as the storage
     key, then this attack is not possible.
  -/
  /-- §8.2: a server recording ClientHellos that finds a matching recorded
  ClientHello "either aborts the handshake with an "illegal_parameter"
  alert or accepts the PSK but rejects 0-RTT". The match is on the
  validated sections of the ClientHello ("The server MUST derive the
  storage key only from validated sections of the ClientHello",
  `ZeroRttValidatedEq`). A data store with false positives "MUST NOT abort
  the handshake", so the record must be exact (`ReplayRecord.exact`). -/
  | replayed (ch' : ClientHello) :
      pol.replay.exact = true → ch' ∈ pol.replay.accepted → ZeroRttValidatedEq ch ch' →
      ServerAbort pol ch .may Alert.illegalParameter
  /- RFC text (verbatim):
  RFC 7250 4.2:
     If the server receives a client hello that contains the
     client_certificate_type extension and/or the server_certificate_type
     extension, then three outcomes are possible:

     1.  The server does not support the extension defined in this
         document.  In this case, the server returns the server hello
         without the extensions defined in this document.

     2.  The server supports the extension defined in this document, but
         it does not have any certificate type in common with the client.
         Then, the server terminates the session with a fatal alert of
         type "unsupported_certificate".

     3.  The server supports the extensions defined in this document and
         has at least one certificate type in common with the client.  In
         this case, the processing rules described below are followed.

  RFC 7250 4.2:
     The server_certificate_type extension in the client hello indicates
     the types of certificates the client is able to process when provided
     by the server in a subsequent certificate payload.
  -/
  /-- RFC 7250 §4.2 outcome 2 for server_certificate_type: the server
  supports the extension and none of the types the client can process is
  one it supports: "the server terminates the session with a fatal alert of
  type "unsupported_certificate"". -/
  | noCommonServerCertificateType (ts sup : List UInt8) :
      ExtIs ch.exts ExtType.serverCertificateType certificateTypesG ts →
      pol.serverCertificateTypes = some sup → (∀ t ∈ ts, t ∉ sup) →
      ServerAbort pol ch .must Alert.unsupportedCertificate
  /- RFC text (verbatim):
  RFC 7250 4.2:
     2.  The server supports the extension defined in this document, but
         it does not have any certificate type in common with the client.
         Then, the server terminates the session with a fatal alert of
         type "unsupported_certificate".

  RFC 7250 4.2:
     If the server does not send a certificate_request payload (for
     example, because client authentication happens at the application
     layer or no client authentication is required) or none of the
     certificates supported by the client (as indicated in the
     client_certificate_type extension in the client hello) match the
     server-supported certificate types, then the client_certificate_type
     payload in the server hello MUST be omitted.
  -/
  /-- RFC 7250 §4.2 outcome 2 for client_certificate_type: the server
  supports the extension and none of the types the client can provide is
  one it supports. Outcome 2 terminates the session; the same section also
  covers this case by continuing with client_certificate_type omitted
  (`EncryptedExtensionsOk`). Both are allowed, so terminating with
  "unsupported_certificate" is a permitted answer, not a required one. -/
  | noCommonClientCertificateType (ts sup : List UInt8) :
      ExtIs ch.exts ExtType.clientCertificateType certificateTypesG ts →
      pol.clientCertificateTypes = some sup → (∀ t ∈ ts, t ∉ sup) →
      ServerAbort pol ch .may Alert.unsupportedCertificate
  /- RFC text (verbatim):
  RFC 8446 4.4.2.2:
     -  The certificate type MUST be X.509v3 [RFC5280], unless explicitly
        negotiated otherwise (e.g., [RFC7250]).

  RFC 8446 4.4.2.2:
     All certificates provided by the server MUST be signed by a signature
     algorithm advertised by the client if it is able to provide such a
     chain (see Section 4.2.3).  Certificates that are self-signed or
     certificates that are expected to be trust anchors are not validated
     as part of the chain and therefore MAY be signed with any algorithm.

  RFC 8446 4.4.2.2:
     If the server cannot produce a certificate chain that is signed only
     via the indicated supported algorithms, then it SHOULD continue the
     handshake by sending the client a certificate chain of its choice
     that may include algorithms that are not known to be supported by the
     client.  This fallback chain SHOULD NOT use the deprecated SHA-1 hash
     algorithm in general, but MAY do so if the client's advertisement
     permits it, and MUST NOT do so otherwise.

  RFC 8446 4.1.1:
     If the server is unable to negotiate a supported set of parameters
     (i.e., there is no overlap between the client and server parameters),
     it MUST abort the handshake with either a "handshake_failure" or
     "insufficient_security" fatal alert (see Section 6).

  RFC 8446 6.2:
     handshake_failure:  Receipt of a "handshake_failure" alert message
        indicates that the sender was unable to negotiate an acceptable
        set of security parameters given the options available.

  RFC 8446 6.2:
     insufficient_security:  Returned instead of "handshake_failure" when
        a negotiation has failed specifically because the server requires
        parameters more secure than those supported by the client.

  RFC 7250 4.2:
     The server_certificate_type extension in the client hello indicates
     the types of certificates the client is able to process when provided
     by the server in a subsequent certificate payload.
  -/
  /-- RFC 8446 §4.4.2.2: a server that authenticates with an X.509 certificate
  (it selected no PSK, and RawPublicKey cannot be negotiated for its
  certificate, RFC 7250 §4.2) and, by RFC 8446 §4.4.2.2, "cannot produce a
  certificate chain that is signed only via the indicated supported
  algorithms" "SHOULD continue the handshake by sending the client a
  certificate chain of its choice".
  A SHOULD, so aborting instead conforms to the MUST rules and not to the
  SHOULD rules (`shouldNot`). §4.4.2.2 names no alert; the alerts §4.1.1
  gives when the server "is unable to negotiate a supported set of
  parameters" are "handshake_failure" and "insufficient_security" (§6.2:
  "unable to negotiate an acceptable set of security parameters").
  `noAdvertisedChainOtherAlert` covers any other alert. -/
  | noAdvertisedChain (a : UInt8) :
      pol.selectedPsk = none →
      (∀ ts sup, ExtIs ch.exts ExtType.serverCertificateType certificateTypesG ts →
        pol.serverCertificateTypes = some sup →
        CertificateType.rawPublicKey ∉ ts ∨ CertificateType.rawPublicKey ∉ sup) →
      ¬ AdvertisedChainAvailable pol.certFacts ch →
      (a = Alert.handshakeFailure ∨ a = Alert.insufficientSecurity) →
      ServerAbort pol ch .shouldNot a
  /- RFC text (verbatim):
  RFC 8446 4.4.2.2:
     If the server cannot produce a certificate chain that is signed only
     via the indicated supported algorithms, then it SHOULD continue the
     handshake by sending the client a certificate chain of its choice
     that may include algorithms that are not known to be supported by the
     client.  This fallback chain SHOULD NOT use the deprecated SHA-1 hash
     algorithm in general, but MAY do so if the client's advertisement
     permits it, and MUST NOT do so otherwise.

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
  /-- §4.4.2.2 with §6.2: the abort of `noAdvertisedChain` with any other
  error alert. §6.2 makes the alert of an abort with no named alert a
  SHOULD ("SHOULD send an appropriate fatal alert"), so this too conforms to
  the MUST rules only. -/
  | noAdvertisedChainOtherAlert (a : UInt8) :
      pol.selectedPsk = none →
      (∀ ts sup, ExtIs ch.exts ExtType.serverCertificateType certificateTypesG ts →
        pol.serverCertificateTypes = some sup →
        CertificateType.rawPublicKey ∉ ts ∨ CertificateType.rawPublicKey ∉ sup) →
      ¬ AdvertisedChainAvailable pol.certFacts ch →
      a ≠ Alert.handshakeFailure → a ≠ Alert.insufficientSecurity →
      ServerAbort pol ch .shouldNot a

end Tls
end
