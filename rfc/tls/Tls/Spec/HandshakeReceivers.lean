import Tls.Spec.CertificateFaults
import Tls.Spec.CertificateRequestFaults
import Tls.Spec.CertificateVerify
import Tls.Spec.ClientHelloFaults
import Tls.Spec.EncryptedExtensions
import Tls.Spec.EndOfEarlyData
import Tls.Spec.Finished
import Tls.Spec.HandshakeEnvironment
import Tls.Spec.KeyUpdate
import Tls.Spec.MessageOrder
import Tls.Spec.NewSessionTicket
import Tls.Spec.ServerHelloFaults

section
namespace Tls

/- RFC text (verbatim):
RFC 8446 4:
  Protocol messages MUST be sent in the order defined in Section 4.4.1
  and shown in the diagrams in Section 2.  A peer which receives a
  handshake message in an unexpected order MUST abort the handshake
  with an "unexpected_message" alert.

RFC 8446 4:
  The handshake protocol is used to negotiate the security parameters
  of a connection.  Handshake messages are supplied to the TLS record
  layer, where they are encapsulated within one or more TLSPlaintext or
  TLSCiphertext structures which are processed and transmitted as
  specified by the current active connection state.
-/
/-- A fixed choice of one of the receiver relations. Unlike an arbitrary
body predicate, this dispatcher cannot declare an invalid Finished or
signature acceptable by choosing a relation that is always true. -/
inductive HandshakeReceiver where
  /- No RFC rule: selects a receiver relation; the rules are in that relation -/
  | clientHello (ctx : ServerHelloCtx)
  /- No RFC rule: selects a receiver relation; the rules are in that relation -/
  | serverHello (ctx : ClientHelloCtx)
  /- No RFC rule: selects a receiver relation; the rules are in that relation -/
  | encryptedExtensions (ctx : ClientEeCtx)
  /- No RFC rule: selects a receiver relation; the rules are in that relation -/
  | certificateRequest (ctx : ClientCrCtx)
  /- No RFC rule: selects a receiver relation; the rules are in that relation -/
  | certificate (ctx : CertificateCtx)
  /- No RFC rule: selects a receiver relation; the rules are in that relation -/
  | certificateVerify (ctx : CertificateVerifyCtx)
  /- No RFC rule: selects a receiver relation; the rules are in that relation -/
  | finished (ctx : FinishedCtx)
  /- No RFC rule: selects a receiver relation; the rules are in that relation -/
  | newSessionTicket (recog : Recognition)
  /- No RFC rule: selects a receiver relation; the rules are in that relation -/
  | endOfEarlyData
  /- No RFC rule: selects a receiver relation; the rules are in that relation -/
  | keyUpdate

/- No RFC rule: the handshake type each receiver relation handles -/
/-- §4: each fixed body receiver handles its matching handshake type. -/
def HandshakeReceiver.msgType : HandshakeReceiver → UInt8
  | .clientHello _ => HsType.clientHello
  | .serverHello _ => HsType.serverHello
  | .encryptedExtensions _ => HsType.encryptedExtensions
  | .certificateRequest _ => HsType.certificateRequest
  | .certificate _ => HsType.certificate
  | .certificateVerify _ => HsType.certificateVerify
  | .finished _ => HsType.finished
  | .newSessionTicket _ => HsType.newSessionTicket
  | .endOfEarlyData => HsType.endOfEarlyData
  | .keyUpdate => HsType.keyUpdate

/- No RFC rule: embeds a typed outcome in the outcome over all bodies -/
/-- §4, §6: embed a typed message result without changing acceptance or alerts. -/
def LiftOutcome {α : Type} (wrap : α → Body) (relation : Outcome α → Prop) : Outcome Body → Prop
  | .accept b => ∃ v, b = wrap v ∧ relation (.accept v)
  | .reject a => relation (.reject a)
  | .close => relation .close

/- RFC text (verbatim):
RFC 8446 4:
  The handshake protocol is used to negotiate the security parameters
  of a connection.  Handshake messages are supplied to the TLS record
  layer, where they are encapsulated within one or more TLSPlaintext or
  TLSCiphertext structures which are processed and transmitted as
  specified by the current active connection state.

RFC 8446 4:
  Protocol messages MUST be sent in the order defined in Section 4.4.1
  and shown in the diagrams in Section 2.  A peer which receives a
  handshake message in an unexpected order MUST abort the handshake
  with an "unexpected_message" alert.
-/
/-- §4.1–§4.6: invoke the specified receiver, rather than a caller-supplied predicate. -/
def HandshakeReceiver.receives (receiver : HandshakeReceiver) (bytes : Bytes) : Outcome Body → Prop :=
  match receiver with
  | .clientHello ctx => LiftOutcome .clientHello (ServerReceivesClientHello ctx bytes)
  | .serverHello ctx => LiftOutcome .serverHello (ClientReceivesServerHello ctx bytes)
  | .encryptedExtensions ctx => LiftOutcome .encryptedExtensions (ClientReceivesEncryptedExtensions ctx bytes)
  | .certificateRequest ctx => LiftOutcome .certificateRequest (ClientReceivesCertificateRequest ctx bytes)
  | .certificate ctx => LiftOutcome .certificate (ReceivesCertificate ctx bytes)
  | .certificateVerify ctx => LiftOutcome .certificateVerify (ReceivesCertificateVerify ctx bytes)
  | .finished ctx => LiftOutcome .finished (ReceivesFinished ctx bytes)
  | .newSessionTicket recog => LiftOutcome .newSessionTicket (ClientReceivesNewSessionTicket recog bytes)
  | .endOfEarlyData => LiftOutcome (fun _ => .endOfEarlyData) (ReceivesEndOfEarlyData bytes)
  | .keyUpdate => LiftOutcome .keyUpdate (ReceivesKeyUpdate bytes)

/- RFC text (verbatim):
RFC 8446 4.4:
  The computations for the Authentication messages all uniformly take
  the following inputs:

  -  The certificate and signing key to be used.

  -  A Handshake Context consisting of the set of messages to be
     included in the transcript hash.

  -  A Base Key to be used to compute a MAC key.

  Based on these inputs, the messages then contain:

  Certificate:  The certificate to be used for authentication, and any
     supporting certificates in the chain.  Note that certificate-based
     client authentication is not available in PSK handshake flows
     (including 0-RTT).

  CertificateVerify:  A signature over the value
     Transcript-Hash(Handshake Context, Certificate).

  Finished:  A MAC over the value Transcript-Hash(Handshake Context,
     Certificate, CertificateVerify) using a MAC key derived from the
     Base Key.

  The following table defines the Handshake Context and MAC Base Key
  for each scenario:

  +-----------+-------------------------+-----------------------------+
  | Mode      | Handshake Context       | Base Key                    |
  +-----------+-------------------------+-----------------------------+
  | Server    | ClientHello ... later   | server_handshake_traffic_   |
  |           | of EncryptedExtensions/ | secret                      |
  |           | CertificateRequest      |                             |
  |           |                         |                             |
  | Client    | ClientHello ... later   | client_handshake_traffic_   |
  |           | of server               | secret                      |
  |           | Finished/EndOfEarlyData |                             |
  |           |                         |                             |
  | Post-     | ClientHello ... client  | client_application_traffic_ |
  | Handshake | Finished +              | secret_N                    |
  |           | CertificateRequest      |                             |
  +-----------+-------------------------+-----------------------------+

RFC 8446 4.4.3:
  If the CertificateVerify message is sent by a server, the signature
  algorithm MUST be one offered in the client's "signature_algorithms"
  extension unless no valid certificate chain can be produced without
  unsupported algorithms (see Section 4.2.3).

RFC 8446 4.4.3:
  If sent by a client, the signature algorithm used in the signature
  MUST be one of those present in the supported_signature_algorithms
  field of the "signature_algorithms" extension in the
  CertificateRequest message.

RFC 8446 7.1:
  The Hash function used by Transcript-Hash and HKDF is the cipher
  suite hash algorithm.  Hash.length is its output length in bytes.
  Messages is the concatenation of the indicated handshake messages,
  including the handshake message type and length fields, but not
  including record layer headers.  Note that in some cases a zero-
  length Context (indicated by "") is passed to HKDF-Expand-Label.  The
  labels specified in this document are all ASCII strings and do not
  include a trailing NUL byte.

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

RFC 8446 4.6.2:
  When the client has sent the "post_handshake_auth" extension (see
  Section 4.2.6), a server MAY request client authentication at any
  time after the handshake has completed by sending a
  CertificateRequest message.  The client MUST respond with the
  appropriate Authentication messages (see Section 4.4).  If the client
  chooses to authenticate, it MUST send Certificate, CertificateVerify,
  and Finished.  If it declines, it MUST send a Certificate message
  containing no certificates followed by Finished.  All of the client's
  messages for a given response MUST appear consecutively on the wire
  with no intervening messages of other types.

RFC 8446 4.2.2:
  When a server is operating statelessly, it may receive an unprotected
  record of type change_cipher_spec between the first and second
  ClientHello (see Section 5).  Since the server is not storing any
  state, this will appear as if it were the first message to be
  received.  Servers operating statelessly MUST ignore these records.

RFC 9001 8.2:
  The quic_transport_parameters extension is carried in the ClientHello
  and the EncryptedExtensions messages during the handshake.  Endpoints
  MUST send the quic_transport_parameters extension; endpoints that
  receive ClientHello or EncryptedExtensions messages without the
  quic_transport_parameters extension MUST close the connection with an
  error of type 0x016d (equivalent to a fatal TLS missing_extension
  alert, see Section 4.8).
-/
/-- §4.1–§4.6: contextual facts for a concrete message check. The environment is fixed
for the connection; all transcript-dependent inputs are obtained from the
completed message history. -/
def HandshakeReceiver.Bound (env : HandshakeEnvironment) (history : List HandshakeEvent)
    (fromServer : Bool) : HandshakeReceiver → Prop
  | .clientHello ctx =>
    fromServer = false ∧ ctx.recog = env.recognition true ∧
    ctx.knownPskHash = env.knownPskHash ∧ ctx.stateless = env.statelessServer ∧
    ctx.transport = env.transport ∧ ctx.quicCapable = env.quicCapable ∧
    (ctx.stateless = false →
      (ctx.retry = none ↔ ¬ ∃ sh ∈ historyServerHellos history, sh.IsRetry)) ∧
    (∀ ch hrr, ctx.retry = some (ch, hrr) →
      (historyClientHellos history).head? = some ch ∧
      hrr ∈ historyServerHellos history ∧ hrr.IsRetry)
  | .serverHello ctx =>
    fromServer = true ∧ ctx.recog = env.recognition false ∧
    (historyClientHellos history).getLast? = some ctx.sent ∧
    (ctx.retry = none ↔ ¬ ∃ sh ∈ historyServerHellos history, sh.IsRetry) ∧
    (∀ hrr, ctx.retry = some hrr → hrr ∈ historyServerHellos history ∧ hrr.IsRetry) ∧
    (∀ o, OfferedPsksOf ctx.sent o → ctx.pskHashes.length = o.identities.length ∧
      ∀ (i : Nat) (identity : PskIdentity) h, o.identities[i]? = some identity → ctx.pskHashes[i]? = some h →
        env.clientPskHash identity.identity = h)
  | .encryptedExtensions ctx =>
    fromServer = true ∧ ctx.recog = env.recognition false ∧
    (historyClientHellos history).getLast? = some ctx.sent ∧
    (historyServerHellos history).getLast? = some ctx.serverHello ∧ ¬ ctx.serverHello.IsRetry ∧
    ctx.transport = env.transport ∧ ctx.quicCapable = env.quicCapable
  | .certificateRequest ctx =>
    fromServer = true ∧ ctx.recog = env.recognition false ∧
    (historyClientHellos history).getLast? = some ctx.sent ∧
    (ctx.phase = .post ↔ MainComplete history) ∧
    (ctx.pskAuth = true ↔ ∃ sh ∈ historyServerHellos history,
      ¬ sh.IsRetry ∧ HasExt sh.exts ExtType.preSharedKey) ∧
    ctx.earlierContexts = (historyRequests history).map (·.context)
  | .certificate ctx =>
    ctx.fromServer = fromServer ∧ ctx.recog = env.recognition (!fromServer) ∧
    ctx.facts = env.facts ∧ ctx.ocspSatisfactory = env.ocspSatisfactory ∧
    (∃ ee, (⟨true, .encryptedExtensions ee⟩ : HandshakeEvent) ∈ history ∧
      NegotiatedCertificateType ee fromServer ctx.certificateType) ∧
    (if fromServer then
      ∃ ch, (historyClientHellos history).getLast? = some ch ∧
        ctx.requests = [([], extTypes ch.exts)]
     else ctx.requests = (outstandingRequests history).map (fun cr => (cr.context, extTypes cr.extensions))) ∧
    (∀ cr ∈ outstandingRequests history,
      (¬ HasExt cr.extensions ExtType.oidFilters → ctx.requestFilters cr.context = []) ∧
      ∀ fs, ExtIs cr.extensions ExtType.oidFilters oidFiltersG fs → ctx.requestFilters cr.context = fs)
  | .certificateVerify ctx =>
    ctx.fromServer = fromServer ∧ AuthContext.Bound fromServer history ctx.context ∧
    HistorySignatureOffers fromServer history ctx.offered ∧
    (∃ h, HistoryHash history h ∧ ctx.hash = (env.hashFns h).hash) ∧
    ∃ c own, (historyCertificates fromServer history).getLast? = some c ∧
      c.certificateList.head?.map (·.certData) = some own ∧
      ctx.keyCompatible = env.facts.keyCompatible own ∧
      ctx.sigVerify = TlsSignatureVerifies env.signaturePrimitives own
  | .finished ctx =>
    ctx.fromServer = fromServer ∧ HistoryHash history ctx.alg ∧
    ctx.fns = env.hashFns ctx.alg ∧ ctx.keys = env.keys ∧
    ctx.generation = historyKeyUpdates false history ∧
    AuthContext.Bound fromServer history ctx.context
  | .newSessionTicket recog => fromServer = true ∧ recog = env.recognition false
  | .endOfEarlyData => fromServer = false
  | .keyUpdate => True

/- RFC text (verbatim):
RFC 8446 4:
  Protocol messages MUST be sent in the order defined in Section 4.4.1
  and shown in the diagrams in Section 2.  A peer which receives a
  handshake message in an unexpected order MUST abort the handshake
  with an "unexpected_message" alert.

RFC 8446 Appendix A.1:
                             START <----+
              Send ClientHello |        | Recv HelloRetryRequest
         [K_send = early data] |        |
                               v        |
          /                 WAIT_SH ----+
          |                    | Recv ServerHello
          |                    | K_recv = handshake
      Can |                    V
     send |                 WAIT_EE
    early |                    | Recv EncryptedExtensions
     data |           +--------+--------+
          |     Using |                 | Using certificate
          |       PSK |                 v
          |           |            WAIT_CERT_CR
          |           |        Recv |       | Recv CertificateRequest
          |           | Certificate |       v
          |           |             |    WAIT_CERT
          |           |             |       | Recv Certificate
          |           |             v       v
          |           |              WAIT_CV
          |           |                 | Recv CertificateVerify
          |           +> WAIT_FINISHED <+
          |                  | Recv Finished
          \                  | [Send EndOfEarlyData]
                             | K_send = handshake
                             | [Send Certificate [+ CertificateVerify]]
   Can send                  | Send Finished
   app data   -->            | K_send = K_recv = application
   after here                v
                         CONNECTED

  Note that with the transitions as shown above, clients may send
  alerts that derive from post-ServerHello messages in the clear or
  with the early data keys.  If clients need to send such alerts, they
  SHOULD first rekey to the handshake keys if possible.
-/
/-- The main handshake's next message, with sender direction distinguished
as in §2 and §4.4.1. -/
inductive HandshakeStage where
  | clientHello | serverHello | encryptedExtensions | certificateOrRequest
  | serverCertificate | serverVerify | serverFinished | endOfEarlyData
  | clientCertificate | clientVerify | clientFinished | connected
  deriving DecidableEq

/- RFC text (verbatim):
RFC 8446 4:
  Protocol messages MUST be sent in the order defined in Section 4.4.1
  and shown in the diagrams in Section 2.  A peer which receives a
  handshake message in an unexpected order MUST abort the handshake
  with an "unexpected_message" alert.

RFC 8446 4.6.2:
  When the client has sent the "post_handshake_auth" extension (see
  Section 4.2.6), a server MAY request client authentication at any
  time after the handshake has completed by sending a
  CertificateRequest message.  The client MUST respond with the
  appropriate Authentication messages (see Section 4.4).  If the client
  chooses to authenticate, it MUST send Certificate, CertificateVerify,
  and Finished.  If it declines, it MUST send a Certificate message
  containing no certificates followed by Finished.  All of the client's
  messages for a given response MUST appear consecutively on the wire
  with no intervening messages of other types.
-/
/-- §4, §4.4.1, §4.6.2: negotiation and outstanding responses learned from messages. -/
structure HandshakeProgress where
  stage : HandshakeStage := .clientHello
  retried : Bool := false
  psk : Bool := false
  earlyAccepted : Bool := false
  /- RFC text (verbatim):
  RFC 9001 8.2:
    Negotiating the quic_transport_parameters extension causes the
    EndOfEarlyData to be removed; see Section 8.3.

  RFC 9001 8.3:
    The TLS EndOfEarlyData message is not used with QUIC.  QUIC does not
    rely on this message to mark the end of 0-RTT data or to signal the
    change to Handshake keys.

    Clients MUST NOT send the EndOfEarlyData message.  A server MUST
    treat receipt of a CRYPTO frame in a 0-RTT packet as a connection
    error of type PROTOCOL_VIOLATION.

    As a result, EndOfEarlyData does not appear in the TLS handshake
    transcript.
  -/
  /-- RFC 9001 §8.2, §8.3: quic_transport_parameters was negotiated (it is
  in EncryptedExtensions), which removes EndOfEarlyData. -/
  quic : Bool := false
  certRequested : Bool := false
  postAuth : Bool := false
  post : PostAuth := .idle []

/- RFC text (verbatim):
RFC 8446 4.5:
  If the server sent an "early_data" extension in EncryptedExtensions,
  the client MUST send an EndOfEarlyData message after receiving the
  server Finished.  If the server does not send an "early_data"
  extension in EncryptedExtensions, then the client MUST NOT send an
  EndOfEarlyData message.  This message indicates that all 0-RTT
  application_data messages, if any, have been transmitted and that the
  following records are protected under handshake traffic keys.
  Servers MUST NOT send this message, and clients receiving it MUST
  terminate the connection with an "unexpected_message" alert.  This
  message is encrypted under keys derived from the
  client_early_traffic_secret.

RFC 8446 4.6.2:
  When the client has sent the "post_handshake_auth" extension (see
  Section 4.2.6), a server MAY request client authentication at any
  time after the handshake has completed by sending a
  CertificateRequest message.  The client MUST respond with the
  appropriate Authentication messages (see Section 4.4).  If the client
  chooses to authenticate, it MUST send Certificate, CertificateVerify,
  and Finished.  If it declines, it MUST send a Certificate message
  containing no certificates followed by Finished.  All of the client's
  messages for a given response MUST appear consecutively on the wire
  with no intervening messages of other types.

RFC 9001 8.2:
  Negotiating the quic_transport_parameters extension causes the
  EndOfEarlyData to be removed; see Section 8.3.

RFC 9001 8.3:
  The TLS EndOfEarlyData message is not used with QUIC.  QUIC does not
  rely on this message to mark the end of 0-RTT data or to signal the
  change to Handshake keys.

  Clients MUST NOT send the EndOfEarlyData message.  A server MUST
  treat receipt of a CRYPTO frame in a 0-RTT packet as a connection
  error of type PROTOCOL_VIOLATION.

  As a result, EndOfEarlyData does not appear in the TLS handshake
  transcript.
-/
/-- §4.4.2, §4.5: early-data acceptance and authentication decide the client flight.
RFC 9001 §8.3: over QUIC "Clients MUST NOT send the EndOfEarlyData message". -/
def HandshakeProgress.afterServerFinished (s : HandshakeProgress) : HandshakeStage :=
  if s.earlyAccepted && !s.quic then .endOfEarlyData
  else if s.certRequested then .clientCertificate else .clientFinished

/- RFC text (verbatim):
RFC 8446 4.6.3:
  The KeyUpdate handshake message is used to indicate that the sender
  is updating its sending cryptographic keys.  This message can be sent
  by either peer after it has sent a Finished message.  Implementations
  that receive a KeyUpdate message prior to receiving a Finished
  message MUST terminate the connection with an "unexpected_message"
  alert.  After sending a KeyUpdate message, the sender SHALL send all
  its traffic using the next generation of keys, computed as described
  in Section 7.2.  Upon receiving a KeyUpdate, the receiver MUST update
  its receiving keys.

RFC 8446 4.6.1:
  Note: Although the resumption master secret depends on the client's
  second flight, a server which does not request client authentication
  MAY compute the remainder of the transcript independently and then
  send a NewSessionTicket immediately upon sending its Finished rather
  than waiting for the client Finished.  This might be appropriate in
  cases where the client is expected to open multiple TLS connections
  in parallel and would benefit from the reduced overhead of a
  resumption handshake, for example.
-/
/-- §4.4.4, §4.6.1, §4.6.3: states after the server's main Finished. -/
def HandshakeProgress.serverFinished (s : HandshakeProgress) : Prop :=
  s.stage = .endOfEarlyData ∨ s.stage = .clientCertificate ∨
  s.stage = .clientVerify ∨ s.stage = .clientFinished ∨ s.stage = .connected

end Tls
end
