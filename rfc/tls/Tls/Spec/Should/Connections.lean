import Tls.Spec.ConnectionRun
import Tls.Spec.ReceiveRunOk
import Tls.Spec.Should.Certificates
import Tls.Spec.Should.ClientHello
import Tls.Spec.Should.NewSessionTicket
import Tls.Spec.Should.Receivers
import Tls.Spec.Should.Records
import Tls.Spec.Should.ServerAnswer

section
namespace Tls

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

end Tls
end
