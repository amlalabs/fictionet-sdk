import Tls.Spec.HandshakeNext
import Tls.Spec.ReceiveRecord

section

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

end Tls
end
