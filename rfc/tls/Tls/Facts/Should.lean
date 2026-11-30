import Tls.Facts.CertificateValidation
import Tls.Spec.Should

section

namespace Tls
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

end
