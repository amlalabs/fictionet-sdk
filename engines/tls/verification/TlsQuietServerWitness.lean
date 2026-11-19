import TlsQuietServer
import TlsQuicServiceExample

/-! # A server walk into the authentication window without a credential

The QUIC server configuration below derives from `quicServerConfig`, whose
credential and PSK lists are already empty and whose services are supported.
It keeps the example's groups and algorithms, so `quicHello` passes the
server's checks. The answer is `serverReply`: unlike the client walk's
`serverHello`, its random is the example crypto's fresh value. It selects
the generated X25519 share and no PSK (RFC 8446 sections 4.1.3 and 4.2.8).

Starting with a real share preparation, the server takes ClientHello,
sends ServerHello, reports both held handshake secrets, and sends
EncryptedExtensions with QUIC transport parameters (RFC 9001 sections
4.1.3, 4.1.4 and 8.2). It then owes authentication but has no credential:
every continuation consisting of own events remains in `ServerAuthWindow`
and fails `QuietAfter`, whatever history is supplied.
-/

namespace TlsEngine

namespace NoCredential

open HandshakeExample

noncomputable section

def cfg : Config := { quicServerConfig with credentials := [], psks := [] }

theorem supported : Supported retryCodec crypto cfg := quicServerSupported

def c0 : State := shared

theorem prepared : Prepared retryCodec crypto cfg c0 :=
  .share .start (Step.share start 29 rfl (Or.inl rfl) (by decide))

theorem clock : c0.nowMs < clockLimit := by decide

def c1 : State :=
  commitMessage retryCodec crypto cfg c0 .client (.clientHello quicHello) .answerHello

def c2 : State :=
  commitMessage retryCodec crypto cfg c1 .server (.serverHello serverReply) .encryptedExtensions

def d : State :=
  commitMessage retryCodec crypto cfg c2 .server (.encryptedExtensions quicEE) .serverAuth

def events : List QuicEvent :=
  [.took .initial (.clientHello quicHello), .sent .initial (.serverHello serverReply),
   .secret .handshake false c2.serverHandshakeSecret,
   .secret .handshake true c2.clientHandshakeSecret,
   .sent .handshake (.encryptedExtensions quicEE)]

@[local simp] theorem encode_eq (w : Codec) (m : Body) : w.encode m = encode m := rfl

attribute [local simp] cfg quicServerConfig serverConfig config c0 shared start
  crypto info helloOf clientHello quicHello quicParams serverReply quicEE serverParams
  Tls.ClientHello.exts Tls.ServerHello.exts Side.peer retryCodec codec retryExtension extension
  findExt Has ExtIs sigs certSigs offered grouped modes Tls.HashAlg.length Tls.suiteHash
  placeVersions placeGroups placeSchemes placeShares placeCertificateTypes placeVersion
  placeShare placeCertificateType goodNil goodCons handshakeChecks messageChecks quicChecks
  Tls.QuicExt helloChecks commonHelloChecks ServerChecks extChecks extTypes placements
  interpreted Responses nextPhase SenderChecks selectedIndex selectedShare selectedPsk SelectedBinder

theorem took_checks :
    Good (handshakeChecks retryCodec crypto cfg c0 .client (.clientHello quicHello)) := by
  simp +decide

theorem c1_eq : c1 =
    { shared with
      phase := .answerHello, firstHello := some quicHello, hello := some quicHello,
      randomCounter := 3, transcript := encode (.clientHello quicHello) } := by
  simp [c1, commitMessage, applyMessage, installEarly, earlyPsk, selectedIdentity, append]

theorem reply_checks :
    Good (handshakeChecks retryCodec crypto cfg c1 .server (.serverHello serverReply)) ∧
    SenderChecks retryCodec crypto cfg c1.nowMs c1 .server (.serverHello serverReply) := by
  have b43 := serverReply_bodies.1
  have b51 : Tls.ExtBodyValid .sh 51 (0 :: 29 :: 0 :: 32 :: publicValue 29) := by
    simpa only [List.cons_append, List.nil_append] using serverReply_bodies.2
  simp +decide [c1_eq, SentServerHello]
  exact ⟨publicValid, b43, b51⟩

theorem c2_eq : c2 =
    { (installHandshake retryCodec crypto cfg c1 serverReply) with
      transcript := (installHandshake retryCodec crypto cfg c1 serverReply).transcript ++
        encode (.serverHello serverReply),
      phase := .encryptedExtensions, firstServerMessage := true,
      randomCounter := c1.randomCounter + 1 } := by
  have phase : c1.phase = .answerHello := rfl
  have notRetry : serverReply.random ≠ retryCodec.retryRandom := by decide
  simp only [c2, commitMessage, applyMessage, notRetry, ↓reduceIte, phase,
    reduceCtorEq, false_or, Bool.or_true, append, encode_eq]

theorem secrets : c2.serverHandshakeSecret ≠ [] ∧ c2.clientHandshakeSecret ≠ [] := by
  have suite : crypto.suite serverReply.cipherSuite = some { info with hash := .sha256 } := by
    simp +decide
  obtain ⟨client, server⟩ := installHandshake_secrets retryCodec crypto cfg c1 serverReply
    { info with hash := .sha256 } suite
  rw [c2_eq, client, server]
  exact ⟨QuicExample.derive_ne supported.records _ _ _ _,
    QuicExample.derive_ne supported.records _ _ _ _⟩

theorem ee_checks :
    Good (handshakeChecks retryCodec crypto cfg c2 .server (.encryptedExtensions quicEE)) ∧
    SenderChecks retryCodec crypto cfg c2.nowMs c2 .server (.encryptedExtensions quicEE) := by
  simp +decide [c2_eq, installHandshake, c1_eq, eeChecks]
  exact groupsBody

/-- Every event is a checked engine transition; secret events report held values. -/
theorem walk : EventPath retryCodec crypto cfg c0 events d := by
  unfold events
  refine .cons (EventStep.took (c := c0) (p := .answerHello) rfl (by simp) took_checks quicEncodable
    (by simp [stateLevel, messageLevel])) ?_
  refine .cons (EventStep.sent (c := c1) (p := .encryptedExtensions)
    (by simp [c1_eq]) (by simp +decide)
    reply_checks.1 reply_checks.2 serverReply_encodable (by simp [stateLevel, messageLevel])
    serverReply_encodable.2) ?_
  refine .cons (EventStep.secret (c := c2) (by simp [levelSecret, secrets.1])) ?_
  refine .cons (EventStep.secret (c := c2) (by simp [levelSecret, secrets.2])) ?_
  refine .cons (EventStep.sent (c := c2) (p := .serverAuth)
    (by simp +decide [c2_eq, installHandshake, c1_eq])
    (by simp [c2_eq]) ee_checks.1 ee_checks.2 ?_
    (by simp [stateLevel, messageLevel]) ?_) (.nil d)
  · simp +decide [Codec.encodable, Tls.Body.syn, Tls.encryptedExtensionsG,
      Tls.extsG, Tls.listVec, Tls.extensionG, Tls.Bound.Holds, Tls.vec]
  · decide

theorem window : ServerAuthWindow d := by
  simp +decide [ServerAuthWindow, d, commitMessage, applyMessage, append, c2_eq,
    installHandshake, c1_eq]

end

end NoCredential

/-- A real QUIC server walk reaches a window that no own continuation can leave. -/
theorem noCredential_stuck :
    ServerAuthWindow NoCredential.d ∧
    ∀ {events : List QuicEvent} {endState : State},
      EventPath HandshakeExample.retryCodec HandshakeExample.crypto NoCredential.cfg
        NoCredential.d events endState →
      (∀ ev ∈ events, ev.Own) → ∀ past : List QuicEvent,
      ServerAuthWindow endState ∧ ¬ QuietAfter NoCredential.cfg past endState := by
  refine ⟨NoCredential.window, fun path own past => ?_⟩
  exact serverAuth_stuck rfl rfl NoCredential.window path own past

#print axioms noCredential_stuck
#print axioms NoCredential.supported
#print axioms NoCredential.prepared
#print axioms NoCredential.clock
#print axioms NoCredential.walk

end TlsEngine
