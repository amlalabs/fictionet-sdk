import TlsQuietWalk
import TlsQuicServiceExample

/-! # A QUIC server with no credential and no PSK aborts with handshake_failure

Decisions 20 and 21. The configuration below is `quicServerConfig` with its
credential and PSK lists empty. It keeps the example's groups and
algorithms, so `quicHello` passes the server's checks.

RFC 8446 section 4.1.1: a server that "cannot negotiate a supported set of
parameters" "MUST abort the handshake with either a handshake_failure or
insufficient_security fatal alert". This server has no PSK the ClientHello
could select and no credential to authenticate with, so:

- it cannot send a ServerHello: one that selects no PSK needs a usable
  credential (`SentServerHello`, sections 4.1.1 and 4.4.3), and none is
  configured (`noCredential_no_serverHello`);
- it takes the ClientHello and aborts with handshake_failure (40), an own
  event `EventStep.aborted` allows (`LocalAbortAllowed`; RFC 9001 section 4.8
  sends it as CONNECTION_CLOSE 0x0128). The walk ends quiet: the state is
  erased and holds no secret (`noCredential_aborts`).
-/

namespace TlsEngine

namespace NoCredential

open HandshakeExample

noncomputable section

def cfg : Config := { quicServerConfig with credentials := [], psks := [] }

theorem supported : Supported retryCodec crypto cfg := retrySupported

def c0 : State := shared

theorem prepared : Prepared retryCodec crypto cfg c0 :=
  .share .start (Step.share start 29 rfl (Or.inl rfl) (by decide))

theorem clock : c0.nowMs < clockLimit := by decide

def c1 : State :=
  commitMessage retryCodec crypto cfg c0 .client (.clientHello quicHello) .answerHello

def events : List QuicEvent :=
  [.took .initial (.clientHello quicHello), .aborted 40]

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

/-- No PSK is configured, so none is known. -/
theorem no_knownPsk : ¬ KnownPsk retryCodec crypto cfg c1 := by
  rintro ⟨_, _, _, _, _, _, _, byId, _⟩
  simp [pskByIdentity] at byId

/-- No credential is configured, so none is usable. -/
theorem no_usable : ¬ UsableCredential retryCodec crypto cfg c1 := by
  rintro ⟨_, mem, _⟩
  simp at mem

/-- RFC 8446 section 4.1.1: handshake_failure is allowed at the ClientHello. -/
theorem abort_allowed : LocalAbortAllowed retryCodec crypto cfg c1 40 := by
  refine ⟨rfl, by rw [c1_eq], Or.inl ⟨Or.inl rfl, Or.inr ⟨no_knownPsk, Or.inr no_usable⟩⟩⟩

/-- Every event is a checked engine transition: the ClientHello taken, then
the abort. -/
theorem walk : EventPath retryCodec crypto cfg c0 events (erase c1) := by
  unfold events
  refine .cons (EventStep.took (c := c0) (p := .answerHello) rfl (by simp) took_checks quicEncodable
    (by simp [stateLevel, messageLevel])) ?_
  refine .cons (EventStep.aborted (c := c1) (by rw [c1_eq]; rfl) abort_allowed) (.nil _)

end

end NoCredential

open HandshakeExample in
/-- Decision 20: a server with no credential sends no ServerHello that
selects no PSK (RFC 8446 sections 4.1.1 and 4.4.3). -/
theorem noCredential_no_serverHello {k : Crypto} {now : Nat} {c : State} {sh : ServerHello}
    (notRetry : sh.random ≠ retryCodec.retryRandom)
    (noPsk : selectedPsk retryCodec NoCredential.cfg (helloOf c) sh = none) :
    ¬ SenderChecks retryCodec k NoCredential.cfg now c .server (.serverHello sh) := by
  rintro ⟨⟨_, _, part, _⟩, _⟩
  simp only [notRetry, ↓reduceIte] at part
  obtain ⟨_, mem, _⟩ := part.2.2.2 noPsk
  simp [NoCredential.cfg] at mem

/-- Decision 21's positive witness: a real QUIC server walk with no credential
and no PSK takes the ClientHello and aborts with handshake_failure (40),
which `LocalAbortAllowed` allows in the state it is taken in. The walk ends
quiet after any history. -/
theorem noCredential_aborts :
    EventPath HandshakeExample.retryCodec HandshakeExample.crypto NoCredential.cfg
        NoCredential.c0 NoCredential.events (erase NoCredential.c1) ∧
      eventsAborted NoCredential.events = some 40 ∧
      LocalAbortAllowed HandshakeExample.retryCodec HandshakeExample.crypto NoCredential.cfg
        NoCredential.c1 40 ∧
      ∀ past : List QuicEvent, QuietAfter NoCredential.cfg past (erase NoCredential.c1) := by
  refine ⟨NoCredential.walk, rfl, NoCredential.abort_allowed, fun past => ⟨?_, ?_⟩⟩
  · intro failed
    simp [erase] at failed
  · intro level fromClient s held
    rw [levelSecret_erase] at held
    cases held

#print axioms noCredential_aborts
#print axioms noCredential_no_serverHello
#print axioms NoCredential.supported
#print axioms NoCredential.prepared
#print axioms NoCredential.clock

end TlsEngine
