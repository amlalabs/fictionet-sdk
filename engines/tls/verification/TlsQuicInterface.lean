import TlsInvariant
import TlsGrammarPrefix

/-! # What TLS provides to QUIC (RFC 9001)

QUIC does not use the TLS record layer. It carries the handshake bytes
itself, in CRYPTO frames at four encryption levels, and protects packets
with keys derived from secrets TLS hands it per level and direction
(RFC 9001 sections 4 and 5). This file states that interface over this
engine's state and messages, for the QUIC engine to import. It does not
build a QUIC mode of the engine; the obligations a QUIC mode must meet are
the fields of `QuicTlsService`.

| RFC 9001 | Requirement | Definition |
| --- | --- | --- |
| 4.1.3 | Handshake bytes are sent and received per encryption level, in order; a message at the wrong level is rejected. Each fits its 24-bit length. | `messageLevel`, `QuicTlsService.sendLevel`, `QuicTlsService.receiveLevel`, `QuicTlsService.sentFits` |
| 4.1.4 | Keys become available per level and direction as the handshake advances, handshake before 1-RTT; no early keys while QUIC has no 0-RTT. | `levelSecret`, `QuicTlsService.secretsAgree`, `QuicTlsService.secretsOrdered`, `QuicTlsService.noEarlyKeys` |
| 4.4 | A server MUST NOT use post-handshake client authentication. | `QuicTlsService.noPostHandshakeAuth` |
| 5.2 | Initial keys come from the client's Destination Connection ID, not from TLS. | `levelSecret` (initial is none) |
| 4.6.1, 8.3 | 0-RTT uses the early traffic secret; clients MUST NOT send EndOfEarlyData. | `messageLevel` (none), `levelSecret` |
| 6 | QUIC does its own key update; endpoints MUST NOT send a TLS KeyUpdate. | `messageLevel` (none) |
| 8.4 | Middlebox compatibility mode (CCS, nonempty legacy_session_id) MUST NOT be used. | `NoCompatibilitySent`, `QuicTlsService.noCompatibility` |
| 8.2 | quic_transport_parameters (0x39) is carried in ClientHello and EncryptedExtensions. | `QuicTlsService.transportParameters` |
| 4.1.1 | Handshake complete is reported to QUIC when both Finished messages are done. | `QuicTlsService.complete` |
-/

namespace TlsEngine

/-- RFC 9001 section 4: the four encryption levels. -/
inductive Level where
  | initial | zeroRtt | handshake | oneRtt
  deriving DecidableEq, Repr

/-- RFC 9001 section 4.1.3: the level each handshake message is carried at.
Post-handshake authentication and tickets use 1-RTT. EndOfEarlyData and
KeyUpdate are never sent over QUIC (sections 8.3 and 6). -/
def messageLevel (connected : Bool) : Body → Option Level
  | .clientHello _ | .serverHello _ => some .initial
  | .encryptedExtensions _ => some .handshake
  | .certificateRequest _ | .certificate _ | .certificateVerify _ | .finished _ =>
      some (if connected then .oneRtt else .handshake)
  | .newSessionTicket _ => some .oneRtt
  | .endOfEarlyData | .keyUpdate _ => none

/-- The stream engine's record epochs, read as QUIC levels: the same keys
protect the same messages. -/
def epochLevel : Epoch → Level
  | .plaintext => .initial
  | .early => .zeroRtt
  | .handshake => .handshake
  | .application _ => .oneRtt

/-- RFC 9001 section 4.1.4: the secret TLS provides for a level and
direction. Initial secrets come from QUIC itself (section 5.2). The 0-RTT
secret exists only from client to server. -/
def levelSecret (c : State) (level : Level) (fromClient : Bool) : Option Bytes :=
  match level with
  | .initial => none
  | .zeroRtt => if fromClient then (c.earlyWrite.or c.earlyRead).map Traffic.secret else none
  | .handshake =>
      let s := if fromClient then c.clientHandshakeSecret else c.serverHandshakeSecret
      if s = [] then none else some s
  | .oneRtt =>
      let s := if fromClient then c.clientApplicationSecret else c.serverApplicationSecret
      if s = [] then none else some s

/-- RFC 9001 section 8.4 ("A client MUST NOT request the use of the TLS 1.3
compatibility mode") and RFC 8446 Appendix D.4 (compatibility mode is
requested with a nonempty legacy_session_id): every well-formed ClientHello
handed to QUIC has an empty legacy_session_id. -/
def NoCompatibilitySent (w : Codec) (sent : List (Level × Bytes)) : Prop :=
  ∀ l bytes ch, (l, bytes) ∈ sent → bytes = w.encode (.clientHello ch) →
    Tls.clientHelloG.syn ch → ch.legacySessionId = []

/-- RFC 9001 section 8.2: the quic_transport_parameters extension. -/
def transportParametersType : UInt16 := 0x39

/-- RFC 9001: what a QUIC mode of this engine must provide. `sent` and
`received` replace the record layer with ordered handshake bytes per level.
`states` are the TLS states the mode passes through, `secrets` the secrets
it hands QUIC (level, direction from the client, secret), `rejects` the
alert TLS raises for handshake bytes QUIC delivers at a level (none when it
accepts them), and `completed` whether it reported the handshake complete.
QUIC has no 0-RTT yet, so the mode holds no early keys. -/
structure QuicTlsService (w : Codec) where
  /-- The handshake bytes handed to QUIC, with their level. -/
  sent : List (Level × Bytes)
  /-- Handshake bytes QUIC delivered, with the level of the packet. -/
  received : List (Level × Bytes)
  states : List State
  secrets : List (Level × Bool × Bytes)
  rejects : Level → Bytes → Option UInt8
  completed : Bool
  /-- Section 4.1.3: every message sent is the exact encoding, at its level,
  and fits the 24-bit length field of its header (RFC 8446 section 4). -/
  sendLevel : ∀ level bytes, (level, bytes) ∈ sent →
    ∃ connected m, bytes = w.encode m ∧ messageLevel connected m = some level ∧
      m.enc.length < 2 ^ 24
  /-- Section 4.1.3: TLS rejects, with an alert, a message QUIC delivered at
  a level no handshake state allows it at. -/
  receiveLevel : ∀ level b, (level, w.encode b) ∈ received →
    (∀ connected, messageLevel connected b ≠ some level) → (rejects level (w.encode b)).isSome
  /-- Section 4.1.4: each secret handed to QUIC is the one a state of the
  mode holds for that level and direction. -/
  secretsAgree : ∀ level fromClient secret, (level, fromClient, secret) ∈ secrets →
    ∃ c ∈ states, levelSecret c level fromClient = some secret
  /-- Section 4.1.4: keys become available level by level as the handshake
  advances, so in each direction the handshake secret is handed to QUIC
  before the 1-RTT secret: no handshake entry follows a 1-RTT entry of the
  same direction. -/
  secretsOrdered : ∀ (i j : Nat) fromClient hs ap,
    secrets[i]? = some (.handshake, fromClient, hs) →
    secrets[j]? = some (.oneRtt, fromClient, ap) → i < j
  /-- Sections 4.6.1 and 4.9.3: no early traffic keys while QUIC has no
  0-RTT, so no 0-RTT secret is ever reported. -/
  noEarlyKeys : ∀ c ∈ states, c.earlyWrite = none ∧ c.earlyRead = none
  /-- Section 8.4: no compatibility mode. -/
  noCompatibility : NoCompatibilitySent w sent
  /-- Section 4.4: "A server MUST NOT use post-handshake client
  authentication": no CertificateRequest is handed to QUIC at 1-RTT. -/
  noPostHandshakeAuth : ∀ level bytes cr, (level, bytes) ∈ sent →
    bytes = w.encode (.certificateRequest cr) → level ≠ .oneRtt
  /-- Section 8.2: every ClientHello and EncryptedExtensions sent carries
  quic_transport_parameters, and one received without it is rejected with
  missing_extension (109; "MUST close the connection with an error of type
  0x016d (equivalent to a fatal TLS missing_extension alert"). -/
  transportParameters :
    (∀ l bytes ch, (l, bytes) ∈ sent → bytes = w.encode (.clientHello ch) → Tls.clientHelloG.syn ch →
      Has ch.exts transportParametersType) ∧
    (∀ l bytes ee, (l, bytes) ∈ sent → bytes = w.encode (.encryptedExtensions ee) →
      Tls.encryptedExtensionsG.syn ee →
      Has ee transportParametersType) ∧
    (∀ l ch, (l, w.encode (.clientHello ch)) ∈ received → Tls.clientHelloG.syn ch →
      ¬ Has ch.exts transportParametersType →
      rejects l (w.encode (.clientHello ch)) = some 109) ∧
    (∀ l ee, (l, w.encode (.encryptedExtensions ee)) ∈ received → Tls.encryptedExtensionsG.syn ee →
      ¬ Has ee transportParametersType → rejects l (w.encode (.encryptedExtensions ee)) = some 109)
  /-- Section 4.1.1: "the TLS handshake is considered complete when the TLS
  stack has reported that the handshake is complete. This happens when the
  TLS stack has both sent a Finished message and verified the peer's
  Finished message." Confirmation (section 4.1.2) is QUIC's. -/
  complete : completed = true ↔ ∃ c ∈ states, c.serverFinished = true ∧ c.clientFinished = true

/-- RFC 8446 section 4: every entry handed to QUIC fits a handshake header
and a 24-bit body. -/
theorem QuicTlsService.sentFits {w : Codec} (svc : QuicTlsService w) :
    ∀ l bytes, (l, bytes) ∈ svc.sent → bytes.length < 2 ^ 24 + 4 := by
  intro l bytes mem
  obtain ⟨_, m, rfl, _, short⟩ := svc.sendLevel l bytes mem
  simp only [Codec.encode, Tls.handshakeG, Tls.u8, List.length_append, List.length_singleton,
    Tls.length_be]
  omega

/-- RFC 9001 section 4.1.4: a QUIC-mode TLS reports no 0-RTT secret. -/
theorem QuicTlsService.noZeroRtt {w : Codec} (svc : QuicTlsService w) (c : State)
    (mem : c ∈ svc.states) (fromClient : Bool) : levelSecret c .zeroRtt fromClient = none := by
  obtain ⟨write, read⟩ := svc.noEarlyKeys c mem
  simp [levelSecret, write, read]

theorem messageLevel_endOfEarlyData (connected : Bool) :
    messageLevel connected .endOfEarlyData = none := rfl

theorem messageLevel_keyUpdate (connected : Bool) (r : UInt8) :
    messageLevel connected (.keyUpdate r) = none := rfl

/-- Every message QUIC carries has a level, and only EndOfEarlyData and
KeyUpdate lack one. -/
theorem messageLevel_isSome (connected : Bool) (m : Body) :
    (messageLevel connected m).isSome ↔ (m ≠ .endOfEarlyData ∧ ∀ r, m ≠ .keyUpdate r) := by
  cases m <;> simp [messageLevel]

/-- RFC 9001 section 4.1.4 for this engine: once a ServerHello has been
committed, both handshake secrets are the RFC 8446 section 7.1 derivations
from the transcript through ServerHello. -/
theorem installHandshake_secrets (w : Codec) (k : Crypto) (cfg : Config) (c : State)
    (sh : ServerHello) (info : SuiteInfo) (suite : k.suite sh.cipherSuite = some info) :
    let d := installHandshake w k cfg c sh
    let h := info.hash
    let psk := selectedPsk w cfg (helloOf c) sh
    let early := extract k h (zeros h) ((psk.map Psk.secret).getD (zeros h))
    let shared := (agreement w k cfg c sh).getD (zeros h)
    let hs := extract k h (derive w k h early "derived" []) shared
    let transcript := c.transcript ++ w.encode (.serverHello sh)
    d.clientHandshakeSecret = derive w k h hs "c hs traffic" transcript ∧
    d.serverHandshakeSecret = derive w k h hs "s hs traffic" transcript := by
  simp [installHandshake, suite]

/-! ## A service that meets every obligation -/

namespace QuicExample

/-- A ClientHello with an empty legacy_session_id and an empty
quic_transport_parameters extension. -/
def hello : ClientHello :=
  ⟨0x0303, List.replicate 32 0, [], [0x1301], [0], some [⟨0x39, []⟩]⟩

def bytes : Bytes := HandshakeExample.codec.encode (.clientHello hello)

theorem hello_syn : Tls.clientHelloG.syn hello := by
  simp [Tls.clientHelloG, hello, Tls.Bound.Holds, Tls.u16, Tls.length_be, Tls.extsG, Tls.listVec,
    Tls.lenWidth, Tls.extensionG, Tls.vec]

theorem hello_short : (Tls.clientHelloG.enc hello).length < 2 ^ 24 := by
  simp [Tls.clientHelloG, hello, Tls.u16, Tls.vec, Tls.be, Tls.lenWidth, Tls.extsG, Tls.listVec,
    Tls.extensionG]

/-- A well-formed ClientHello with the same encoding is `hello`. -/
theorem hello_unique {ch : ClientHello} (syn : Tls.clientHelloG.syn ch)
    (same : bytes = HandshakeExample.codec.encode (.clientHello ch)) : ch = hello := by
  have frame : Tls.handshakeG.enc ⟨Tls.HsType.clientHello, Tls.clientHelloG.enc hello⟩ =
      Tls.handshakeG.enc ⟨Tls.HsType.clientHello, Tls.clientHelloG.enc ch⟩ := same
  have lengths := congrArg List.length frame
  simp only [Tls.handshakeG, Tls.u8, List.length_append, List.length_singleton, Tls.length_be]
    at lengths
  have short : (Tls.clientHelloG.enc ch).length < 2 ^ 24 := by
    have := hello_short
    omega
  have body := (Tls.handshakeG_prefixFree ⟨Tls.HsType.clientHello, _⟩ ⟨Tls.HsType.clientHello, _⟩
    [] [] hello_short short (by simpa using frame)).1
  simp only [Tls.Handshake.mk.injEq, true_and] at body
  exact (Tls.clientHelloG_inj hello_syn syn body).symm

/-- A state holding a client handshake traffic secret and a client
application traffic secret. -/
def state : State := { clientHandshakeSecret := [1], clientApplicationSecret := [2] }

/-- A QUIC-mode TLS client that sent `hello` at the Initial level, was
handed the same ClientHello at the Handshake level (rejected with
unexpected_message), and reported its client handshake secret, then its
client 1-RTT secret. -/
def service : QuicTlsService HandshakeExample.codec where
  sent := [(.initial, bytes)]
  received := [(.handshake, bytes)]
  states := [state]
  secrets := [(.handshake, true, [1]), (.oneRtt, true, [2])]
  rejects l _ := if l = .initial then none else some 10
  completed := false
  sendLevel := by
    intro level b mem
    simp only [List.mem_singleton, Prod.mk.injEq] at mem
    obtain ⟨rfl, rfl⟩ := mem
    exact ⟨false, .clientHello hello, rfl, rfl, hello_short⟩
  receiveLevel := by
    intro level b mem _
    simp only [List.mem_singleton, Prod.mk.injEq] at mem
    obtain ⟨rfl, _⟩ := mem
    simp
  secretsAgree := by
    intro level fromClient secret mem
    simp only [List.mem_cons, List.not_mem_nil, or_false,
      Prod.mk.injEq] at mem
    rcases mem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact ⟨state, List.mem_singleton_self _, by simp [levelSecret, state]⟩
    · exact ⟨state, List.mem_singleton_self _, by simp [levelSecret, state]⟩
  secretsOrdered := by
    intro i j fromClient hs ap hi hj
    match i, j with
    | 0, 1 => decide
    | 0, 0 => simp at hj
    | 1, _ => simp at hi
    | _, j + 2 => simp at hj
    | i + 2, _ => simp at hi
  noEarlyKeys := by
    intro c mem
    rw [List.mem_singleton.mp mem]
    exact ⟨rfl, rfl⟩
  noCompatibility := by
    intro l b ch mem encoded syn
    simp only [List.mem_singleton, Prod.mk.injEq] at mem
    obtain ⟨rfl, rfl⟩ := mem
    rw [hello_unique syn encoded]
    rfl
  noPostHandshakeAuth := by
    intro level b cr mem encoded
    simp only [List.mem_singleton, Prod.mk.injEq] at mem
    obtain ⟨rfl, rfl⟩ := mem
    have first := congrArg List.head? encoded
    simp [bytes, Codec.encode, Tls.handshakeG, Tls.u8, Tls.Body.msgType, Tls.HsType.clientHello,
      Tls.HsType.certificateRequest] at first
  transportParameters := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro l b ch mem encoded syn
      simp only [List.mem_singleton, Prod.mk.injEq] at mem
      obtain ⟨rfl, rfl⟩ := mem
      rw [hello_unique syn encoded]
      simp +decide [Has]
    · intro l b ee mem encoded _
      simp only [List.mem_singleton, Prod.mk.injEq] at mem
      obtain ⟨rfl, rfl⟩ := mem
      have first := congrArg List.head? encoded
      simp [bytes, Codec.encode, Tls.handshakeG, Tls.u8, Tls.Body.msgType, Tls.HsType.clientHello,
        Tls.HsType.encryptedExtensions] at first
    · intro l ch mem syn missing
      simp only [List.mem_singleton, Prod.mk.injEq] at mem
      obtain ⟨rfl, encoded⟩ := mem
      rw [hello_unique syn encoded.symm] at missing
      exact absurd (by simp +decide [Has]) missing
    · intro l ee mem _ _
      simp only [List.mem_singleton, Prod.mk.injEq] at mem
      have first := congrArg List.head? mem.2
      simp [bytes, Codec.encode, Tls.handshakeG, Tls.u8, Tls.Body.msgType, Tls.HsType.clientHello,
        Tls.HsType.encryptedExtensions] at first
  complete := by simp [state]

#print axioms service

/-- The service's obligations are not vacuous: it hands QUIC one
ClientHello, rejects the one delivered at the wrong level, and reports a
secret its state holds. -/
theorem service_nonvacuous :
    service.sent ≠ [] ∧ service.secrets ≠ [] ∧
      service.rejects .handshake bytes = some 10 ∧
      (∀ connected, messageLevel connected (.clientHello hello) ≠ some .handshake) := by
  refine ⟨by simp [service], by simp [service], by simp [service], fun _ => by simp [messageLevel]⟩

/-- `secretsOrdered` is met with entries of both levels in one direction:
the service hands QUIC the client handshake secret, then the client 1-RTT
secret. -/
theorem service_secretsOrdered_nonvacuous :
    service.secrets[0]? = some (.handshake, true, [1]) ∧
      service.secrets[1]? = some (.oneRtt, true, [2]) := by
  simp [service]

end QuicExample

end TlsEngine
