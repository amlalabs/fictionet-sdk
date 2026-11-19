import TlsInvariant
import TlsWindowShape
import TlsRecordRefinement

/-! # Every installed secret is one hash long (decision 14)

RFC 8446 section 7.1: the handshake traffic secrets and the master secret
exist from the ServerHello until the client's Finished, the application
traffic secrets and exporter_master_secret from the server's Finished on,
and resumption_master_secret from the client's Finished on. Each is a
Derive-Secret or HKDF-Extract output, so it is `Hash.length` octets
(`RecordServicesOk.expandLength`, `hmacLength`; RFC 5869 section 2.3), and a
`traffic_upd` expansion (section 7.2) keeps that length. `SecretsHeld` says
so for every reachable state, phase by phase (`Reachable.secretsHeld`).

Since every hash is at least 32 octets long, an installed secret is never
empty: `reachable_exporterMaster` (section 7.5: an exporter is defined once
the server's Finished is in) and `reachable_clientHandshakeSecret` (the
client's handshake secret in the client window, which RFC 9001 section 4.1.4
hands to QUIC before the client's last flight).
-/

namespace TlsEngine

noncomputable section

/-- RFC 8446 section 7.1: every secret of the main key schedule that the
phase says is installed has the length of the negotiated hash. -/
def SecretsHeld (c : State) : Prop :=
  (¬ EarlyPhase c.phase → c.clientFinished = false →
    c.clientHandshakeSecret.length = c.hash.length ∧ c.masterSecret.length = c.hash.length) ∧
  (¬ EarlyPhase c.phase → c.serverFinished = false →
    c.serverHandshakeSecret.length = c.hash.length) ∧
  (c.serverFinished = true →
    c.clientApplicationSecret.length = c.hash.length ∧
    c.serverApplicationSecret.length = c.hash.length ∧ c.exporterMaster.length = c.hash.length) ∧
  (c.clientFinished = true → c.resumptionMaster.length = c.hash.length)

theorem HashAlg.length_pos (h : HashAlg) : 0 < h.length := by
  cases h <;> decide

theorem SecretsHeld.start (now : Nat) : SecretsHeld ({ nowMs := now } : State) := by
  simp [SecretsHeld, EarlyPhase]

theorem SecretsHeld.erase (c : State) : SecretsHeld (erase c) := by
  simp [SecretsHeld, EarlyPhase, TlsEngine.erase]

theorem SecretsHeld.abort {w : Codec} {k : Crypto} {cfg : Config} {c d : State} {a : UInt8}
    {effects : List Effect} (abort : Abort w k cfg c a d effects) : SecretsHeld d := by
  rw [abort.erased]
  exact SecretsHeld.erase c

theorem SecretsHeld.same {c d : State} (same : SameButWrite c d) (h : SecretsHeld c) :
    SecretsHeld d := by
  rw [same]
  exact h

theorem SecretsHeld.bumpRead {cfg : Config} {c : State} (h : SecretsHeld c) :
    SecretsHeld (bumpRead cfg c) := by
  unfold TlsEngine.bumpRead
  split <;> exact h

variable {w : Codec} {k : Crypto} {cfg : Config}

set_option maxHeartbeats 4000000 in
/-- Sections 7.1 and 7.2: a committed message installs secrets one hash
long, erases them, or leaves them. The ServerHello's suite is one the
service implements (`CommitFacts`), and the phase order (`WindowShape`) says
which Finished messages are in. -/
theorem SecretsHeld.commit (services : RecordServicesOk w k) {c : State} {s : Side} {m : Body}
    {p : Phase} (h : SecretsHeld c) (shape : WindowShape c) (order : nextPhase w c s m = some p)
    (facts : CommitFacts k cfg c m) : SecretsHeld (commitMessage w k cfg c s m p) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  obtain ⟨sb, sw, sc, _⟩ := shape
  have suiteOk := facts.1
  clear facts
  unfold SecretsHeld
  rw [commitMessage_phase,
    commitMessage_proj State.clientFinished (fun _ _ => rfl) (fun _ _ _ => rfl),
    commitMessage_proj State.serverFinished (fun _ _ => rfl) (fun _ _ _ => rfl),
    commitMessage_proj State.hash (fun _ _ => rfl) (fun _ _ _ => rfl),
    commitMessage_proj State.clientHandshakeSecret (fun _ _ => rfl) (fun _ _ _ => rfl),
    commitMessage_proj State.masterSecret (fun _ _ => rfl) (fun _ _ _ => rfl),
    commitMessage_proj State.serverHandshakeSecret (fun _ _ => rfl) (fun _ _ _ => rfl),
    commitMessage_proj State.clientApplicationSecret (fun _ _ => rfl) (fun _ _ _ => rfl),
    commitMessage_proj State.serverApplicationSecret (fun _ _ => rfl) (fun _ _ _ => rfl),
    commitMessage_proj State.exporterMaster (fun _ _ => rfl) (fun _ _ _ => rfl),
    commitMessage_proj State.resumptionMaster (fun _ _ => rfl) (fun _ _ _ => rfl)]
  cases m <;> cases s <;> cases hph : c.phase <;>
    simp [nextPhase, hph, EarlyPhase, BeforeServerFinished, InClientWindow] at order h1 h2 sb sw sc ⊢
  all_goals simp only [applyMessage, installEarly, installHandshake, installApplication, setTraffic,
    startResponse, hph]
  all_goals (repeat' split) <;>
    simp_all [derive, expandLabel, extract, services.expandLength, services.hmacLength]

theorem SecretsHeld.consume (services : RecordServicesOk w k) {c d : State} {bytes : Bytes}
    {effects : List Effect} {work : Nat} (h : SecretsHeld c) (shape : WindowShape c)
    (consumed : Consume w k cfg c bytes d effects work) : SecretsHeld d := by
  induction consumed with
  | empty c => exact h
  | «prefix» c bytes _ _ => exact h
  | message _ _ _ _ _ _ _ _ _ _ _ _ received _ ih =>
    cases received
    have order := ‹nextPhase _ _ _ _ = some _›
    have checked := ‹Good (handshakeChecks _ _ _ _ _ _)›
    exact ih (h.commit services shape order (commitFacts_of_checks checked)) (shape.commit order)
  | malformed _ _ _ _ _ _ _ _ abort => exact SecretsHeld.abort abort
  | unknown _ _ _ _ _ _ _ _ abort => exact SecretsHeld.abort abort
  | rejected _ _ _ _ _ _ _ _ _ _ _ abort => exact SecretsHeld.abort abort
  | boundary _ _ _ _ _ _ _ _ _ _ _ abort => exact SecretsHeld.abort abort
  | optional _ _ _ _ _ _ _ _ _ _ _ abort => exact SecretsHeld.abort abort

theorem SecretsHeld.deliver (services : RecordServicesOk w k) {c d : State} {kind : UInt8}
    {bytes : Bytes} {effects : List Effect} (h : SecretsHeld c) (shape : WindowShape c)
    (delivered : Deliver w k cfg c kind bytes d effects) : SecretsHeld d := by
  cases delivered
  case handshake =>
    rename_i consumed
    exact h.consume services shape consumed
  case fatal => exact SecretsHeld.erase c
  case rejected => exact SecretsHeld.abort (by assumption)
  case canceledRejected => exact SecretsHeld.abort (by assumption)
  all_goals exact h

theorem SecretsHeld.receiveRecord (services : RecordServicesOk w k) {c d : State}
    {r : TLSPlaintext} {effects : List Effect} (h : SecretsHeld c) (shape : WindowShape c)
    (received : ReceiveRecord w k cfg c r d effects) : SecretsHeld d := by
  cases received
  case plain =>
    rename_i delivered
    exact h.deliver services shape delivered
  case encrypted =>
    rename_i delivered
    exact SecretsHeld.deliver services
      (SecretsHeld.bumpRead (cfg := cfg) (c := { c with earlySkipEnded := true }) h)
      (WindowShape.bumpRead (cfg := cfg) (c := { c with earlySkipEnded := true }) shape) delivered
  case badHeader => exact SecretsHeld.abort (by assumption)
  case badMac => exact SecretsHeld.abort (by assumption)
  case badInner => exact SecretsHeld.abort (by assumption)
  case skipExceeded => exact SecretsHeld.abort (by assumption)
  case exhausted => exact SecretsHeld.abort (by assumption)
  all_goals exact h

theorem SecretsHeld.localFlight (services : RecordServicesOk w k) {c d : State}
    {messages : List Body} {effects : List Effect} (h : SecretsHeld c) (shape : WindowShape c)
    (flight : LocalFlight w k cfg c messages d effects) : SecretsHeld d := by
  induction flight with
  | last _ _ _ order checked =>
    exact h.commit services shape order (commitFacts_of_checks checked)
  | more _ _ _ _ _ _ _ order checked _ _ _ ih =>
    exact ih (h.commit services shape order (commitFacts_of_checks checked)) (shape.commit order)

/-- Every step keeps every installed secret one hash long. -/
theorem SecretsHeld.step (services : RecordServicesOk w k) {c d : State} {input : Input}
    {effects : List Effect} (h : SecretsHeld c) (shape : WindowShape c)
    (step : Step w k cfg c input d effects) : SecretsHeld d := by
  cases step
  case receive =>
    rename_i received
    exact h.receiveRecord services shape received
  case malformedRecord => exact SecretsHeld.abort (by assumption)
  case send =>
    rename_i order checked _ _ chunks _ _ emit
    have same := chunks.same
    exact emit.preserve _ (fun _ _ h => h)
      ((h.same same).commit services (shape.same same) ((nextPhase_same same _ _).trans order)
        ((commitFacts_of_checks checked).same same))
  case sendFlight =>
    rename_i planned sent _ _ _ _ _ _ flight _ _ _ emit
    have same : SameButWrite planned (sentFlight c planned sent) := rfl
    exact emit.preserve _ (fun _ _ h => h) ((h.localFlight services shape flight).same same)
  case abortNegotiation => exact SecretsHeld.abort (by assumption)
  case invalidSelectedBinder => exact SecretsHeld.abort (by assumption)
  case invalidSelectedBinderFlight => exact SecretsHeld.abort (by assumption)
  case application =>
    have after := h.same (‹SendRecord _ _ _ _ _ _ _ _›).same
    exact after
  case earlyApplication =>
    have after := h.same (‹SendRecord _ _ _ _ _ _ _ _›).same
    exact after
  case close =>
    have after := h.same (‹SendRecord _ _ _ _ _ _ _ _›).same
    exact after
  case cancelClose =>
    have after := h.same (‹SendRecord _ _ _ _ _ _ _ _›).same
    exact after
  case cancel =>
    have after := h.same (‹SendRecord _ _ _ _ _ _ _ _›).same
    exact after
  case truncatedEnd => exact SecretsHeld.erase c
  case transportFailure => exact SecretsHeld.erase c
  case internalFailure => exact SecretsHeld.abort (by assumption)
  all_goals exact h

/-- Decision 14: on every reachable state each installed secret of the main
key schedule is one hash long (RFC 8446 sections 7.1 and 7.2). -/
theorem Reachable.secretsHeld (supported : Supported w k cfg) {e : Endpoint}
    (reach : Reachable w k cfg e) : SecretsHeld e.connection := by
  induction reach with
  | initial => exact SecretsHeld.start _
  | step prior transition ih =>
    cases transition
    case input =>
      exact ih.step supported.recordServices prior.windowShape ‹Step _ _ _ _ _ _ _›
    all_goals exact ih

/-- RFC 8446 section 7.5: once the client's Finished is in, the exporter
master secret is installed, so an exporter has a secret of `Hash.length`
octets to expand (RFC 5869 section 2.3). -/
theorem reachable_exporterMaster (supported : Supported w k cfg) {e : Endpoint}
    (reach : Reachable w k cfg e) (client : e.connection.clientFinished = true)
    (_running : e.connection.failed = false) : e.connection.exporterMaster ≠ [] := by
  obtain ⟨_, _, connected, _⟩ := reach.windowShape
  have server : e.connection.serverFinished = true := by
    have notCert := reachable_not_clientCertificate reach
    obtain ⟨before, window, _, _⟩ := reach.windowShape
    cases hph : e.connection.phase <;>
      simp_all [BeforeServerFinished, InClientWindow]
  have held := (reach.secretsHeld supported).2.2.1 server
  intro empty
  have := held.2.2
  rw [empty] at this
  exact absurd this.symm (Nat.ne_of_gt (HashAlg.length_pos _))

/-- RFC 8446 section 7.1 and RFC 9001 section 4.1.4: a reachable endpoint
between the server's Finished and the client's holds the client handshake
secret, one hash long, so a QUIC client has a Handshake key for its last
flight. -/
theorem reachable_clientHandshakeSecret (supported : Supported w k cfg) {e : Endpoint}
    (reach : Reachable w k cfg e) (server : e.connection.serverFinished = true)
    (own : e.connection.clientFinished = false) :
    e.connection.clientHandshakeSecret.length = e.connection.hash.length ∧
      e.connection.clientHandshakeSecret ≠ [] := by
  obtain ⟨phase, _⟩ := reachable_window reach server own
  have notEarly : ¬ EarlyPhase e.connection.phase := by
    rcases phase with h | h | h <;> simp [EarlyPhase, h]
  have held := ((reach.secretsHeld supported).1 notEarly own).1
  refine ⟨held, fun empty => ?_⟩
  rw [empty] at held
  exact absurd held.symm (Nat.ne_of_gt (HashAlg.length_pos _))

#print axioms Reachable.secretsHeld
#print axioms reachable_exporterMaster
#print axioms reachable_clientHandshakeSecret

end

end TlsEngine
